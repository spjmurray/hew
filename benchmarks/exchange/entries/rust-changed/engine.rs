//! A matching engine for one stock: binary messages in, text events out.
//!
//! Orders live in one pool and are linked, oldest first, into price levels.
//! Each side keeps its levels in a B+tree ordered best price first. Ids are
//! found through an extendible hash table with a random seed, which grows a
//! small shard at a time, so no single message pays for a big rehash. What an
//! iceberg has over a plain order is kept in a pool of its own.

use std::fs::File;
use std::hash::{BuildHasher, RandomState};
use std::io::{ErrorKind, Read, Write};
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;

/// Pools start with this much address space (untouched, so not resident).
/// Blocks this big are grown by the allocator by remapping, not copying.
const RESERVE: usize = 40 << 20;

fn pool<T>() -> Vec<T> {
    Vec::with_capacity(RESERVE / size_of::<T>())
}

#[inline(always)]
fn prefetch<T>(v: &[T], i: usize) {
    #[cfg(target_arch = "x86_64")]
    if i < v.len() {
        use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        // SAFETY: a prefetch has no effect on memory, and i is in bounds.
        unsafe { _mm_prefetch::<_MM_HINT_T0>(v.as_ptr().add(i).cast()) }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (v, i);
}

// ---------------------------------------------------------------- output

const OUT: usize = 64 << 10;

struct Out {
    file: ManuallyDrop<File>,
    buf: Box<[u8]>,
    len: usize,
}

/// The eight digits of n, below 10^8, as bytes from 0 to 9, first digit lowest.
#[inline(always)]
fn digits(n: u64) -> u64 {
    let x = n / 10_000 | (n % 10_000) << 32;
    let hundreds = (x * 10_486 >> 20) & 0x7f_0000_007f;
    let x = hundreds | (x - 100 * hundreds) << 16;
    let tens = (x * 103 >> 10) & 0x000f_000f_000f_000f;
    tens | (x - 10 * tens) << 8
}

const ASCII: u64 = 0x3030_3030_3030_3030;

/// Write n and a space at the start of b, and return how long they are. Up to
/// 24 bytes may be written.
#[inline(always)]
fn write_num(b: &mut [u8; 24], n: u64) -> usize {
    if n < 100_000_000 {
        let d = digits(n);
        // Leading zeros, but the last digit always stays.
        let skip = (d | 1 << 56).trailing_zeros() as usize / 8;
        b[..8].copy_from_slice(&((d | ASCII) >> (8 * skip)).to_le_bytes());
        b[8 - skip] = b' ';
        9 - skip
    } else {
        write_long(b, n)
    }
}

#[inline(never)]
fn write_long(b: &mut [u8; 24], n: u64) -> usize {
    const E8: u64 = 100_000_000;
    let mut t = [b' '; 48];
    t[..8].copy_from_slice(&(digits(n / E8 / E8) | ASCII).to_le_bytes());
    t[8..16].copy_from_slice(&(digits(n / E8 % E8) | ASCII).to_le_bytes());
    t[16..24].copy_from_slice(&(digits(n % E8) | ASCII).to_le_bytes());
    let len = n.ilog10() as usize + 1;
    b.copy_from_slice(&t[24 - len..48 - len]);
    len + 1
}

/// Text of one number and the space after it, ready to copy.
#[derive(Clone, Copy)]
struct Num {
    text: [u8; 24],
    len: usize,
}

impl Num {
    #[inline(always)]
    fn new(n: u64) -> Num {
        let mut text = [0; 24];
        let len = write_num(&mut text, n);
        Num { text, len }
    }
}

impl Out {
    fn new() -> Out {
        // SAFETY: standard output is ours for the whole run and never closed.
        let file = ManuallyDrop::new(unsafe { File::from_raw_fd(1) });
        Out { file, buf: vec![0; OUT + 256].into_boxed_slice(), len: 0 }
    }

    /// Start a line: at least 256 bytes are free afterwards.
    #[inline(always)]
    fn line(&mut self, kind: u8) {
        if self.len >= OUT {
            self.flush();
        }
        self.buf[self.len] = kind;
        self.buf[self.len + 1] = b' ';
        self.len += 2;
    }

    #[inline(always)]
    fn put(&mut self, n: u64) {
        let b = &mut self.buf[self.len..self.len + 24];
        self.len += write_num(b.try_into().unwrap(), n);
    }

    /// The same, for a number already in text.
    #[inline(always)]
    fn num(&mut self, n: &Num) {
        self.buf[self.len..self.len + 24].copy_from_slice(&n.text);
        self.len += n.len;
    }

    /// End a line, putting the newline over the last space.
    #[inline(always)]
    fn end(&mut self) {
        self.buf[self.len - 1] = b'\n';
    }

    fn word(&mut self, w: &str) {
        self.buf[self.len..self.len + w.len()].copy_from_slice(w.as_bytes());
        self.len += w.len();
        self.buf[self.len] = b'\n';
        self.len += 1;
    }

    fn flush(&mut self) {
        if self.len > 0 && self.file.write_all(&self.buf[..self.len]).is_err() {
            // Nobody is listening any more: there is nothing left to do.
            std::process::exit(0);
        }
        self.len = 0;
    }
}

// ---------------------------------------------------------------- id table

const SHARD_BITS: u32 = 12;
const SHARD: usize = 1 << SHARD_BITS;
const SHARD_MASK: usize = SHARD - 1;
const SHARD_MAX: u32 = (SHARD / 5 * 4) as u32;

/// Id to order slot. An entry is `tag << 32 | slot`; 0 is empty, as slot 0 is
/// never used. The tag's top bits pick the shard, its low bits the place.
struct Ids {
    seed: [u64; 4],
    dir: Vec<u32>,
    dir_bits: u32,
    entries: Vec<u64>,
    /// For each shard, how many entries it has and how many top bits it owns.
    shards: Vec<(u32, u32)>,
}

#[inline(always)]
fn fold(a: u64, b: u64) -> u64 {
    let p = a as u128 * b as u128;
    p as u64 ^ (p >> 64) as u64
}

impl Ids {
    fn new() -> Ids {
        let r = RandomState::new();
        let mut entries = pool();
        entries.resize(SHARD, 0);
        Ids {
            seed: [r.hash_one(1), r.hash_one(2) | 1, r.hash_one(3), r.hash_one(4) | 1],
            dir: vec![0],
            dir_bits: 0,
            entries,
            shards: vec![(0, 0)],
        }
    }

    #[inline(always)]
    fn tag(&self, id: u64) -> u32 {
        let [a, b, c, d] = self.seed;
        (fold(fold(id ^ a, b) ^ c, d) >> 32) as u32
    }

    #[inline(always)]
    fn shard(&self, tag: u32) -> usize {
        self.dir[(tag as u64 >> (32 - self.dir_bits)) as usize] as usize
    }

    #[inline(always)]
    fn home(&self, tag: u32) -> usize {
        self.shard(tag) << SHARD_BITS | tag as usize & SHARD_MASK
    }

    #[inline(always)]
    fn table(&self, shard: usize) -> &[u64; SHARD] {
        self.entries[shard << SHARD_BITS..][..SHARD].try_into().unwrap()
    }

    #[inline(always)]
    fn table_mut(&mut self, shard: usize) -> &mut [u64; SHARD] {
        (&mut self.entries[shard << SHARD_BITS..][..SHARD]).try_into().unwrap()
    }

    /// A slot that probably holds the id, for prefetching only.
    #[inline(always)]
    fn guess(&self, tag: u32) -> usize {
        let t = self.table(self.shard(tag));
        let mut at = tag as usize & SHARD_MASK;
        for _ in 0..16 {
            let e = t[at];
            if e == 0 {
                break;
            }
            if (e >> 32) as u32 == tag {
                return e as u32 as usize;
            }
            at = (at + 1) & SHARD_MASK;
        }
        0
    }

    /// The slot with this id, or 0.
    #[inline(always)]
    fn find(&self, orders: &[Order], id: u64, tag: u32) -> u32 {
        let t = self.table(self.shard(tag));
        let mut at = tag as usize & SHARD_MASK;
        loop {
            let e = t[at];
            if e == 0 {
                return 0;
            }
            if (e >> 32) as u32 == tag && orders[e as u32 as usize].id == id {
                return e as u32;
            }
            at = (at + 1) & SHARD_MASK;
        }
    }

    #[inline(always)]
    fn put(t: &mut [u64; SHARD], e: u64) {
        let mut at = (e >> 32) as usize & SHARD_MASK;
        while t[at] != 0 {
            at = (at + 1) & SHARD_MASK;
        }
        t[at] = e;
    }

    #[inline(always)]
    fn insert(&mut self, tag: u32, slot: u32) {
        let mut s = self.shard(tag);
        while self.shards[s].0 >= SHARD_MAX {
            self.split(s, tag);
            s = self.shard(tag);
        }
        self.shards[s].0 += 1;
        Self::put(self.table_mut(s), (tag as u64) << 32 | slot as u64);
    }

    #[cold]
    #[inline(never)]
    fn split(&mut self, s: usize, tag: u32) {
        let bits = self.shards[s].1;
        if bits == self.dir_bits {
            self.dir = self.dir.iter().flat_map(|&d| [d, d]).collect();
            self.dir_bits += 1;
        }
        let new = self.shards.len();
        self.entries.resize((new + 1) << SHARD_BITS, 0);
        // The directory entries of this shard share its top bits; the upper
        // half of them now lead to the new shard.
        let width = 1usize << (self.dir_bits - bits);
        let first = (tag as u64 >> (32 - self.dir_bits)) as usize & !(width - 1);
        self.dir[first + width / 2..first + width].fill(new as u32);
        let old = *self.table(s);
        self.table_mut(s).fill(0);
        let mut moved = 0;
        let mut kept = 0;
        for e in old {
            if e == 0 {
                continue;
            }
            if e >> (63 - bits) & 1 == 1 {
                moved += 1;
                Self::put(self.table_mut(new), e);
            } else {
                kept += 1;
                Self::put(self.table_mut(s), e);
            }
        }
        self.shards[s] = (kept, bits + 1);
        self.shards.push((moved, bits + 1));
    }

    /// Remove the entry for a slot, closing the gap it leaves.
    #[inline(always)]
    fn remove(&mut self, tag: u32, slot: u32) {
        let s = self.shard(tag);
        self.shards[s].0 -= 1;
        let t = self.table_mut(s);
        let mut gap = tag as usize & SHARD_MASK;
        while t[gap] as u32 != slot {
            gap = (gap + 1) & SHARD_MASK;
        }
        let mut at = gap;
        loop {
            at = (at + 1) & SHARD_MASK;
            let e = t[at];
            if e == 0 {
                break;
            }
            let home = (e >> 32) as usize & SHARD_MASK;
            // Move it back unless its home lies after the gap.
            if at.wrapping_sub(home) & SHARD_MASK >= at.wrapping_sub(gap) & SHARD_MASK {
                t[gap] = e;
                gap = at;
            }
        }
        t[gap] = 0;
    }
}

// ---------------------------------------------------------------- price tree

const CAP: usize = 63;
const LINES: usize = size_of::<Node>() / 64;
const MAX_HEIGHT: usize = 24;

/// In a leaf, `keys` are prices' keys and `vals` levels. In a branch, `vals`
/// are children and a child holds keys up to and including its key in `keys`;
/// the last child takes whatever is higher. Unused keys are all `u32::MAX`.
#[derive(Clone)]
#[repr(C)]
struct Node {
    keys: [u32; CAP + 1],
    vals: [u32; CAP],
    n: u32,
}

impl Node {
    const EMPTY: Node = Node { keys: [u32::MAX; CAP + 1], vals: [0; CAP], n: 0 };

    /// How many keys are below k.
    #[inline(always)]
    fn rank(&self, k: u32) -> usize {
        self.keys.iter().map(|&x| (x < k) as u32).sum::<u32>() as usize
    }

    #[inline(always)]
    fn child(&self, k: u32) -> usize {
        self.rank(k).min(self.n as usize - 1)
    }

    fn insert(&mut self, at: usize, k: u32, v: u32) {
        let n = self.n as usize;
        self.keys.copy_within(at..n, at + 1);
        self.vals.copy_within(at..n, at + 1);
        self.keys[at] = k;
        self.vals[at] = v;
        self.n += 1;
    }

    fn remove(&mut self, at: usize) {
        let n = self.n as usize;
        self.keys.copy_within(at + 1..n + 1, at);
        self.vals.copy_within(at + 1..n, at);
        self.keys[n - 1] = u32::MAX;
        self.n -= 1;
    }

    /// Cut the entries from `at` on into a new node.
    fn split_off(&mut self, at: usize) -> Node {
        let n = self.n as usize;
        let mut right = Node::EMPTY;
        right.keys[..n - at].copy_from_slice(&self.keys[at..n]);
        right.vals[..n - at].copy_from_slice(&self.vals[at..n]);
        right.n = (n - at) as u32;
        self.keys[at..].fill(u32::MAX);
        self.n = at as u32;
        right
    }
}

/// A B+tree from key to level; the lowest key is the best price.
struct Tree {
    nodes: Vec<Node>,
    free: Vec<u32>,
    root: u32,
    /// Branches above the leaves.
    height: usize,
}

type Path = [(u32, u32); MAX_HEIGHT];

impl Tree {
    fn new() -> Tree {
        let mut nodes = pool();
        nodes.push(Node::EMPTY);
        Tree { nodes, free: Vec::new(), root: 0, height: 0 }
    }

    fn add(&mut self, node: Node) -> u32 {
        if let Some(i) = self.free.pop() {
            self.nodes[i as usize] = node;
            i
        } else {
            self.nodes.push(node);
            (self.nodes.len() - 1) as u32
        }
    }

    /// Where the key is or would go: its leaf, and its place there.
    #[inline(always)]
    fn seek(&self, k: u32, path: &mut Path) -> (u32, usize) {
        let mut at = self.root;
        for step in &mut path[..self.height] {
            let node = &self.nodes[at as usize];
            let c = node.child(k);
            *step = (at, c as u32);
            at = node.vals[c];
        }
        (at, self.nodes[at as usize].rank(k))
    }

    /// Ask for a node.
    #[inline(always)]
    fn expect(&self, at: u32) {
        #[cfg(target_arch = "x86_64")]
        if let Some(node) = self.nodes.get(at as usize) {
            use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
            let lines = (&raw const *node).cast::<[u32; 16]>();
            for line in 0..LINES {
                // SAFETY: a prefetch has no effect on memory; the line is in the node.
                unsafe { _mm_prefetch::<_MM_HINT_T0>(lines.add(line).cast()) }
            }
        }
    }

    /// The level at the place `seek` gave, or 0.
    #[inline(always)]
    fn get(&self, (leaf, at): (u32, usize), k: u32) -> u32 {
        let node = &self.nodes[leaf as usize];
        if at < node.n as usize && node.keys[at] == k { node.vals[at] } else { 0 }
    }

    /// The lowest key, its level and its leaf; level 0 if the tree is empty.
    fn first(&self) -> (u32, u32, u32) {
        let mut at = self.root;
        for _ in 0..self.height {
            at = self.nodes[at as usize].vals[0];
        }
        let node = &self.nodes[at as usize];
        (node.keys[0], if node.n == 0 { 0 } else { node.vals[0] }, at)
    }

    fn insert(&mut self, path: &Path, (leaf, mut at): (u32, usize), mut k: u32, mut v: u32) {
        let mut node = leaf;
        let mut up = self.height;
        loop {
            let nd = &mut self.nodes[node as usize];
            let n = nd.n as usize;
            if n < CAP {
                nd.insert(at, k, v);
                return;
            }
            // Full. Runs of rising or falling prices leave full leaves behind
            // them; anything else is cut in half.
            let is_leaf = up == self.height;
            let cut = match at {
                _ if !is_leaf => n / 2,
                0 => 1,
                CAP => n - 1,
                _ => n / 2,
            };
            let mut right = nd.split_off(cut);
            if at <= cut {
                nd.insert(at, k, v);
            } else {
                right.insert(at - cut, k, v);
            }
            let bound = nd.keys[nd.n as usize - 1];
            let new = self.add(right);
            // The left half keeps the node, and the right half takes over its
            // entry in the parent, so the parent gains an entry for the left.
            if up == 0 {
                let mut root = Node::EMPTY;
                root.insert(0, bound, node);
                root.insert(1, u32::MAX, new);
                self.root = self.add(root);
                self.height += 1;
                return;
            }
            up -= 1;
            let (parent, c) = path[up];
            self.nodes[parent as usize].vals[c as usize] = new;
            (at, k, v) = (c as usize, bound, node);
            node = parent;
        }
    }

    fn remove(&mut self, k: u32) {
        let mut path = [(0, 0); MAX_HEIGHT];
        let (leaf, at) = self.seek(k, &mut path);
        self.nodes[leaf as usize].remove(at);
        let mut node = leaf;
        for up in (0..self.height).rev() {
            let n = self.nodes[node as usize].n as usize;
            if n >= CAP / 4 {
                return;
            }
            let (parent, c) = path[up];
            let c = c as usize;
            let p = &self.nodes[parent as usize];
            let pn = p.n as usize;
            if n == 0 {
                let p = &mut self.nodes[parent as usize];
                p.remove(c);
                self.free.push(node);
            } else {
                // Join it to a neighbour, if there is one with room to spare.
                let fits = |s: usize| self.nodes[p.vals[s] as usize].n as usize + n <= CAP * 3 / 4;
                let l = if c > 0 && fits(c - 1) {
                    c - 1
                } else if c + 1 < pn && fits(c + 1) {
                    c
                } else {
                    return;
                };
                let (left, right, bound) = (p.vals[l], p.vals[l + 1], p.keys[l]);
                let r = self.nodes[right as usize].clone();
                let ln = &mut self.nodes[left as usize];
                let (a, b) = (ln.n as usize, r.n as usize);
                if up + 1 < self.height {
                    ln.keys[a - 1] = bound;
                }
                ln.keys[a..a + b].copy_from_slice(&r.keys[..b]);
                ln.vals[a..a + b].copy_from_slice(&r.vals[..b]);
                ln.n = (a + b) as u32;
                let p = &mut self.nodes[parent as usize];
                p.vals[l + 1] = left;
                p.remove(l);
                self.free.push(right);
            }
            node = parent;
        }
        // The root was reached: drop branches with nothing to choose between.
        while self.height > 0 && self.nodes[self.root as usize].n <= 1 {
            let old = self.root;
            let nd = &self.nodes[old as usize];
            if nd.n == 0 {
                self.nodes[old as usize] = Node::EMPTY;
                self.height = 0;
                return;
            }
            self.root = nd.vals[0];
            self.height -= 1;
            self.free.push(old);
        }
    }
}

// ---------------------------------------------------------------- book

/// An open order. `level` is its level's index times four, plus `ICE` if it is
/// an iceberg, plus its side. A slot not in use never has `ICE` set.
struct Order {
    id: u64,
    /// What is left; for an iceberg, its place in `Engine::ices` instead.
    quantity: u32,
    level: u32,
    prev: u32,
    next: u32,
}

const ICE: u32 = 2;

/// The quantities of an iceberg. Slots not in use are chained through `shown`.
#[derive(Clone, Copy)]
struct Ice {
    shown: u32,
    hidden: u32,
    show: u32,
}

impl Ice {
    #[inline(always)]
    fn total(&self) -> u32 {
        self.shown + self.hidden
    }

    /// Hold this much, showing no more than `most`.
    #[inline(always)]
    fn set(&mut self, total: u32, most: u32) {
        self.shown = total.min(most);
        self.hidden = total - self.shown;
    }
}

/// Whether an iceberg would show too little of its quantity.
#[inline(always)]
fn thin(show: u32, quantity: u32) -> bool {
    show as u64 * 1000 < quantity as u64
}

/// The orders at one price, oldest at the head.
struct Level {
    /// Shown and hidden together.
    quantity: u64,
    count: u32,
    key: u32,
    head: u32,
    tail: u32,
}

impl Level {
    /// What is hidden here, once `sum_hidden` has been run.
    fn hidden(&self) -> u64 {
        (self.tail as u64) << 32 | self.head as u64
    }
}

const NO_LEVEL: Level = Level { quantity: 0, count: 0, key: 0, head: 0, tail: 0 };

struct Side {
    levels: Vec<Level>,
    /// The sum of all the levels' quantities.
    total: u64,
    /// A chain through `head` of levels not in use.
    free: u32,
    tree: Tree,
    best_key: u32,
    /// 0 if the side is empty.
    best: u32,
    /// The leaf that holds the best key, as of the last time it was sought.
    first_leaf: u32,
}

/// The order that puts the best price of a side first. Its own inverse.
#[inline(always)]
fn key(side: usize, price: u32) -> u32 {
    if side == 0 { !price } else { price }
}

impl Side {
    fn new() -> Side {
        let mut levels = pool();
        levels.push(NO_LEVEL);
        Side { levels, total: 0, free: 0, tree: Tree::new(), best_key: 0, best: 0, first_leaf: 0 }
    }

    /// The level with this key, made if need be.
    #[inline(always)]
    fn level(&mut self, k: u32) -> u32 {
        if self.best != 0 && self.best_key == k {
            return self.best;
        }
        let mut path = [(0, 0); MAX_HEIGHT];
        let place = self.tree.seek(k, &mut path);
        let found = self.tree.get(place, k);
        if found != 0 {
            return found;
        }
        let fresh = Level { key: k, ..NO_LEVEL };
        let l = if self.free != 0 {
            let l = self.free;
            self.free = self.levels[l as usize].head;
            self.levels[l as usize] = fresh;
            l
        } else {
            self.levels.push(fresh);
            (self.levels.len() - 1) as u32
        };
        self.tree.insert(&path, place, k, l);
        if self.best == 0 || k < self.best_key {
            (self.best_key, self.best) = (k, l);
        }
        l
    }

    /// Ask for the memory a long sweep will soon need.
    #[inline(always)]
    fn look_ahead(&self, orders: &[Order]) {
        if self.tree.height > 0 {
            let leaf = &self.tree.nodes[self.first_leaf as usize];
            if leaf.n > 8 {
                prefetch(&self.levels, leaf.vals[8] as usize);
                prefetch(orders, self.levels[leaf.vals[4] as usize].head as usize);
            }
        }
    }

    /// Whether the orders with keys up to `reach` have `want` between them.
    #[inline(always)]
    fn holds(&self, reach: u32, want: u32) -> bool {
        if self.best == 0 || self.best_key > reach || self.total < want as u64 {
            return false;
        }
        self.levels[self.best as usize].quantity >= want as u64
            || self.count_up(self.tree.root, 0, reach, &mut (want as u64))
    }

    /// Take the quantities under a node from `want`, best first, until it is
    /// met (true) or there are no more in reach (false).
    fn count_up(&self, at: u32, depth: usize, reach: u32, want: &mut u64) -> bool {
        let node = &self.tree.nodes[at as usize];
        let n = node.n as usize;
        if depth < self.tree.height {
            for c in 0..n {
                if self.count_up(node.vals[c], depth + 1, reach, want) {
                    return true;
                }
                if node.keys[c] >= reach {
                    return false;
                }
            }
            return false;
        }
        let vals = &node.vals[..node.keys[..n].partition_point(|&k| k <= reach)];
        for (i, &l) in vals.iter().enumerate() {
            if let Some(&ahead) = vals.get(i + 12) {
                prefetch(&self.levels, ahead as usize);
            }
            let has = self.levels[l as usize].quantity;
            if has >= *want {
                return true;
            }
            *want -= has;
        }
        false
    }

    /// Drop a level that has no orders left.
    fn drop_level(&mut self, l: u32) {
        let lv = &mut self.levels[l as usize];
        let k = lv.key;
        lv.head = self.free;
        self.free = l;
        self.tree.remove(k);
        if l == self.best {
            (self.best_key, self.best, self.first_leaf) = self.tree.first();
        }
    }
}

struct Engine {
    limit: u32,
    open: u32,
    orders: Vec<Order>,
    /// A chain through `next` of slots not in use.
    free: u32,
    ices: Vec<Ice>,
    /// A chain of slots in `ices` not in use.
    free_ice: u32,
    ids: Ids,
    sides: [Side; 2],
    out: Out,
    trades: u64,
    volume: u64,
    value: u64,
}

#[derive(Clone, Copy, Default)]
struct Msg {
    kind: u8,
    side: u8,
    tag: u32,
    price: u32,
    quantity: u32,
    show: u32,
    id: u64,
    slot: u32,
}

const NEW: u8 = 1;
const CANCEL: u8 = 2;
const AMEND: u8 = 3;
const FILL_OR_KILL: u8 = 4;
const ICEBERG: u8 = 5;

impl Msg {
    /// Whether it is about an order that should be open.
    #[inline(always)]
    fn seeks_open(&self) -> bool {
        self.kind == CANCEL || self.kind == AMEND
    }
}

impl Engine {
    fn new(limit: u32, out: Out) -> Engine {
        let mut orders = pool();
        orders.push(Order { id: 0, quantity: 0, level: 0, prev: 0, next: 0 });
        let mut ices = pool();
        ices.push(Ice { shown: 0, hidden: 0, show: 0 });
        Engine {
            limit,
            open: 0,
            orders,
            free: 0,
            ices,
            free_ice: 0,
            ids: Ids::new(),
            sides: [Side::new(), Side::new()],
            out,
            trades: 0,
            volume: 0,
            value: 0,
        }
    }

    #[cold]
    #[inline(never)]
    fn reject(&mut self, id: u64, why: &str) {
        self.out.line(b'R');
        self.out.put(id);
        self.out.word(why);
    }

    /// Trade an incoming order; returns what is left of it.
    #[inline(always)]
    fn trade(&mut self, side: usize, id: u64, price: u32, quantity: u32) -> u32 {
        let reach = key(1 - side, price);
        let book = &self.sides[1 - side];
        if book.best == 0 || book.best_key > reach {
            return quantity;
        }
        self.trade_on(side, id, reach, quantity)
    }

    #[inline(never)]
    fn trade_on(&mut self, side: usize, id: u64, reach: u32, mut left: u32) -> u32 {
        let incoming = Num::new(id);
        let book = &mut self.sides[1 - side];
        // Ids of filled orders wait here while their table entries load.
        let mut gone = [(0, 0); 16];
        let mut waiting = 0;
        while left > 0 && book.best != 0 && book.best_key <= reach {
            let l = book.best;
            let price = key(1 - side, book.best_key);
            let price_text = Num::new(price as u64);
            let level = &mut book.levels[l as usize];
            let mut traded = 0u64;
            let mut at = level.head;
            while left > 0 && at != 0 {
                let o = &mut self.orders[at as usize];
                let ice = o.level & ICE != 0;
                let shown = if ice {
                    &mut self.ices[o.quantity as usize].shown
                } else {
                    &mut o.quantity
                };
                let q = left.min(*shown);
                left -= q;
                *shown -= q;
                let more = *shown > 0;
                traded += q as u64;
                self.trades += 1;
                self.value = self.value.saturating_add(price as u64 * q as u64);
                self.out.line(b'T');
                self.out.num(&incoming);
                self.out.put(o.id);
                self.out.num(&price_text);
                self.out.put(q as u64);
                self.out.end();
                if more {
                    break;
                }
                if ice {
                    let i = o.quantity;
                    let x = &mut self.ices[i as usize];
                    if x.hidden > 0 {
                        // Show more, behind the others if there are any.
                        x.set(x.hidden, x.show);
                        if o.next != 0 {
                            let next = o.next;
                            (o.prev, o.next) = (level.tail, 0);
                            self.orders[level.tail as usize].next = at;
                            level.tail = at;
                            prefetch(&self.orders, next as usize);
                            at = next;
                        }
                        continue;
                    }
                    x.shown = self.free_ice;
                    self.free_ice = i;
                    o.level = 0;
                }
                let (tag, next) = (self.ids.tag(o.id), o.next);
                o.next = self.free;
                self.free = at;
                prefetch(&self.orders, next as usize);
                if waiting == gone.len() {
                    gone.iter().for_each(|&(tag, slot)| self.ids.remove(tag, slot));
                    waiting = 0;
                }
                prefetch(&self.ids.entries, self.ids.home(tag));
                gone[waiting] = (tag, at);
                waiting += 1;
                self.open -= 1;
                level.count -= 1;
                at = next;
            }
            self.volume = self.volume.saturating_add(traded);
            level.quantity -= traded;
            book.total -= traded;
            level.head = at;
            if at == 0 {
                book.drop_level(l);
                book.look_ahead(&self.orders);
            } else {
                self.orders[at as usize].prev = 0;
            }
        }
        gone[..waiting].iter().for_each(|&(tag, slot)| self.ids.remove(tag, slot));
        left
    }

    /// Put an order at the back of its price. `ice` is its place in `ices`, or
    /// 0 if it is a plain order.
    #[inline(always)]
    fn rest(&mut self, slot: u32, side: usize, id: u64, price: u32, quantity: u32, ice: u32) {
        let (own, flag) = if ice != 0 {
            let x = &mut self.ices[ice as usize];
            x.set(quantity, x.show);
            (ice, ICE)
        } else {
            (quantity, 0)
        };
        let book = &mut self.sides[side];
        let l = book.level(key(side, price));
        let level = &mut book.levels[l as usize];
        let prev = level.tail;
        let o = Order { id, quantity: own, level: l << 2 | flag | side as u32, prev, next: 0 };
        self.orders[slot as usize] = o;
        if level.count == 0 {
            self.orders[slot as usize].prev = 0;
            level.head = slot;
        } else {
            self.orders[prev as usize].next = slot;
        }
        level.tail = slot;
        level.count += 1;
        level.quantity += quantity as u64;
        book.total += quantity as u64;
    }

    /// Take an order out of its price, leaving its slot and id alone.
    #[inline(always)]
    fn leave(&mut self, slot: u32) {
        let Order { mut quantity, level, prev, next, .. } = self.orders[slot as usize];
        if level & ICE != 0 {
            quantity = self.ices[quantity as usize].total();
        }
        let book = &mut self.sides[(level & 1) as usize];
        let l = level >> 2;
        let level = &mut book.levels[l as usize];
        level.count -= 1;
        level.quantity -= quantity as u64;
        book.total -= quantity as u64;
        if level.count == 0 {
            book.drop_level(l);
            return;
        }
        if prev == 0 {
            level.head = next;
        } else {
            self.orders[prev as usize].next = next;
        }
        if next == 0 {
            level.tail = prev;
        } else {
            self.orders[next as usize].prev = prev;
        }
    }

    /// Give back the slot and id of an order that is in no level.
    #[inline(always)]
    fn close(&mut self, slot: u32, tag: u32) {
        self.ids.remove(tag, slot);
        let o = &mut self.orders[slot as usize];
        if o.level & ICE != 0 {
            self.ices[o.quantity as usize].shown = self.free_ice;
            self.free_ice = o.quantity;
            o.level = 0;
        }
        o.next = self.free;
        self.free = slot;
        self.open -= 1;
    }

    /// A new order or, if `ICEBERG`, an iceberg.
    #[inline(always)]
    fn new_order<const ICEBERG: bool>(&mut self, m: &Msg) {
        if m.side > 1 {
            return self.reject(m.id, "side");
        }
        if m.price == 0 || m.quantity == 0 || ICEBERG && m.show == 0 {
            return self.reject(m.id, "zero");
        }
        if ICEBERG && thin(m.show, m.quantity) {
            return self.reject(m.id, "thin");
        }
        if self.ids.find(&self.orders, m.id, m.tag) != 0 {
            return self.reject(m.id, "duplicate");
        }
        if self.open >= self.limit {
            return self.reject(m.id, "busy");
        }
        let side = m.side as usize;
        let left = self.trade(side, m.id, m.price, m.quantity);
        if left == 0 {
            return;
        }
        let slot = if self.free != 0 {
            let s = self.free;
            self.free = self.orders[s as usize].next;
            s
        } else {
            self.orders.push(Order { id: 0, quantity: 0, level: 0, prev: 0, next: 0 });
            (self.orders.len() - 1) as u32
        };
        self.open += 1;
        self.ids.insert(m.tag, slot);
        let ice = if ICEBERG { self.new_ice(m.show) } else { 0 };
        self.rest(slot, side, m.id, m.price, left, ice);
    }

    #[inline(always)]
    fn new_ice(&mut self, show: u32) -> u32 {
        let fresh = Ice { shown: 0, hidden: 0, show };
        if self.free_ice != 0 {
            let i = self.free_ice;
            self.free_ice = self.ices[i as usize].shown;
            self.ices[i as usize] = fresh;
            i
        } else {
            self.ices.push(fresh);
            (self.ices.len() - 1) as u32
        }
    }

    #[inline(always)]
    fn fill_or_kill(&mut self, m: &Msg) {
        if m.side > 1 {
            return self.reject(m.id, "side");
        }
        if m.price == 0 || m.quantity == 0 {
            return self.reject(m.id, "zero");
        }
        if self.ids.find(&self.orders, m.id, m.tag) != 0 {
            return self.reject(m.id, "duplicate");
        }
        let side = m.side as usize;
        let reach = key(1 - side, m.price);
        if !self.sides[1 - side].holds(reach, m.quantity) {
            return self.reject(m.id, "unfilled");
        }
        self.trade_on(side, m.id, reach, m.quantity);
    }

    #[inline(always)]
    fn cancel(&mut self, m: &Msg) {
        let slot = self.ids.find(&self.orders, m.id, m.tag);
        if slot == 0 {
            return self.reject(m.id, "unknown");
        }
        self.leave(slot);
        self.close(slot, m.tag);
    }

    #[inline(always)]
    fn amend(&mut self, m: &Msg) {
        if m.price == 0 || m.quantity == 0 {
            return self.reject(m.id, "zero");
        }
        let slot = self.ids.find(&self.orders, m.id, m.tag);
        if slot == 0 {
            return self.reject(m.id, "unknown");
        }
        let o = &mut self.orders[slot as usize];
        let side = (o.level & 1) as usize;
        let ice = if o.level & ICE != 0 { o.quantity } else { 0 };
        let x = &mut self.ices[ice as usize];
        let has = if ice != 0 { x.total() } else { o.quantity };
        if ice != 0 && thin(x.show, m.quantity) {
            return self.reject(m.id, "thin");
        }
        let book = &mut self.sides[side];
        let level = &mut book.levels[(o.level >> 2) as usize];
        if level.key == key(side, m.price) && (m.quantity <= has || o.next == 0) {
            // It keeps its place, or is already last and so stays there. An
            // unchanged price cannot trade, or it would have done so before.
            level.quantity = level.quantity - has as u64 + m.quantity as u64;
            book.total = book.total - has as u64 + m.quantity as u64;
            if ice != 0 {
                x.set(m.quantity, if m.quantity <= has { x.shown } else { x.show });
            } else {
                o.quantity = m.quantity;
            }
            return;
        }
        self.leave(slot);
        let left = self.trade(side, m.id, m.price, m.quantity);
        if left == 0 {
            self.close(slot, m.tag);
        } else {
            self.rest(slot, side, m.id, m.price, left, ice);
        }
    }

    /// Ask for the tree nodes, levels and last orders that messages will need.
    #[inline(never)]
    fn expect_levels(&self, batch: &[Msg]) {
        // Side, key and node of each place that will be sought.
        let mut seeks = [(0, 0, 0); 2 * BATCH];
        let mut n = 0;
        let mut add = |side: usize, k: u32| {
            seeks[n] = (side, k, self.sides[side].tree.root);
            n += 1;
        };
        for m in batch {
            let mut side = (m.side & 1) as usize;
            if m.seeks_open() {
                let l = self.orders[m.slot as usize].level;
                side = (l & 1) as usize;
                let level = &self.sides[side].levels[(l >> 2) as usize];
                if level.count == 1 {
                    add(side, level.key);
                }
            }
            if m.kind != CANCEL && m.kind != FILL_OR_KILL {
                add(side, key(side, m.price));
            }
        }
        let seeks = &mut seeks[..n];
        // Go down the trees together, a step at a time.
        for depth in 0..self.sides[0].tree.height.max(self.sides[1].tree.height) {
            for (side, k, at) in &mut *seeks {
                let tree = &self.sides[*side].tree;
                if depth < tree.height {
                    let node = &tree.nodes[*at as usize];
                    *at = node.vals[node.child(*k)];
                    tree.expect(*at);
                }
            }
        }
        for (side, k, at) in &mut *seeks {
            let book = &self.sides[*side];
            let place = (*at, book.tree.nodes[*at as usize].rank(*k));
            *at = book.tree.get(place, *k);
            prefetch(&book.levels, *at as usize);
        }
        for (side, _, l) in seeks {
            prefetch(&self.orders, self.sides[*side].levels[*l as usize].tail as usize);
        }
    }

    /// Carry out some messages. Memory they will need is asked for first, in
    /// steps, so that they wait for it together and not one after another.
    /// Nothing seen in those steps is relied on: earlier messages may change it.
    #[inline(always)]
    fn run(&mut self, batch: &mut [Msg]) {
        if self.orders.len() > 4096 {
            for m in &mut *batch {
                if m.seeks_open() {
                    m.slot = self.ids.guess(m.tag) as u32;
                    prefetch(&self.orders, m.slot as usize);
                }
            }
            for m in &*batch {
                if m.seeks_open() {
                    let o = &self.orders[m.slot as usize];
                    prefetch(&self.orders, o.prev as usize);
                    prefetch(&self.orders, o.next as usize);
                    prefetch(&self.sides[(o.level & 1) as usize].levels, (o.level >> 2) as usize);
                    if o.level & ICE != 0 {
                        prefetch(&self.ices, o.quantity as usize);
                    }
                }
            }
            if self.sides[0].tree.height + self.sides[1].tree.height > 2 {
                self.expect_levels(batch);
            }
        }
        for m in &*batch {
            match m.kind {
                NEW => self.new_order::<false>(m),
                CANCEL => self.cancel(m),
                AMEND => self.amend(m),
                FILL_OR_KILL => self.fill_or_kill(m),
                _ => self.new_order::<true>(m),
            }
        }
    }

    /// Put the sum of what is hidden at each level, in two halves, where the
    /// ends of its list were. This spares levels a field, and trades the work
    /// of keeping it. The lists are of no more use after it.
    fn sum_hidden(&mut self) {
        for level in self.sides.iter_mut().flat_map(|s| &mut s.levels) {
            (level.head, level.tail) = (0, 0);
        }
        if self.ices.len() == 1 {
            return;
        }
        for at in 0..self.orders.len() {
            if let Some(o) = self.orders.get(at + 16)
                && o.level & ICE != 0
            {
                prefetch(&self.ices, o.quantity as usize);
                prefetch(&self.sides[(o.level & 1) as usize].levels, (o.level >> 2) as usize);
            }
            let o = &self.orders[at];
            if o.level & ICE != 0 {
                let book = &mut self.sides[(o.level & 1) as usize];
                let level = &mut book.levels[(o.level >> 2) as usize];
                let sum = level.hidden() + self.ices[o.quantity as usize].hidden as u64;
                (level.head, level.tail) = (sum as u32, (sum >> 32) as u32);
            }
        }
    }

    fn finish(&mut self, end: &str) {
        self.sum_hidden();
        for (side, name) in [(0, b'B'), (1, b'S')] {
            let book = &self.sides[side];
            // Walk the tree in key order, a node at a time.
            let mut stack = vec![(book.tree.root, 0)];
            while let Some((at, depth)) = stack.pop() {
                let node = &book.tree.nodes[at as usize];
                let vals = &node.vals[..node.n as usize];
                if depth < book.tree.height {
                    stack.extend(vals.iter().rev().map(|&c| (c, depth + 1)));
                    continue;
                }
                for &l in vals {
                    prefetch(&book.levels, l as usize);
                }
                for &l in vals {
                    let level = &book.levels[l as usize];
                    self.out.line(name);
                    self.out.put(key(side, level.key) as u64);
                    self.out.put(level.count as u64);
                    self.out.put(level.quantity - level.hidden());
                    self.out.put(level.hidden());
                    self.out.end();
                }
            }
        }
        self.out.line(b'E');
        self.out.put(self.trades);
        self.out.put(self.volume);
        self.out.put(self.value);
        self.out.word(end);
        self.out.flush();
    }
}

// ---------------------------------------------------------------- input

struct Input {
    file: ManuallyDrop<File>,
    buf: Box<[u8]>,
    from: usize,
    to: usize,
}

impl Input {
    /// Read more after what is left. False at the end of the input.
    fn more(&mut self) -> bool {
        self.buf.copy_within(self.from..self.to, 0);
        self.to -= self.from;
        self.from = 0;
        loop {
            match self.file.read(&mut self.buf[self.to..]) {
                Ok(n) => {
                    self.to += n;
                    return n > 0;
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(_) => return false,
            }
        }
    }
}

#[inline(always)]
fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

#[inline(always)]
fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

const BATCH: usize = 32;

fn main() {
    // SAFETY: standard input is ours for the whole run and never closed.
    let file = ManuallyDrop::new(unsafe { File::from_raw_fd(0) });
    let mut input = Input { file, buf: vec![0; 128 << 10].into_boxed_slice(), from: 0, to: 0 };
    let mut ended = false;
    while input.to < 4 && !ended {
        ended = !input.more();
    }
    let limit = if ended { 0 } else { u32_at(&input.buf, 0) };
    let mut engine = Engine::new(limit, Out::new());
    if ended {
        return engine.finish("cut");
    }
    input.from = 4;

    let mut batch = [Msg::default(); BATCH];
    let end = loop {
        let mut n = 0;
        let mut bad = false;
        let mut rest = &input.buf[input.from..input.to];
        while n < BATCH {
            let Some(&kind) = rest.first() else { break };
            let size = match kind {
                NEW | FILL_OR_KILL => 18,
                CANCEL => 9,
                AMEND => 17,
                ICEBERG => 22,
                _ => {
                    bad = true;
                    break;
                }
            };
            if rest.len() < size {
                break;
            }
            let (b, after) = rest.split_at(size);
            rest = after;
            let m = &mut batch[n];
            m.kind = kind;
            match kind {
                NEW | FILL_OR_KILL | ICEBERG => {
                    m.side = b[1];
                    m.id = u64_at(b, 2);
                    m.price = u32_at(b, 10);
                    m.quantity = u32_at(b, 14);
                    if kind == ICEBERG {
                        m.show = u32_at(b, 18);
                    }
                }
                CANCEL => m.id = u64_at(b, 1),
                _ => {
                    m.id = u64_at(b, 1);
                    m.price = u32_at(b, 9);
                    m.quantity = u32_at(b, 13);
                }
            }
            m.tag = engine.ids.tag(m.id);
            prefetch(&engine.ids.entries, engine.ids.home(m.tag));
            n += 1;
        }
        let left = rest.len();
        input.from = input.to - left;
        engine.run(&mut batch[..n]);
        if bad {
            break "bad";
        }
        if n < BATCH {
            // Let out what has happened before waiting for more.
            engine.out.flush();
            if !input.more() {
                break if left == 0 { "ok" } else { "cut" };
            }
        }
    };
    engine.finish(end);
}
