//! A matching engine for a single stock. See SPEC.md.
//!
//! - Orders live in a slab, linked into a queue per price level.
//! - `Ids` maps an order id to its slab index: open addressing under a randomly
//!   keyed hash, so hostile ids cannot be made to collide.
//! - `Tree` is a B+ tree from price to level. The book is never crossed between
//!   messages, so one tree holds both sides: every price at or below the best
//!   bid is a buy, the rest are sells.
//! - Messages are decoded in small batches, which lets the memory each one will
//!   need be prefetched. The prefetch passes are only hints.

use std::fs::File;
use std::hash::{BuildHasher, RandomState};
use std::io::{ErrorKind, Read, Write};
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;

/// Index 0 of every slab is reserved, and means "none".
const NIL: u32 = 0;

#[inline(always)]
fn prefetch<T>(v: &[T], i: usize) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        // A prefetch never faults, whatever the address.
        use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        _mm_prefetch::<_MM_HINT_T0>(v.as_ptr().wrapping_add(i) as *const i8);
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (v, i);
}

// ---------------------------------------------------------------- output

const OUT_CAP: usize = 1 << 16;
/// Longer than any line: "T", two 20-digit and two 10-digit numbers, or "E",
/// three 20-digit numbers and a word.
const LINE_MAX: usize = 96;

struct Out {
    buf: Box<[u8]>,
    len: usize,
    file: ManuallyDrop<File>,
    dead: bool,
}

/// The eight decimal digits of a number below 100,000,000, one to a byte, the
/// first in the lowest byte. Each step halves the fields: 8 digits to 4 and 4,
/// then to 2s, then to 1s.
#[inline(always)]
fn digits8(v: u32) -> u64 {
    let x = (v / 10_000) as u64 | ((v % 10_000) as u64) << 32;
    let q = (x * 10_486 >> 20) & 0x0000_007f_0000_007f;
    let x = q + ((x - q * 100) << 16);
    let q = (x * 103 >> 10) & 0x000f_000f_000f_000f;
    q + ((x - q * 10) << 8)
}

impl Out {
    fn new() -> Self {
        Out {
            buf: vec![0; OUT_CAP].into_boxed_slice(),
            len: 0,
            file: ManuallyDrop::new(unsafe { File::from_raw_fd(1) }),
            dead: false,
        }
    }

    #[cold]
    #[inline(never)]
    fn flush(&mut self) {
        if !self.dead && self.len > 0 && self.file.write_all(&self.buf[..self.len]).is_err() {
            self.dead = true;
        }
        self.len = 0;
    }

    /// Start a line, making sure that all of it will fit.
    #[inline(always)]
    fn line(&mut self, kind: u8) {
        if self.len + LINE_MAX > OUT_CAP {
            self.flush();
        }
        self.buf[self.len] = kind;
        self.len += 1;
    }

    #[inline(always)]
    fn end(&mut self) {
        self.buf[self.len] = b'\n';
        self.len += 1;
    }

    #[inline(always)]
    fn word(&mut self, w: &str) {
        self.buf[self.len] = b' ';
        self.len += 1;
        self.buf[self.len..self.len + w.len()].copy_from_slice(w.as_bytes());
        self.len += w.len();
    }

    /// A space, then the number.
    #[inline(always)]
    fn num(&mut self, v: u64) {
        const E8: u64 = 100_000_000;
        self.buf[self.len] = b' ';
        self.len += 1;
        if v < E8 {
            self.first(v as u32);
        } else if v < E8 * E8 {
            self.first((v / E8) as u32);
            self.rest((v % E8) as u32);
        } else {
            let high = v / E8;
            self.first((high / E8) as u32);
            self.rest((high % E8) as u32);
            self.rest((v % E8) as u32);
        }
    }

    /// Up to eight digits, without leading zeros.
    #[inline(always)]
    fn first(&mut self, v: u32) {
        let d = digits8(v);
        // The last digit is always shown.
        let zeros = (d | 1 << 56).trailing_zeros() / 8;
        self.put8((d | ASCII) >> (8 * zeros));
        self.len += 8 - zeros as usize;
    }

    /// Exactly eight digits.
    #[inline(always)]
    fn rest(&mut self, v: u32) {
        self.put8(digits8(v) | ASCII);
        self.len += 8;
    }

    #[inline(always)]
    fn put8(&mut self, d: u64) {
        self.buf[self.len..self.len + 8].copy_from_slice(&d.to_le_bytes());
    }
}

const ASCII: u64 = 0x3030_3030_3030_3030;

// ---------------------------------------------------------------- ids

/// Each slot is 0 when empty, else the 32-bit hash above the order's index.
/// Linear probing; removal shifts entries back, so there are no tombstones.
struct Ids {
    slots: Vec<u64>,
    used: usize,
    room: usize,
    key: [u64; 4],
}

impl Ids {
    fn new() -> Self {
        let s = RandomState::new();
        Ids {
            slots: vec![0; 1024],
            used: 0,
            room: 768,
            key: [s.hash_one(1), s.hash_one(2) | 1, s.hash_one(3), s.hash_one(4) | 1],
        }
    }

    #[inline(always)]
    fn hash(&self, id: u64) -> u32 {
        let fold = |a: u64, b: u64| {
            let m = a as u128 * b as u128;
            m as u64 ^ (m >> 64) as u64
        };
        let t = fold(id ^ self.key[0], self.key[1]);
        (fold(t ^ self.key[2], self.key[3]) >> 32) as u32
    }

    #[inline(always)]
    fn home(&self, hash: u32) -> usize {
        ((hash as u64 * self.slots.len() as u64) >> 32) as usize
    }

    #[inline(always)]
    fn after(&self, i: usize) -> usize {
        if i + 1 == self.slots.len() { 0 } else { i + 1 }
    }

    /// The slot and the index of the open order with this id. If there is none,
    /// the slot is the empty one it would take, and the index is NIL.
    #[inline(always)]
    fn find(&self, hash: u32, id: u64, orders: &[Order]) -> (usize, u32) {
        let mut i = self.home(hash);
        loop {
            let s = self.slots[i];
            if s == 0 {
                return (i, NIL);
            }
            if (s >> 32) as u32 == hash && orders[s as u32 as usize].id == id {
                return (i, s as u32);
            }
            i = self.after(i);
        }
    }

    /// Like `find`, going by the hash alone and never touching the orders.
    #[inline(always)]
    fn guess(&self, hash: u32) -> u32 {
        let mut i = self.home(hash);
        loop {
            let s = self.slots[i];
            if s == 0 || (s >> 32) as u32 == hash {
                return s as u32;
            }
            i = self.after(i);
        }
    }

    /// Add an order that is absent. `slot` is what `find` gave for it, if
    /// nothing has been removed since.
    #[inline(always)]
    fn insert(&mut self, slot: Option<usize>, hash: u32, order: u32) {
        let entry = (hash as u64) << 32 | order as u64;
        self.used += 1;
        if self.used <= self.room
            && let Some(i) = slot
        {
            self.slots[i] = entry;
            return;
        }
        if self.used > self.room {
            self.grow();
        }
        self.place(entry);
    }

    #[inline(always)]
    fn place(&mut self, slot: u64) {
        let mut i = self.home((slot >> 32) as u32);
        while self.slots[i] != 0 {
            i = self.after(i);
        }
        self.slots[i] = slot;
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        // Homes keep their order as the table grows, so this runs through both
        // tables from front to back.
        let cap = self.slots.len() + self.slots.len() / 2;
        let old = std::mem::replace(&mut self.slots, vec![0; cap]);
        self.room = cap / 4 * 3;
        for s in old {
            if s != 0 {
                self.place(s);
            }
        }
    }

    /// The slot of an order that is present.
    #[inline(always)]
    fn slot_of(&self, hash: u32, order: u32) -> usize {
        let entry = (hash as u64) << 32 | order as u64;
        let mut i = self.home(hash);
        while self.slots[i] != entry {
            i = self.after(i);
        }
        i
    }

    #[inline(always)]
    fn remove(&mut self, mut hole: usize) {
        let cap = self.slots.len();
        self.used -= 1;
        let mut j = hole;
        loop {
            j = self.after(j);
            let s = self.slots[j];
            if s == 0 {
                break;
            }
            let home = self.home((s >> 32) as u32);
            // How far each lies behind j, going round the end of the table.
            let from_home = if j >= home { j - home } else { j + cap - home };
            let from_hole = if j >= hole { j - hole } else { j + cap - hole };
            if from_home >= from_hole {
                self.slots[hole] = s;
                hole = j;
            }
        }
        self.slots[hole] = 0;
    }
}

// ---------------------------------------------------------------- price tree

/// The most entries a node holds. The last key is always padding.
const FULL: usize = 31;
/// The fewest, other than in the root.
const LOW: usize = 10;
const DEPTH: usize = 16;

/// In a leaf, `key` are prices and `val` levels. In an inner node `val` are
/// children, and `key[i]` is at most every price under child i and above every
/// price under child i-1; `key[0]` is not relied on.
#[derive(Clone)]
#[repr(C, align(64))]
struct Node {
    key: [u32; 32],
    n: u32,
    val: [u32; FULL],
}

const EMPTY: Node = Node { key: [u32::MAX; 32], n: 0, val: [0; FULL] };

impl Node {
    /// How many keys are at most `p`.
    #[inline(always)]
    fn rank(&self, p: u32) -> usize {
        let mut c = 0u32;
        for k in &self.key {
            c += (*k <= p) as u32;
        }
        c.min(self.n) as usize
    }

    #[inline(always)]
    fn child(&self, p: u32) -> usize {
        self.rank(p).max(1) - 1
    }

    #[inline(always)]
    fn put(&mut self, at: usize, key: u32, val: u32) {
        let n = self.n as usize;
        self.key.copy_within(at..n, at + 1);
        self.val.copy_within(at..n, at + 1);
        self.key[at] = key;
        self.val[at] = val;
        self.n += 1;
    }

    #[inline(always)]
    fn cut(&mut self, at: usize) {
        let n = self.n as usize;
        self.key.copy_within(at + 1..n, at);
        self.val.copy_within(at + 1..n, at);
        self.key[n - 1] = u32::MAX;
        self.n -= 1;
    }

    /// Keep the first `keep` entries and return the rest.
    fn split(&mut self, keep: usize) -> Node {
        let n = self.n as usize;
        let mut right = EMPTY;
        right.key[..n - keep].copy_from_slice(&self.key[keep..n]);
        right.val[..n - keep].copy_from_slice(&self.val[keep..n]);
        right.n = (n - keep) as u32;
        self.key[keep..n].fill(u32::MAX);
        self.n = keep as u32;
        right
    }
}

struct Tree {
    nodes: Vec<Node>,
    free: Vec<u32>,
    root: u32,
    /// How many inner nodes lie above each leaf.
    height: usize,
}

type Path = [(u32, usize); DEPTH];

impl Tree {
    fn new() -> Self {
        Tree { nodes: vec![EMPTY], free: Vec::new(), root: 0, height: 0 }
    }

    fn alloc(&mut self, node: Node) -> u32 {
        if let Some(i) = self.free.pop() {
            self.nodes[i as usize] = node;
            return i;
        }
        self.nodes.push(node);
        (self.nodes.len() - 1) as u32
    }

    #[inline(always)]
    fn descend(&self, p: u32, path: &mut Path) -> u32 {
        let mut at = self.root;
        for step in &mut path[..self.height] {
            let node = &self.nodes[at as usize];
            let c = node.child(p);
            *step = (at, c);
            at = node.val[c];
        }
        at
    }

    /// The level at price `p`; if there is none, `level` is put there.
    fn get_or_insert(&mut self, p: u32, level: u32) -> u32 {
        let mut path = [(0, 0); DEPTH];
        let mut at = self.descend(p, &mut path);
        let node = &self.nodes[at as usize];
        let mut pos = node.rank(p);
        if pos > 0 && node.key[pos - 1] == p {
            return node.val[pos - 1];
        }
        let (mut key, mut val) = (p, level);
        let mut depth = self.height;
        loop {
            let node = &mut self.nodes[at as usize];
            if (node.n as usize) < FULL {
                node.put(pos, key, val);
                return level;
            }
            // Runs of rising or falling prices leave fuller nodes behind them.
            let keep = match pos {
                FULL => FULL - LOW,
                0 => LOW,
                _ => FULL / 2,
            };
            let mut right = node.split(keep);
            if pos > keep {
                right.put(pos - keep, key, val);
            } else {
                node.put(pos, key, val);
            }
            key = right.key[0];
            val = self.alloc(right);
            if depth == 0 {
                let mut root = EMPTY;
                root.put(0, 0, at);
                root.put(1, key, val);
                self.root = self.alloc(root);
                self.height += 1;
                return level;
            }
            depth -= 1;
            let (parent, c) = path[depth];
            at = parent;
            pos = c + 1;
        }
    }

    /// Remove a price that is present.
    fn remove(&mut self, p: u32) {
        let mut path = [(0, 0); DEPTH];
        let mut at = self.descend(p, &mut path);
        let mut pos = self.nodes[at as usize].rank(p) - 1;
        let mut depth = self.height;
        loop {
            let node = &mut self.nodes[at as usize];
            node.cut(pos);
            let n = node.n as usize;
            if depth == 0 {
                if self.height > 0 && n == 1 {
                    self.free.push(at);
                    self.root = self.nodes[at as usize].val[0];
                    self.height -= 1;
                }
                return;
            }
            if n >= LOW {
                return;
            }
            let leaf = depth == self.height;
            depth -= 1;
            let (parent, c) = path[depth];
            // The pair to even out: child r-1 and child r of the parent.
            let r = c.max(1);
            let up = &self.nodes[parent as usize];
            let (li, ri, sep) = (up.val[r - 1], up.val[r], up.key[r]);
            let mut right = self.nodes[ri as usize].clone();
            let left = &mut self.nodes[li as usize];
            if !leaf {
                right.key[0] = sep;
            }
            let (ln, rn) = (left.n as usize, right.n as usize);
            let sum = ln + rn;
            // What the left should end with: everything, or half.
            let want = if sum <= FULL - 3 { sum } else { sum / 2 };
            if want >= ln {
                let m = want - ln;
                left.key[ln..want].copy_from_slice(&right.key[..m]);
                left.val[ln..want].copy_from_slice(&right.val[..m]);
                left.n = want as u32;
                right = right.split(m);
            } else {
                let mut moved = left.split(want);
                let m = ln - want;
                moved.key[m..m + rn].copy_from_slice(&right.key[..rn]);
                moved.val[m..m + rn].copy_from_slice(&right.val[..rn]);
                moved.n = (m + rn) as u32;
                right = moved;
            }
            if want < sum {
                self.nodes[parent as usize].key[r] = right.key[0];
                self.nodes[ri as usize] = right;
                return;
            }
            self.free.push(ri);
            at = parent;
            pos = r;
        }
    }

    /// The lowest price at or above `p`, and its level.
    fn at_or_above(&self, p: u32) -> Option<(u32, u32)> {
        let mut path = [(0, 0); DEPTH];
        let node = &self.nodes[self.descend(p, &mut path) as usize];
        let r = if p == 0 { 0 } else { node.rank(p - 1) };
        if r < node.n as usize {
            return Some((node.key[r], node.val[r]));
        }
        for d in (0..self.height).rev() {
            let (up, c) = path[d];
            let up = &self.nodes[up as usize];
            if c + 1 < up.n as usize {
                let mut node = &self.nodes[up.val[c + 1] as usize];
                for _ in d + 1..self.height {
                    node = &self.nodes[node.val[0] as usize];
                }
                return Some((node.key[0], node.val[0]));
            }
        }
        None
    }

    /// The highest price at or below `p`, and its level.
    fn at_or_below(&self, p: u32) -> Option<(u32, u32)> {
        let mut path = [(0, 0); DEPTH];
        let node = &self.nodes[self.descend(p, &mut path) as usize];
        let r = node.rank(p);
        if r > 0 {
            return Some((node.key[r - 1], node.val[r - 1]));
        }
        for d in (0..self.height).rev() {
            let (up, c) = path[d];
            if c > 0 {
                let mut node = &self.nodes[self.nodes[up as usize].val[c - 1] as usize];
                for _ in d + 1..self.height {
                    node = &self.nodes[node.val[node.n as usize - 1] as usize];
                }
                let last = node.n as usize - 1;
                return Some((node.key[last], node.val[last]));
            }
        }
        None
    }
}

// ---------------------------------------------------------------- book

#[derive(Clone, Copy)]
struct Order {
    id: u64,
    qty: u32,
    level: u32,
    /// Towards the back of the queue; in a free slot, the next free one.
    next: u32,
    prev: u32,
}

#[derive(Clone, Copy)]
struct Level {
    qty: u64,
    price: u32,
    count: u32,
    /// In a free slot, the next free one.
    head: u32,
    tail: u32,
}

/// Remembers levels by the low bits of the price. Every entry is live and right.
const NEAR: usize = 4096;

struct Book {
    limit: u32,
    open: u32,
    orders: Vec<Order>,
    free_order: u32,
    levels: Vec<Level>,
    free_level: u32,
    near: Box<[(u32, u32)]>,
    ids: Ids,
    tree: Tree,
    /// Level and price of the best on each side. With no buys the price is 0,
    /// with no sells it is above every price.
    bid: u32,
    bid_price: u64,
    ask: u32,
    ask_price: u64,
    trades: u64,
    volume: u64,
    value: u64,
    out: Out,
}

const NO_ASK: u64 = u64::MAX;

impl Book {
    fn new() -> Self {
        Book {
            limit: 0,
            open: 0,
            orders: vec![Order { id: 0, qty: 0, level: 0, next: 0, prev: 0 }],
            free_order: NIL,
            levels: vec![Level { qty: 0, price: 0, count: 0, head: 0, tail: 0 }],
            free_level: NIL,
            near: vec![(0, NIL); NEAR].into_boxed_slice(),
            ids: Ids::new(),
            tree: Tree::new(),
            bid: NIL,
            bid_price: 0,
            ask: NIL,
            ask_price: NO_ASK,
            trades: 0,
            volume: 0,
            value: 0,
            out: Out::new(),
        }
    }

    #[inline(always)]
    fn reject(&mut self, id: u64, why: &str) {
        self.out.line(b'R');
        self.out.num(id);
        self.out.word(why);
        self.out.end();
    }

    #[inline(always)]
    fn new_order(&mut self, m: &Msg) {
        if m.side > 1 {
            return self.reject(m.id, "side");
        }
        if m.price == 0 || m.qty == 0 {
            return self.reject(m.id, "zero");
        }
        let (slot, dup) = self.ids.find(m.hash, m.id, &self.orders);
        if dup != NIL {
            return self.reject(m.id, "duplicate");
        }
        if self.open >= self.limit {
            return self.reject(m.id, "busy");
        }
        let buy = m.side == 0;
        let left = self.trade(m.id, buy, m.price, m.qty);
        if left > 0 {
            let o = Order { id: m.id, qty: left, level: NIL, next: NIL, prev: NIL };
            let i = self.free_order;
            let i = if i != NIL {
                self.free_order = self.orders[i as usize].next;
                self.orders[i as usize] = o;
                i
            } else {
                self.orders.push(o);
                (self.orders.len() - 1) as u32
            };
            self.open += 1;
            self.ids.insert((left == m.qty).then_some(slot), m.hash, i);
            self.rest(i, buy, m.price);
        }
    }

    #[inline(always)]
    fn cancel(&mut self, m: &Msg) {
        let (slot, i) = self.ids.find(m.hash, m.id, &self.orders);
        if i == NIL {
            return self.reject(m.id, "unknown");
        }
        self.unlink(i);
        self.close(slot, i);
    }

    #[inline(always)]
    fn amend(&mut self, m: &Msg) {
        if m.price == 0 || m.qty == 0 {
            return self.reject(m.id, "zero");
        }
        let (_, i) = self.ids.find(m.hash, m.id, &self.orders);
        if i == NIL {
            return self.reject(m.id, "unknown");
        }
        let o = &mut self.orders[i as usize];
        let level = &mut self.levels[o.level as usize];
        if level.price == m.price && (m.qty <= o.qty || level.tail == i) {
            // Keeps its place, or is last already. Nothing on the other side
            // can be at this price.
            level.qty = level.qty - o.qty as u64 + m.qty as u64;
            o.qty = m.qty;
            return;
        }
        let buy = level.price as u64 <= self.bid_price;
        self.unlink(i);
        let left = self.trade(m.id, buy, m.price, m.qty);
        if left > 0 {
            self.orders[i as usize].qty = left;
            self.rest(i, buy, m.price);
        } else {
            self.close(self.ids.slot_of(m.hash, i), i);
        }
    }

    /// Trade an incoming order, and return what is left of it.
    #[inline(always)]
    fn trade(&mut self, id: u64, buy: bool, price: u32, mut left: u32) -> u32 {
        let price = price as u64;
        while left > 0 {
            let l = if buy {
                if self.ask_price > price {
                    break;
                }
                self.ask
            } else {
                if self.bid_price < price {
                    break;
                }
                self.bid
            };
            left = self.trade_level(id, l, left);
        }
        left
    }

    /// Trade against one level, until it or the incoming order is used up.
    fn trade_level(&mut self, id: u64, l: u32, mut left: u32) -> u32 {
        let mut level = self.levels[l as usize];
        // Within one level neither the count nor the quantity can overflow.
        let (mut trades, mut volume) = (0u64, 0u64);
        while left > 0 && level.head != NIL {
            let i = level.head;
            let o = &mut self.orders[i as usize];
            let q = left.min(o.qty);
            left -= q;
            trades += 1;
            volume += q as u64;
            self.out.line(b'T');
            self.out.num(id);
            self.out.num(o.id);
            self.out.num(level.price as u64);
            self.out.num(q as u64);
            self.out.end();
            if q < o.qty {
                o.qty -= q;
                break;
            }
            let hash = self.ids.hash(o.id);
            level.head = o.next;
            level.count -= 1;
            if left > 0 {
                let next = self.orders[level.head as usize];
                prefetch(&self.orders, next.next as usize);
                prefetch(&self.ids.slots, self.ids.home(self.ids.hash(next.id)));
            }
            self.close(self.ids.slot_of(hash, i), i);
        }
        level.qty -= volume;
        self.trades += trades;
        self.volume = self.volume.saturating_add(volume);
        let value = volume as u128 * level.price as u128;
        self.value = self.value.saturating_add(value.min(u64::MAX as u128) as u64);
        if level.head == NIL {
            self.drop_level(l);
        } else {
            self.orders[level.head as usize].prev = NIL;
            self.levels[l as usize] = level;
        }
        left
    }

    /// Forget an order that has already left its queue.
    #[inline(always)]
    fn close(&mut self, slot: usize, i: u32) {
        self.ids.remove(slot);
        self.orders[i as usize].next = self.free_order;
        self.free_order = i;
        self.open -= 1;
    }

    /// Put an order at the back of the queue at this price.
    #[inline(always)]
    fn rest(&mut self, i: u32, buy: bool, price: u32) {
        let (p, mut l) = self.near[price as usize % NEAR];
        if p != price {
            l = self.level_at(buy, price);
        }
        let level = &mut self.levels[l as usize];
        let tail = level.tail;
        level.tail = i;
        level.count += 1;
        let o = &mut self.orders[i as usize];
        level.qty += o.qty as u64;
        o.level = l;
        o.next = NIL;
        o.prev = tail;
        if tail == NIL {
            level.head = i;
        } else {
            self.orders[tail as usize].next = i;
        }
    }

    /// Find or make the level at a price.
    #[inline(never)]
    fn level_at(&mut self, buy: bool, price: u32) -> u32 {
        // The slot that a new level would take.
        let free = self.free_level;
        let new = if free != NIL { free } else { self.levels.len() as u32 };
        let l = self.tree.get_or_insert(price, new);
        if l == new {
            let level = Level { qty: 0, price, count: 0, head: NIL, tail: NIL };
            if free != NIL {
                self.free_level = self.levels[l as usize].head;
                self.levels[l as usize] = level;
            } else {
                self.levels.push(level);
            }
            if buy {
                if price as u64 > self.bid_price {
                    self.bid = l;
                    self.bid_price = price as u64;
                }
            } else if (price as u64) < self.ask_price {
                self.ask = l;
                self.ask_price = price as u64;
            }
        }
        self.near[price as usize % NEAR] = (price, l);
        l
    }

    /// Take an order out of its queue.
    #[inline(always)]
    fn unlink(&mut self, i: u32) {
        let o = self.orders[i as usize];
        let level = &mut self.levels[o.level as usize];
        level.count -= 1;
        if level.count == 0 {
            return self.drop_level(o.level);
        }
        level.qty -= o.qty as u64;
        if o.prev == NIL {
            level.head = o.next;
        } else {
            self.orders[o.prev as usize].next = o.next;
        }
        if o.next == NIL {
            level.tail = o.prev;
        } else {
            self.orders[o.next as usize].prev = o.prev;
        }
    }

    #[inline(never)]
    fn drop_level(&mut self, l: u32) {
        let price = self.levels[l as usize].price;
        self.levels[l as usize].head = self.free_level;
        self.free_level = l;
        let near = &mut self.near[price as usize % NEAR];
        if near.0 == price {
            *near = (0, NIL);
        }
        self.tree.remove(price);
        if l == self.bid {
            (self.bid_price, self.bid) =
                self.tree.at_or_below(price).map_or((0, NIL), |(p, l)| (p as u64, l));
        } else if l == self.ask {
            (self.ask_price, self.ask) =
                self.tree.at_or_above(price).map_or((NO_ASK, NIL), |(p, l)| (p as u64, l));
        }
    }

    /// Prefetch what a batch is about to touch. Changes nothing.
    fn warm(&self, batch: &[Msg]) {
        for m in batch {
            prefetch(&self.ids.slots, self.ids.home(m.hash));
        }
        let mut found = [NIL; BATCH];
        for (m, f) in batch.iter().zip(&mut found) {
            *f = self.ids.guess(m.hash);
            prefetch(&self.orders, *f as usize);
        }
        for f in &found[..batch.len()] {
            let o = &self.orders[*f as usize];
            prefetch(&self.levels, o.level as usize);
            prefetch(&self.orders, o.prev as usize);
            prefetch(&self.orders, o.next as usize);
        }
        // The prices whose place in the tree may be wanted.
        let deep = self.tree.nodes.len() > 256;
        let mut seek = [(0u32, 0u32); 2 * BATCH];
        let mut n = 0;
        for (m, f) in batch.iter().zip(&found) {
            if m.kind != 2 {
                let (p, l) = self.near[m.price as usize % NEAR];
                if p == m.price {
                    prefetch(&self.orders, self.levels[l as usize].tail as usize);
                } else if deep {
                    seek[n] = (m.price, self.tree.root);
                    n += 1;
                }
            }
            if deep && m.kind != 1 && *f != NIL {
                let level = &self.levels[self.orders[*f as usize].level as usize];
                if level.count == 1 {
                    seek[n] = (level.price, self.tree.root);
                    n += 1;
                }
            }
        }
        for _ in 0..self.tree.height {
            for (p, at) in &mut seek[..n] {
                let node = &self.tree.nodes[*at as usize];
                *at = node.val[node.child(*p)];
                // The keys, then the values.
                let at = &self.tree.nodes[*at as usize];
                prefetch(&at.key, 0);
                prefetch(&at.key, 16);
                prefetch(&at.val, 0);
                prefetch(&at.val, 16);
            }
        }
    }

    fn show(&mut self, kind: u8, l: u32) {
        let level = self.levels[l as usize];
        self.out.line(kind);
        self.out.num(level.price as u64);
        self.out.num(level.count as u64);
        self.out.num(level.qty);
        self.out.end();
    }

    /// Show the buys under a node, from the highest price down.
    fn show_buys(&mut self, at: u32, above: usize) {
        for c in (0..self.tree.nodes[at as usize].n as usize).rev() {
            let node = &self.tree.nodes[at as usize];
            let (key, val) = (node.key[c], node.val[c]);
            if above > 0 {
                if c == 0 || key as u64 <= self.bid_price {
                    self.show_buys(val, above - 1);
                }
            } else if key as u64 <= self.bid_price {
                prefetch(&self.levels, node.val[c.saturating_sub(8)] as usize);
                self.show(b'B', val);
            }
        }
    }

    /// Show the sells under a node, from the lowest price up.
    fn show_sells(&mut self, at: u32, above: usize) {
        let n = self.tree.nodes[at as usize].n as usize;
        for c in 0..n {
            let node = &self.tree.nodes[at as usize];
            let (key, val) = (node.key[c], node.val[c]);
            if above > 0 {
                // Everything under this child is below the next child's key.
                if c + 1 == n || node.key[c + 1] as u64 > self.bid_price {
                    self.show_sells(val, above - 1);
                }
            } else if key as u64 > self.bid_price {
                prefetch(&self.levels, node.val[(c + 8).min(n - 1)] as usize);
                self.show(b'S', val);
            }
        }
    }

    fn finish(&mut self, end: &str) {
        let (root, height) = (self.tree.root, self.tree.height);
        self.show_buys(root, height);
        self.show_sells(root, height);
        self.out.line(b'E');
        self.out.num(self.trades);
        self.out.num(self.volume);
        self.out.num(self.value);
        self.out.word(end);
        self.out.end();
        self.out.flush();
    }
}

// ---------------------------------------------------------------- input

#[derive(Clone, Copy, Default)]
struct Msg {
    id: u64,
    hash: u32,
    price: u32,
    qty: u32,
    kind: u8,
    side: u8,
}

const BATCH: usize = 32;
const IN_CAP: usize = 1 << 17;
/// The longest message. The buffer has this much to spare at its end, so that
/// decoding can read a whole one's worth from anywhere.
const MSG_MAX: usize = 18;

struct Input {
    buf: Box<[u8]>,
    pos: usize,
    end: usize,
    file: ManuallyDrop<File>,
}

impl Input {
    /// Read more behind what is not used yet. False at the end of the input.
    fn fill(&mut self) -> bool {
        self.buf.copy_within(self.pos..self.end, 0);
        self.end -= self.pos;
        self.pos = 0;
        loop {
            match self.file.read(&mut self.buf[self.end..IN_CAP]) {
                Ok(0) => return false,
                Ok(n) => {
                    self.end += n;
                    return true;
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(_) => return false,
            }
        }
    }
}

fn run(book: &mut Book) -> &'static str {
    let mut input = Input {
        buf: vec![0; IN_CAP + MSG_MAX].into_boxed_slice(),
        pos: 0,
        end: 0,
        file: ManuallyDrop::new(unsafe { File::from_raw_fd(0) }),
    };
    while input.end < 4 {
        if !input.fill() {
            return "cut";
        }
    }
    book.limit = u32::from_le_bytes(input.buf[..4].try_into().unwrap());
    input.pos = 4;

    let mut batch = [Msg::default(); BATCH];
    loop {
        let mut n = 0;
        let mut bad = false;
        while n < BATCH && input.pos < input.end {
            let b: &[u8; MSG_MAX] = input.buf[input.pos..input.pos + MSG_MAX].try_into().unwrap();
            let kind = b[0];
            let (len, at) = match kind {
                1 => (18, 2),
                2 => (9, 1),
                3 => (17, 1),
                _ => {
                    bad = true;
                    break;
                }
            };
            if input.end - input.pos < len {
                break;
            }
            let id = u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
            batch[n] = Msg {
                id,
                hash: book.ids.hash(id),
                price: u32::from_le_bytes(b[at + 8..at + 12].try_into().unwrap_or_default()),
                qty: 0,
                kind,
                side: b[1],
            };
            if kind != 2 {
                batch[n].qty = u32::from_le_bytes(b[at + 12..at + 16].try_into().unwrap());
            }
            input.pos += len;
            n += 1;
        }
        // A small book is in the cache as it is.
        if book.orders.len() > 8192 {
            book.warm(&batch[..n]);
        }
        for m in &batch[..n] {
            match m.kind {
                1 => book.new_order(m),
                2 => book.cancel(m),
                _ => book.amend(m),
            }
        }
        if bad {
            return "bad";
        }
        if n < BATCH {
            // Nobody should wait for an event while this waits for input.
            book.out.flush();
            if !input.fill() {
                return if input.pos == input.end { "ok" } else { "cut" };
            }
        }
    }
}

fn main() {
    let mut book = Book::new();
    let end = run(&mut book);
    book.finish(end);
    // The system takes the memory back faster than dropping it would.
    std::process::exit(0);
}
