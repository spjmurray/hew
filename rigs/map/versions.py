"""Our own benchmarks, changed to use `map` and `ordered`.

Each version is the benchmark's source as it stands, with the text that kept a
table, a list or a heap taken out and calls to the two types put in. A change
that no longer fits its benchmark stops the run.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.join(os.path.dirname(os.path.dirname(HERE)), "benchmarks")


def source(name):
    with open(os.path.join(BENCH, name)) as f:
        return f.read()


# What the versions below call a `map` by. Nothing here is proved, only what it
# calls.
CALLS = """
fn no_map(v: Val) -> Map uses { clock.deadline } { nothing(v, 0, v) }
// The slot of `key`, or 0.
fn slot(m: Map, key: u64) -> u32 uses { clock.deadline }
{
    find(m.es, m.hs, m.mode, m.n, key)
}
// A key that is not held.
fn admit_key(m: &mut Map, key: u64, v: Val) -> u32 uses { clock.deadline }
{
    m.n = put_new(m.es, m.hs, m.vs, m.mode, m.n, key, v, 11400714819323198485, 0, v);
    m.n
}
fn forget_slot(m: &mut Map, i: u32) -> bool uses { clock.deadline }
{
    let v = m.vs[i].v;
    m.n = take(m.es, m.hs, m.vs, m.mode, m.n, i, 0, v);
    true
}
"""


def typed(which, val):
    """`map` or `ordered` for one type of value. Each is proved for a u32 and
       never looks inside one."""
    with open(os.path.join(HERE, which + ".hew")) as f:
        s, n = re.subn(r"(?m)^type Val +=.*$", "type Val = { %s }" % val,
                       f.read())
    if n != 1:
        raise SystemExit(f"{which}.hew has {n} types of value")
    return s + (CALLS if which == "hashed" else "")


class Text:
    def __init__(self, s):
        self.s = s

    def swap(self, a, b, n=1):
        if self.s.count(a) != n:
            raise SystemExit(f"{self.s.count(a)} of, not {n}:\n{a}")
        self.s = self.s.replace(a, b)
        return self

    def cut(self, a, b, new=""):
        """Everything from `a` up to `b`."""
        i = self.s.index(a)
        self.s = self.s[:i] + new + self.s[self.s.index(b, i):]
        return self


def knucleotide():
    t = Text(source("knucleotide/knucleotide.hew"))
    t.cut("type Slot  =", "type Index")
    t.cut("fn empty_table", "// Every frame of `k` letters", '''
use hashed { Map, Val, no_map, slot, admit_key }

fn add(t: &mut Map, key: u64) -> bool uses { clock.deadline }
{
    let i = slot(t, key);
    if i != 0 { t.vs[i].v.n = t.vs[i].v.n + 1; true } else {
        admit_key(t, key, Val { n: 1 });
        true
    }
}

''')
    t.swap("add(t, key, 1);\n            if t.used > len(t.at) / 2 { t = double(t) }",
           "add(t, key)")
    t.swap("empty_table(16)", "no_map(Val { n: 0 })")
    t.swap("let s = seek(t, key);", "let s = slot(t, key);")
    t.swap("if t.at[s].key == key { t.at[s].n } else { 0 }",
           "if s != 0 { t.vs[s].v.n } else { 0 }")
    t.swap("t.at[best].key", "t.es[best].key")
    t.s = (t.s.replace("len(t.at)", "len(t.vs)").replace("t.at[best].n", "t.vs[best].v.n").replace("t.at[i].n", "t.vs[i].v.n")
           .replace("    t.ok\n", "    true\n").replace("Table", "Map"))
    use = "use hashed { Map, Val, no_map, slot, admit_key }\n"
    t.swap(use, "")
    i = t.s.index("\nuse ") + 1
    t.s = t.s[:i] + use + t.s[i:]
    return {"main.hew": t.s, "hashed.hew": typed("hashed", "n: u32")}


LRU = '''use io { Byte, read, write }
use bytes { next_number, put_byte, put_number }
'''


def lru(order):
    """`order`: the order kept by `ordered` too, and not by order.hew."""
    old = source("lru/lru.hew")
    numbers = old[old.index("type Word"):old.index("fn no_order")]
    play = '''type Score = { hit: u32, missed: u32 }

fn play(limit: u32, rounds: u32) -> Score uses { clock.deadline }
{
    BEGIN
    let r0: u64 = 0;
    let r1: u64 = 1;
    let span = 10 * limit;
    let hit: u32 = 0;
    let k: u32 = 0;
    while k < rounds decreases rounds - k
    {
        r0 = after(r0);
        let key = pick(r0, span);
        let s = slot(m, key);
        if s != 0 { HELD } else { NEW };
        r1 = after(r1);
        let g = slot(m, pick(r1, span));
        if g != 0 { hit = hit + 1; GOT } else { true };
        k = k + 1
    };
    Score { hit: hit, missed: rounds - hit }
}

'''
    if order:
        head = LRU + '''use hashed { Map, Val, no_map, slot, admit_key, forget_slot }
use ordered { Ordered, Val as Who, nothing, set_key, lose_key }
'''
        touch = '''now = now + 1;
            let was = m.vs[%s].v.at;
            let who = Who { key: %s };
            o.nd = lose_key(o.dir, o.nd, o.pool, was, 0, who);
            o.nd = set_key(o.dir, o.nd, o.pool, now, who, 0, who);
            m.vs[%s].v.at = now;
            true'''
        play = (play
                .replace("BEGIN", '''let m = no_map(Val { val: 0, at: 0 });
    let who = Who { key: 0 };
    let o = nothing(who, 0, who);
    let now: u64 = 0;''')
                .replace("HELD", "m.vs[s].v.val = key;\n            "
                         + touch % ("s", "key", "s"))
                .replace("NEW", '''if m.n == limit {
                let old = o.pool[o.dir[0].b].at[0];
                let c = slot(m, old.v.key);
                forget_slot(m, c);
                o.nd = lose_key(o.dir, o.nd, o.pool, old.k, 0, old.v);
                true
            } else { true };
            now = now + 1;
            let who = Who { key: key };
            o.nd = set_key(o.dir, o.nd, o.pool, now, who, 0, who);
            admit_key(m, key, Val { val: key, at: now });
            true''')
                .replace("GOT", touch % ("g", "pick(r1, span)", "g")))
        mods = {"hashed.hew": typed("hashed", "val: u32, at: u64"),
                "ordered.hew": typed("ordered", "key: u32")}
    else:
        head = LRU + '''use hashed { Map, Val, no_map, slot, admit_key, forget_slot }
use order { Link, Order, ring, aged, oldest, unlink, link_last }
'''
        numbers += old[old.index("fn no_order"):old.index("// Nothing in any")]
        numbers += "type Kept = { key: u32, val: u32 }\n\n"
        play = (play
                .replace("BEGIN", '''let m = no_map(Val { v: 0 });
    let o = no_order(limit);
    let ks = [Kept { key: 0, val: 0 }];
    while len(ks) <= limit decreases limit + 1 - len(ks)
    { ks = append(ks, Kept { key: 0, val: 0 }) };''')
                .replace("HELD", '''let i = m.vs[s].v.v;
            ks[i].val = key;
            unlink(o, i);
            link_last(o, i)''')
                .replace("NEW", '''let i = if o.n < limit { o.n + 1 } else { oldest(o) };
            if o.n < limit { o.n = i; true } else {
                let c = slot(m, ks[i].key);
                forget_slot(m, c);
                unlink(o, i)
            };
            admit_key(m, key, Val { v: i });
            ks[i].key = key;
            ks[i].val = key;
            link_last(o, i)''')
                .replace("GOT", '''let i = m.vs[g].v.v;
            unlink(o, i);
            link_last(o, i)'''))
        mods = {"hashed.hew": typed("hashed", "v: u32"),
                "order.hew": source("lru/order.hew")}
    return {"main.hew": head + "\n" + numbers + play + old[old.index("fn main"):],
            **mods}


def heapsort():
    """Counts of each number, kept in order."""
    t = Text(source("vacid/heapsort.hew"))
    t.swap("use heap { Int, Moved, heap_sort, same_items, in_order }",
           "use ordered { Ordered, Val, nothing, place, put_new }")
    t.cut("type Out", "fn numbers", '''type Int = { v: i32 }
type Any = i32 where this <= 2147483647
type Wide = i64 where this <= 4294967295

fn sort(xs: &mut list<Int>) -> bool uses { clock.deadline }
{
    let once = Val { n: 1 };
    let o = nothing(once, 0, once);
    let i = 0;
    while i < len(xs) decreases len(xs) - i {
        let v: i64 = xs[i].v;
        let k = Natural(v + 2147483648);
        let p = place(o.dir, o.nd, o.pool, k);
        if p.found {
            let b = o.dir[p.d].b;
            o.pool[b].at[p.i].v.n = o.pool[b].at[p.i].v.n + 1;
            true
        } else {
            let to = put_new(o.dir, o.nd, o.pool, k, once, 0, once);
            o.nd = to.nd;
            true
        };
        i = i + 1
    };
    let at = 0;
    let d = 0;
    while d < o.nd decreases o.nd - d {
        let j = 0;
        while j < o.dir[d].n decreases o.dir[d].n - j {
            let b = o.dir[d].b;
            let k = Wide(o.pool[b].at[j].k);
            let n = o.pool[b].at[j].v.n;
            while n > 0 decreases n {
                xs[at].v = Any(k - 2147483648);
                at = at + 1;
                n = n - 1
            };
            j = j + 1
        };
        d = d + 1
    };
    true
}

''')
    t.swap("    heap_sort(xs);\n", "    sort(xs);\n")
    return {"main.hew": t.s, "ordered.hew": typed("ordered", "n: u32")}


def lrat():
    """Clauses by number. A deleted one is gone, where a list keeps its place."""
    t = Text(source("lrat/lrat.hew"))
    i = t.s.index("\nuse ") + 1
    t.s = (t.s[:i] + "use hashed { Map, Val, no_map, slot, admit_key, forget_slot }\n"
           + t.s[i:])
    t.cut("fact bounded(", "// Follow the hints")
    j = t.s.index("fn hints(")
    a, b = t.s[:j], t.s[j:]
    b = b.replace("spans: list<Span>", "spans: Map", 1)
    b = b.replace("             bounded(lits, spans),\n             follow(f, a, lits, spans),\n", "", 1)
    t.s = a + b
    t.swap("if t.v >= len(spans) || spans[t.v].to == 0 {\n                            why",
           "let c = slot(spans, t.v);\n                        if c == 0 {\n                            why")
    t.swap("step(f, a, lits, spans[t.v], from, mark,",
           "step(f, a, lits, Span { from: spans.vs[c].v.from, to: spans.vs[c].v.to }, from, mark,")
    t.swap("fn delete(spans: &mut list<Span>", "fn delete(spans: &mut Map")
    t.swap('''    ensures  len(spans) == old(len(spans)),
             all c in 0 .. len(spans) ::
                 spans[c] == old(spans)[c] || spans[c].to == 0,
             result.at''', "    ensures  result.at")
    t.swap('''                  len(spans) == old(len(spans)),
                  all c in 0 .. len(spans) ::
                      spans[c] == old(spans)[c] || spans[c].to == 0
''', "                  true\n")
    t.swap("if t.v >= len(spans) || spans[t.v].to == 0 {",
           "let c = slot(spans, t.v);\n                if c == 0 {")
    t.swap("spans[t.v].to = 0;", "forget_slot(spans, c);")
    t.cut("    let spans = [Span { from: 0, to: 0 }];", "    let now: u32 = 0;", '''    let spans = no_map(Val { from: 0, to: 0 });
    let top: u32 = 1;
    while top <= len(f.spans) decreases len(f.spans) + 1 - top
    {
        admit_key(spans, top, Val { from: f.spans[top - 1].from, to: f.spans[top - 1].to });
        top = top + 1
    };
''')
    t.swap('''                  len(spans) <= 268435457,
                  in_range(lits, len(mark)),
                  bounded(lits, spans),
                  follow(f, a, lits, spans),
''', "                  in_range(lits, len(mark)),\n")
    t.swap("if id < len(spans) ||", "if id < top ||")
    t.cut("                            while len(spans) < id",
          "                            go = true", '''                            admit_key(spans, id, Val { from: from, to: to });
                            top = id + 1;
''')
    return {"main.hew": t.s,
            "hashed.hew": typed("hashed", "from: u32, to: u32")}


BIG, LESS = "1152921504606846976", "562949953421312"


def satlib(use):
    """The most active variable from `ordered`, and not by looking at them
       all. A key is an activity and a variable, so activities stop at 2 to
       the 49 and not the 60, in both versions, so that they search alike."""
    t = Text(source("satlib/satlib.hew"))
    t.swap(BIG, LESS, 2)
    if not use:
        return {"main.hew": t.s}
    i = t.s.index("\nuse ") + 1
    t.s = (t.s[:i] + "use ordered { Ordered, Val as Nil, nothing, set_key, lose_key, most_key }\n"
           + t.s[i:])
    t.swap("    bad:     bool,\n}\n    where nvars",
           "    bad:     bool,\n    ord:     Ordered,\n    inq:     list<Flag>,\n}\n    where nvars")
    t.swap("        bad: false }\n}", '''        bad: false, ord: all_of(act, flag, nvars, true), inq: yes }
}''')
    t.swap("    let cs: list<Clause> = [];\n    S { nvars", '''    let yes = flag;
    i = 0;
    while i < nvars decreases nvars - i { yes[i].on = true; i = i + 1 };
    let cs: list<Clause> = [];
    S { nvars''')
    t.swap("// Raise a variable's activity", '''fn rated(a: u64, v: u32) -> u64 uses { }
{
    a * 16384 + (16383 - v)
}

// Those of the first n variables that are in, or all of them.
fn all_of(act: list<Act>, inq: list<Flag>, n: u32, every: bool) -> Ordered
    uses { clock.deadline }
{
    let nil = Nil { x: 0 };
    let o = nothing(nil, 0, nil);
    let v = 0;
    while v < n decreases n - v {
        if every || inq[v].on {
            o.nd = set_key(o.dir, o.nd, o.pool, rated(act[v].a, v), nil, 0, nil)
        };
        v = v + 1
    };
    o
}

// Raise a variable's activity''')
    t.swap("    s.act[v].a = plus64(s.act[v].a, s.inc);",
           "    let was = rated(s.act[v].a, v);\n    s.act[v].a = plus64(s.act[v].a, s.inc);")
    t.swap("        s.inc = s.inc / 1099511627776\n    };",
           '''        s.inc = s.inc / 1099511627776;
        s.ord = all_of(s.act, s.inq, s.nvars, false);
        true
    } else {
        if s.inq[v].on {
            let nil = Nil { x: 0 };
            let k = rated(s.act[v].a, v);
            s.ord.nd = lose_key(s.ord.dir, s.ord.nd, s.ord.pool, was, 0, nil);
            s.ord.nd = set_key(s.ord.dir, s.ord.nd, s.ord.pool, k, nil, 0, nil);
            true
        } else { true }
    };''')
    t.swap("                s.val[v].v = 2\n", '''                s.val[v].v = 2;
                if !s.inq[v].on {
                    s.inq[v].on = true;
                    let nil = Nil { x: 0 };
                    let k = rated(s.act[v].a, v);
                    s.ord.nd = set_key(s.ord.dir, s.ord.nd, s.ord.pool, k, nil, 0, nil)
                }
''')
    j = t.s.index("fn decide(")
    a, b = t.s[:j], t.s[j:]
    i, k = b.index("    let v = 0;"), b.index("    if best < 16384 &&")
    t.s = a + b[:i] + '''    let best: u32 = none();
    while best == none() && s.ord.dir[0].n > 0 decreases s.ord.nd
    {
        let nil = Nil { x: 0 };
        let k = most_key(s.ord.dir, s.ord.nd, s.ord.pool, 0);
        let v = Var(16383 - k % 16384);
        s.ord.nd = lose_key(s.ord.dir, s.ord.nd, s.ord.pool, k, 0, nil);
        s.inq[v].on = false;
        if s.val[v].v == 2 { best = v }
    };
''' + b[k:]
    return {"main.hew": t.s, "ordered.hew": typed("ordered", "x: u8")}


SPARSE = '''use io { Byte, read, write }
use bytes { next_number, put_byte, put_number }
USE

// Reads how many slots and how many operations. Half write and half read, at
// slots picked at random. Prints the sum of what was read.
type Small = u32 where this <= 4294967295
type Value = i32 where this <= 1000

fn main() -> u8 uses { io.read, io.write, clock.deadline }
{
    let line: list<Byte> = [];
    read(line, 64);
    let a = next_number(line, 0);
    let b = next_number(line, a.end);
    let n = Small(a.value);
    let ops = Small(b.value);
    BEGIN
    let x: u64 = 1;
    let sum: u64 = 0;
    let k = 0;
    while k < ops decreases ops - k
    {
        x = x * 48271 % 2147483647;
        let i = Small(x % n);
        x = x * 48271 % 2147483647;
        if x % 2 == 0 { WRITE } else { sum = sum + READ; true };
        k = k + 1
    };
    let out: list<Byte> = [];
    put_number(out, sum, 1);
    put_byte(out, 10);
    write(out, 0, len(out));
    0
}
'''


def sparse(use):
    if use:
        s = (SPARSE.replace("USE", "use hashed { Map, Val, no_map, slot, admit_key }")
             .replace("BEGIN", "let m = no_map(Val { v: 0 });")
             .replace("WRITE", '''
            let s = slot(m, i);
            if s != 0 { m.vs[s].v.v = Value(x % 1000); true } else {
                admit_key(m, i, Val { v: Value(x % 1000) });
                true
            } ''')
             .replace("READ", "got(m, i)")
             .replace("fn main", '''fn got(m: Map, i: u32) -> u32 uses { clock.deadline }
{
    let s = slot(m, i);
    if s != 0 { Small(m.vs[s].v.v) } else { 0 }
}

fn main'''))
        return {"main.hew": s, "hashed.hew": typed("hashed", "v: i32")}
    s = (SPARSE.replace("USE", "use sparse { Sparse, Int, Pos, create, get, put, junk, junk_values }")
         .replace("BEGIN", "let m = create(junk_values(n), junk(n, 7), junk(n, 3));")
         .replace("WRITE", "put(m, i, Value(x % 1000)); true")
         .replace("READ", "Small(get(m, i))"))
    return {"main.hew": s, "sparse.hew": source("vacid/sparse.hew")}
