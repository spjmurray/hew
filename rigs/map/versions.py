"""Our own benchmarks, changed to use `map` and `ordered`.

Each version is the benchmark's source as it stands, with the text that kept a
table, a list or a heap taken out and one of the two types put in. A change
that no longer fits its benchmark stops the run.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.join(os.path.dirname(os.path.dirname(HERE)), "benchmarks")


def source(name):
    with open(os.path.join(BENCH, name)) as f:
        return f.read()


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
    """The table that it had, before `map` was there to use."""
    with open(os.path.join(HERE, "knucleotide_table.hew")) as f:
        return {"main.hew": f.read()}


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
        if has(m, key) { HELD } else { NEW };
        r1 = after(r1);
        let g = pick(r1, span);
        if has(m, g) { hit = hit + 1; GOT } else { true };
        k = k + 1
    };
    Score { hit: hit, missed: rounds - hit }
}

'''
    if order:
        head = LRU
        numbers += "type Kept = { val: u32, at: u64 }\n\n"
        touch = '''now = now + 1;
            o = forget(o, m[%s].at);
            o = keep(o, now, %s);
            m[%s].at = now;
            true'''
        play = (play
                .replace("BEGIN", '''let m: map<u32, Kept> = [];
    let o: ordered<u64, u32> = [];
    let now: u64 = 0;''')
                .replace("HELD", "m[key].val = key;\n            "
                         + touch % (("key",) * 3))
                .replace("NEW", '''if len(m) == limit {
                let old = lowest(o);
                m = forget(m, o[old]);
                o = forget(o, old);
                true
            } else { true };
            now = now + 1;
            o = keep(o, now, key);
            m = keep(m, key, Kept { val: key, at: now });
            true''')
                .replace("GOT", touch % (("g",) * 3)))
        mods = {}
    else:
        head = LRU + '''use order { Link, Order, ring, aged, oldest, unlink, link_last }
'''
        numbers += old[old.index("fn no_order"):old.index("// Nothing in any")]
        numbers += "type Kept = { key: u32, val: u32 }\n\n"
        play = (play
                .replace("BEGIN", '''let m: map<u32, u32> = [];
    let o = no_order(limit);
    let ks = [Kept { key: 0, val: 0 }];
    while len(ks) <= limit decreases limit + 1 - len(ks)
    { ks = append(ks, Kept { key: 0, val: 0 }) };''')
                .replace("HELD", '''let i = m[key];
            ks[i].val = key;
            unlink(o, i);
            link_last(o, i)''')
                .replace("NEW", '''let i = if o.n < limit { o.n + 1 } else { oldest(o) };
            if o.n < limit { o.n = i; true } else {
                m = forget(m, ks[i].key);
                unlink(o, i)
            };
            m = keep(m, key, i);
            ks[i].key = key;
            ks[i].val = key;
            link_last(o, i)''')
                .replace("GOT", '''let i = m[g];
            unlink(o, i);
            link_last(o, i)'''))
        mods = {"order.hew": source("lru/order.hew")}
    return {"main.hew": head + "\n" + numbers + play + old[old.index("fn main"):],
            **mods}


def heapsort():
    """Counts of each number, kept in order."""
    t = Text(source("vacid/heapsort.hew"))
    t.swap("use heap { Int, Moved, heap_sort, same_items, in_order }\n", "")
    t.cut("type Out", "fn numbers", '''type Int = { v: i32 }
type Count = { n: u32 }

fn sort(xs: &mut list<Int>) -> bool uses { clock.deadline }
{
    let o: ordered<i32, Count> = [];
    let i = 0;
    while i < len(xs) decreases len(xs) - i {
        let v = xs[i].v;
        if has(o, v) { o[v].n = o[v].n + 1; true } else {
            o = keep(o, v, Count { n: 1 });
            true
        };
        i = i + 1
    };
    let ks = keys(o);
    let at = 0;
    i = 0;
    while i < len(ks) decreases len(ks) - i {
        let n = o[ks[i]].n;
        while n > 0 decreases n {
            xs[at].v = ks[i];
            at = at + 1;
            n = n - 1
        };
        i = i + 1
    };
    true
}

''')
    t.swap("    heap_sort(xs);\n", "    sort(xs);\n")
    return {"main.hew": t.s}


def lrat():
    """Clauses by number. A deleted one is gone, where a list keeps its place."""
    t = Text(source("lrat/lrat.hew"))
    t.cut("fact bounded(", "// Follow the hints")
    j = t.s.index("fn hints(")
    a, b = t.s[:j], t.s[j:]
    b = b.replace("spans: list<Span>", "spans: map<u32, Span>", 1)
    b = b.replace("             bounded(lits, spans),\n             follow(f, a, lits, spans),\n", "", 1)
    t.s = a + b
    t.swap("if t.v >= len(spans) || spans[t.v].to == 0 {\n                            why",
           "if !has(spans, t.v) {\n                            why")
    t.swap("fn delete(spans: &mut list<Span>", "fn delete(spans: &mut map<u32, Span>")
    t.swap('''    ensures  len(spans) == old(len(spans)),
             all c in 0 .. len(spans) ::
                 spans[c] == old(spans)[c] || spans[c].to == 0,
             result.at''', "    ensures  result.at")
    t.swap('''                  len(spans) == old(len(spans)),
                  all c in 0 .. len(spans) ::
                      spans[c] == old(spans)[c] || spans[c].to == 0
''', "                  true\n")
    t.swap("if t.v >= len(spans) || spans[t.v].to == 0 {",
           "if !has(spans, t.v) {")
    t.swap("spans[t.v].to = 0;", "spans = forget(spans, t.v);")
    t.cut("    let spans = [Span { from: 0, to: 0 }];", "    let now: u32 = 0;", '''    let spans: map<u32, Span> = [];
    let top: u32 = 1;
    while top <= len(f.spans) decreases len(f.spans) + 1 - top
    {
        spans = keep(spans, top, f.spans[top - 1]);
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
          "                            go = true", '''                            spans = keep(spans, id, Span { from: from, to: to });
                            top = id + 1;
''')
    return {"main.hew": t.s}


BIG, LESS = "1152921504606846976", "562949953421312"


def satlib(use):
    """The most active variable from `ordered`, and not by looking at them
       all. A key is an activity and a variable, so activities stop at 2 to
       the 49 and not the 60, in both versions, so that they search alike."""
    t = Text(source("satlib/satlib.hew"))
    t.swap(BIG, LESS, 2)
    if not use:
        return {"main.hew": t.s}
    t.swap("    bad:     bool,\n}\n    where nvars",
           "    bad:     bool,\n    ord:     ordered<u64, bool>,\n    inq:     list<Flag>,\n}\n    where nvars")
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
fn all_of(act: list<Act>, inq: list<Flag>, n: u32, every: bool) -> ordered<u64, bool>
    uses { clock.deadline }
{
    let o: ordered<u64, bool> = [];
    let v = 0;
    while v < n decreases n - v {
        if every || inq[v].on {
            o = keep(o, rated(act[v].a, v), true);
            true
        } else { true };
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
            s.ord = forget(s.ord, was);
            s.ord = keep(s.ord, rated(s.act[v].a, v), true);
            true
        } else { true }
    };''')
    t.swap("                s.val[v].v = 2\n", '''                s.val[v].v = 2;
                if !s.inq[v].on {
                    s.inq[v].on = true;
                    s.ord = keep(s.ord, rated(s.act[v].a, v), true);
                    true
                } else { true }
''')
    j = t.s.index("fn decide(")
    a, b = t.s[:j], t.s[j:]
    i, k = b.index("    let v = 0;"), b.index("    if best < 16384 &&")
    t.s = a + b[:i] + '''    let best: u32 = none();
    while best == none() && len(s.ord) > 0 decreases len(s.ord)
    {
        let k = highest(s.ord);
        let v = Var(16383 - k % 16384);
        s.ord = forget(s.ord, k);
        s.inq[v].on = false;
        if s.val[v].v == 2 { best = v }
    };
''' + b[k:]
    return {"main.hew": t.s}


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
        return {"main.hew": SPARSE.replace("USE", "type Held = { v: Value }")
                .replace("BEGIN", "let m: map<u32, Held> = [];")
                .replace("WRITE", '''
            let v = Value(x % 1000);
            if has(m, i) { m[i].v = v; true } else {
                m = keep(m, i, Held { v: v });
                true
            } ''')
                .replace("READ", "(if has(m, i) { Small(m[i].v) } else { 0 })")}
    s = (SPARSE.replace("USE", "use sparse { Sparse, Int, Pos, create, get, put, junk, junk_values }")
         .replace("BEGIN", "let m = create(junk_values(n), junk(n, 7), junk(n, 3));")
         .replace("WRITE", "put(m, i, Value(x % 1000)); true")
         .replace("READ", "Small(get(m, i))"))
    return {"main.hew": s, "sparse.hew": source("vacid/sparse.hew")}
