#!/usr/bin/env python3
"""hew interpreter test suite.

Every example in examples/ has expected static errors and expected dynamic
behaviour. This is the regression baseline: anything that changes these
results is either a fix (update the expectation deliberately) or a bug.

    python3 tests/run_tests.py            run everything
    python3 tests/run_tests.py -v         show each case

Host prelude: the DPLL example calls four helper functions (lookup,
first_unit, first_unassigned, unassigned_lit) implemented in Python below.
They exist because the interpreter has no standard library for list search
yet. They are a known gap, not part of the language.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "interpreter"))
sys.path.insert(0, os.path.join(ROOT, "tests"))

# What is proved here is proved here: nobody's kept proofs, and none left.
import atexit, shutil, tempfile                                      # noqa: E402
os.environ["XDG_CACHE_HOME"] = tempfile.mkdtemp()
atexit.register(shutil.rmtree, os.environ["XDG_CACHE_HOME"], True)

import hewrun                                                      # noqa: E402
from hewast import parse                                           # noqa: E402
from hewrun import Checker, Interp, HewError, Raised, Record, Variant  # noqa: E402
from hewast import Lit                                                 # noqa: E402
from hewrun import Interrupted                                          # noqa: E402

VERBOSE = "-v" in sys.argv

# What a program has when it ends early is discharged, newest first.
ENDS_HOLDING = """
use io { Byte, write }
linear type Tx = { id: u8, log: list<Byte> } discharged_by rollback
fn rollback(t: Tx) -> bool
    uses { io.write, clock.deadline }
{
    write([Byte { b: 82 }, Byte { b: t.id }], 0, 2);
    write(t.log, 0, len(t.log));
    write([Byte { b: 10 }], 0, 1);
    true
}
linear type Tag = { id: u8 } discharged_by untag
fn untag(t: Tag) -> bool uses { io.write } { write([Byte { b: 85 }, Byte { b: t.id }, Byte { b: 10 }], 0, 3); true }
fn begin(id: u8) -> Tx uses { io.write, clock.deadline } { let l: list<Byte> = []; Tx { id: id, log: l } }
fn note(t: &mut Tx, b: u8) -> bool
    uses { }
{ if len(t.log) < 100 { t.log = append(t.log, Byte { b: b }) }; true }
fn spin(n: u32) -> u32
    uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n
        invariant i <= n
        decreases n - i
    { h = scatter(7, h, 4294967295); i = i + 1; }
    h
}
fn busy(t: &mut Tx, n: u32) -> u32
    uses { clock.deadline }
{ note(t, 98); let k = spin(n); note(t, 99); k }
fn hog(n: u32) -> u32
    uses { clock.deadline }
{
    let xs: list<u32> = [];
    let i = 0;
    while i < n
        invariant i <= n, len(xs) == i
        decreases n - i
    { xs = append(xs, i); i = i + 1; }
    len(xs)
}
fn deep(n: u32, g: Tag) -> u32
    decreases n
    uses { io.write, clock.deadline }
{ if n == 0 { untag(g); 0 } else { let h = Tag { id: g.id }; untag(h); deep(n - 1, g) } }
fn finish(t: Tx, how: u8, n: u32) -> u32
    uses { io.write, clock.deadline }
{
    let g = Tag { id: 50 };
    note(t, 97);
    let k = if how == 0 { 0 } else { if how == 1 { busy(t, n) } else { hog(n) } };
    let u = t;
    note(u, 100);
    let more = Tag { id: 51 };
    untag(g);
    let w = if how == 3 { spin(4294967295) } else { 0 };
    untag(more);
    rollback(u);
    k % 7 + w % 2
}
fn go(how: u8, n: u32) -> u32
    uses { io.write, clock.deadline }
{
    let a = begin(65);
    let b = begin(66);
    let r = if how == 4 { rollback(b); deep(n, Tag { id: 52 }) } else { finish(b_of(b), how, n) };
    rollback(a);
    r
}
fn b_of(b: Tx) -> Tx uses { io.write, clock.deadline } { b }
"""
ENDS_BADLY = """
use io { Byte, write }
fn say(a: u8, b: u8) -> bool uses { io.write } { write([Byte { b: a }, Byte { b: b }, Byte { b: 10 }], 0, 3); true }
// Wants memory to be discharged.
linear type Big = { id: u8 } discharged_by unbig
fn unbig(t: Big) -> bool uses { io.write, clock.deadline } { let n = fill(20000); say(66, t.id); n == 20000 }
// Never ends in time.
linear type Slow = { id: u8 } discharged_by unslow
fn unslow(t: Slow) -> bool uses { io.write, clock.deadline }
{ say(83, t.id); let in = Tag { id: 57 }; let k = spin(4294967295); untag(in); say(115, t.id); k > 0 }
linear type Tag = { id: u8 } discharged_by untag
fn untag(t: Tag) -> bool uses { io.write } { say(84, t.id) }
fn fill(n: u32) -> u32
    ensures result == n
    uses { clock.deadline }
{
    let xs: list<u32> = [];
    let i = 0;
    while i < n
        invariant i <= n, len(xs) == i
        decreases n - i
    { xs = append(xs, i); i = i + 1; }
    len(xs)
}
fn spin(n: u32) -> u32
    uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n
        invariant i <= n
        decreases n - i
    { h = scatter(7, h, 4294967295); i = i + 1; }
    h
}
fn dive(n: u32) -> u32
    decreases n
    uses { io.write, clock.deadline }
{
    if n == 0 { 0 } else {
        if n % 1000000 == 0 {
            let t = Tag { id: 53 };
            let k = dive(n - 1);
            untag(t);
            k
        } else { let k = dive(n - 1); (k % 1000 + n % 1000) % 1000 }
    }
}
fn go(how: u8) -> u32
    uses { io.write, clock.deadline }
{
    let a = Tag { id: 49 };
    let b = Big { id: 50 };
    let c = Tag { id: 51 };
    let r = if how == 0 { spin(4294967295) } else { if how == 1 { fill(4294967295) } else { if how == 2 { dive(4000000) } else {
        let s = Slow { id: 52 };
        let k = spin(4294967295);
        unslow(s);
        k
    } } };
    untag(c); unbig(b); untag(a);
    r
}
"""

# A log and a connection, each held; and a bank that many tasks share.
HELD_TWO = """
use io { Byte, write }
type Log = { lines: u32, last: u8 } where lines <= 1000
fn open_log(first: u8) -> Log uses { io.write }
{ write([Byte { b: 79 }, Byte { b: 10 }], 0, 2); Log { lines: 0, last: first } }
fn record(l: &mut Log, what: u8) -> u32
    ensures result <= 1000
    uses { io.write }
{
    write([Byte { b: 65 + what % 26 }, Byte { b: 10 }], 0, 2);
    if l.lines < 1000 { l.lines = l.lines + 1 };
    l.last = what;
    l.lines
}
fn slow(l: &mut Log, n: u32) -> u32
    uses { clock.deadline }
{
    l.lines = 999;
    let i = 0;
    while i < n
        invariant i <= n
        decreases n - i
    { i = i + 1; }
    i
}
linear type Conn = { id: u8, used: u32 } discharged_by close
fn close(c: Conn) -> bool uses { io.write } { write([Byte { b: 67 }, Byte { b: c.id }, Byte { b: 10 }], 0, 3); true }
fn dial(id: u8) -> Conn uses { io.write } { write([Byte { b: 68 }, Byte { b: id }, Byte { b: 10 }], 0, 3); Conn { id: id, used: 0 } }
fn query(c: &mut Conn, log: held<Log>, n: u8) -> u32
    uses { io.write, held.ask }
{
    record(log, n);
    c.used = c.used % 1000 + 1;
    c.used
}
fn request(db: held<Conn>, log: held<Log>, n: u8) -> u32
    uses { io.write, held.ask }
{ query(db, log, n) % 1000 + record(log, 25) }
fn go(how: u8, n: u32) -> u32
    uses { io.write, held.ask, clock.deadline }
{
    hold { log = open_log(1), db = dial(49), }
    let a = request(db, log, 0);
    let b = request(db, log, 1);
    if how == 1 { slow(log, n); };
    a % 1000 + b % 1000
}
"""
HELD_BANK = """
// Two accounts that always add up to 1000, whoever dies in the middle.
type Bank = { a: u32, b: u32, moves: u32, seen: list<u32> }
fn bank(a: u32) -> Bank
    requires a <= 1000
    uses { }
{ let none: list<u32> = []; Bank { a: a, b: 1000 - a, moves: 0, seen: none } }
fn fill(n: u32) -> list<u32>
    ensures len(result) == n
    uses { clock.deadline }
{
    let xs: list<u32> = [];
    let i = 0;
    while i < n
        invariant i <= n, len(xs) == i
        decreases n - i
    { xs = append(xs, i); i = i + 1; }
    xs
}
fn spin(n: u32) -> u32
    uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n
        invariant i <= n
        decreases n - i
    { h = scatter(7, h, 4294967295); i = i + 1; }
    h
}
// One out, some work, and one in.
fn move(k: &mut Bank, n: u32, work: u32, wait: u32) -> list<u32>
    requires n <= 10
    uses { clock.deadline }
{
    let some = if n < k.a { n } else { k.a };
    k.a = k.a - some;
    let scratch = fill(work);
    let w = spin(wait);
    if k.b <= 1000 { k.b = k.b + some };
    k.moves = k.moves % 1000000 + 1;
    if len(k.seen) < 500 { k.seen = append(k.seen, len(scratch) % 100 + w % 2) };
    let left = k.a;
    k.a = if k.b <= 1000 { 1000 - k.b } else { 0 };
    let back = k.seen;
    append_one(back, left)
}
fn append_one(xs: list<u32>, x: u32) -> list<u32> uses { } { if len(xs) < 1000 { append(xs, x) } else { xs } }
fn total(k: &Bank) -> u32 uses { } { (k.a % 100000 + k.b % 100000) % 100000 }
fn moves(k: &Bank) -> u32 ensures result < 2000000 uses { } { k.moves % 2000000 }
fn single(k: held<Bank>, i: u32, work: u32, wait: u32) -> u32
    uses { held.ask, clock.deadline }
{
    let seen = move(k, i % 10, work, wait);
    if total(k) == 1000 { len(seen) % 1000 } else { 1000000 }
}
// 2 to the `d` of them at once, and one in eight wants too much.
fn many(k: held<Bank>, d: u8, i: u32, work: u32, wait: u32) -> u32
    decreases d
    uses { held.ask, clock.deadline }
{
    if d == 0 { single(k, i, if i % 8 == 3 { work } else { 10 }, wait) } else {
        together {
            l = many(k, d - 1, i % 1000000 * 2, work, wait) else { 1000 },
            r = many(k, d - 1, i % 1000000 * 2 + 1, work, wait) else { 1000 },
        }
        if l >= 1000000 || r >= 1000000 { 1000000 } else { (l + r) % 1000000 }
    }
}
fn go(d: u8, work: u32, wait: u32) -> u32
    requires d <= 12
    uses { held.ask, clock.deadline }
{
    hold { k = bank(400) }
    let x = many(k, d, 1, work, wait);
    if x == 1000000 || total(k) != 1000 { 0 } else { moves(k) + 1 }
}
"""

# A call with a time of its own, and one that is dropped if nobody can take it.
WITHIN = """
type Tel = { seen: u32, sum: u32 }
fn tel() -> Tel uses { } { Tel { seen: 0, sum: 0 } }
fn spin(n: u32) -> u32 uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n invariant i <= n decreases n - i { h = scatter(i, h, 1048575) + i % 2; i = i + 1; }
    h % 1000
}
fn spun(n: u32) -> u32 ensures result < 1000 uses { clock.deadline } { spin(n) % 1000 }
fn tally(t: &mut Tel, k: u32, work: u32) -> u32 ensures result == 1 uses { clock.deadline }
{ t.seen = t.seen % 1000000 + 1; t.sum = (t.sum % 1000000) + k % 1000 + spun(work) % 1; 1 }
fn seen(t: &Tel) -> u32 uses { } { t.seen }
fn fill(n: u32, work: u32) -> list<u32> ensures len(result) == n uses { clock.deadline }
{
    let xs: list<u32> = []; let i = 0;
    while i < n invariant i <= n, len(xs) == i decreases n - i { xs = append(xs, i + spun(work) % 1); i = i + 1; }
    xs
}
// Its own time, and an answer with memory.
fn list_or(n: u32, work: u32, ms: u32) -> u32 uses { clock.deadline }
{
    let xs: list<u32> = within ms { fill(n, work) } else { [] };
    let ys = within ms { fill(n, work) } else { fill(3, 0) };
    len(xs) % 1000 * 1000 + len(ys) % 1000
}
fn note(t: held<Tel>, n: u32, work: u32) -> u32 ensures result <= n uses { clock.deadline, held.ask }
{
    let got = 0; let i = 0;
    while i < n invariant i <= n, got <= i decreases n - i
    {
        got = got + within 0 { tally(t, i, work) } else { 0 };
        i = i + 1;
    }
    got
}
// Every one is counted or dropped, and those that asked know which.
fn go(how: u8, n: u32, work: u32, ms: u32) -> u32 requires n <= 1000000 uses { clock.deadline, held.ask }
{
    if how == 0 { list_or(n, work, ms) } else {
        hold { t = tel() }
        together { a = note(t, n, work), b = note(t, n, work), c = note(t, n, work), d = note(t, n, work) }
        let every = a + b + c + d;
        if seen(t) != every { 0 } else { if how == 1 { every } else { if every < 4 * n { 2 } else { 1 } } }
    }
}
"""

# A server, and what one may not be. `%s` is a row and a body.
SERVES = """
use io { Byte, write }
use bytes { put_byte, put_number }
use net { Socket, receive, send }

// A bank that is asked by a line: three bytes are what is to be done, how many,
// and how much work it is.
linear type Bank = { a: u32, b: u32, moves: u32 } discharged_by close
type Tel = { seen: u32 }

fn say(b: u8) -> bool uses { io.write } { write([Byte { b: b }, Byte { b: 10 }], 0, 2) }
fn open(a: u32) -> Bank requires a <= 1000 uses { io.write } { say(79); Bank { a: a, b: 1000 - a, moves: 0 } }
fn close(k: Bank) -> bool uses { io.write } { say(67) }
fn telemetry() -> Tel uses { } { Tel { seen: 0 } }
fn tally(t: &mut Tel) -> u32 uses { } { t.seen = t.seen % 1000000 + 1; 1 }

fn fill(n: u32) -> list<u32> uses { clock.deadline }
{
    let xs: list<u32> = []; let i = 0;
    while i < n invariant i <= n, len(xs) == i decreases n - i { xs = append(xs, i); i = i + 1; }
    xs
}
fn spin(n: u32) -> u32 uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n invariant i <= n decreases n - i { h = scatter(i, h, 1048575) + i % 2; i = i + 1; }
    h % 10
}
fn move(k: &mut Bank, n: u32) -> u32 requires n <= 10 uses { }
{
    let some = if n < k.a { n } else { k.a };
    k.a = k.a - some;
    if k.b <= 1000 { k.b = k.b + some };
    k.moves = k.moves % 1000000 + 1;
    if k.a < 10 { let b = k.b; k.b = k.a; k.a = b; };
    k.a
}
fn total(k: &Bank) -> u32 ensures result < 10000 uses { } { (k.a % 5000 + k.b % 5000) % 10000 }

fn answer(s: &mut Socket, c: u8, n: u32) -> bool uses { net.talk, clock.deadline }
{
    let out: list<Byte> = [];
    put_byte(out, c);
    put_number(out, n, 4);
    put_byte(out, 10);
    send(s, out, 0, len(out))
}

// k: move. m: too much memory before anything. l: too long before anything.
// M: too much memory once it has moved. L: too long then. anything else: total.
fn request(s: &mut Socket, k: held<Bank>, t: held<Tel>, first: list<u32>) -> bool
    uses { net.talk, held.ask, clock.deadline }
{
    let xs: list<Byte> = [];
    let more = true; let turns = 0;
    while more && len(xs) < 2 && turns < 9
        invariant len(xs) <= 1000 + turns, turns <= 9
        decreases 9 - turns
    { turns = turns + 1; more = len(xs) < 1000 && receive(s, xs, 1) > 0; }
    if len(xs) < 2 { false } else {
        let what = xs[0].b;
        let a = if what == 109 { len(fill(50000000)) } else { if what == 108 { spin(4000000000) } else { 0 } };
        if what == 107 || what == 77 || what == 76 { move(k, xs[1].b % 10); };
        let b = if what == 77 { len(fill(50000000)) } else { if what == 76 { spin(4000000000) } else { 0 } };
        let got = within 0 { tally(t) } else { 0 };
        answer(s, 89, (total(k) + len(first) % 100 + a % 2 + b % 2) % 10000)
    }
}
fn busy(s: &mut Socket) -> bool uses { net.talk, clock.deadline } { answer(s, 78, 0) }

fn go(port: u16) -> u32
    uses { net.serve, net.talk, held.ask, io.write, clock.deadline }
{
    hold { k = open(400), t = telemetry() }
    let first = fill(7);
    serve port { request(it, k, t, first) } else { busy(it) }
    say(69);
    total(k)
}
"""
SERVE = """use net { Socket, send, receive }
use io { Byte }
type A = { n: u32 }
linear type L = { n: u32 } discharged_by end
fn end(t: L) -> bool uses { } { true }
fn a0() -> A uses { } { A { n: 1 } }
fn add(a: &mut A) -> u32 uses { } { a.n = 2; a.n }
fn ok(s: &mut Socket) -> bool uses { } { true }
fn say(s: &mut Socket, n: u32) -> bool uses { net.talk } { true }
fn low(s: &mut Socket, n: u32) -> bool requires n < 10 uses { } { true }
fn by(s: Socket) -> bool uses { } { true }
fn mu(s: &mut Socket, a: &mut A) -> bool uses { } { a.n = 1; true }
fn bad(s: &mut Socket) -> bool uses { } fails { Odd when true } { raise Odd }
fn li(s: &mut Socket) -> L uses { } { L { n: 1 } }
fn num(n: u32) -> u32 uses { } { n }
fn rec(s: &mut Socket) -> bool uses { net.serve } { serve 1 { ok(it) } else { ok(it) } true }
fn go(n: u32) -> u32 uses { %s } { %s 1 }
"""

# A server whose money is in a database somewhere else, and its audit in a file.
SERVES_DB = """
use io { Byte }
use bytes { put_byte, put_number }
use net { Socket, receive, send, Connection, address, dial, redial, hear, tell }
use file { File, add_to, add, sync }

linear type Tx = { id: u32 } discharged_by over
fn over(t: Tx) -> bool uses { } { true }

fn log_at(path: list<Byte>) -> File uses { file.write } { add_to(path) }

// One line of a letter and a number, and one byte back: 89 if it was done.
fn says(c: &mut Connection, what: u8, n: u32) -> bool
    uses { net.dial, clock.deadline }
{
    let out: list<Byte> = [];
    put_byte(out, what); put_number(out, n, 1); put_byte(out, 10);
    let back: list<Byte> = [];
    tell(c, out, 0, len(out)) && hear(c, back, 1) == 1 && back[0].b == 89
}
// If the other end went since the last one, this is when that is found out.
fn begin(c: &mut Connection, id: u32) -> Tx uses { net.dial, clock.deadline }
{
    if !says(c, 66, id) { redial(c); says(c, 66, id); };
    Tx { id: id }
}
fn rollback(c: &mut Connection, t: Tx) -> bool uses { net.dial, clock.deadline } { let id = t.id; over(t); says(c, 82, id) }
fn commit(c: &mut Connection, t: Tx) -> bool uses { net.dial, clock.deadline } { let id = t.id; over(t); says(c, 67, id) }

fn spin(n: u32) -> u32 ensures result <= 9 uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n invariant i <= n decreases n - i { h = scatter(i, h, 1048575) + i % 2; i = i + 1; }
    h % 10
}
fn audit(f: &mut File, id: u32) -> bool uses { file.write, clock.deadline }
{
    let out: list<Byte> = [];
    put_number(out, id, 1); put_byte(out, 10);
    add(f, out, 0, len(out)) && sync(f)
}
// Out of one and into the other, or neither. `hang` is one that never ends.
fn transfer(c: &mut Connection, log: held<File>, id: u32, hang: bool) -> bool
    uses { net.dial, file.write, held.ask, clock.deadline }
{
    let t = begin(c, id);
    let out = says(c, 45, id);
    let w = if hang { spin(4000000000) + spin(4000000000) + spin(4000000000) } else { 0 };
    let in = out && w < 100 && says(c, 43, id);
    if in && audit(log, id) { commit(c, t) } else { rollback(c, t); false }
}
fn answer(s: &mut Socket, c: u8, n: u32) -> bool uses { net.talk, clock.deadline }
{
    let out: list<Byte> = [];
    put_byte(out, c); put_number(out, n, 1); put_byte(out, 10);
    send(s, out, 0, len(out))
}
fn request(s: &mut Socket, db: held<Connection>, log: held<File>) -> bool
    uses { net.talk, net.dial, file.write, held.ask, clock.deadline }
{
    let xs: list<Byte> = [];
    if receive(s, xs, 1) == 0 { false } else {
        let id = s.id;
        answer(s, if transfer(db, log, id, xs[0].b == 104) { 89 } else { 70 }, id)
    }
}
fn busy(s: &mut Socket) -> bool uses { net.talk, clock.deadline } { let id = s.id; answer(s, 78, id) }
fn go(port: u16, db_port: u16) -> bool
    uses { net.serve, net.talk, net.dial, file.write, held.ask, clock.deadline }
{
    let path = [Byte { b: 97 }, Byte { b: 46 }, Byte { b: 108 }, Byte { b: 111 }, Byte { b: 103 }];
    hold { log = log_at(path), db = dial(address(127, 0, 0, 1), db_port) }
    serve port { request(it, db, log) } else { busy(it) }
    true
}
"""

# A transaction is a function that has the connection, and a linear value that it
# cannot return without ending. No form of its own is needed.
HELD_TX = """
use io { Byte, write }
// A connection, and a transaction on it that has to be ended one way or the other.
linear type Conn = { id: u8, a: u32, b: u32 } discharged_by close
linear type Tx = { a: u32, b: u32 } discharged_by lost
fn say(b: u8) -> bool uses { io.write } { write([Byte { b: b }, Byte { b: 10 }], 0, 2); true }
fn close(c: Conn) -> bool uses { io.write } { say(67) }
fn lost(t: Tx) -> bool uses { io.write } { say(76) }
fn dial(id: u8) -> Conn uses { io.write } { say(68); Conn { id: id, a: 400, b: 600 } }
fn begin(c: &mut Conn) -> Tx
    ensures result.a == c.a, result.b == c.b
    uses { io.write }
{ say(66); Tx { a: c.a, b: c.b } }
fn commit(c: &mut Conn, t: Tx) -> bool uses { io.write } { c.a = t.a; c.b = t.b; say(75); lost(t) }
fn rollback(c: &mut Conn, t: Tx) -> bool uses { io.write } { say(82); lost(t) }
fn spin(n: u32) -> u32 uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n invariant i <= n decreases n - i { h = scatter(7, h, 4294967295); i = i + 1; }
    h
}
fn transfer(c: &mut Conn, n: u32, work: u32) -> bool
    uses { io.write, clock.deadline }
{
    let t = begin(c);
    if t.a < n || t.b > 1000 { rollback(c, t); false } else {
        t.a = t.a - n;
        let w = spin(work);
        if n <= 1000 { t.b = t.b + n };
        commit(c, t);
        w != 4294967295
    }
}
fn total(c: &Conn) -> u32 uses { } { c.a % 10000 + c.b % 10000 }
fn request(db: held<Conn>, n: u32, work: u32) -> u32
    uses { held.ask, io.write, clock.deadline }
{ if transfer(db, n, work) { 1 } else { 0 } }
fn go(n: u32, work: u32) -> u32
    uses { held.ask, io.write, clock.deadline }
{
    hold { db = dial(49) }
    together { x = request(db, n, work) else { 7 } }
    let y = request(db, 5000, 0);
    total(db) % 100000 * 100 + x % 10 * 10 + y % 10
}
"""

# Calls run at once, each with its own memory, by `together`.
TOGETHER = """
type Tree = | Leaf(u32) | Fork(Tree, Tree)
type Out = { got: list<u32>, ran: u32 }
fn fill(n: u32) -> list<u32>
    ensures len(result) == n
    uses    { clock.deadline }
{
    let xs: list<u32> = [];
    let i = 0;
    while i < n
        invariant i <= n, len(xs) == i
        decreases n - i
    { xs = append(xs, i); i = i + 1; }
    xs
}
fn spin(n: u32) -> u32
    uses { clock.deadline }
{
    let i = 0; let h = 1;
    while i < n
        invariant i <= n
        decreases n - i
    { h = scatter(7, h, 4294967295); i = i + 1; }
    h
}
// Tasks that begin tasks, more of them than there are threads.
fn grow(d: u8) -> Tree
    decreases d
    uses      { clock.deadline }
{
    if d == 0 { Leaf(1) } else {
        together { l = grow(d - 1), r = grow(d - 1) }
        Fork(l, r)
    }
}
fn weigh(t: Tree, room: u8) -> u32
    decreases room
    uses      { clock.deadline }
{
    match t {
        Leaf(n) => n % 1000,
        Fork(l, r) => if room == 0 { 0 } else {
            (weigh(l, room - 1) % 65536 + weigh(r, room - 1) % 65536) % 65536 } }
}
// What each step uses goes when it ends, and its answer comes out.
fn step(o: Out, n: u32) -> Out
    requires len(o.got) <= 100
    ensures  len(result.got) <= 100
    uses     { clock.deadline }
{
    let scratch = fill(n);
    let got = o.got;
    if len(got) < 100 { got = append(got, len(scratch) % 100) };
    Out { got: got, ran: o.ran % 1000000 + 1 }
}
fn steps(k: u32, n: u32) -> Out
    uses { clock.deadline }
{
    let none: list<u32> = [];
    let o = Out { got: none, ran: 0 };
    let i = 0;
    while i < k
        invariant i <= k, len(o.got) <= 100
        decreases k - i
    {
        together { next = step(o, n) }
        o = next;
        i = i + 1;
    }
    o
}
fn go(what: u8, n: u32) -> u32
    uses { clock.deadline }
{
    if what == 0 {
        // The first asks for too much, and the other does not suffer for it.
        together { a = fill(n) else { [] }, b = fill(10) }
        len(a) % 1000000 + len(b)
    } else { if what == 1 {
        together { a = fill(n), b = fill(10) }
        len(a) % 1000000 + len(b)
    } else { if what == 2 {
        together { a = spin(n) else { 7 }, b = spin(5) else { 7 } }
        a % 2 + b % 2
    } else { if what == 3 {
        weigh(grow(if n < 5 { 3 } else { 10 }), 20)
    } else {
        let o = steps(n, 50000);
        o.ran % 1000000 + len(o.got) % 1000
    } } } }
}
"""

# Memory that is asked for, and may not be there.
ROOM = """
type Num = { v: u32 }
type Row = { at: list<Num>, n: u32 }
type Tree = | Leaf | Node(Tree, Tree)

// Asks for room `n` at a time, and stops when there is none. How many it holds.
fn fill(most: u32, n: u32) -> u32
    requires most <= 4000000, n <= 1000000, n >= 1
    ensures  result <= most
    uses     { clock.deadline }
{
    let xs: list<Num> = [];
    let go = true;
    while go && len(xs) < most
        invariant len(xs) <= most, most <= 4000000
        decreases 2 * (most - len(xs)) + (if go { 1 } else { 0 })
    {
        if make_room(xs, 1) { xs = append(xs, Num { v: len(xs) }); go = true } else { go = false }
    };
    len(xs)
}
// What was there is there after, whether or not it moved.
fn kept(s: &mut Row, more: u32) -> bool
    requires len(s.at) >= 1, s.at[0].v == 7
    ensures  len(s.at) == old(len(s.at)), s.at[0].v == 7
    uses     { }
{ make_room(s.at, more) }

fn given(xs: list<Num>, more: u32) -> u32
    uses { }
{ if make_room(xs, more) { len(xs) } else { len(xs) } }

fn deep(n: u32) -> u32 requires n <= 100 ensures result <= 101 uses { clock.deadline }
{
    let rows: list<Row> = [];
    let i: u32 = 0;
    make_room(rows, 0);
    while i < n invariant i <= n, n <= 100, len(rows) == i decreases n - i
    {
        let t = Node(Leaf, Leaf);
        make_room(rows, 3);
        let r = Row { at: [Num { v: 7 }], n: i };
        kept(r, i);
        rows = append(rows, r);
        i = i + 1
    };
    len(rows)
}
fn go(most: u32, more: u32) -> u32
    requires most <= 4000000, more <= 4294967295
    uses { clock.deadline }
{
    let r = Row { at: [Num { v: 7 }], n: 0 };
    let a = if kept(r, more) { 1 } else { 0 };
    let b = given(r.at, 5);
    let c = fill(most, 1);
    min(c, 100000000) + min(deep(20), 101) * 0 + min(b, 1) * 0 + a * 0
}
"""

# Loops that make trees. `last`, `lent` and `listed` keep some of them.
KEPT = """
type Tree = | Leaf | Node(Tree, Tree)
type Box = { t: Tree, n: u32 }

fn make(d: u32) -> Tree
    decreases d
    uses { clock.deadline }
{ if d == 0 { Node(Leaf, Leaf) } else { Node(make(d - 1), make(d - 1)) } }

fn nodes(t: Tree, room: u32) -> u32
    requires room >= 1
    ensures result < room
    decreases room
    uses { clock.deadline }
{ match t { Leaf => 0, Node(l, r) => if room < 2 { 0 } else {
    1 + nodes(l, room / 2) + nodes(r, room / 2) } } }

fn put(b: &mut Box, d: u32) -> bool uses { clock.deadline }
{ b.t = make(d); true }

// Keeps the last tree.
fn last(n: u32) -> u32 requires n <= 6 ensures result < 1024 uses { clock.deadline }
{
    let keep = Leaf;
    let i: u32 = 0;
    while i < n invariant i <= n, n <= 6 decreases n - i
    { let t = make(i); nodes(t, 1024); keep = t; i = i + 1 };
    nodes(keep, 1024)
}
// Keeps it by lending.
fn lent(n: u32) -> u32 requires n <= 6 ensures result < 1024 uses { clock.deadline }
{
    let b = Box { t: Leaf, n: 1 };
    let i: u32 = 0;
    while i < n invariant i <= n, n <= 6 decreases n - i
    { let t = make(1); nodes(t, 1024); put(b, i); i = i + 1 };
    nodes(b.t, 1024)
}
// Keeps them in a list.
fn listed(n: u32) -> u32 requires n <= 6 ensures result < 1024 uses { clock.deadline }
{
    let ts: list<Tree> = [];
    let i: u32 = 0;
    while i < n invariant i <= n, n <= 6, len(ts) == i decreases n - i
    { ts = append(ts, make(i)); i = i + 1 };
    if len(ts) > 2 { nodes(ts[1], 1024) } else { 0 }
}
// Keeps nothing, but reads what was there, copies it, and nests.
fn reads(n: u32) -> u32 requires n <= 6 ensures result < 200000 uses { clock.deadline }
{
    let old = make(3);
    let sum: u32 = 0;
    let i: u32 = 0;
    while i < n invariant i <= n, n <= 6, sum <= i * 20000 decreases n - i
    {
        let mine = old;
        let j: u32 = 0;
        let in: u32 = 0;
        while j < 4 invariant j <= 4, in <= j * 2048 decreases 4 - j
        { let u = make(j); let v = u; in = in + nodes(u, 1024) + nodes(v, 1024); j = j + 1 };
        mine = make(i);
        sum = sum + in + nodes(mine, 1024) + nodes(old, 1024);
        i = i + 1
    };
    let after = make(4);
    sum + nodes(old, 1024) * 2 + nodes(after, 1024) * 3
}
fn go(n: u32) -> u32 requires n <= 6 uses { clock.deadline }
{ last(n) + lent(n) * 2 + listed(n) * 3 + reads(n) * 4 }
"""
results = []


def ex(name):
    return os.path.join(ROOT, "examples", name)


def load(name):
    p = ex(name)
    decls = parse(open(p, encoding="utf-8").read(), p)
    return decls, Checker(decls, p).check(), p


def acc_mix(lo, hi):
    a = 0
    for i in range(lo, hi + 1):
        a = (a + i) % 1000003
    return a


def case(label, ok, detail=""):
    results.append((label, ok, detail))
    if VERBOSE or not ok:
        print(f"  {'PASS' if ok else 'FAIL'}  {label}" + (f"\n        {detail}" if detail and not ok else ""))


def expect_static(name, fragments):
    """Exactly these static errors, in any order. Each entry is a substring,
       or a tuple of substrings that must all appear in the same error."""
    _, errs, _ = load(name)
    case(f"{name}: {len(fragments)} static error(s)", len(errs) == len(fragments),
         f"got {len(errs)}: {errs}")
    for frag in fragments:
        parts = frag if isinstance(frag, tuple) else (frag,)
        case(f"{name}: error mentions {' + '.join(parts)!r}",
             any(all(p in e for p in parts) for e in errs),
             f"errors were: {errs}")


def _parse_fails(src, frag):
    from hewast import ParseError
    try:
        parse(src, "<p>")
        return False
    except ParseError as e:
        return frag in str(e)


def call(interp, fn, args):
    try:
        return ("ok", interp.call(fn, args))
    except Raised as r:
        return ("raised", r.variant)
    except Interrupted as e:
        return ("interrupted", str(e))
    except HewError as e:
        return ("error", str(e))


# ───────────────────────────────────────────────────────────── cidr

print("cidr.hew")
expect_static("cidr.hew", [])
d, _, p = load("cidr.hew")
it = Interp(d, p)


def cidr(b, pre):
    return it.check_refinement("Cidr", Record("Cidr", {"base": b, "prefix": pre}), 0)


pool = cidr(0x0A000000, 8)
k, v = call(it, "allocate", [pool, [cidr(0x0A000000, 24), cidr(0x0A000100, 24)], 24])
case("allocate returns 10.0.2.0/24",
     k == "ok" and v.fields["base"] == 0x0A000200 and v.fields["prefix"] == 24, f"{k} {v}")
k, v = call(it, "allocate", [pool, [cidr(0x0A000000, 8)], 8])
case("exhausted pool raises Exhausted", (k, v) == ("raised", "Exhausted"), f"{k} {v}")
try:
    cidr(0x0A000001, 8)
    case("un-normalised Cidr rejected by refinement", False, "accepted")
except HewError as e:
    case("un-normalised Cidr rejected by refinement", "refinement violated" in str(e))
k, v = call(it, "allocate", [pool, [], 4])
case("want < pool.prefix rejected by precondition",
     k == "error" and "precondition failed" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── identity

print("identity.hew")
expect_static("identity.hew", [
    "sneaky calls create_group",
    "`requires false` in vacuous",
    "Forbidden in unreachable_arm is unreachable",
])
d, _, p = load("identity.hew")
it = Interp(d, p)
it.install("authority.store", lambda acl, g: True)
it.install("kube.write", lambda what: True)
org_admin = Record("Acl", {"org": {("O", "identity:groups")}, "proj": set()})
proj_admin = Record("Acl", {"org": set(), "proj": {("O", "P", "identity:groups")}})
k, v = call(it, "create_group", [org_admin, "O", "identity:groups"])
case("create_group allowed for an org admin", (k, v) == ("ok", True), f"{k} {v}")
k, v = call(it, "create_group", [proj_admin, "O", "identity:groups"])
case("create_group refused for a project-only admin",
     k == "error" and "precondition failed" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── errors

print("errors.hew")
expect_static("errors.hew", [("leaky calls reserve, which can raise ['Exhausted']",
                              "neither declares them nor handles them")])
d, _, p = load("errors.hew")
it = Interp(d, p)
for fn, args, want in [
    ("handle_propagating", [10, 100], ("ok", 90)),
    ("handle_propagating", [2000, 100], ("raised", "Malformed")),
    ("handle_propagating", [500, 100], ("raised", "Exhausted")),
    ("handle_narrowing", [2000, 100], ("ok", 100)),
    ("handle_narrowing", [500, 100], ("raised", "Exhausted")),
    ("boundary", [2000, 100], ("ok", 100)),
    ("boundary", [500, 100], ("ok", 0)),
]:
    got = call(it, fn, args)
    case(f"{fn}{tuple(args)} -> {want}", got == want, f"got {got}")

# ───────────────────────────────────────────────────────────── loops

print("loop.hew")
expect_static("loop.hew", [])
d, _, p = load("loop.hew")
it = Interp(d, p)
for n in (0, 1, 10, 100):
    got = call(it, "sum_to", [n])
    case(f"sum_to({n})", got == ("ok", n * (n + 1) // 2), f"got {got}")
case("search stops at found", call(it, "search", [0, 50, 7]) == ("ok", 7))
case("search stops at budget", call(it, "search", [0, 50, 999]) == ("ok", 50))
k, v = call(it, "broken", [5])
case("non-falling decreases rejected", k == "error" and "did not fall" in v, f"{k} {v}")

# ───────────────────────────────────────────────────────────── match

print("match.hew")
expect_static("match.hew", [("non-exhaustive match in partial", "GaveUp")])
d, _, p = load("match.hew")
it = Interp(d, p)
for var, want in [(Variant("Sat", {}), 100), (Variant("Unit", {"_0": 7}), 7),
                  (Variant("Conflict", {}), 0)]:
    case(f"describe({var.name})", call(it, "describe", [var]) == ("ok", want))

# ───────────────────────────────────────────────────────────── cdcl fragment

print("cdcl.hew")
expect_static("cdcl.hew", [])

# ───────────────────────────────────────────────────────────── dpll

print("dpll.hew")
expect_static("dpll.hew", [])
d, _, p = load("dpll.hew")
it = Interp(d, p)

NONE = 4294967295


def _lookup(trail, v):
    for code in trail:
        if code // 2 == v:
            return 0 if code % 2 else 1
    return 2


def _lv(trail, v, neg):
    a = _lookup(trail, v)
    return 2 if a == 2 else (1 - a if neg else a)


def _first_unit(s):
    for c in s.fields["clauses"]:
        vals = [_lv(s.fields["trail"], x.fields["v"], x.fields["neg"]) for x in c]
        if 1 in vals:
            continue
        if vals.count(2) == 1:
            x = c[vals.index(2)]
            return x.fields["v"] * 2 + (1 if x.fields["neg"] else 0)
    return NONE


def _first_unassigned(s):
    for v in range(s.fields["nvars"]):
        if _lookup(s.fields["trail"], v) == 2:
            return v
    return NONE


# Two of the original four are gone: `lookup` and `unassigned_lit` are now
# written in hew (dpll.hew, `assigned` and `clause_status`), because `the`
# can name the witness that `one` asserts. The two that remain are
# order-dependent — "the first such" is not a property, it is a traversal —
# and stay host code until hew can take a list apart.
HOST = {"first_unit": _first_unit, "first_unassigned": _first_unassigned}
for _n, _f in HOST.items():
    it.provide(_n, _f)
case("host prelude is down to two helpers from four, and is declared "
     "in the source rather than injected as builtins",
     set(HOST) == {"first_unit", "first_unassigned"}
     and not (set(HOST) & set(hewrun.BUILTINS)))


def L(v, neg):
    return Record("Lit", {"v": v, "neg": neg})


def solver(n, cs, limit=50):
    return it.check_refinement("Solver", Record("Solver", {
        "nvars": n, "clauses": cs, "trail": [], "decisions": 0, "limit": limit}), 0)


def brute(n, cs):
    for m in range(1 << n):
        if all(any(((m >> x.fields["v"]) & 1) != x.fields["neg"] for x in c) for c in cs):
            return True
    return False


for label, n, cs in [
    ("unit propagation only", 2, [[L(0, False)], [L(0, True), L(1, False)]]),
    ("immediate conflict", 1, [[L(0, False)], [L(0, True)]]),
    ("needs a decision", 2, [[L(0, False), L(1, False)], [L(0, True), L(1, False)]]),
]:
    s = solver(n, cs)
    k, _ = call(it, "solve", [s])
    got_sat = k == "ok"
    case(f"dpll: {label} agrees with brute force", got_sat == brute(n, cs),
         f"hew said {'SAT' if got_sat else 'UNSAT'}")

# ───────────────────────────────────────────────── linearity (inline source)

print("linearity")
src = """
linear type Socket = { fd: u32 } discharged_by close
type Box = { n: u32 }
fn close(s: Socket) -> u32 { s.fd }
fn peek(b: Box) -> u32 { b.n }
fn double_close(s: Socket) -> u32 { close(s) + close(s) }
fn double_peek(b: Box) -> u32 { peek(b) + peek(b) }
"""
it = Interp(parse(src, "<linear>"), "<linear>")
k, v = call(it, "double_close", [Record("Socket", {"fd": 3})])
case("linear value used twice is rejected", k == "error" and "moved" in v, f"{k} {v}")
case("plain value used twice is copied", call(it, "double_peek", [Record("Box", {"n": 21})]) == ("ok", 42))


# ───────────────────────────────────────────────── preemption (preempt.hew)

print("preempt.hew")
expect_static("preempt.hew", [("undeclared can reach a back-edge", "clock.deadline")])
d, _, p = load("preempt.hew")

import time as _time

it = Interp(d, p)
case("grind runs to completion with no deadline",
     call(it, "grind", [4000]) == ("ok", acc_mix(1, 4000)))
case("the loop hit safepoints", it.safepoints > 4000, f"{it.safepoints}")

it2 = Interp(d, p)
it2.deadline = _time.monotonic() + 0.020
t0 = _time.monotonic()
k, v = call(it2, "grind", [10_000_000])
dt = _time.monotonic() - t0
case("compute-bound loop is interrupted at a safepoint", k == "interrupted", f"{k} {v}")
case("interruption is prompt (< 500 ms for a 20 ms deadline)", dt < 0.5, f"{dt*1000:.0f} ms")
case("an interruption needs no `fails` entry: it is not an error variant",
     not any("grind" in e for e in Checker(d, p).check()),
     "grind declares no `fails` row yet is interrupted")

it3 = Interp(d, p)
it3.deadline = _time.monotonic() - 1.0      # already expired
case("empty-row function ignores the deadline: it cannot loop",
     call(it3, "combine", [2, 3]) == ("ok", 8))
case("empty-row function reaches no safepoint", it3.safepoints == 0, f"{it3.safepoints}")


# ──────────────────────────────────── linear discharge (discharge.hew)

print("discharge.hew")
# `forgets` deliberately never consumes its socket. That used to be a
# runtime error; ownership is static now, so it is caught before it runs.
expect_static("discharge.hew", [
    ("forgets returns without consuming the linear Socket", "on the normal exit path")])
d, _, p = load("discharge.hew")
import time as _t2

it = Interp(d, p)
it.deadline = _t2.monotonic() + 0.020
k, v = call(it, "serve", [Record("Socket", {"fd": 3}), 10_000_000])
case("deadline mid-loop interrupts", k == "interrupted", f"{k} {v}")
case("the live socket is discharged on the failure path",
     it.discharged == [("Socket", "s", "Interrupted")], f"{it.discharged}")

it2 = Interp(d, p)
case("normal completion consumes it in the tail",
     call(it2, "serve", [Record("Socket", {"fd": 3}), 100]) == ("ok", True))
case("no double discharge when the tail consumed it", it2.discharged == [], f"{it2.discharged}")

it3 = Interp(d, p)
k, v = call(it3, "forgets", [Record("Socket", {"fd": 3}), 1])
case("...and the runtime still refuses it, as the backstop",
     k == "error" and "does not consume" in v, f"{k} {v}")

bad = parse("linear type Leaky = { fd: u32 }\nfn f(x: u32) -> u32 { x }", "<b>")
case("a linear type naming no discharge is rejected",
     any("names no discharge" in e for e in Checker(bad, "<b>").check()))

bad2 = parse("linear type S = { fd: u32 } discharged_by shut\n"
             "fn shut(s: S) -> bool fails { Nope when true } { true }", "<b2>")
case("a discharge MAY declare a `fails` row: a checkpoint write can fail",
     Checker(bad2, "<b2>").check() == [], f"{Checker(bad2, chr(60)+chr(98)+chr(50)+chr(62)).check()}")

# ────────────────────────────────── specification position (fact.hew)

print("fact.hew")
expect_static("fact.hew", [
    # the two exploits the adversarial review reproduced against running code
    ("a `requires` on exploit_effect_in_requires", "performs the effect"),
    ("a `requires` on exploit_mutation_in_requires", "calls `fn bump`"),
    # a fact body is specification position too
    ("the body of fact calls_a_fn", "calls `fn bump`"),
    ("the body of fact assigns", "read-only"),
    ("fact takes_mut takes c by `&mut`",),
    ("the body of fact performs_an_effect", "performs the effect"),
    ("the body of fact divides", "not a non-zero literal"),
    ("a specification is part of a cycle", "ping -> pong -> ping"),
    ("the body of fact loops", "`while` loop"),
    ("the body of fact raises", "A specification is total"),
])

# The clauses a fact may not declare are refused at the parse, with the
# reason. A parse error is the right place: there is no such declaration.
from hewast import ParseError                                      # noqa: E402

for clause, frag in [("requires x > 0", "would make it partial"),
                     ("uses { kube.write }", "performs no effects"),
                     ("fails { Nope when true }", "cannot fail"),
                     ("budget 10", "no run time of its own")]:
    try:
        parse(f"fact f(x: u32) -> bool {clause} {{ true }}", "<c>")
        case(f"fact declaring `{clause.split()[0]}` is refused", False, "parsed")
    except ParseError as e:
        case(f"fact declaring `{clause.split()[0]}` is refused",
             "declares `ensures` and nothing else" in str(e) and frag in str(e),
             str(e))

try:
    parse("fact f(x: u32) -> bool", "<c>")
    case("a fact with no body is refused", False, "parsed")
except ParseError as e:
    case("a fact with no body is refused", "is a definition, not a declaration" in str(e))

# A name given twice in one list: whichever was kept, the other was gone
# without a word. The proof and the program did agree on which.
for label, frag, src in [
    ("a type", "type N is declared twice",
     "type N = u32 where this <= 5\ntype N = u32 where this <= 500"),
    ("a function", "fn f is declared twice",
     "fn f() -> u8 uses { } { 1 }\nfn f() -> u8 uses { } { 2 }"),
    ("a parameter", "f takes 'a' twice", "fn f(a: u8, a: u8) -> u8 uses { } { a }"),
    ("a field", "type R has the field 'a' twice", "type R = { a: u8, a: u8 }"),
    ("a value for a field", "f gives R the field 'a' twice",
     "type R = { a: u8 }\nfn f() -> R uses { } { R { a: 1, a: 2 } }"),
    ("a variant", "type A has the variant 'X' twice", "type A = | X | X | Y"),
    ("a variant of two types", "X is a variant of both A and B",
     "type A = | X | Y\ntype B = | X | Z"),
    ("an arm", "f has an arm for 'X' twice",
     "type A = | X | Y\nfn f(a: A) -> u8 uses { } { match a { X => 1, X => 2, Y => 3 } }"),
    ("what an arm unpacks", "f unpacks T into 'a' twice",
     "type P = | T(u8, u8)\nfn f(p: P) -> u8 uses { } { match p { T(a, a) => a } }"),
]:
    _e = Checker(parse(src, "<s>"), "<s>").check()
    case(f"{label} given twice is refused", any(frag in e for e in _e), f"{_e[:2]}")
case("a name may be used again where it is another list",
     not Checker(parse("type R = { a: u8 }\ntype Q = { a: u8 }\n"
                       "type P = | T(u8, u8) | V(u8)\n"
                       "fn f(p: P) -> u8 uses { } { match p { T(_, _) => 0, V(a) => a } }\n"
                       "fn g(a: u8) -> u8 uses { } { a }", "<s>"), "<s>").check())

case("a fact shadowing a builtin is refused",
     any("shadows a builtin" in e for e in
         Checker(parse("fact len(x: u32) -> u32 { x }", "<s>"), "<s>").check()))

# ── the same rules, reached indirectly. fact.hew has the direct forms;
#    a rule like this leaks through indirection, not through the obvious case.
for label, frag, src in [
    ("effect inside a quantifier predicate in a requires", "performs the effect",
     'effect kube { write(w: string) -> bool }\ntype T = { xs: list<u32> }\n'
     'fn f(t: T) -> bool requires all x in t.xs :: kube.write("q") uses { } { true }'),
    ("effect inside a type `where`", "the `where` on type T performs the effect",
     'effect kube { write(w: string) -> bool }\ntype T = { n: u32 } where kube.write("w")\n'
     'fn f(t: T) -> u32 { t.n }'),
    ("fact -> fact -> fn, one hop of indirection", "the body of fact mid calls `fn bump`",
     'type C = { n: u32 }\nfn bump(c: &mut C) -> bool { c.n = c.n + 1; true }\n'
     'fact mid(c: C) -> bool { bump(c) }\nfact outer(c: C) -> bool { mid(c) }\n'
     'fn g(c: C) -> u32 requires outer(c) { c.n }'),
    ("fact cycle hidden inside a quantifier predicate", "a specification is part of a cycle: a -> b -> a",
     'fact a(xs: list<u32>) -> bool { all x in xs :: b(xs) }\nfact b(xs: list<u32>) -> bool { a(xs) }'),
    ("effect in a loop `decreases`", "a loop `decreases` in f performs the effect",
     'effect kube { write(w: string) -> u32 }\n'
     'fn f(n: u32) -> u32 uses { clock.deadline, kube.write }\n'
     '{ let i = 0; while i < n decreases kube.write("d") { i = i + 1 }; i }'),
    ("a mutating builtin in a fact", "calls push, which is neither a fact",
     'fact grow(xs: list<u32>) -> bool { push(xs, 1) }'),
    ("effect in an effect operation's own requires", "the `requires` on db.put performs the effect",
     'effect kube { write(w: string) -> bool }\n'
     'effect db { put(k: string) -> bool requires kube.write(k) }'),
    ("assignment through an index target in a fact", "assigns. A specification is read-only",
     'fact poke(xs: list<u32>) -> bool { xs[0] = 1; true }'),
]:
    errs = Checker(parse(src, "<x>"), "<x>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# ── `the`: the elimination form for `one`
src = """
fact only_even(xs: list<u32>) -> u32 { the x in xs :: x % 2 == 0 }
fn pick(xs: list<u32>) -> u32 ensures result == only_even(xs) { only_even(xs) }
"""
d = parse(src, "<the>")
case("`the` parses and a fn may call a fact",
     [e for e in Checker(d, "<the>").check() if "back-edge" not in e] == [],
     f"{Checker(d, chr(60)+chr(116)+chr(104)+chr(101)+chr(62)).check()}")
it = Interp(d, "<the>")
case("`the` names the unique witness", call(it, "pick", [[1, 4, 7]]) == ("ok", 4))
k, v = call(it, "pick", [[1, 4, 6]])
case("`the` with two witnesses is a well-definedness failure",
     k == "error" and "not well defined" in v and "2 of 3" in v, f"{k} {v}")
k, v = call(it, "pick", [[1, 3]])
case("`the` with no witness is a well-definedness failure",
     k == "error" and "0 of 2" in v, f"{k} {v}")

# ── a fact observes a linear value without consuming it
src = """
linear type Socket = { fd: u32 } discharged_by close
fact is_open(s: Socket) -> bool { s.fd > 0 }
fn close(s: Socket) -> u32 { s.fd }
fn use_twice(s: Socket) -> u32 requires is_open(s) ensures is_open(s) { close(s) }
"""
d = parse(src, "<lin>")
case("a fact over a linear value passes the checker",
     Checker(d, "<lin>").check() == [])
case("stating a property about a linear value does not consume it",
     call(Interp(d, "<lin>"), "use_twice", [Record("Socket", {"fd": 3})]) == ("ok", 3))

# ── A6: a quantifier is the only loop a specification can contain, so one
#    poll bounds every specification in the language.

src = """
fact pairwise(xs: list<u32>) -> bool { all x in xs :: all y in xs :: x + y >= x }
fn admit(xs: list<u32>) -> bool requires pairwise(xs) { true }
"""
d = parse(src, "<a6>")
# a quantifier is a loop, so the function evaluating it must now say so
case("a nested quantifier in a `requires` demands clock.deadline",
     any("can reach a back-edge" in e for e in Checker(d, "<a6>").check()))
it = Interp(d, "<a6>")
big = list(range(1500))
t0 = _time.monotonic()
case("attacker-shaped specification completes with no deadline",
     call(it, "admit", [list(range(200))]) == ("ok", True))

it2 = Interp(d, "<a6>")
it2.deadline = _time.monotonic() + 0.020
t0 = _time.monotonic()
try:
    it2.call("admit", [big])
    case("a specification past the deadline is rejected", False, "completed")
except Interrupted as e:
    dt = _time.monotonic() - t0
    case("a specification past the deadline is rejected", True)
    case("rejection is prompt (< 500 ms for a 20 ms deadline)", dt < 0.5,
         f"{dt*1000:.0f} ms")
    # the inner quantifier is the one that trips, which is the useful one
    # to name: it says where the time went, not where it started
    case("the rejection says what it gave up on",
         "all y in xs :: x + y >= x" in str(e) and "1500 items" in str(e), str(e))

case("an interruption is not an error variant; no `fails` row can name it",
     not issubclass(Interrupted, Raised))

# a live linear value is still discharged when the runtime gives up
src = """
linear type Socket = { fd: u32 } discharged_by close
fact pairwise(xs: list<u32>) -> bool { all x in xs :: all y in xs :: x + y >= x }
fn close(s: Socket) -> u32 { s.fd }
fn serve(s: Socket, xs: list) -> u32 requires pairwise(xs) { close(s) }
"""
d = parse(src, "<sb>")
it3 = Interp(d, "<sb>")
it3.deadline = _time.monotonic() - 1.0
try:
    it3.call("serve", [Record("Socket", {"fd": 3}), big])
    case("a rejected specification still discharges the live socket", False, "completed")
except Interrupted:
    case("a rejected specification still discharges the live socket",
         it3.discharged == [("Socket", "s", "Interrupted")], f"{it3.discharged}")

# ─────────────────────────── signature termination (recurse.hew)

print("recurse.hew")
expect_static("recurse.hew", [
    ("spin_a is recursive (mutually, with spin_b)", "declares no `decreases`"),
    ("spin_a can reach a back-edge", "clock.deadline"),
    ("spin_b is recursive (mutually, with spin_a)", "declares no `decreases`"),
    ("spin_b can reach a back-edge", "clock.deadline"),
    ("countdown is recursive", "declares no `decreases`"),
    ("quiet can reach a back-edge", "clock.deadline"),
    ("straight declares `decreases` but has no back-edge",),
    ("a `decreases` on impure calls `fn side`",),
])

# The tree-walker recurses on the host stack, so a deep hew recursion needs
# headroom CPython does not give by default. An interpreter artefact, not a
# language one — see DESIGN §13.
sys.setrecursionlimit(100_000)

d, _, p = load("recurse.hew")
it = Interp(d, p)
case("sum_down(100)", call(it, "sum_down", [100]) == ("ok", 5050))
case("a recursive call is a safepoint", it.safepoints == 101, f"{it.safepoints}")
case("mutual recursion runs with a shared measure",
     call(it, "even_down", [10]) == ("ok", 1) and call(it, "odd_down", [10]) == ("ok", 0))
k, v = call(it, "stuck", [5])
case("a measure that does not fall is rejected",
     k == "error" and "did not fall on the recursive call stuck -> stuck" in v,
     f"{k} {v}")

it2 = Interp(d, p)
it2.deadline = _time.monotonic() - 1.0
k, v = call(it2, "sum_down", [10])
case("an expired deadline trips on the first back-edge",
     k == "interrupted" and it2.safepoints == 1,
     f"{k} {v} safepoints={it2.safepoints}")

# The review's exploit, verbatim: "ran 6 ms past a 200 ms deadline with zero
# safepoints, then died by host stack overflow."
it3 = Interp(d, p)
it3.deadline = _time.monotonic() + 0.020
t0 = _time.monotonic()
k, v = call(it3, "sum_down", [10_000_000])
dt = _time.monotonic() - t0
case("deep recursion is interrupted, not stack-overflowed",
     k == "interrupted", f"{k} {v}")
case("it reached safepoints where the review measured zero",
     it3.safepoints > 100, f"{it3.safepoints}")
case("interruption is prompt (< 500 ms for a 20 ms deadline)", dt < 0.5,
     f"{dt*1000:.0f} ms")

# a back-edge is a back-edge however it is spelled
for label, frag, src in [
    ("a 3-cycle where only one member declares a measure",
     "b is recursive (mutually, with a, c) but declares no `decreases`",
     'fn a(n: u32) -> u32 decreases n uses { clock.deadline } { b(n) }\n'
     'fn b(n: u32) -> u32 { c(n) }\nfn c(n: u32) -> u32 { a(n) }'),
    ("a self-call hidden inside a quantifier predicate", "f is recursive",
     'fn f(xs: list<u32>, n: u32) -> bool { any x in xs :: f(xs, n) }'),
    ("a self-call with no marker at all", "f is recursive",
     'fn f(n: u32) -> u32 fails { Bad when true } { f(n) }'),
    ("a self-call only in an `else` handler arm", "f is recursive",
     'fn g(n: u32) -> u32 fails { Bad when true } { raise Bad }\n'
     'fn f(n: u32) -> u32 fails { Bad when true } '
     '{ let r = g(n) else { Bad => f(n) }; r }'),
    ("recursion laundered through a fact", "the body of fact m calls `fn f`",
     'fact m(n: u32) -> u32 { f(n) }\n'
     'fn f(n: u32) -> u32 decreases m(n) uses { clock.deadline } { f(n) }'),
]:
    errs = Checker(parse(src, "<x>"), "<x>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# ...and the check is syntactic, so an unreachable back-edge still owes a
# measure. Conservative in the sound direction: it demands more than it
# strictly must, never less.
case("a measure for a back-edge in a dead branch is accepted",
     Checker(parse('fn f(n: u32) -> u32 decreases n uses { clock.deadline } '
                   '{ if false { f(n) } else { 0 } }', "<d>"), "<d>").check() == [])

# ──────────────────── the inherited deadline vs your own (deadline.hew)

print("deadline.hew")
expect_static("deadline.hew", [])
d, _, p = load("deadline.hew")

it = Interp(d, p)
case("a fast body returns the real answer",
     call(it, "speculate", [100]) == ("ok", acc_mix(1, 100)))
t0 = _time.monotonic()
k, v = call(it, "speculate", [10_000_000])
dt = _time.monotonic() - t0
case("a slow body falls back when the scoped budget elapses", (k, v) == ("ok", 0), f"{k} {v}")
case("the scoped budget was what elapsed", it.within_elapsed == 1, f"{it.within_elapsed}")
case("it fell back promptly (< 500 ms for a 20 ms budget)", dt < 0.5, f"{dt*1000:.0f} ms")

# the distinction the whole construct exists for
it2 = Interp(d, p)
it2.deadline = _time.monotonic() - 1.0
k, v = call(it2, "speculate", [10_000_000])
case("the INHERITED deadline is not caught by a `within` else", k == "interrupted", f"{k} {v}")
case("and no scoped budget was credited with it", it2.within_elapsed == 0, f"{it2.within_elapsed}")

it3 = Interp(d, p)
t0 = _time.monotonic()
k, v = call(it3, "nested", [10_000_000])
case("nesting tightens: the inner 10 ms budget fires, not the outer 50 ms",
     (k, v) == ("ok", 1), f"{k} {v}")
case("and it tightened in time", _time.monotonic() - t0 < 0.5)

# ── the row is now literal
for label, frag, src in [
    ("a `raise` not in a written empty row", "not in its `fails` row {}",
     'fn f(n: u32) -> u32 uses { clock.deadline } fails { } '
     '{ let i = 0; while i < n decreases n - i { i = i + 1 }; raise Boom }'),
    ("a handler arm for a variant the callee cannot raise",
     "handles Expired from g, which cannot raise it",
     'fn g(n: u32) -> u32 uses { clock.deadline } '
     '{ let i = 0; while i < n decreases n - i { i = i + 1 }; i }\n'
     'fn f(n: u32) -> u32 uses { clock.deadline } '
     '{ let r = g(n) else { Expired => 0 }; r }'),
    ("a `within` without clock.deadline in the row",
     "can reach a back-edge",
     'fn f(n: u32) -> u32 { within 5 { n } else { 0 } }'),
    ("room made in a value with no name", "that has no name",
     "fn f(n: u32) -> bool uses { } { make_room([n], 3) }"),
    ("a specification that asks for memory", "calls make_room",
     "fn f(xs: &mut list<u32>) -> bool requires make_room(xs, 1) uses { } "
     "{ true }"),
    ("a `within` in specification position", "A specification is timeless",
     'fn f(n: u32) -> u32 requires within 5 { true } else { false } '
     'uses { clock.deadline } { n }'),
]:
    errs = Checker(parse(src, "<x>"), "<x>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# What is held, by a `hold`: who may have it, and what may be known of it.
import hewvc                                                       # noqa: E402
HELD = """type A = { n: u32 } where n <= 100
type B = { n: u32 }
linear type T = { n: u32 } discharged_by end
fn end(t: T) -> bool uses { } { true }
fn a0(n: u32) -> A uses { } { A { n: n % 100 } }
fn b0(n: u32) -> B uses { } { B { n: n } }
fn t0(n: u32) -> T uses { } { T { n: n } }
fn num(n: u32) -> u32 uses { } { n }
fn odd(n: u32) -> B uses { } fails { Odd when n % 2 == 1 } { if n % 2 == 1 { raise Odd } else { B { n: n } } }
fn add(a: &mut A, k: u32) -> u32 ensures a.n == k % 100, result <= 100 uses { } { a.n = k % 100; a.n }
fn look(a: &A) -> u32 ensures result == a.n uses { } { a.n }
fn need(a: &mut A) -> u32 requires a.n == 5 uses { } { 1 }
fn two(a: &mut A, b: &mut B) -> u32 uses { } { a.n + b.n % 7 }
fn give(a: &mut A, x: &mut u32) -> u32 uses { } { x = 1; a.n }
fn may(a: &mut A) -> u32 uses { } fails { Odd when true } { raise Odd }
fn tget(t: &mut T) -> u32 uses { } { t.n }
"""
_H = "hold { a = a0(n), b = b0(n) } "


def _held(body, row="uses { held.ask }"):
    return f"fn go(n: u32) -> u32 {row} {{ {body} }}"


for _what, _src, _frag in (
        ("asked", _held(_H + "add(a, 3) + look(a)"), None),
        ("asked, and discharged at the end",
         _held("hold { t = t0(n) } tget(t)"), None),
        ("asked by tasks", _held("hold { a = a0(n) } together { x = by(a, 1), "
         "y = by(a, 2) } x + y") + " fn by(a: held<A>, k: u32) -> u32 "
         "ensures result <= 100 uses { held.ask } { add(a, k) }", None),
        ("asked and not said so", _held(_H + "add(a, 3)", "uses { }"),
         "without `uses { held.ask }`"),
        ("begun by no call", _held("hold { a = n + 1 } n"), "is a call of a"),
        ("no record", _held("hold { a = num(n) } n"), "keeps a record"),
        ("begun by what can fail", _held("hold { a = odd(n) } n"),
         "nobody to handle that"),
        ("two at once", _held(_H + "two(a, b)"), "wait for one with the other"),
        ("lent beside the asker's own",
         _held(_H + "let x = n; give(a, x)"), "other memory"),
        ("asked what can fail", _held(_H + "may(a)"), "Return what went wrong"),
        ("read by nobody's leave", _held(_H + "a.n"), "is not a record"),
        ("written by nobody's leave", _held(_H + "a.n = 3; 1"),
         "is not a record"),
        ("given away", "fn eat(a: A) -> u32 uses { } { a.n } "
         + _held(_H + "eat(a)"), "expected A"),
        ("returned", "fn r(n: u32) -> held<A> uses { } { hold { a = a0(n) } a }",
         "returns what is held"),
        ("in a record", "type Z = { a: held<A> }", "may outlive that"),
        ("in a list", "fn z(xs: list<held<A>>) -> u32 uses { } { 1 }",
         "inside something else"),
        ("begun in a loop", _held("let i = 0; while i < 3 invariant i <= 3 "
         "decreases 3 - i { hold { a = a0(i) } i = i + 1 } 1",
         "uses { held.ask, clock.deadline }"), "each time round"),
        ("waited for in a circle", "fn ab(a: &mut A, b: held<B>) -> u32 uses "
         "{ held.ask } { bb(b) } fn ba(b: &mut B, a: held<A>) -> u32 uses { "
         "held.ask } { add(a, 1) } fn bb(b: &mut B) -> u32 uses { } { 1 } "
         + _held(_H + "ab(a, b) % 9 + ba(b, a) % 9"), "wait in a circle"),
        ("waited for by its own beginning", "fn b1(b: held<A>) -> B uses { "
         "held.ask } { B { n: add(b, 1) } } fn ab(a: &mut A, b: held<B>) -> "
         "u32 uses { held.ask } { bb(b) } fn bb(b: &mut B) -> u32 uses { } "
         "{ 1 } " + _held("hold { a = a0(n) } hold { b = b1(a) } ab(a, b)"),
         "wait in a circle"),
        ("in a contract", "fn c(a: held<A>) -> u32 requires a.n > 1 uses { } "
         "{ 1 }", "is not a record")):
    try:
        _e = Checker(parse(HELD + _src, "<x>"), "<x>").check()
    except ParseError as _x:
        _e = [str(_x)]
    case(f"held: {_what}", any(_frag in x for x in _e) if _frag else not _e,
         f"{_e}")
for _what, _src, _ok in (
        ("a call's promise of its answer",
         _held(_H + "let x = add(a, 3); x", "ensures result <= 100 uses { held.ask }"), True),
        ("what its type says", _held(_H + "let x = look(a); x",
         "ensures result <= 100 uses { held.ask }"), True),
        ("that nobody asked between", _held(
            _H + "add(a, 3); look(a)", "ensures result == 3 uses { held.ask }"), False),
        ("that it is as it began", "fn bl(b: &B) -> u32 ensures result == b.n "
         "uses { } { b.n } " + _held("hold { b = b0(5) } bl(b)",
                                     "ensures result == 5 uses { held.ask }"), False),
        ("what a call needs of it", _held(_H + "add(a, 5); need(a)"), False)):
    _c = Checker(parse(HELD + _src, "<x>"), "<x>")
    assert _c.check() == [], _c.errors
    _ks = {o.result.kind for o in hewvc.verify(_c, {"go"})}
    case(f"held, and proved: {_what}: {_ok}",
         _ks == {"PROVED"} if _ok else "REFUTED" in _ks, f"{_ks}")

for _what, _was, _now, _frag in (
        ("ended on every path", "", "", None),
        ("never committed", "        commit(c, t);\n", "", "without consuming"),
        ("left open on one path", "{ rollback(c, t); false }", "{ false }",
         "without consuming"),
        ("over two questions", "{ if transfer(db, n, work) { 1 } else { 0 } }",
         "{ let t = begin(db); commit(db, t); 1 }", "has to be discharged")):
    assert _was in HELD_TX
    _src = HELD_TX.replace(
        "use io { Byte, write }", "type Byte = { b: u8 }\nfn write(xs: "
        "list<Byte>, a: u32, b: u32) -> bool uses { io.write }")
    _e = Checker(parse(_src.replace(_was, _now) if _was else _src, "<x>"),
                 "<x>").check()
    case(f"a transaction, {_what}",
         any(_frag in x for x in _e) if _frag else not _e, f"{_e}")

# Lent part of what a deadline may discharge, a function could break a `where`
# that the discharge was proved on, and mend it too late.
LENT_PART = """linear type T = { xs: list<u32>, at: u32 } discharged_by done
    where at < len(xs)
fn done(t: T) -> bool uses { } { t.xs[t.at] >= 0 }
fn up(n: &mut u32, k: u32) -> bool
    ensures n == 0
    uses    { clock.deadline }
{
    n = 99;
    let i = 0;
    while i < k
        invariant i <= k
        decreases k - i
    { i = i + 1; }
    n = 0;
    true
}
fn f(xs: list<u32>, k: u32) -> bool
    requires len(xs) == 1
    uses { clock.deadline }
{
    let t = T { xs: xs, at: 0 };
    up(t.at, k);
    done(t)
}"""
for _what, _src, _ok in (
        ("a field that a `where` speaks of", LENT_PART, False),
        ("the same with no `where`",
         LENT_PART.replace("\n    where at < len(xs)", "").replace(
             "t.xs[t.at] >= 0", "len(t.xs) >= 0"), True),
        ("a number narrower than what it is lent as",
         LENT_PART.replace("at: u32 }", "at: Low }").replace(
             "\n    where at < len(xs)", "").replace(
             "t.xs[t.at] >= 0", "t.at < 5")
         + "\ntype Low = u32 where this < 5", False)):
    _e = Checker(parse(_src, "<x>"), "<x>").check()
    case(f"lending {_what} of what may be discharged",
         not _e if _ok else any("could break its `where`" in x for x in _e),
         f"{_e}")
_i = Interp(parse(LENT_PART, "<x>"), "<x>")
_i.deadline = _i.now() + .05
call(_i, "f", [[5], 4000000000])
case("and it does break", len(_i.discharge_failures) == 1,
     f"{_i.discharge_failures}")

# A `together`: it can make no odds which task runs first.
TASKS = """effect io { put(n: u32) -> u32 }
linear type Tok = { n: u32 } discharged_by drop_tok
fn drop_tok(t: Tok) -> u32 uses { } { t.n }
fn sq(n: u32) -> u32 uses { } { n % 7 }
fn wr(n: &mut u32) -> u32 uses { } { n = 3; n }
fn pr(n: u32) -> u32 uses { io.put } { io.put(n) }
fn bad(n: u32) -> u32 uses { } fails { Odd when n % 2 == 1 } { if n % 2 == 1 { raise Odd } else { n } }
fn mk(n: u32) -> Tok uses { } { Tok { n: n } }
"""
for _what, _body, _frag in (
        ("two, and an else", "{ together { a = sq(n), b = sq(3) else { 2 } } a + b }",
         None),
        ("one that writes", "{ let k = n; together { a = wr(k), b = sq(k) } a + b }",
         "writes what it is lent"),
        ("one with an effect", "{ together { a = pr(n), b = pr(2) } a + b }",
         "which task would do so first"),
        ("one that can fail", "{ together { a = bad(2) } a }", "can fail with"),
        ("one that gives what must be discharged",
         "{ together { a = mk(2) } drop_tok(a) }", "has to be discharged"),
        ("a builtin", "{ let xs = [n]; together { a = len(xs) } a }",
         "is a call of a function"),
        ("no call", "{ together { a = n + 1 } a }", "is a call of a function"),
        ("one that is given another's answer",
         "{ together { a = sq(n), b = sq(a) } b }", "another task's answer"),
        ("an argument that writes",
         "{ let k = n; together { a = sq(k), b = sq(wr(k)) } a + b }",
         "writes to a name"),
        ("an else that writes", "{ let k = n; together { a = sq(k) "
         "else { k = 5; 1 }, b = sq(k) } a + b }", "writes to a name"),
        ("an else of another type",
         "{ together { a = sq(n) else { true } } a }", "must agree"),
        ("two of one name", "{ together { a = sq(n), a = sq(3) } a }",
         "are both 'a'"),
        ("none", "{ together { } n }", "nothing in it")):
    try:
        _e = Checker(parse(TASKS + "fn f(n: u32) -> u32 uses { io.put } " + _body,
                           "<x>"), "<x>").check()
    except ParseError as _x:
        _e = [str(_x)]
    case(f"together: {_what}", any(_frag in x for x in _e) if _frag else not _e,
         f"{_e}")

# Being told there is room is worth one append and not two, and nobody is
# promised it.
for _src, _ok in (
        ("fn f(xs: list<u32>) -> list<u32> uses { } "
         "{ if make_room(xs, 1) { append(xs, 1) } else { xs } }", True),
        ("fn f(xs: list<u32>) -> list<u32> uses { } "
         "{ if make_room(xs, 1) { append(append(xs, 1), 2) } else { xs } }",
         False),
        ("fn f(xs: list<u32>) -> bool ensures result uses { } "
         "{ make_room(xs, 1) }", False)):
    _c = Checker(parse(_src, "<x>"), "<x>")
    _e = _c.check()
    import hewvc as _vc
    _r = {o.result.kind for o in _vc.verify(_c)} if not _e else {"static"}
    case(f"make_room: {'proved' if _ok else 'refuted'}: {_src[27:80]}",
         (_r <= {"PROVED"}) == _ok and "static" not in _r, f"{_e} {_r}")

# A budget can only tighten. Two ways an author might try to loosen one.
src = """
fn grind(n: u32) -> u32 uses { clock.deadline }
{ let i = 1; let a = 0; while i <= n decreases n + 1 - i { a = a + i; i = i + 1 }; a }
fn loosen(n: u32) -> u32 uses { clock.deadline }
{ within 100000 { grind(n) } else { 0 } }
fn ratchet(n: u32, k: u32) -> u32 uses { clock.deadline }
{ let i = 0; let a = 0;
  while i < k decreases k - i { a = within 30 { grind(n) } else { 0 }; i = i + 1 };
  a }
"""
d = parse(src, "<w>")
case("the budget cases pass the checker", Checker(d, "<w>").check() == [])
it = Interp(d, "<w>")
it.deadline = _time.monotonic() + 0.020
t0 = _time.monotonic()
k, v = call(it, "loosen", [10_000_000])
case("a 100 s `within` cannot loosen a 20 ms inherited deadline",
     k == "interrupted" and _time.monotonic() - t0 < 0.5, f"{k} {v}")

it = Interp(d, "<w>")
it.deadline = _time.monotonic() + 0.050
t0 = _time.monotonic()
k, v = call(it, "ratchet", [10_000_000, 20])
case("a fresh budget per iteration does not escape the inherited deadline",
     k == "interrupted" and _time.monotonic() - t0 < 0.5, f"{k} {v}")

case("there are no implied variants left in the checker",
     not hasattr(hewrun, "EFFECT_VARIANTS") and not hasattr(hewrun, "implied_variants"))

# ───────────────────── adversarial review 2 (docs/history/review-02.md)
#
# Eleven findings, two reviewers, one root cause: every decision in the old
# checker failed open. These are the exact reproductions, now rejected.

print("review 2")
for label, frag, src in [
    ("R1  a fact cycle through `ensures`", "a specification is part of a cycle",
     'fact ping(n: u32) -> u32 ensures pong(n) == pong(n) { n }\n'
     'fact pong(n: u32) -> u32 ensures ping(n) == ping(n) { n }\n'
     'fn main(n: u32) -> u32 { ping(n) }'),
    ("R2  a cycle through a type `where`", "a specification is part of a cycle",
     'type T = { a: u32 } where ok(this)\n'
     'fact ok(x: T) -> bool { T { a: 1 }.a == 1 }\n'
     'fn make(v: u32) -> T { T { a: v } }'),

    ("R5  an empty row evaluating a quantifier", "can reach a back-edge",
     'fn probe(xs: list<u32>) -> bool requires all a in xs :: all b in xs :: '
     'a + b >= 0 uses { } fails { } { true }'),
    ("R7  a fallible call with no marker at all",
     "neither declares them nor handles them",
     'fn parse(r: u32) -> u32 fails { Bad when r > 1000 } '
     '{ if r > 1000 { raise Bad } else { r } }\n'
     'fn outer(r: u32) -> u32 uses { } fails { } { parse(r) }'),
    # R8 used to live here: `xs[3]` in specification position was
    # REFUSED outright. That was the wrong rule — it left an author no
    # way to state the ordering property of an array-backed structure,
    # so they stated a weaker one instead. Indexing is allowed now and
    # owes `index < len`, which is checked below rather than banned.
    ("R9  a match arm from an unrelated type", "mixes variants of",
     'type S = | Sat | Unsat | Unknown\ntype C = | Red | Green\n'
     'fn evasive(s: S) -> u32 { match s { Sat => 1, Red => 2 } }'),
    ("R9c a sum's payload taken by field name", "has no names",
     'type S = | P(u32, u32) | Q\n'
     'fn f(s: S) -> u32 { match s { P { a, b } => b, Q => 2 } }'),
    ("R9d a match arm binding more than is carried", "which carries 2",
     'type S = | P(u32, u32) | Q\n'
     'fn f(s: S) -> u32 { match s { P(a, b, c) => a, _ => 2 } }'),
    ("R10a a borrow begins where its argument is evaluated",
     "a later argument of the same call writes `r`",
     'type C = { v: u32 }\ntype R = { c: C }\n'
     'fn fill(r: &mut R) -> u32 uses { } { r = R { c: C { v: 7 } }; 1 }\n'
     'fn add(c: &mut C, n: u32) -> bool uses { } { c.v = n; true }\n'
     'fn f(r: &mut R) -> bool uses { } { add(r.c, fill(r)) }'),
    ("R10b two elements of a list that could be one", "Two live borrows",
     'type C = { v: u32 }\n'
     'fn both(a: &mut C, b: &mut C) -> bool uses { } { a.v = 1; b.v = 2; true }\n'
     'fn f(xs: &mut list<C>, i: u32) -> bool requires i < len(xs), len(xs) > 0 '
     'uses { } { both(xs[0], xs[i]) }'),
    ("R10c an element and the list it is in", "Two live borrows",
     'type C = { v: u32 }\n'
     'fn both(a: &mut C, b: list<C>) -> bool uses { } { a.v = 1; true }\n'
     'fn f(xs: &mut list<C>) -> bool requires len(xs) > 0 '
     'uses { } { both(xs[0], xs) }'),
    ("R10d an index that writes while it is lent", "Bind the index first",
     'type C = { v: u32 }\nfn inc(n: &mut u32) -> u32 uses { } { n = 0; 0 }\n'
     'fn one1(a: &mut C) -> bool uses { } { a.v = 1; true }\n'
     'fn f(xs: &mut list<C>, i: u32) -> bool requires len(xs) > 0 '
     'uses { } { one1(xs[inc(i)]) }'),
    ("R9b a match arm naming no variant at all", "is not a variant of any type",
     'type S = | Sat | Unsat\nfn f(s: S) -> u32 { match s { Nonesuch => 1 } }'),
    ("R10 `min` over a list is partial; only the 2-arity form is total",
     "it takes exactly 2, which is the form that is total",
     'fn f(xs: list<u32>) -> u32 requires min(xs) >= 0 { 1 }'),
    ("R11 a `when` reading the body's locals", "is not in scope there",
     'fn sneaky(x: u32) -> u32 fails { Boom when hidden > 100 } '
     '{ let hidden = x * 1000; raise Boom }'),
    ("R11b an undefined name in a `requires`", "is not in scope there",
     'fn f(n: u32) -> u32 requires nosuchthing > 0 { n }'),
    ("    a match inside a fact is exhaustiveness-checked",
     "non-exhaustive match",
     'type S = | Sat | Unsat\nfact classify(s: S) -> u32 { match s { Sat => 1 } }'),
    ("    a fact calling another with the wrong arity", "arguments; it takes",
     'fact g(a: u32, b: u32) -> u32 { a + b }\nfact f(a: u32) -> u32 { g(a) }'),
]:
    errs = Checker(parse(src, "<r>"), "<r>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# R3. Ownership follows the value. `owned` was built from parameters only,
# so every function that ACQUIRES a resource — the actual shape of resource
# code — was outside both the must-consume check and the discharge.
src = """
linear type Socket = { fd: u32 } discharged_by close
fn close(s: Socket) -> bool { true }
fn leaks(fd: u32) -> u32 { let s = Socket { fd: fd }; fd }
fn serves(n: u32) -> u32 uses { clock.deadline }
{ let s = Socket { fd: 3 }; let i = 0;
  while i < n invariant i <= n decreases n - i { i = i + 1 };
  let ok = close(s); i }
"""
d = parse(src, "<r3>")
_e = Checker(d, "<r3>").check()
case("R3  one a function creates and loses is refused, and only that",
     len(_e) == 1 and "leaks returns without consuming" in _e[0], f"{_e}")
it = Interp(d, "<r3>")
k, v = call(it, "leaks", [7])
case("R3  a linear value a function CREATES is must-consume checked",
     k == "error" and "does not consume" in v, f"{k} {v}")
it = Interp(d, "<r3>")
it.deadline = _time.monotonic() + 0.010
k, v = call(it, "serves", [10_000_000])
case("R3  ...and is discharged when the deadline interrupts it",
     k == "interrupted" and it.discharged == [("Socket", "<created>", "Interrupted")],
     f"{k} {it.discharged}")

# R6. The host stack is a resource. `decreases` bounds the measure's value;
# nothing bounded the frame count, so a correct recursion killed the process.
src = ("fn down(n: u32) -> u32 decreases n uses { clock.deadline } "
       "{ if n == 0 { 0 } else { n + down(n - 1) } }")
d = parse(src, "<r6>")
case("R6  the deep-recursion case passes the checker", Checker(d, "<r6>").check() == [])
_lim = sys.getrecursionlimit()
sys.setrecursionlimit(1000)                      # stock CPython
it = Interp(d, "<r6>")
it.deadline = _time.monotonic() + 5.0            # a budget time will not reach
k, v = call(it, "down", [100_000])
case("R6  running out of host stack is a rejection, not a dead process",
     k == "interrupted" and "depth" in v, f"{k} {v}")
case("R6  both bounds are derived from the host's own limit, not guessed",
     it.max_depth == max(16, 1000 // 15) and it.max_edepth == max(32, 1000 // 10),
     f"{it.max_depth}/{it.max_edepth}")

# ...and the interpreter's own recursion is bounded too. Frames-per-call
# is not a constant: it grows with expression nesting, so a call-depth cap
# alone was evadable with ten parentheses.
src = ("fn f(k: u32) -> u32 decreases k uses { clock.deadline }\n"
       "{ if k == 0 { 0 } else { (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + "
       "(1 + (1 + f(k - 1))))))))))) } }")
d = parse(src, "<r6b>")
case("R6b nested expressions cannot outrun the depth bound",
     Checker(d, "<r6b>").check() == [] and
     call(Interp(d, "<r6b>"), "f", [1_000_000_000])[0] == "interrupted")

# a `within` owns a span of time, not the interpreter's stack
src = ("fn deep(n: u32) -> u32 decreases n uses { clock.deadline } "
       "{ if n == 0 { 0 } else { deep(n - 1) } }\n"
       "fn recover(n: u32) -> u32 uses { clock.deadline } "
       "{ within 60000 { deep(n) } else { 111 } }")
d = parse(src, "<r8>")
k2, v2 = call(Interp(d, "<r8>"), "recover", [100_000])
case("R8  `within` does not swallow depth exhaustion as a budget expiry",
     k2 == "interrupted", f"{k2} {v2}")
sys.setrecursionlimit(_lim)

# The mechanisms that make the above stay fixed, rather than the fixes.
print("fail-closed mechanisms")
case("`?` is gone: every call is row-checked, marked or not",
     _parse_fails("fn f(n: u32) -> u32 { g(n)? }", "`?` was deleted"))
case("a list is a value: no in-place mutators",
     all(b not in hewrun.BUILTINS for b in ("push", "pop", "set_at", "truncate", "at")))
case("assigning through `[]` is refused",
     "cannot assign through" in call(
         Interp(parse("type B = { xs: list<u32> }\n"
                      "fn f(b: B) -> bool { b.xs[0] = 1; true }", "<ix>"), "<ix>"),
         "f", [Record("B", {"xs": [9]})])[1])

# specification position is an ALLOW-list: an unrecognised construct is
# refused rather than permitted by omission. This is what stopped `Index`.
from hewrun import SPEC_ALLOWED, SPEC_KINDS, Region                # noqa: E402
import hewast                                                      # noqa: E402
ast_nodes = {n for n in vars(hewast).values()
             if isinstance(n, type) and hasattr(n, "__dataclass_fields__")
             and "line" in getattr(n, "__dataclass_fields__", {})
             and n.__name__ not in ("TypeRef", "TypeDecl", "FnDecl", "EffectDecl",
                                    "FailVariant", "Tok", "UseDecl")}
refused = {n.__name__ for n in ast_nodes if not issubclass(n, SPEC_ALLOWED)}
case("every node type is either allowed in a specification or refused",
     refused == {"Assign", "While", "Raise", "Try", "Within", "Task",
                 "Hold", "Serve"},
     f"{sorted(refused)}")

# and the region enumeration refuses to run if a clause it does not
# classify could hold code — which is what stopped `decreases` becoming a
# silent eighth specification position when it was added.
d = parse("fn f(n: u32) -> u32 { n }", "<drift>")
d[0].surprise = parse("fn g(n: u32) -> u32 { n }", "<x>")[0].body
c = Checker(d, "<drift>")
case("a new clause holding code fails the checker until it is classified",
     any("does not classify" in e for e in c.check()), f"{c.errors}")

# ────────────────── adversarial review 3 — attacking the rebuild
#
# "One enumeration, one graph" closed the declaration-shaped holes and
# left the statement-shaped ones: a field write re-runs a `where`, a
# nested field holds a resource, and the recursion safepoint ran before
# the frame's failure handler existed.

print("review 3")

# S1. The recursion safepoint sat outside the frame's `except`, so the
# safepoint added FOR recursion was the one place a resource leaked.
src = """
linear type Socket = { fd: u32 } discharged_by close
fn close(s: Socket) -> u32 { s.fd }
fn serve(s: Socket, k: u32) -> u32 decreases k uses { clock.deadline }
{ if k == 0 { close(s) } else { serve(s, k - 1) } }
"""
d = parse(src, "<s1>")
case("S1  the recursive-discharge case passes the checker",
     Checker(d, "<s1>").check() == [])
it = Interp(d, "<s1>")
it.deadline = _time.monotonic() - 1.0
k, v = call(it, "serve", [Record("Socket", {"fd": 3}), 4])
case("S1  an interrupt at a RECURSIVE call discharges the live resource",
     k == "interrupted" and it.discharged == [("Socket", "s", "Interrupted")],
     f"{k} {it.discharged}")

# S4 + S10. A returned linear value has left the frame; a CONSUMED one
# must not be laundered back to unconsumed by being returned.
src = """
linear type Socket = { fd: u32 } discharged_by close
fn close(s: Socket) -> u32 { s.fd }
fn open_socket(fd: u32) -> Socket { Socket { fd: fd } }
fn launder(s: Socket) -> Socket { let n = close(s); s }
fn twice(s: Socket) -> u32 { let t = launder(s); close(t) }
"""
d = parse(src, "<s4>")
it = Interp(d, "<s4>")
case("S10 a function that ACQUIRES a resource can be written",
     call(it, "open_socket", [3])[0] == "ok", f"{call(it, 'open_socket', [3])}")
k, v = call(Interp(d, "<s4>"), "twice", [Record("Socket", {"fd": 7})])
case("S4  returning a consumed value does not resurrect it",
     k == "error" and "moved" in v, f"{k} {v}")

# S6. Ownership follows the value into fields: a Socket inside a Conn is
# still a Socket, and used to be owned by nobody.
src = """
linear type Socket = { fd: u32 } discharged_by close
type Conn = { s: Socket, id: u32 }
fn close(s: Socket) -> u32 { s.fd }
fn serve(c: Conn, k: u32) -> u32 uses { clock.deadline }
{ let i = 0; while i < k invariant i <= k decreases k - i { i = i + 1 }; c.id }
"""
d = parse(src, "<s6>")
it = Interp(d, "<s6>")
it.deadline = _time.monotonic() + 0.010
k, v = call(it, "serve", [Record("Conn", {"s": Record("Socket", {"fd": 1}), "id": 9}),
                          10_000_000])
case("S6  a linear value behind a non-linear field is still discharged",
     k == "interrupted" and it.discharged == [("Socket", "c.s", "Interrupted")],
     f"{k} {it.discharged}")

# S7. Only records were refined, so `where false` on a sum admitted
# every value in silence.
d = parse("type Res = | Ok(u32) | Err(u32) where false\n"
          "fn f(v: u32) -> Res { Ok(v) }", "<s7>")
k, v = call(Interp(d, "<s7>"), "f", [5])
case("S7  a sum type's `where` is evaluated too",
     k == "error" and "refinement violated" in v, f"{k} {v}")

# S3 + S5. A field write re-runs the record's `where`. The graph had no
# edge for it, so a quantified refinement was reachable from a function
# declaring `uses { }` — and from a discharge, which then re-entered
# itself.
for label, frag, src in [
    ("S5  a field write reaching a quantified `where`", "can reach a back-edge",
     'type Buf = { n: u32, xs: list<u32> } where all i in xs :: all j in xs :: i + j >= 0\n'
     'fn bump(b: &mut Buf, v: u32) -> u32 uses { } { b.n = v }'),

    ("S9  a match arm naming another arm's binder", "is not in scope there",
     'type Res = | Ok(u32) | Err(u32)\n'
     'fact pick(r: Res) -> u32 { match r { Ok(a) => a, Err(b) => a } }\n'
     'fn use_it(r: Res) -> u32 requires pick(r) > 0 { 1 }'),
]:
    errs = Checker(parse(src, "<s>"), "<s>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

# the anti-drift assertion now looks inside tuples and covers effects
from hewast import TypeDecl as _TD                                 # noqa: E402
d = parse("type T = { a: u32 }", "<t>")
d[0].sneaky = [("A", Lit(1, 3))]
c = Checker(d, "<t>")
case("code hidden in a tuple is still caught by the drift assertion",
     any("does not classify" in e for e in c.check()), f"{c.errors}")

# ───────────────────── batch and long-running work (batch.hew)
#
# Nothing about the deadline assumes low latency. A batch run sets none,
# and the safepoint costs 0.9x a bare loop. What it buys at batch scale is
# what SLURM's `--time` SIGKILL does not: a job that reaches its wall
# limit having written a checkpoint.

print("batch.hew")
expect_static("batch.hew", [])
d, _, p_ = load("batch.hew")

it = Interp(d, p_)
written = []
it.install("store.put", lambda k, i: (written.append((k, i)), True)[1])
case("with no deadline a long run completes",
     call(it, "simulate", [Record("Run", {"id": 1, "iteration": 0}), 2000]) == ("ok", True))
case("...and checkpoints at the end", written == [("run", 2000)], f"{written}")
case("...having never been discharged on a failure path", it.discharged == [])

it = Interp(d, p_)
written = []
it.install("store.put", lambda k, i: (written.append((k, i)), True)[1])
it.deadline = _time.monotonic() + 0.020
k, v = call(it, "simulate", [Record("Run", {"id": 1, "iteration": 0}), 50_000_000])
case("a run that outlives its wall clock is interrupted", k == "interrupted", f"{k} {v}")
case("...and the checkpoint is still written, mid-run",
     len(written) == 1 and written[0][0] == "run" and written[0][1] > 0, f"{written}")
case("...exactly once", it.discharged == [("Run", "r", "Interrupted")], f"{it.discharged}")
case("...with no failure recorded", it.discharge_failures == [], f"{it.discharge_failures}")

# the discharge gets a budget of its own, so it can do work the expired
# deadline would have forbidden; if it fails, that is recorded, not raised
it = Interp(d, p_)
it.install("store.put", lambda k, i: False)
it.deadline = _time.monotonic() + 0.020
k, v = call(it, "simulate", [Record("Run", {"id": 1, "iteration": 0}), 50_000_000])
case("a checkpoint that fails is recorded, not propagated",
     k == "interrupted" and it.discharge_failures == [("Run", "r", "Unwritable")],
     f"{k} {it.discharge_failures}")
case("...and the resource is released anyway",
     it.discharged == [("Run", "r", "Interrupted")], f"{it.discharged}")

# what used to happen instead: the discharge inherited the expired
# deadline and re-entered itself. Once only, now, however it unwinds.
src = """
linear type S = { fd: u32 } discharged_by close
fn close(s: S) -> bool uses { clock.deadline }
{ let j = 3; while j > 0 invariant j <= 3 decreases j { j = j - 1 }; true }
fn hold(s: S, n: u32) -> bool uses { clock.deadline }
{ let i = 0; while i < n invariant i <= n decreases n - i { i = i + 1 }; close(s) }
"""
d2 = parse(src, "<g>")
case("an interruptible discharge now passes the checker",
     Checker(d2, "<g>").check() == [], f"{Checker(d2, chr(60)+chr(103)+chr(62)).check()}")
it = Interp(d2, "<g>")
it.deadline = _time.monotonic() + 0.010
k, v = call(it, "hold", [Record("S", {"fd": 1}), 10_000_000])
case("an interrupted discharge runs once under the grace budget, not 49,994 times",
     k == "interrupted" and len(it.discharged) == 1, f"{k} {len(it.discharged)}")

# ── the two lexer/checker defects the batch question surfaced
case("a `while` with no `decreases` is refused: a loop is a back-edge",
     any("declares no `decreases`" in e for e in Checker(
         parse("fn f(x: u32) -> u32 uses { clock.deadline } "
               "{ let r = x; while r > 1 { r = r / 2 }; r }", "<w>"), "<w>").check()))
case("a bounded convergence loop is accepted",
     Checker(parse("fn f(x: u32, k: u32) -> u32 uses { clock.deadline } "
                   "{ let r = x; let n = k; while r > 1 && n > 0 invariant n <= k "
                   "decreases n { r = r / 2; n = n - 1 }; r }", "<w2>"), "<w2>").check() == [])
case("`0.5` is an f64, and not a field access",
     any("returns u32 but its body has type f64" in e for e in Checker(
         parse("fn f() -> u32 uses { } { 0.5 }", "<f>"), "<f>").check()))
_c = Checker(parse("fn f(b: bool) -> i8 uses { } { if b { -128 } else { 127 } }",
                   "<least>"), "<least>")
case("the least number of a type can be written",
     _c.check() == [] and {o.result.kind for o in __import__("hewvc").verify(
         _c, workers=1)} <= {"PROVED"})
_c = Checker(parse("fn f() -> i8 uses { } { -129 }", "<less>"), "<less>")
case("and one less than it cannot",
     _c.check() == [] and "REFUTED" in {o.result.kind for o in __import__(
         "hewvc").verify(_c, workers=1)})
case("`x.5` is refused as a field name",
     _parse_fails("fn f(x: u32) -> u32 { x.5 }", "is not a field name"))

# ─────────────────────────────────────────────── the type checker
#
# Parameter and field types were parsed and ignored. Everything hew
# checked was checked syntactically over NAMES, which blocked the static
# half of a specification, verification conditions, and two compromises
# the reviews forced.

_HOSTS = ("type In = { k: u32 }\n"
          "linear type Card = { n: u32, kept: In } discharged_by close\n"
          "fn open() -> Card\nfn close(c: Card) -> bool\n")
print("types")
for label, frag, src in [
    ("a field that only the host may write", "only a function with no body",
     _HOSTS + "fn f() -> bool { let c = open(); c.n = 9; close(c) }"),
    ("the same, further in", "only a function with no body",
     _HOSTS + "fn f() -> bool { let c = open(); c.kept.k = 9; close(c) }"),
    ("lending part of what the host keeps", "only a function with no body",
     _HOSTS + "fn g(i: &mut In) -> bool { i.k = 9; true }\n"
     "fn f() -> bool { let c = open(); g(c.kept); close(c) }"),
    ("making what only the host makes", "only the host can",
     _HOSTS + "fn f() -> bool "
     "{ close(Card { n: 1, kept: In { k: 1 } }) }"),
    ("a bare `list` is a hole", "needs its element type written",
     'fn f(xs: list) -> u32 { len(xs) }'),
    ("a missing return type", "declares no return type",
     'fn f(n: u32) { n }'),
    ("an unknown type name", "no such type 'Widget'",
     'fn f(w: Widget) -> u32 { 1 }'),
    ("a bool where an integer is wanted", "`+` wants integers, not bool",
     'fn f(a: u32, b: bool) -> u32 { a + b }'),
    ("comparing a string with an integer", "cannot compare",
     'fn f(s: string, n: u32) -> bool { s == n }'),
    ("narrowing without a cast", "expected u8",
     'fn g(x: u8) -> u8 { x }\nfn f(n: u32) -> u8 { g(n) }'),
    ("a field that does not exist", "has no field",
     'type T = { a: u32 }\nfn f(t: T) -> u32 { t.b }'),
    ("a record built short of its fields", "is built without",
     'type T = { a: u32, b: u32 }\nfn f() -> T { T { a: 1 } }'),
    ("a body whose type is not the return type", "but its body has type",
     'fn f(n: u32) -> bool { n }'),
    ("indexing something that is not a list", "cannot be indexed",
     'fn f(n: u32) -> u32 { n[0] }'),
    ("quantifying over a non-collection", "quantifies over a list or set",
     'fn f(n: u32) -> bool uses { clock.deadline } { all x in n :: x > 0 }'),
    ("`in` against a non-collection", "wants a list or set",
     'fn f(a: u32, b: u32) -> bool { a in b }'),
    ("an `if` whose branches disagree", "do not agree",
     'fn f(c: bool) -> u32 { if c { 1 } else { true } }'),
    ("a `requires` that is not a bool", "must be bool",
     'fn f(n: u32) -> u32 requires n { n }'),
    ("an undeclared call: the trusted surface must be in the source",
     "is not declared", 'fn f(n: u32) -> u32 { mystery(n) }'),
    ("a wrong-arity call", "argument(s), given",
     'fn g(a: u32, b: u32) -> u32 { a }\nfn f(n: u32) -> u32 { g(n) }'),
    ("a variant constructed without its payload", "must be constructed with one",
     'type S = | Ok(u32) | No\nfn f() -> S { Ok }'),
    ("moving out of a borrow of a linear type", "expected",
     'linear type L = { n: u32 } discharged_by drop\n'
     'fn drop(l: L) -> bool { true }\n'
     'fn take(l: L) -> bool { drop(l) }\n'
     'fn f(l: &mut L) -> bool { take(l) }'),
    ("a tuple written with one element", "at least two element types",
     'fn f(s: set<tuple<u32>>) -> u32 { 1 }'),
]:
    errs = Checker(parse(src, "<ty>"), "<ty>").check()
    case(f"rejected: {label}", any(frag in e for e in errs), f"{errs}")

for label, src in [
    ("integer widening is implicit",
     'fn g(x: u32) -> u32 { x }\nfn f(n: u8) -> u32 { g(n) }'),
    ("an integer literal takes the width it is used at",
     'fn f(p: u8) -> bool { p <= 32 }'),
    ("lending something you own",
     'type T = { a: u32 }\nfn g(t: &mut T) -> u32 { t.a = 1 }\n'
     'fn f(t: T) -> u32 { g(t) }'),
    ("an alias stands for its base",
     'type Port = u32\nfn g(x: u32) -> u32 { x }\nfn f(p: Port) -> u32 { g(p) }'),
    ("`the` has the element type, not bool",
     'fact only(xs: list<u32>) -> u32 { the x in xs :: x > 0 }'),
    ("a host function declared with a signature and no body",
     'type S = { n: u32 }\nfn probe(s: S) -> u32\n'
     'fn f(s: S) -> u32 { probe(s) }'),
]:
    case(f"accepted: {label}",
         Checker(parse(src, "<ty>"), "<ty>").check() == [],
         f"{Checker(parse(src, chr(60)+chr(116)+chr(121)+chr(62))).check() if False else Checker(parse(src, 2*chr(60))).check()}")

# What types bought, beyond catching mistakes: the two compromises the
# adversarial reviews forced because the target's type was unknowable.
src = """
type Hot = { n: u32, xs: list<u32> } where all i in xs :: all j in xs :: i + j >= 0
type Cold = { m: u32 } where m <= 10
fn touch_cold(c: &mut Cold, v: u32) -> u32 uses { } { c.m = v }
fn touch_hot(h: &mut Hot, v: u32) -> u32 uses { clock.deadline } { h.n = v }
"""
c = Checker(parse(src, "<edge>"), "<edge>")
case("a field write edges to the one type it re-checks", c.check() == [], f"{c.errors}")
g = c.graph()
case("...not to every refined type in the program",
     sorted(g["touch_cold"]) == ["type Cold"] and sorted(g["touch_hot"]) == ["type Hot"],
     f"{sorted(g['touch_cold'])} {sorted(g['touch_hot'])}")
case("...so a write to an unquantified type needs no deadline",
     c.reaches_backedge()["touch_cold"] is False and
     c.reaches_backedge()["touch_hot"] is True)

src = """
linear type Socket = { fd: u32 } discharged_by close
type Conn = { s: Socket, id: u32 }
type Pool = { c: Conn, n: u32 }
fn close(s: Socket) -> bool uses { store.put } { true }
fn serve(p: Pool) -> u32 uses { } { p.n }
"""
c = Checker(parse(src, "<nest>"), "<nest>")
errs = c.check()
case("a linear value two fields deep is found statically",
     "Socket" in c.linear_types_owned_by(c.fns["serve"]),
     f"{c.linear_types_owned_by(c.fns['serve'])}")
case("...and its discharge's effects land in the owner's row",
     any("owns a Socket, whose discharge close uses" in e for e in errs), f"{errs}")

# ───────────────────────── the grammar document matches the parser
#
# A grammar nobody checks is prose. These assert that docs/GRAMMAR.md and
# the parser agree on the alphabet, so the document cannot drift.

print("grammar")
import re                                                          # noqa: E402
G = open(os.path.join(ROOT, "docs", "GRAMMAR.md"), encoding="utf-8").read()

kw_block = G.split("### Keywords")[1].split("```")[1]
documented_kw = set(kw_block.split())
case("every keyword the lexer knows is in the grammar document",
     hewast.KEYWORDS <= documented_kw,
     f"undocumented: {sorted(hewast.KEYWORDS - documented_kw)}")
case("the document invents no keyword the lexer lacks",
     documented_kw <= hewast.KEYWORDS,
     f"not in the lexer: {sorted(documented_kw - hewast.KEYWORDS)}")

doc_ops = set()
for row in G.split("loosest to tightest")[1].split("Prefix")[0].split("\n"):
    for m in re.finditer(r"`([^`]+)`", row):
        doc_ops.add(m.group(1).replace("\\", ""))
parser_ops = {o for ops, _ in hewast.BINPREC for o in ops}
case("every binary operator is documented at its precedence",
     parser_ops <= doc_ops, f"undocumented: {sorted(parser_ops - doc_ops)}")
case("the operator table has one row per distinct precedence level",
     len([r for r in G.split("loosest to tightest")[1].split("Prefix")[0].split("\n")
          if r.startswith("| ") and "---" not in r and "level" not in r])
     == len({lvl for _, lvl in hewast.BINPREC}),
     f"{len({lvl for _, lvl in hewast.BINPREC})} distinct levels")

# the grammar's production names should cover the parser's methods
prods = {m.group(1) for m in re.finditer(r"^([a-z][a-z-]*)\s*=", G, re.M)}
case("the grammar has productions for the declaration forms",
     {"program", "decl", "type-decl", "fn-decl", "effect-decl", "block",
      "stmt", "expr", "primary", "quantifier", "type-ref"} <= prods,
     f"{sorted(prods)}")

# and the refusals it documents are real
case("the grammar's `?` claim is true", _parse_fails(
     "fn f(n: u32) -> u32 { g(n)? }", "`?` was deleted"))
case("the grammar's float claim is true", _parse_fails(
     "fn f() -> f32 { 0.5g }", "0.5g is not a number"))
case("the grammar's clause-order claim is true", _parse_fails(
     "fn f(n: u32) -> u32 uses { } requires n > 0 { n }", "out of order"))
case("the grammar's record-literal-in-condition claim is true",
     Checker(parse("type S = | A | B\nfn f(s: S) -> u32 "
                   "{ if s == A { 1 } else { 2 } }", "<rl>"), "<rl>").check() == [])

# ───────────────── the keystone: can the row drive lowering? (chan.hew)
#
# DESIGN section 11 claims coroutine lowering is driven by the effect
# row, and says that if it cannot be, the execution model is back to Go's
# growable stacks. tools/lowering.py answers it against running code.

print("chan.hew — the lowering keystone")
expect_static("chan.hew", [])
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lowering                                                    # noqa: E402

a = lowering.analyse(ex("chan.hew"))
case("H1 the row never under-approximates: everything that can suspend is coloured",
     a["reaches"] - a["coloured"] == set(), f"{sorted(a['reaches'] - a['coloured'])}")
case("H2 and it does not over-approximate here either",
     a["coloured"] - a["reaches"] == set(), f"{sorted(a['coloured'] - a['reaches'])}")
case("H3 a recursive suspendable function has no static frame bound",
     a["unsized"] == {"drain"}, f"{sorted(a['unsized'])}")
case("H4 the row beats a body-only analysis: `refuse` suspends at a point "
     "its body never names",
     a["reaches"] - a["syn_reaches"] == {"refuse"},
     f"{sorted(a['reaches'] - a['syn_reaches'])}")
# H5 is now a decision, not a gap (DESIGN section 14): a monomorphic call
# graph is what makes every check exact, and row polymorphism would put
# approximation back into the one property that tested positive.
case("there is no arrow type, by decision: the call graph stays monomorphic",
     "FAILS" in lowering.h5())
for src in ["fn apply(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }",
            "fn hof(f: fn() -> bool) -> bool { f() }"]:
    case("a function type is refused at the parse",
         _parse_fails(src, "expected") or _parse_fails(src, "unexpected"),
         f"{src}")

# over the corpus, not just the purpose-written file
import glob                                                        # noqa: E402
rs = [lowering.analyse(p) for p in sorted(glob.glob(os.path.join(ROOT, "examples", "*.hew")))
      if os.path.basename(p) not in ("fact.hew", "recurse.hew")]
case("H1 holds across the whole corpus",
     all(r["reaches"] <= r["coloured"] for r in rs),
     f"{[(r['path'], sorted(r['reaches'] - r['coloured'])) for r in rs if r['reaches'] - r['coloured']]}")
case("the corpus is 60+ functions, so that is not a one-file result",
     sum(len(r["fns"]) for r in rs) >= 60, f"{sum(len(r['fns']) for r in rs)}")

# ──────────────────────── refinement types are enforced (the discipline)
#
# `type Prefix = u8 where this <= 32` used to accept 200. Three separate
# causes, each of which is pinned here: `unalias` resolved the
# declaration away so `assignable(u8, Prefix)` was true; a scalar has no
# literal, so nothing checked it at construction; and the prover treated
# a refinement cast as the identity, so a cast could never be refuted.
#
# The rule the language settled on: a refinement is checked where a
# value of that type is CONSTRUCTED, and nowhere else — the same place a
# record's `where` is checked, which is its literal.

print("refinements")

REFINE = """
type Prefix = u8 where this <= 32

fn raw_in(x: u8) -> Prefix
    uses { }
{
    x
}
"""
d = parse(REFINE, "<refine>")
case("a raw value may not acquire a refinement implicitly",
     any("Prefix" in e and "u8" in e for e in Checker(d, "<refine>").check()))

REFINE_OUT = """
type Prefix = u8 where this <= 32

fn loosen(p: Prefix) -> u8
    uses { }
{
    p
}
"""
d = parse(REFINE_OUT, "<refine2>")
case("forgetting a refinement stays implicit — a Prefix IS a u8",
     Checker(d, "<refine2>").check() == [])

REFINE_CTOR = """
type Prefix = u8 where this <= 32

fn mk(x: u8) -> Prefix
    uses { }
{
    Prefix(x)
}
"""
d = parse(REFINE_CTOR, "<refine3>")
case("construction is the way in, and it checks",
     Checker(d, "<refine3>").check() == [])
it = Interp(d, "<refine3>")
case("construction refuses a value outside the refinement",
     call(it, "mk", [200])[0] == "error"
     and call(it, "mk", [32]) == ("ok", 32))

c3 = Checker(d, "<refine3>")
c3.check()
case("construction is an edge in the call graph, not an invisible check",
     "type Prefix" in c3.graph().get("mk", set()))

# ───────────────────────────────── static ownership (hewborrow.py)
#
# Linearity was tracked at run time: a flag on the record and a check at
# frame exit. For a language whose author may be adversarial, that is a
# test away from being missed. hew makes the static version far smaller
# than Rust's problem: there are no reference VALUES, so a borrow lives
# exactly one call and there are no lifetimes to infer.

print("ownership")
_P = ("linear type Socket = { fd: u32 } discharged_by close\n"
      "fn close(s: Socket) -> u32 { s.fd }\n")
_C = "type C = { n: u32 }\n"

for label, src in [
    ("a double move", _P + "fn f(s: Socket) -> u32 { close(s) + close(s) }"),
    ("a use after move", _P + "fn f(s: Socket) -> u32 { let n = close(s); s.fd }"),
    ("a linear value never consumed", _P + "fn f(s: Socket, n: u32) -> u32 { n }"),
    ("consumed on one branch only",
     _P + "fn f(s: Socket, c: bool) -> u32 { if c { close(s) } else { 0 } }"),
    ("two `&mut` to the same place in one call",
     _C + "fn g(a: &mut C, b: &mut C) -> u32 { a.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("a move and a `&mut` of the same place in one call",
     _C + "fn g(a: C, b: &mut C) -> u32 { b.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("returning a reference, with no lifetimes to scope it",
     _C + "fn f(c: &mut C) -> &mut C { c }"),
    ("moving out of a loop body",
     _P + "fn f(s: Socket, n: u32) -> u32 uses { clock.deadline } "
          "{ let i = 0; let r = 0; while i < n invariant i <= n "
          "decreases n - i { r = close(s); i = i + 1 }; r }"),
    ("a double move through a field path",
     _P + "type Conn = { s: Socket, id: u32 }\n"
          "fn f(k: Conn) -> u32 { close(k.s) + close(k.s) }"),
    ("use after being stored into a record",
     _P + "type Conn = { s: Socket, id: u32 }\n"
          "fn f(s: Socket) -> u32 { let k = Conn { s: s, id: 1 }; s.fd }"),
]:
    errs = Checker(parse(src, "<bw>"), "<bw>").check()
    case(f"rejected: {label}", bool(errs), "accepted")

# What a raise carries was never looked at, so it could be anything or
# nothing, and whoever caught it bound a name to what was not there.
for label, ty, sent, says in [
    ("nothing where something is owed", "u32", "", "carries ['at']"),
    ("a field by another name", "u32", "{ to: 1 }", "carries ['at']"),
    ("a field twice", "u32", "{ at: 1, at: 2 }", "carries ['at']"),
    ("a field of another type", "u32", "{ at: true }", "expected u32"),
    ("a name that is nowhere", "u32", "{ at: nosuch }", "not in scope"),
    ("a number never shown to be small", "Low", "{ at: 200 }", "expected Low"),
    ("just what it says", "u32", "{ at: n }", None),
    ("a number shown to be small", "Low", "{ at: Low(3) }", None),
]:
    errs = Checker(parse(
        "type Low = u32 where this <= 9\n"
        f"fn g(n: u32) -> u32 fails {{ Bad {{ at: {ty} }} when true }} "
        f"{{ raise Bad {sent} }}", "<rz>"), "<rz>").check()
    case(f"{'rejected' if says else 'accepted'}: raising with {label}",
         any(says in e for e in errs) if says else errs == [], f"{errs}")

# Every value has one receiver, wherever it was made. Only parameters were
# followed once, so each of these was accepted; and what each says is part of
# it, since a program may be refused for something else.
_Q = _P + ("fn open(n: u32) -> Socket { Socket { fd: n } }\n"
           "fn peek(s: &Socket) -> u32 { s.fd }\n"
           "fn may(n: u32) -> u32 fails { No when n > 3 } "
           "{ if n > 3 { raise No } else { n } }\n"
           "fn both(s: Socket, n: u32) -> u32 { close(s) + 0 * n }\n"
           "type Conn = { s: Socket, id: u32 }\n"
           "type Got = | None | Some(Socket)\n"
           "type Bag = { xs: list<Socket> }\n")
for label, src, says in [
    ("a field read is not the whole consumed",
     "fn f(s: Socket) -> u32 { s.fd }", "without consuming"),
    ("a field passed on is not either",
     "fn f(s: Socket) -> u32 { may2(s.fd) }\nfn may2(n: u32) -> u32 { n }",
     "without consuming"),
    ("a local never consumed", "fn f() -> u32 { let s = open(1); 2 }",
     "without consuming"),
    ("a local that is a record holding one",
     "fn f() -> u32 { let k = Conn { s: open(1), id: 2 }; k.id }",
     "without consuming"),
    ("a local consumed twice",
     "fn f() -> u32 { let s = open(1); let n = close(s); n + close(s) }",
     "was moved"),
    ("a local consumed on one branch only",
     "fn f(c: bool) -> u32 { let s = open(1); if c { close(s) } else { 0 } }",
     "on at least one path"),
    ("one consumed only if the left of `&&` holds",
     "fn f(c: bool) -> bool { let s = open(1); c && close(s) == 1 }",
     "on at least one path"),
    ("one left in an inner block",
     "fn f() -> u32 { let n = { let s = open(1); s.fd }; n }",
     "without consuming"),
    ("one made and dropped", "fn f() -> u32 { open(1); 2 }", "drops it"),
    ("one made and only looked at", "fn f() -> u32 { peek(open(1)) }",
     "drops it"),
    ("one made for a field of it", "fn f() -> u32 { open(1).fd }", "drops it"),
    ("one written over",
     "fn f() -> u32 { let s = open(1); s = open(2); close(s) }",
     "writes over"),
    ("one lent, written over",
     "fn f(s: &mut Socket) -> u32 { s = open(2); 1 }", "writes over"),
    ("one lent, inside a record, moved out",
     "fn f(k: &mut Conn) -> u32 { close(k.s) }", "only lent"),
    ("used under its old name after being bound to another",
     "fn f() -> u32 { let s = open(1); let t = s; close(t) + s.fd }",
     "was moved"),
    ("made in a loop and left there",
     "fn f(n: u32) -> u32 uses { clock.deadline } { let i = 0; while i < n "
     "invariant i <= n decreases n - i { let s = open(i); i = i + 1 }; i }",
     "without consuming"),
    ("a sum that holds one, never matched",
     "fn f(g: Got) -> u32 { 1 }", "without consuming"),
    ("a piece of a sum, bound and left",
     "fn f(g: Got) -> u32 { match g { None => 0, Some(s) => s.fd } }",
     "without consuming"),
    ("a sum taken apart by an arm that names nothing",
     "fn f() -> u32 { match Some(open(1)) { _ => 0 } }", "does not name"),
    ("a list that holds one, dropped",
     "fn f() -> u32 { let xs = [open(1)]; len(xs) }", "without consuming"),
    ("one copied out of a list",
     "fn f(b: &Bag) -> u32 requires len(b.xs) > 0 { close(b.xs[0]) }",
     "out of the middle"),
    ("lent and given in one call",
     "fn g(a: &Socket, b: Socket) -> u32 { close(b) + a.fd }\n"
     "fn f(s: Socket) -> u32 { g(s, s) }", "the same place"),
    ("raised with one inside",
     "fn f(s: Socket) -> u32 fails { Bad { s: Socket } when true } "
     "{ raise Bad { s: s } }", "raises Bad"),
    ("an error caught while one is held",
     "fn f(n: u32) -> u32 { let r = { let s = open(1); let m = may(n); "
     "close(s) + m } else { No => 0 }; r }", "still holding"),
    ("an error caught before the call that would have consumed it",
     "fn f(n: u32) -> u32 { let r = both(open(1), may(n)) else "
     "{ No => 0 }; r }", "still holding"),
    ("a deadline caught while one is held",
     "fn f(n: u32) -> u32 uses { clock.deadline } { within n "
     "{ let s = open(1); let m = peek(s); close(s) + 0 * m } else { 0 } }",
     "still holding"),
]:
    errs = Checker(parse(_Q + src, "<bw>"), "<bw>").check()
    case(f"rejected: {label}", any(says in e for e in errs), f"{errs}")

for label, src in [
    ("a local consumed", "fn f() -> u32 { let s = open(1); close(s) }"),
    ("one consumed where it is made", "fn f() -> u32 { close(open(1)) }"),
    ("a field read, and then the whole consumed",
     "fn f() -> u32 { let s = open(1); let n = s.fd; close(s) + 0 * n }"),
    ("lent, and then consumed",
     "fn f() -> u32 { let s = open(1); let n = peek(s); close(s) + 0 * n }"),
    ("consumed, and the name used again for another",
     "fn f() -> u32 { let s = open(1); close(s); s = open(2); close(s) }"),
    ("consumed in the loop that makes it",
     "fn f(n: u32) -> u32 uses { clock.deadline } { let i = 0; while i < n "
     "invariant i <= n decreases n - i { let s = open(i); close(s); "
     "i = i + 1 }; i }"),
    ("a sum taken apart, each arm answering for its own",
     "fn f(g: Got) -> u32 { match g { None => 0, Some(s) => close(s) } }"),
    ("taken out of a record, and the rest of it read",
     "fn f(k: Conn) -> u32 { let s = k.s; close(s) + 0 * k.id }"),
    ("handed on inside a sum", "fn f() -> Got { Some(open(1)) }"),
    ("an error caught, once it is somebody else's",
     "fn g(s: Socket, n: u32) -> u32 fails { No when n > 3 } "
     "{ let m = may(n); close(s) + 0 * m }\n"
     "fn f(n: u32) -> u32 { let s = open(1); let r = g(s, n) else "
     "{ No => 0 }; r }"),
    ("a deadline caught, with nothing held where one can fall",
     "fn f(n: u32) -> u32 uses { clock.deadline } { within n "
     "{ let s = open(1); close(s) } else { 0 } }"),
    ("an error on the way out of the function, which releases it",
     "fn f(n: u32) -> u32 fails { No when n > 3 } { let s = open(1); "
     "let m = may(n); close(s) + 0 * m }"),
]:
    errs = Checker(parse(_Q + src, "<bw>"), "<bw>").check()
    case(f"accepted: {label}", errs == [], f"{errs}")

for label, src in [
    ("consumed exactly once", _P + "fn f(s: Socket) -> u32 { close(s) }"),
    ("the discharge itself, which owes nobody anything further", _P),
    ("two `&mut` to disjoint fields",
     "type C = { a: u32, b: u32 }\ntype D = { x: C, y: C }\n"
     "fn g(p: &mut C, q: &mut C) -> u32 { p.a }\nfn f(d: D) -> u32 { g(d.x, d.y) }"),
    ("consumed on every branch",
     _P + "fn f(s: Socket, c: bool) -> u32 { if c { close(s) } else { close(s) } }"),
    ("handed on by being returned", _P + "fn f(s: Socket) -> Socket { s }"),
    ("returned from a branch",
     _P + "fn f(s: Socket, c: bool) -> Socket { if c { s } else { s } }"),
    ("two shared borrows of the same place",
     _C + "fn g(a: &C, b: &C) -> u32 { a.n }\nfn f(c: C) -> u32 { g(c, c) }"),
    ("a body that raises: there is no normal exit to have consumed on",
     _P + "fn f(s: Socket) -> u32 fails { No when true } { raise No }"),
]:
    errs = Checker(parse(src, "<bw>"), "<bw>").check()
    case(f"accepted: {label}", errs == [], f"{errs}")

# the three-state lattice: `maybe` exists because the two rules want
# opposite answers at a join, and collapsing it either way loses an error
import hewborrow                                                   # noqa: E402
case("`maybe` is its own state",
     hewborrow.BorrowChecker(Checker(parse(_P, "<l>"), "<l>")).join(
         [{("s",): "live"}, {("s",): "moved"}]) == {("s",): "maybe"})
case("a diverged branch is dropped from the join, not merged",
     hewborrow.BorrowChecker(Checker(parse(_P, "<l>"), "<l>")).join(
         [{("s",): "live"}, {("s",): "moved", hewborrow.DIVERGED: True}])
     == {("s",): "live"})

# ───────────────────────────────── verification conditions (hewvc.py)
#
# Nothing was proved before this. Every obligation was a dynamic
# assertion or a syntactic match. The property that matters most is that
# the GENERATOR fails closed: an obligation it cannot express is
# UNMODELLED, never proved.

# The two maps: what each operation refuses.
print("maps")
for _frag, _src in (
        ("the keys of a map are integers, or records of nothing but integers",
         "fn f(m: map<bool, u32>) -> u32 uses { } { 0 }"),
        ("records of nothing but integers, not N",
         "type N = { a: u8, b: bool } "
         "fn f(m: map<N, u32>) -> u32 uses { } { 0 }"),
        ("records of nothing but integers, not N",
         "linear type N = { a: u8 } discharged_by shut "
         "fn shut(n: N) -> bool uses { } "
         "fn f(m: map<N, u32>) -> u32 uses { } { 0 }"),
        ("the keys of an ordered are integers, or records of nothing but",
         "type N = { a: u8, b: bool } "
         "fn f(m: ordered<N, u32>) -> u32 uses { } { 0 }"),
        ("a key given to has has type O, expected N",
         "type N = { a: u8 } type O = { a: u8 } "
         "fn f(m: map<N, u32>, k: O) -> bool uses { } { has(m, k) }"),
        ("`<` wants integers, or records of nothing else",
         "type N = { a: bool } fn f(j: N, k: N) -> bool uses { } { j < k }"),
        ("cannot compare N with O",
         "type N = { a: u8 } type O = { a: u8 } "
         "fn f(j: N, k: O) -> bool uses { } { j < k }"),
        ("scatter does not accept",
         "type N = { a: bool } "
         "fn f(k: N) -> u32 uses { } { scatter(0, k, 7) }"),
        ("as map<K, V>", "fn f(m: map<u8>) -> u32 uses { } { 0 }"),
        ("a map cannot hold a H, which is linear",
         "linear type H = { fd: u32 } discharged_by shut "
         "fn shut(h: H) -> bool uses { } "
         "fn f(m: map<u8, H>) -> u32 uses { } { 0 }"),
        ("not an assignable place",
         "fn f(m: map<u8, u32>) -> u32 uses { } { m[1] = 2; 0 }"),
        ("Make it an ordered<u8, u32>",
         "fn f(m: map<u8, u32>) -> u8 requires len(m) > 0 uses { } "
         "{ lowest(m) }"),
        ("uses { clock.deadline }",
         "fn f(m: map<u8, u32>) -> list<u8> uses { } { keys(m) }"),
        ("a key given to has has type bool",
         "fn f(m: map<u8, u32>) -> bool uses { } { has(m, true) }"),
        ("a value given to keep has type bool",
         "fn f(m: map<u8, u32>) -> bool uses { } { keep(m, 1, true); true }"),
        ("declared map<u8, u32> but its value",
         "fn f() -> u32 uses { } { let m: map<u8, u32> = [1]; 0 }"),
        ("shadows a builtin", "fn has(a: u32) -> bool uses { } { true }"),
        ("has wants a map or an ordered",
         "fn f(xs: list<u32>) -> bool uses { } { has(xs, 1) }"),
        ("append does not accept",
         "fn f(m: map<u8, u32>) -> bool uses { } { m = append(m, 1); true }")):
    _e = Checker(parse(_src, "<maps>"), "<maps>").check()
    case(f"maps: refused, {_frag}", any(_frag in x for x in _e), f"{_e}")

# And what each owes: proved with it written, refuted without.
MAP_OWES = (
    ("m[k]", "m: map<u8, u32>, k: u8", "has(m, k)", "u32"),
    ("keep(m, k, 1)", "m: map<u64, u32>, k: u64",
     "has(m, k) || len(m) < 4294967294", "map<u64, u32>"),
    ("lowest(m)", "m: ordered<i8, u32>", "len(m) > 0", "i8"),
    ("highest(m)", "m: ordered<i8, u32>", "len(m) > 0", "i8"),
    ("key_above(m, k)", "m: ordered<i8, u32>, k: i8",
     "len(m) > 0, k < highest(m)", "i8"),
    ("key_below(m, k)", "m: ordered<i8, u32>, k: i8",
     "len(m) > 0, lowest(m) < k", "i8"))
for _does, _ps, _need, _t in MAP_OWES:
    _d = parse(f"fn f({_ps}) -> {_t} uses {{ }} {{ {_does} }}", "<maps>")
    case(f"maps: checked, {_does}", Checker(_d, "<maps>").check() == [])
    _a = [hewrun.Table(_ps.startswith("m: ordered"))]
    _r = call(Interp(_d, "<maps>"), "f", _a + ([1] if ", k" in _ps else []))
    case(f"maps: traps on an empty one, {_does}",
         _r[0] == ("ok" if "keep" in _does else "error"), f"{_r}")

# Run both ways, below.
MAPS_RUN = '''type Cell = { v: u32 }
type Shop = { name: u32, stock: map<u16, Cell> }

fn f(a: u32) -> u32
    uses { clock.deadline }
{
    let m: map<u32, Cell> = [];
    m = keep(m, 5, Cell { v: 1 });
    m = keep(m, 9, Cell { v: 2 });
    m = keep(m, a, Cell { v: 3 });
    let c = m;
    m[5].v = m[5].v + 10;
    m = forget(m, 9);
    let ks = keys(m);
    let sum = 0;
    let i = 0;
    while i < len(ks) invariant i <= len(ks) decreases len(ks) - i { sum = sum + m[ks[i]].v; i = i + 1 };
    sum * 100 + len(m) * 10 + c[5].v
}
fn g() -> list<i32>
    uses { clock.deadline }
{
    let m: ordered<i32, bool> = [];
    m = keep(m, 5, true);
    m = keep(m, -9, true);
    m = keep(m, 0, false);
    let ks = keys(m);
    ks = append(ks, lowest(m));
    ks = append(ks, highest(m));
    ks = append(ks, key_above(m, -9));
    append(ks, key_below(m, 5))
}
type Deep = { xs: list<Cell>, m: map<i8, Cell> }
fn h(n: u32) -> ordered<i32, Deep>
    uses { clock.deadline }
{
    let o: ordered<i32, Deep> = [];
    let none: map<i8, Cell> = [];
    let i = 0;
    while i < n decreases n - i {
        let k: i32 = if i % 2 == 0 { 5 } else { -5 };
        let j: i8 = if i % 3 == 0 { -7 } else { 7 };
        if has(o, k) {
            o[k].xs = append(o[k].xs, Cell { v: i });
            o[k].m = keep(o[k].m, j, Cell { v: i });
            true
        } else {
            o = keep(o, k, Deep { xs: [Cell { v: i }], m: none });
            true
        };
        i = i + 1
    };
    let p = keep(o, 6, o[5]);
    p[5].xs[0].v = 99;
    p = keep(p, -8, p[5]);
    p = forget(p, -5);
    p
}
fn far(n: u32, by: u64) -> list<u64>
    uses { clock.deadline }
{
    let m: map<u64, u32> = [];
    let i = 0;
    let k: u64 = 0;
    while i < n decreases n - i {
        m = keep(m, k, i);
        if i % 3 == 2 { m = forget(m, k - 2 * by) };
        k = k + by;
        i = i + 1
    };
    keys(m)
}
type Name = { b: u64, a: i32, n: u8 } where n <= 200
type Alias = Name
fn name(i: u32) -> Name uses { }
{ if i % 2 == 0 { Name { b: i, a: -3, n: 7 } } else { Name { n: 200, b: i / 2, a: 2147483647 } } }
fn names(n: u32) -> list<Alias>
    requires n <= 100000
    uses { clock.deadline }
{
    let m: map<Alias, Cell> = [];
    let i = 0;
    while i < n invariant i <= n, n <= 100000, len(m) <= i decreases n - i {
        let k = name(i);
        if has(m, k) { m[k].v = i; true } else { m = keep(m, k, Cell { v: i }); true };
        if i % 5 == 4 { m = forget(m, name(i - 3)); true } else { true };
        i = i + 1
    };
    keys(m)
}
fn nest(n: u32) -> map<Name, map<Name, u32>> uses { }
{ let a: map<Name, u32> = []; a = keep(a, name(n), 5);
  let b: map<Name, map<Name, u32>> = []; b = keep(b, name(1), a); let two = name(2); b = keep(b, two, a);
  b = keep(b, two, keep(b[two], name(3), 9)); b }
fn hashed(s: u64, k: u64, a: i32, n: u8, m: u32) -> u32 requires n <= 200 uses { }
{ scatter(s, Name { b: k, a: a, n: n }, m) }
fn alike(x: u32, y: u32) -> bool ensures result == (name_of(x, 1) == name_of(y, 1)) uses { }
{ let p = name_of(x, 1); let q = Name { n: 1, b: y, a: 0 }; p == q && !(p != q) }
fact name_of(x: u32, n: u8) -> Name { Name { b: x, a: 0, n: 1 } }
fn high(n: u32) -> list<Alias> uses { clock.deadline }
{
    let m: map<Alias, bool> = [];
    let i = 0;
    let b: u64 = 0;
    while i < n decreases n - i {
        m = keep(m, Name { b: b, a: -1, n: 0 }, true);
        b = b + 72057594037927936;
        i = i + 1
    };
    keys(m)
}
type When = { day: i32, slot: u8, who: u64 } where slot <= 99
type Job = { cost: u32 }
type Diary = { days: ordered<When, Job>, deep: ordered<When, map<When, u32>> }
fn at(i: u32) -> When requires i <= 100000 uses { }
{ if i % 3 == 0 { When { who: i, slot: 7, day: -5 } } else {
  if i % 3 == 1 { When { day: -5, slot: 9, who: i / 2 } } else { When { day: 4, who: 18446744073709551615, slot: 0 } } } }
fn plan(n: u32) -> list<When>
    requires n <= 100000
    uses { clock.deadline }
{
    let o: ordered<When, Job> = [];
    let i = 0;
    while i < n invariant i <= n, n <= 100000, len(o) <= i decreases n - i {
        let k = at(i);
        if has(o, k) { o[k].cost = i; true } else { o = keep(o, k, Job { cost: i }); true };
        if i % 7 == 6 { o = forget(o, at(i - 3)); true } else { true };
        i = i + 1
    };
    let ks = keys(o);
    if len(o) > 1 && lowest(o) < highest(o) {
        let a = lowest(o); let b = highest(o);
        let c = key_above(o, a); let d = key_below(o, b);
        if len(ks) < 4000000 { ks = append(ks, a); ks = append(ks, b); ks = append(ks, c); ks = append(ks, d); true } else { true }
    } else { true };
    ks
}
fn order(a: i32, b: u8, c: i32, d: u8) -> u32 requires b <= 99, d <= 99 uses { }
{ let x = When { who: 1, day: a, slot: b }; let y = When { day: c, slot: d, who: 1 };
  (if x < y { 1 } else { 0 }) + (if x > y { 2 } else { 0 }) + (if x <= y { 4 } else { 0 }) + (if x >= y { 8 } else { 0 }) }
fn diary(n: u32) -> Diary requires n <= 9 uses { }
{ let a: map<When, u32> = []; let k = at(n); a = keep(a, k, 3);
  let days: ordered<When, Job> = []; let deep: ordered<When, map<When, u32>> = [];
  let r = Diary { days: days, deep: deep };
  r.deep = keep(r.deep, k, a); r.deep = keep(r.deep, at(n + 1), a); r }
'''

print("proofs")
try:
    import z3                                                      # noqa: F401
    import hewvc                                                   # noqa: E402
    HAVE_Z3 = True
except ImportError:
    HAVE_Z3 = False
    case("z3 available (pip install z3-solver)", False, "skipping proofs")

if HAVE_Z3:
    import collections, glob                                       # noqa: E402

    tally = collections.Counter()
    refuted, spent = [], 0
    for _p in sorted(glob.glob(os.path.join(ROOT, "examples", "*.hew"))):
        _d = parse(open(_p, encoding="utf-8").read(), _p)
        _c = Checker(_d, _p)
        if _c.check():
            continue                       # the rejection suites
        for o in hewvc.verify(_c):
            tally[o.result.kind] += 1
            spent += max(o.result.cost, 0)
            if o.result.kind == "REFUTED":
                refuted.append((os.path.basename(_p), o.owner, o.kind))

    # `loop.hew`'s `broken` is a deliberate rejection case: its measure
    # does not fall and it must be refuted. Everything else must not be,
    # so the expected set is named rather than merely tolerated — a
    # whitelist that says "this one, for this reason" is a check; one
    # that says "some failures are fine" is not.
    EXPECTED_REFUTED = {("loop.hew", "broken", "loop measure falls")}
    case("the deliberate rejection case is still refuted",
         EXPECTED_REFUTED <= set(refuted), f"{sorted(refuted)}")
    case("and nothing else in the corpus is",
         not (set(refuted) - EXPECTED_REFUTED),
         f"{sorted(set(refuted) - EXPECTED_REFUTED)}")
    case("and the corpus states enough to be worth proving",
         sum(tally.values()) >= 70, f"{sum(tally.values())} obligations")
    case("everything else is proved",
         tally["PROVED"] + len(refuted) == sum(tally.values()), f"{tally}")
    # Nobody uses a slow compiler. Counted in solver steps, so it says the
    # same on any machine; the whole corpus is a few seconds.
    case("and cheaply", spent < 8_000_000, f"{spent} steps")

    # Indexing in a specification is allowed and OBLIGATED. The ban it
    # replaced made the ordering property of every array-backed
    # structure unstateable, so authors stated weaker ones. Partiality
    # is a proof obligation here, as it is for `the`.
    _IDX = ("type C = { v: u32 }\n"
            "fn unsafe_read(xs: list<C>, i: u32) -> u32 uses { } "
            "{ xs[i].v }\n"
            "fn safe_read(xs: list<C>, i: u32) -> u32 requires i < len(xs) "
            "uses { } { xs[i].v }\n")
    _c = Checker(parse(_IDX, "<idx>"), "<idx>")
    case("indexing is no longer refused in a specification",
         _c.check() == [], f"{_c.check()}")
    _v = {(o.owner, o.result.kind) for o in hewvc.verify(_c)
          if o.kind == "index in range"}
    case("an unbounded index is refuted, a bounded one proved",
         ("unsafe_read", "REFUTED") in _v and ("safe_read", "PROVED") in _v,
         f"{sorted(_v)}")

    # Aliasing a refined record's list and writing through the alias.
    # §14 retired in-place list mutation for exactly this reason, and
    # indexed writes reintroduced it until a list became a value on
    # binding. A record is NOT copied: that duplicates a linear value.
    _AL = ("type C = { v: u32 }\n"
           "type Bx = { cells: list<C> }\n"
           "    where all i in 0 .. len(cells) :: cells[i].v <= 10\n"
           "fn sneak(b: &mut Bx) -> bool requires len(b.cells) > 2\n"
           "    uses { clock.deadline }\n"
           "{ let xs = b.cells; xs[2].v = 999; true }\n")
    _da = parse(_AL, "<al>")
    _ia = Interp(_da, "<al>")
    _bx = Record("Bx", {"cells": [Record("C", {"v": 1}), Record("C", {"v": 2}),
                                  Record("C", {"v": 3})]})
    _ia.call("sneak", [_bx])
    case("a write through an aliased list cannot escape the where",
         _bx.fields["cells"][2].fields["v"] == 3,
         f'{_bx.fields["cells"][2].fields["v"]}')

    _LN = ("linear type Tok = { id: u32 } discharged_by burn\n"
           "fn burn(t: Tok) -> bool uses { } { true }\n"
           "fn dup(t: Tok) -> bool uses { } "
           "{ let a = t; burn(a); burn(t) }\n")
    _il = Interp(parse(_LN, "<ln>"), "<ln>")
    case("binding a record does not duplicate a linear value",
         call(_il, "dup", [Record("Tok", {"id": 1})])[0] == "error")

    # An in-place write through an index. Previously the whole
    # enclosing function was unmodelled, which is every array-backed
    # structure's sift, swap and push.
    _WR = ("type C = { v: u32 }\ntype B = { cells: list<C> }\n"
           "fn put(b: &mut B, i: u32, x: u32) -> bool\n"
           "    requires i < len(b.cells)\n"
           "    ensures b.cells[i].v == x, len(b.cells) == old(len(b.cells))\n"
           "    uses { } { b.cells[i].v = x; true }\n")
    _cw = Checker(parse(_WR, "<wr>"), "<wr>")
    _cw.check()
    _wv = {(o.kind, o.result.kind) for o in hewvc.verify(_cw)}
    case("an indexed write is modelled, not refused",
         ("body satisfies its contract", "PROVED") in _wv, f"{sorted(_wv)}")

    # An empty collection can be bound, because the type can be written
    # at the binding — which the error message had long claimed.
    _EM = ("type C = { v: u32 }\n"
           "fn build() -> list<C> uses { } "
           "{ let xs: list<C> = []; append(xs, C { v: 1 }) }\n"
           "fn lies() -> list<C> uses { } { let ys: list<C> = 7; ys }\n")
    _ce = Checker(parse(_EM, "<em>"), "<em>")
    _ee = _ce.check()
    case("an empty list literal can be bound with a declared type",
         len(_ee) == 1 and "declared" in _ee[0], f"{_ee}")

    # A range quantifier says what an element quantifier cannot: a claim
    # about POSITIONS. Without it the heap property is unwritable.
    _RNG = ("type C = { v: u32 }\n"
            "type H = { cells: list<C>, n: u32 }\n"
            "    where n < len(cells),\n"
            "          all i in 2 .. n :: cells[i / 2].v <= cells[i].v\n")
    _cr = Checker(parse(_RNG, "<rng>"), "<rng>")
    case("a range quantifier states a property of positions",
         _cr.check() == [], f"{_cr.check()}")

    # THE property: what the generator cannot express, it refuses to tick.
    _src = ("effect io { put(x: u32) -> bool }\n"
            "fn f(n: u32) -> u32 requires io.put(n) uses { io.put } { n }")
    _c = Checker(parse(_src, "<vc>"), "<vc>")
    _c.check()
    _obs = hewvc.verify(_c)
    case("an obligation the generator cannot express is UNMODELLED",
         any(o.result.kind == "UNMODELLED" for o in _obs), f"{_obs}")
    case("...and never PROVED",
         not any(o.result.kind == "PROVED" and "precondition" in o.kind
                 for o in _obs))

    # The bounds the solver forced are load-bearing: take one away and the
    # claim becomes refutable again. The Gauss-sum identity is false in
    # modular arithmetic, and no test could find that — the interpreter's
    # integers do not wrap.
    _unbounded = """
fn sum_to(n: u32) -> u32
    requires n >= 0
    ensures  result == n * (n + 1) / 2
    uses     { clock.deadline }
{
    let total = 0;
    let i = 0;
    while i < n invariant total == i * (i + 1) / 2, i <= n decreases n - i
    { i = i + 1; total = total + i; };
    total
}
"""
    _c = Checker(parse(_unbounded, "<gauss>"), "<gauss>")
    _c.check()
    case("without its bound, the Gauss-sum invariant is REFUTED with a witness",
         any(o.result.kind == "REFUTED" for o in hewvc.verify(_c)))

    # determinism, per the rule rig 1b established: pinned seed, step
    # bound, and the SMT-LIB form hashed so a proof is re-checkable
    _c = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                       ex("cidr.hew")), ex("cidr.hew"))
    _c.check()
    _h1 = [o.result.digest for o in hewvc.verify(_c)]
    _c2 = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                        ex("cidr.hew")), ex("cidr.hew"))
    _c2.check()
    _h2 = [o.result.digest for o in hewvc.verify(_c2)]
    case("the same program produces the same queries, hash for hash",
         _h1 == _h2 and any(_h1), f"{_h1[:3]} vs {_h2[:3]}")

    # What is not going to be read is not written down, and that is all the
    # difference it makes.
    _quick = hewvc.verify(_c, written=False)
    case("a proof nobody will re-ask is the same proof, without the hashes",
         [(o.kind, o.line, o.result.kind) for o in _quick]
         == [(o.kind, o.line, o.result.kind) for o in hewvc.verify(_c)]
         and not any(o.result.digest for o in _quick))

    # An obligation that simplifies to a fact is not searched for. Searching
    # must say the same, and one that only resembles a fact is searched for.
    _asked, _keep = [], hewvc.Already.discharge

    def _both(self, facts, goal):
        r = _keep(self, facts, goal)
        near = [f for f in facts if self.form(f) == self.form(goal)]
        if near:
            _asked.append((r.kind, hewvc.discharge(
                self.z3, near[:1], goal).kind))
        return r
    hewvc.Already.discharge = _both
    try:
        hewvc.verify(_c, workers=1)
    finally:
        hewvc.Already.discharge = _keep
    case("what is settled by being known already, a search settles too",
         len(_asked) > 5 and set(_asked) == {("PROVED", "PROVED")},
         f"{len(_asked)} {set(_asked)}")
    _x = z3.Int("x")
    _al = hewvc.Already(z3, set())
    case("a goal that is not quite a fact is not taken for one",
         [_al.discharge((_x >= 3,), g).kind
          for g in (_x >= 3, 3 <= _x, _x >= 2, _x > 3, _x <= 3)]
         == ["PROVED"] * 3 + ["REFUTED"] * 2)

    # A proof is kept until something it saw changes, and no longer.
    import hewcache
    _CACHED = '''type Low = u32 where this <= 10
type Box = { n: Low }
type Case = { b: Box, m: u32 }
effect meter { read(k: u32) -> u32 requires k <= 5 }
fact small(n: u32) -> bool { n <= 20 }
fn low(n: u32) -> u32
    requires n <= 100
    ensures  result <= 10
    uses     { }
{ if n > 10 { 10 } else { n } }
fn uses_low(n: u32) -> u32
    requires n <= 100
    ensures  small(result)
    uses     { }
{ low(n) + 10 }
fn unbox(c: Case) -> u32
    ensures result <= 10
    uses    { }
{ c.b.n }
fn metered() -> u32
    uses { meter.read }
{ meter.read(5) }
fn down(n: u32) -> u32
    decreases n
    uses      { clock.deadline }
{ if n == 0 { other(n) } else { down(n - 1) } }
fn other(n: u32) -> u32
    decreases n
    uses      { clock.deadline }
{ if n == 0 { 0 } else { other(n - 1) } }
'''

    def _kept(src):
        """(what is not proved, what was asked again), with proofs kept."""
        c = Checker(parse(src, "<kept>"), "<kept>")
        c.check()
        assert not c.errors, c.errors[:2]
        ps, again = hewcache.Proofs(c), []
        ps.holds = lambda job, holds=ps.holds: holds(job) or bool(
            again.append(job[1]))
        bad = {(o.owner, o.kind) for o in hewvc.verify(
            c, written=False, proofs=ps, workers=1)
            if o.result.kind != "PROVED"}
        cold = {(o.owner, o.kind) for o in hewvc.verify(c, workers=1)
                if o.result.kind != "PROVED"}
        assert bad == cold, (bad, cold)
        return {o for o, _ in bad}, set(again)

    with tempfile.TemporaryDirectory() as _t:
        _env = os.environ.get("XDG_CACHE_HOME")
        os.environ["XDG_CACHE_HOME"] = _t
        try:
            _first = _kept(_CACHED)
            case("kept proofs: everything is asked once, and then nothing",
                 _first == (set(), {"Low", "low", "uses_low", "small", "unbox",
                                    "metered", "down", "other"})
                 and _kept(_CACHED) == (set(), set()), f"{_first}")
            for _why, _a, _b, _bad, _again in (
                    ("nothing is asked for having moved",
                     "type Low", "\n\n// moved\ntype Low", set(), set()),
                    ("a body is its own affair", "{ if n > 10 { 10 }",
                     "{ if n >= 10 { 10 }", set(), {"low"}),
                    ("a promise is its callers' as well", "result <= 10\n    uses     { }\n{ if",
                     "result <= 11\n    uses     { }\n{ if", {"uses_low"}, {"low", "uses_low"}),
                    ("a fact is its body", "{ n <= 20 }", "{ n <= 19 }",
                     {"uses_low"}, {"small", "uses_low"}),
                    ("a type is what it is made of, all the way down",
                     "this <= 10", "this <= 11", {"unbox"}, {"Low", "unbox"}),
                    ("an operation is what it requires", "k <= 5", "k <= 4",
                     {"metered"}, {"metered"}),
                    ("a function is in a cycle that another one closes",
                     "{ if n == 0 { 0 } else { other(n - 1) } }",
                     "{ if n == 0 { 0 } else { down(n - 1) } }",
                     {"down"}, {"down", "other"})):
                assert _CACHED.count(_a) == 1, _a
                _got = _kept(_CACHED.replace(_a, _b))
                case(f"kept proofs: {_why}", _got == (_bad, _again), f"{_got}")
            _twice = _CACHED.replace("n <= 20", "n <= 19")
            case("kept proofs: what is not proved is not kept",
                 _kept(_twice) == ({"uses_low"}, {"uses_low"}))
            hewvc.RLIMIT += 1
            _other = _kept(_CACHED)
            hewvc.RLIMIT -= 1
            case("kept proofs: another prover's are not this one's",
                 _other[1] == _first[1], f"{_other}")
        finally:
            os.environ.pop("XDG_CACHE_HOME")
            if _env is not None:
                os.environ["XDG_CACHE_HOME"] = _env
    def _will_not(f, *errors):
        try:
            f()
        except errors:
            return True
        return False
    _s = hewcache.Sight(_c)
    case("the prover can look at nothing without its being noted",
         _will_not(lambda: list(_s.types), TypeError)
         and _will_not(lambda: _s.decls, AttributeError)
         and not _s.log and ("fns", "nobody") in
         (_s.fns.get("nobody"), _s.log)[1])
    import fuzzcache
    _w, _tried, _reused = fuzzcache.fuzz(16, "suite")
    case("kept proofs leave unproved just what a fresh prover does",
         not _w and _tried > 4 and _reused > 20,
         f"{_w[:1]} {_tried} {_reused}")

    # The call graph is taken apart once, however many functions ask.
    _n, _keep = [], Checker.components
    Checker.components = lambda self, g: _n.append(1) or _keep(self, g)
    try:
        _c3 = Checker(parse(open(ex("cidr.hew"), encoding="utf-8").read(),
                            ex("cidr.hew")), ex("cidr.hew"))
        _c3.check()
        _once, _c3._graph = len(_n), None
        _c3.sccs()
    finally:
        Checker.components = _keep
    case("the call graph is taken apart once, and again if it is another",
         (_once, len(_n)) == (1, 2), f"{_once} {len(_n)}")

    # a refined type's `where` is a free hypothesis about its values
    _src = ("type B = { n: u32 } where n <= 10\n"
            "fn f(b: B) -> bool ensures result == true { b.n <= 10 }")
    _c = Checker(parse(_src, "<ref>"), "<ref>")
    _c.check()
    case("a refinement is assumed of every value of its type",
         all(o.result.kind == "PROVED" for o in hewvc.verify(_c)),
         f"{[(o.kind, o.result.kind) for o in hewvc.verify(_c)]}")

    # Law 18. False programs, each of which the prover once accepted or
    # the interpreter once made true. Each must trap when run, and must not
    # prove. Adding one is the first step of fixing a soundness bug.
    print("unsound")
    from hewnum import Bits, Integers                              # noqa: E402
    _box = lambda v: Record("Box", {"v": v})
    UNSOUND = {
        "branch_fact": lambda: [0], "field_write":
            lambda: [Record("Small", {"v": 1})],
        "recursion": lambda: [3], "raise_when": lambda: [2],
        "condition_writes": lambda: [_box(1)],
        "lent_field":
            lambda: [Record("Outer", {"a": Record("Inner", {"v": 1})})],
        "fallback": lambda: [_box(1)], "fact_ensures": lambda: [1],
        "divide": lambda: [5, 0], "wide_literal": lambda: [4294967296],
        "copy_argument": lambda: [_box(1)],
        "copy_operand": lambda: [_box(1)],
        "copy_binding": lambda: [_box(1)], "scope": lambda: [True],
        "missing_when_payload": lambda: [200],
        "merged_type": lambda: [False, [Record("Cell", {"v": 0})] * 2, []],
        "one_of_two": lambda: [[Record("Cell", {"v": 5}),
                                Record("Cell", {"v": 5})]],
        "element_bounds": lambda: [[Record("Cell", {"v": 0})], 4294967295],
        "hash_known": lambda: [5], "map_keys": lambda: [7],
        "lowest_bounds": lambda: [255],
        "task_ran": lambda: [1], "task_needs": lambda: [0],
        "held_between": lambda: [3],
        "nan_equal": lambda: [0x7FC00000],
        "nan_order": lambda: [0x7FC00000, 0], "nan_denied": lambda: [2**64 - 1],
        "nan_minus": lambda: [0x7F800000],
        "float_index": lambda: [[Record("Cell", {"v": 0})] * 4, 0x42000000],
    }
    _dir = os.path.join(ROOT, "tests", "unsound")
    # These are not the prover's to refuse: the checker does, before it.
    LOST = {"lost_local": "without consuming", "spent_local": "was moved"}
    case("every false program is run",
         {f[:-4] for f in os.listdir(_dir)} == set(UNSOUND) | set(LOST))
    for _n, _says in LOST.items():
        _d = parse(open(os.path.join(_dir, _n + ".hew"),
                        encoding="utf-8").read(), _n)
        _e = Checker(_d, _n).check()
        case(f"{_n}: is refused", len(_e) == 1 and _says in _e[0], f"{_e}")
        _r = call(Interp(_d, _n), "lies", [3])
        case(f"{_n}: traps when run", _r[0] == "error", f"{_r}")
    for _n, _args in sorted(UNSOUND.items()):
        _d = parse(open(os.path.join(_dir, _n + ".hew"),
                        encoding="utf-8").read(), _n)
        _c = Checker(_d, _n)
        case(f"{_n}: is well formed", _c.check() == [], f"{_c.errors}")
        _i = Interp(_d, _n)
        _i.room = _n != "task_ran"
        _r = call(_i, "lies", _args())
        case(f"{_n}: traps when run", _r[0] == "error", f"{_r}")
        for _how in ((Integers, Bits), (Bits,)):
            _o = [(o.kind, o.result.kind)
                  for o in hewvc.verify(_c, {"lies"}, _how)]
            case(f"{_n}: is refuted, in {_how[0].__name__.lower()}",
                 any(k == "REFUTED" for _, k in _o), f"{_o}")

    print("floats")
    sys.path.insert(0, os.path.join(ROOT, "tests"))
    import floats                                                  # noqa: E402
    floats.check(case)

    # A hash is a function and in range, and that is all a proof may have.
    for _says, _src, _want in (
            ("is in range", "ensures result <= m", "PROVED"),
            ("is a function", "ensures a == b ==> result == scatter(s, b, m)",
             "PROVED"),
            ("is any function", "ensures result == (a ^ a / 128) & m",
             "REFUTED")):
        _d = parse(f"fn f(s: u64, a: u64, b: u64, m: u32) -> u32 {_src} "
                   "uses { } { scatter(s, a, m) }", "<hash>")
        _c = Checker(_d, "<hash>")
        assert _c.check() == [], _c.errors
        _ks = {o.result.kind for o in hewvc.verify(_c, {"f"})}
        case(f"scatter {_says}: {_want}",
             _ks == {"PROVED"} if _want == "PROVED" else _want in _ks, f"{_ks}")

    for _does, _ps, _need, _t in MAP_OWES:
        for _req, _want in (("", "REFUTED"), (f"requires {_need} ", "PROVED")):
            _c = Checker(parse(f"fn f({_ps}) -> {_t} {_req}uses {{ }} "
                               f"{{ {_does} }}", "<maps>"), "<maps>")
            _c.check()
            _ks = {o.result.kind for o in hewvc.verify(_c, {"f"})}
            case(f"of maps, {_does} {'with' if _req else 'without'} what it "
                 f"owes: {_want}", _ks == {"PROVED"} if _req else _want in _ks,
                 f"{_ks}")
    _c = Checker(parse(
        "fn f(m: map<u32, u32>, k: u32, b: bool) -> map<u32, u32> "
        "requires len(m) < 100, k != 7, has(m, 7) "
        "ensures !has(result, k), len(result) > 0 uses { } "
        "{ let n = if b { keep(m, 9, 1) } else { m }; "
        "forget(if k == 3 { n } else { m }, k) }", "<maps>"), "<maps>")
    assert _c.check() == [], _c.errors
    _ks = {o.result.kind for o in hewvc.verify(_c)}
    case("of maps, whichever it was, one that is left with a key is not empty",
         _ks == {"PROVED"}, f"{_ks}")

    # And what may, of the order of records: all that an order is.
    for _claim, _need in (("j < k", "j.a < k.a"), ("j < k", "j.a == k.a, j.b < k.b"),
                          ("j < l", "j < k, k < l"), ("!(k < j)", "j < k"),
                          ("j == k", "!(j < k), !(k < j)")):
        _c = Checker(parse("type N = { a: u8, b: i32 } fn f(j: N, k: N, l: N) "
                           f"-> bool requires {_need} ensures {_claim} "
                           "uses { } { true }", "<maps>"), "<maps>")
        assert _c.check() == [], _c.errors
        _ks = [o.result.kind for o in hewvc.verify(_c) if "body" in o.kind]
        case(f"of records, where {_need}, proves: {_claim}", _ks == ["PROVED"],
             f"{_ks}")

    # What may not be believed of a map: each is false of some map, or relies
    # on there being none like it.
    for _says, _ps, _claim, _need in (
            ("forget leaves it",
             "m: map<u32, V>, k: u32",
             "has(forget(m, k), k)",
             ""),
            ("keep loses others",
             "m: map<u32, V>, k: u32, j: u32",
             "!has(keep(m, k, V { v: 1 }), j)",
             "len(m) < 5, j != k"),
            ("count always grows",
             "m: map<u32, V>, k: u32",
             "len(keep(m, k, V { v: 1 })) == len(m) + 1",
             "len(m) < 5"),
            ("a map has an order",
             "m: map<u32, V>",
             "all i in 1 .. len(m) :: keys(m)[i - 1] < keys(m)[i]",
             ""),
            ("lowest is highest",
             "m: ordered<i32, V>",
             "lowest(m) == highest(m)",
             "len(m) > 1"),
            ("nothing between",
             "m: ordered<i32, V>, k: i32",
             "key_above(m, k) == k + 1",
             "len(m) > 0, k < highest(m), k < 100"),
            ("one field of a key is all of it", "m: map<N, V>, j: N, k: N",
             "has(m, k)", "has(m, j), j.a == k.a"),
            ("less in a later field is less", "j: N, k: N", "j < k",
             "j.b < k.b"),
            ("less is less in the first field", "j: N, k: N", "j.a < k.a",
             "j < k"),
            ("the ends differ in the first field", "m: ordered<N, V>",
             "lowest(m).a < highest(m).a", "len(m) > 1"),
            ("one field of a key is what is hashed",
             "s: u64, j: N, k: N, m: u32",
             "scatter(s, j, m) == scatter(s, k, m)", "j.a == k.a"),
            ("false, of keys that are records", "m: map<N, V>, k: N", "false",
             "has(m, k), len(m) > 2, keys(m)[0].a < k.a, "
             "all q in keys(m) :: m[q].v > q.a"),
            ("same count, same map",
             "m: map<u32, V>, n: map<u32, V>",
             "m == n",
             "len(m) == len(n)"),
            ("order survives forget",
             "m: map<u32, V>, k: u32",
             "keys(m)[0] == keys(forget(m, k))[0]",
             "len(m) > 3, has(m, k)"),
            ("anything after everything",
             "m: ordered<i8, V>, k: i8",
             "false",
             "has(m, k), lowest(m) < k, k < highest(m), key_below(m, k) "
             "< key_above(m, k), len(keys(m)) > 2, all q in keys(m) :: "
             "m[q].v > 0, len(forget(m, k)) > 1, has(forget(m, k), "
             "key_above(m, k))"),
            ("false, from a map changed",
             "m: map<u8, V>, k: u8",
             "false",
             "has(m, k), len(m) > 2, keys(m)[0] != k, len(keep(m, k, V "
             "{ v: 2 })) == len(m), len(forget(forget(m, k), "
             "keys(m)[0])) >= 1, any q in keys(m) :: q != k && m[q].v "
             "== 3")):
        _d = parse(f"type V = {{ v: u32 }}\ntype N = {{ a: u8, b: i32 }}"
                   f" where a <= 9\nfn f({_ps}) -> bool "
                   + (f"requires {_need} " if _need else "")
                   + f"ensures {_claim} uses {{ clock.deadline }} {{ true }}",
                   "<maps>")
        _c = Checker(_d, "<maps>")
        assert _c.check() == [], _c.errors
        for _how in ((Integers, Bits), (Bits,)):
            _ks = [o.result.kind for o in hewvc.verify(_c, {"f"}, _how)
                   if "body" in o.kind]
            case(f"of maps, does not prove: {_says}",
                 _ks and "PROVED" not in _ks, f"{_ks}")

    # However many processes share the work, the verdicts are the same.
    _c = Checker(parse(open(os.path.join(ROOT, "examples", "cidr.hew"),
                            encoding="utf-8").read(), "cidr"), "cidr")
    _c.check()
    _one, _many = [[(o.kind, o.owner, o.line, o.result.kind, o.result.digest)
                    for o in hewvc.verify(_c, workers=_n)] for _n in (1, 3)]
    case("shared among processes, the proofs are the same ones",
         _one == _many and len(_one) > 10, f"{len(_one)} and {len(_many)}")

    # What a callee promises of what it was lent is known when that is put
    # back, which is a write and owes the `where` of what it goes into.
    _LENT = ("type C = {{ v: u32 }}\n"
             "type Two = {{ xs: list<C> }} where len(xs) == 2\n"
             "fn put(xs: &mut list<C>) -> bool\n{}    uses {{ }}\n"
             "{{ {} true }}\n"
             "fn f(t: &mut Two) -> bool uses {{ }} {{ put(t.xs) }}\n")
    for _says, _does, _want in (
            ("    ensures len(xs) == old(len(xs))\n", "", "PROVED"),
            ("", "xs = [C { v: 1 }];", "REFUTED")):
        _c = Checker(parse(_LENT.format(_says, _does), "<lent>"), "<lent>")
        assert _c.check() == [], _c.errors
        _ks = {o.result.kind for o in hewvc.verify(_c, {"f"})}
        case(f"lent back: {'promised' if _says else 'not promised'}, "
             f"so {_want}", _want in _ks and (
                 _want != "PROVED" or _ks == {"PROVED"}), f"{_ks}")

    # Two arms come to a type both of them are.
    _ARMS = ("type Low = u32 where this <= 9\n"
             "type R = {{ v: u32 }}\n"
             "type Two = list<R> where len(this) == 2\n"
             "type Way = | Here | There\n"
             "fn low(n: Low) -> u32 uses {{ }} {{ n }}\n"
             "fn two(xs: Two) -> u32 uses {{ }} {{ xs[1].v }}\n"
             "fn f(c: bool, w: Way, k: Low, n: u32, xs: Two, ys: list<R>) "
             "-> u32\n    uses {{ }} {{ {} }}\n")
    for _t, _good in (
            ("two(if c { xs } else { xs })", True),
            ("two(if c { xs } else { ys })", False),
            ("two(if c { ys } else { xs })", False),
            ("low(if c { k } else { k })", True),
            ("low(if c { k } else { n })", False),
            ("low(if c { k } else { 99 })", False),
            ("low(match w { Here => k, There => 99, })", False),
            ("low(match w { Here => k, There => k, })", True),
            ("if c { k } else { 99 }", True)):
        _c = Checker(parse(_ARMS.format(_t), "<arms>"), "<arms>")
        case(f"arms: {_t} is {'taken' if _good else 'refused'}",
             (_c.check() == []) == _good, f"{_c.errors}")

    # What a list's elements are known to be. Each claim is the whole of an
    # `ensures`; `b` holds u32s, `s` i32s, `t` a u8 and a record of u32,
    # `w` a type with a `where`. The false ones sit next to the true ones.
    _EL = ("type C = {{ v: u32 }}\ntype S = {{ v: i32 }}\n"
           "type T = {{ c: C, n: u8 }}\ntype W = {{ v: u32 }} where v <= 9\n"
           "fact under(b: list<C>, i: u32, n: u32) -> bool "
           "{{ i < len(b) && b[i].v < n }}\n"
           "fn f(b: list<C>, s: list<S>, t: list<T>, w: list<W>, "
           "x: list<u32>, n: u32) -> bool\n"
           "    ensures {}\n    uses {{ clock.deadline }} {{ true }}\n")

    def _claim(text, src=_EL, only="f"):
        """The verdicts on one claim, in each rendering: PROVED only if
           all of the function is."""
        c = Checker(parse(src.format(text), "<el>"), "<el>")
        assert c.check() == [], c.errors
        out = []
        for how in ((Integers, Bits), (Bits,)):
            ks = {o.result.kind for o in hewvc.verify(c, {only}, how)}
            out.append("PROVED" if ks == {"PROVED"} else
                       "REFUTED" if "REFUTED" in ks else "UNKNOWN")
        return out

    for _what, _verdict, _texts in (
        ("known", "PROVED", [
            "n == 0 ==> all i in 0 .. len(b) :: result == !under(b, i, n)",
            "all i in 0 .. len(b) :: result == (b[i].v <= 4294967295)",
            "all c in b :: result == (c.v >= 0)",
            "all i in 0 .. len(x) :: result == (x[i] >= 0)",
            "all i in 0 .. len(s) :: result == (s[i].v >= -2147483648)",
            "all i in 0 .. len(t) :: "
            "result == (t[i].n <= 255 && t[i].c.v >= 0)",
            "all i in 0 .. len(w) :: result == (w[i].v <= 9)",
            "all i in 0 .. len(b) :: all j in 0 .. len(t) :: "
            "result == (b[i].v >= 0 && t[j].n >= 0)"]),
        ("not claimed", "REFUTED", [
            "n == 1 ==> all i in 0 .. len(b) :: result == !under(b, i, n)",
            "all i in 0 .. len(b) :: result == (b[i].v < 4294967295)",
            "all c in b :: result == (c.v > 0)",
            "all i in 0 .. len(x) :: result == (x[i] > 0)",
            "all i in 0 .. len(s) :: result == (s[i].v >= 0)",
            "all i in 0 .. len(t) :: result == (t[i].n < 255)",
            "all i in 0 .. len(w) :: result == (w[i].v < 9)",
            "all i in 0 .. n :: result == (b[i].v >= 0)"])):
        for _text in _texts:
            _v = _claim(_text)
            case(f"an element's bounds are {_what}: {_text}",
                 _v == [_verdict] * 2, f"{_v}")
    # So a claim that only repeats the type says nothing.
    _v = [(o.kind, o.result.kind) for o in hewvc.verify((lambda c: (
        c.check(), c)[1])(Checker(parse(
            "type C = { v: u32 } fn f(b: &mut list<C>) -> bool "
            "ensures all i in 0 .. len(b) :: b[i].v >= 0 "
            "uses { clock.deadline } { true }", "<el>"), "<el>")))]
    case("an `ensures` that repeats an element's type is a tautology",
         ("postcondition non-trivial", "REFUTED") in _v, f"{_v}")

    # Where things sit after `append`: `x` last, the rest where they were.
    # Each claim is an `ensures` of one append to a list of unknown length.
    _AP = ("type C = {{ v: u32 }}\n"
           "fn f(xs: list<C>, ys: list<C>, x: C, y: C, n: u32) "
           "-> list<C>\n"
           "    requires len(xs) < 4294967295, len(ys) < 4294967295, "
           "n < len(xs)\n"
           "    ensures {0}\n    uses {{ clock.deadline }}\n"
           "{{ {1} }}\n")
    _ONE = "append(xs, x)"
    _TWO = ("if len(xs) < 4294967294 { append(append(xs, x), y) } "
            "else { append(xs, x) }")
    _ARM = "append(if x.v < 5 { xs } else { ys }, x)"
    for _what, _verdict, _texts in (
        ("known", "PROVED", [
            ("result[len(xs)] == x", _ONE),
            ("result[len(result) - 1] == x", _ONE),
            ("result[n] == xs[n]", _ONE),
            ("all i in 0 .. len(xs) :: result[i] == xs[i]", _ONE),
            ("all i in 0 .. len(xs) :: result[i].v == xs[i].v", _ONE),
            ("all i in 0 .. len(xs) :: xs[i].v < 9 ==> result[i].v < 9",
             _ONE),
            ("len(xs) < 4294967294 ==> len(result) == len(xs) + 2 "
             "&& result[len(xs)] == x && result[len(xs) + 1] == y", _TWO),
            ("all i in 0 .. len(xs) :: result[i] == xs[i]", _TWO),
            ("result[len(result) - 1] == x", _ARM),
            ("x.v < 5 ==> result[n] == xs[n]", _ARM)]),
        ("not claimed", "REFUTED", [
            ("result[0] == x", _ONE),
            ("result[len(xs)] == y", _ONE),
            ("result[len(xs) - 1] == x", _ONE),
            ("result[n] == x", _ONE),
            ("all i in 0 .. len(result) :: i > 0 ==> result[i] == xs[i - 1]",
             _ONE),
            ("all i in 0 .. len(result) :: result[i].v == x.v", _ONE),
            ("len(result) > len(xs) + 1 ==> result[len(xs)] == y", _TWO),
            ("n < len(result) ==> result[n] == xs[n]", _ARM)])):
        for _text in _texts:
            _c = Checker(parse(_AP.format(*_text), "<ap>"), "<ap>")
            assert _c.check() == [], _c.errors
            _v = []
            for _how in ((Integers, Bits), (Bits,)):
                # What fails must be the claim, and not an index in it.
                _bad = {(o.kind, o.result.kind)
                        for o in hewvc.verify(_c, {"f"}, _how)
                        if o.result.kind != "PROVED"}
                _v.append("PROVED" if not _bad else "REFUTED" if _bad == {
                    ("body satisfies its contract", "REFUTED")} else _bad)
            case(f"where `append` puts things is {_what}: {_text[0]}",
                 _v == [_verdict] * 2, f"{_v}")

    # An effect's precondition is a call's precondition like any other. It
    # used to be matched as text by the static checks, which refused true
    # programs; the prover owes it now, so `check` has to run the prover
    # or the RBAC bypass would pass.
    print("check proves")
    import io, contextlib, tempfile                                # noqa: E402
    import hew                                                     # noqa: E402

    def _check(src):
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, "x"))
            p = os.path.join(d, "x", "p.hew")
            open(p, "w", encoding="utf-8").write(src)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = hew.main(["hew", "check", p])
            return code, out.getvalue()

    _id = open(ex("identity.hew"), encoding="utf-8").read()
    _good = _id[:_id.index("// The injected route")]

    # Every tool sees the whole program, and says which file is at fault.
    for _f in ("quota", "service"):
        _out = io.StringIO()
        with contextlib.redirect_stdout(_out):
            _code = hew.main(["hew", "check",
                              os.path.join(ROOT, "examples", "mod",
                                           _f + ".hew")])
        case(f"mod/{_f}.hew passes check", _code == 0, _out.getvalue())
    with tempfile.TemporaryDirectory() as _t:
        open(os.path.join(_t, "dep.hew"), "w").write(
            "// one\n// two\nfn bad(n: u32) -> u32 { n + 1 }\n")
        open(os.path.join(_t, "app.hew"), "w").write(
            "use dep { bad }\nfn f(n: u32) -> u32 { bad(n) }\n")
        _out = io.StringIO()
        with contextlib.redirect_stdout(_out):
            _code = hew.main(["hew", "check", os.path.join(_t, "app.hew")])
    case("a fault in a dependency is reported in the dependency",
         _code == 1 and "dep.hew:3: REFUTED overflow" in _out.getvalue(),
         _out.getvalue())
    _bypass = _id[:_id.index("// Undeclared effect")]
    _r = _check(_good)
    case("the org-scoped route to authority.store passes",
         _r[0] == 0, _r[1])
    _r = _check(_bypass)
    case("the project-scoped one is refused, and named",
         _r[0] == 1 and "bulk_attach_roles calls authority.store" in _r[1]
         and "REFUTED" in _r[1], _r[1])
    _eff = ("effect store {{ put(n: u32) -> bool requires n <= 10 }}\n"
            "fn f(n: u32) -> bool requires n <= {} uses {{ store.put }} "
            "{{ store.put(n) }}\n")
    case("a stronger bound than the effect asks for is enough",
         _check(_eff.format(5))[0] == 0, _check(_eff.format(5))[1])
    case("a weaker one is not", _check(_eff.format(11))[0] == 1)
    _keep = sys.modules["z3"]
    sys.modules["z3"] = None                    # as if not installed
    try:
        _r = _check(_good)
    finally:
        sys.modules["z3"] = _keep
    case("without a solver, check fails",
         _r[0] == 1 and "nothing is proved" in _r[1], _r[1])

    # A verdict is a function of the question, not of what was asked before.
    def _verdicts(only=None):
        c = Checker(parse(open(ex("dpll.hew"), encoding="utf-8").read(),
                          "d"), "d")
        c.check()
        return [(o.owner, o.kind, o.line, o.result.kind, o.result.cost)
                for o in hewvc.verify(c, only)]
    case("asking alone or among others gives the same verdict and cost",
         _verdicts({"propagate"})
         == [o for o in _verdicts() if o[0] == "propagate"])

    # Numbers have one meaning and two renderings. Both must raise the same
    # obligations, and neither may prove what the other refutes.
    for _n in ("batch", "chan", "deadline", "loop"):
        _c = Checker(parse(open(ex(_n + ".hew"), encoding="utf-8").read(),
                           _n), _n)
        _c.check()
        _two = [[((o.owner, o.kind, o.line, o.note), o.result.kind)
                 for o in hewvc.verify(_c, None, (_how,))]
                for _how in (Integers, Bits)]
        case(f"{_n}: integers and bits agree",
             [k for k, _ in _two[0]] == [k for k, _ in _two[1]]
             and not any({a, b} == {"PROVED", "REFUTED"}
                         for (_, a), (_, b) in zip(*_two)), f"{_two}")

    # A digest is of the whole query. These two differ only deep inside a
    # long formula, and once shared one.
    def _deep(k):
        steps = "; ".join(f"if n == {i} {{ r = 1; true }} else {{ true }}"
                          for i in range(40))
        c = Checker(parse("fn f(n: u32) -> u32 ensures result <= 5 "
                          f"{{ let r = 0 + {k}; {steps}; r }}", "<d>"), "<d>")
        c.check()
        return c
    _two = [hewvc.verify(_deep(k))[-1].result for k in (2, 9)]
    case("two different queries have two digests",
         [r.kind for r in _two] == ["PROVED", "REFUTED"]
         and _two[0].digest != _two[1].digest, f"{[r.kind for r in _two]}")

    # Two renderings of one type, side by side. Sharing a solver context,
    # the second replaced the first, and `put` was found to contradict
    # itself: a contradiction proves anything, so this must not prove.
    _c = Checker(parse("""
type Cell = { v: u32 }
type Box = { cells: list<Cell> }
fn mask(c: Cell) -> u32 { c.v & 7 }
fn put(b: &mut Box, i: u32, x: u32) -> u32
    requires i < len(b.cells)
    ensures  result == 5
{ b.cells[i].v = x; x }""", "<c>"), "<c>")
    _c.check()
    _bad = [(o.owner, o.kind, o.result.kind) for o in hewvc.verify(_c)
            if o.result.kind != "PROVED"]
    case("one rendering cannot contradict the other",
         _bad == [("put", "body satisfies its contract", "REFUTED")],
         f"{_bad}")

    # A builtin over "some integer" gives back that integer's type.
    for _label, _src, _ok in [
        ("abs of an i32 is an i32",
         "fn f(n: i32) -> i32 requires n > -9, n < 9 { abs(n) - 5 }", True),
        ("min of two u32s is not a u8",
         "fn f(a: u32, b: u32) -> u8 { min(a, b) }", False),
        ("min does not mix signs",
         "fn f(a: u32, b: i32) -> u32 { min(a, b) }", False),
    ]:
        _d = parse(_src, "<n>")
        case(_label, (Checker(_d, "<n>").check() == []) == _ok,
             f"{Checker(_d, '<n>').check()}")
    _it = Interp(parse("fn f(n: i32) -> i32 { abs(n) - 5 }", "<n>"), "<n>")
    case("...at run time too", call(_it, "f", [-1]) == ("ok", -4),
         f"{call(_it, 'f', [-1])}")
    # A sum no bitvector solver finished, and a mask no integer one did.
    for _label, _src in [
        ("a sum proves", "fn f(n: u32, r: u32, d: u32) -> u32\n"
         "    requires n > 0, n <= 65535, r <= 65535, d <= (n - 1) * 65535\n"
         "    ensures result <= n * 65535\n{ r + d }"),
        ("a mask proves", "fn f(a: u32) -> u32 ensures result % 8 == 0\n"
         "{ a & 4294967288 }"),
    ]:
        _c = Checker(parse(_src, "<n>"), "<n>")
        case(_label, not _c.check() and all(
            o.result.kind == "PROVED" for o in hewvc.verify(_c)),
            f"{[(o.kind, o.result) for o in hewvc.verify(_c)]}")

    # Law 6. A short run of the fuzzer; `tests/fuzz.py` runs a long one,
    # and `--break` shows it can see what it is looking for.
    import fuzz                                                    # noqa: E402
    _holes, _tried = fuzz.fuzz(40, "suite")
    case("no falsehood proves, over random programs",
         not _holes and _tried > 30, f"{_tried} tried: {_holes[:1]}")

    # What one call rule bought: things that needed a workaround, or could
    # not be said, and now simply hold.
    print("one rule")
    for _label, _src in [
        ("a loop ended by a flag needs no flag in its measure", """
fn f(n: u32) -> u32 requires n < 100 uses { clock.deadline }
{ let i = 0; let go = true;
  while go invariant i <= n decreases n - i
  { if i < n { i = i + 1; true } else { go = false; true } }; i }"""),
        ("a measure need not be defined where the loop never runs", """
fn f(cap: u32) -> u32 requires cap < 100 uses { clock.deadline }
{ let i = 1; while i < cap invariant i >= 1 decreases cap - i
  { i = i + 1 }; i }"""),
        ("a call in a loop guard is a call", """
type C = { n: u32 } where n <= 9
fn take(c: &mut C) -> bool ensures result ==> c.n < old(c.n), c.n <= old(c.n)
{ if c.n > 0 { c.n = c.n - 1; true } else { false } }
fn f(c: &mut C) -> bool uses { clock.deadline }
{ while take(c) decreases c.n { let k = 0 }; true }"""),
        ("a handled raise is an exit like any other", """
fn g(x: u32) -> u32 ensures result == x, x <= 9 fails { Big when x > 9 }
{ if x > 9 { raise Big } else { x } }
fn f(x: u32) -> u32 ensures result <= 9
{ let y = g(x) else { Big => 0 }; y }"""),
        ("a match knows which arm it is in", """
type S = | A(u32) | B
fn f(s: S) -> u32 ensures s == B ==> result == 0
{ match s { A(n) => n, B => 0 } }"""),
    ]:
        _d = parse(_src, "<one>")
        _c = Checker(_d, "<one>")
        _e = _c.check()
        _o = [(o.owner, o.kind, o.note, o.result.kind)
              for o in hewvc.verify(_c) if o.result.kind != "PROVED"]
        case(_label, not _e and not _o, f"{_e} {_o}")
    _it = Interp(parse("""
fn f(cap: u32) -> u32 uses { clock.deadline }
{ let i = 1; while i < cap decreases cap - i { i = i + 1 }; i }""", "<m>"),
                 "<m>")
    case("...and the interpreter agrees", call(_it, "f", [0]) == ("ok", 1))
    _it = Interp(parse("fn f(a: i32, b: i32) -> i32 requires b != 0 "
                       "{ (a / b) * 100 + a % b }", "<d>"), "<d>")
    case("division is towards zero, as the prover has it",
         call(_it, "f", [-7, 2]) == ("ok", -301),
         f"{call(_it, 'f', [-7, 2])}")

# ─────────────────────────── modules and the variance law (hewmod.py)
#
# A language without a way to collaborate is a toy, and one that lets a
# collaborator break you silently is worse. The lockfile records the
# PROMISE, not just a hash: a hash says something changed, the recorded
# signature says whether the change was allowed.

print("modules")
import hewmod                                                      # noqa: E402
import tempfile, shutil                                            # noqa: E402

MOD = os.path.join(ROOT, "examples", "mod")
_d = hewmod.load(os.path.join(MOD, "service.hew"))
_names = {getattr(x, "name", None) for x in _d}
case("`use` resolves a module into one flat namespace",
     {"Quota", "room", "fits", "reserve", "admit"} <= _names, f"{_names}")
case("and the result checks as one program",
     Checker(_d, "service").check() == [], f"{Checker(_d, 'service').check()}")


def _mod(files):
    """A throwaway module tree."""
    d = tempfile.mkdtemp()
    for n, src in files.items():
        open(os.path.join(d, n), "w", encoding="utf-8").write(src)
    return d


BASE = """
type Q = { used: u32, cap: u32 } where used <= cap
fact fits(q: Q, want: u32) -> bool { want <= q.cap - q.used }
fact room(q: Q) -> u32 { q.cap - q.used }
fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }
{ q.used + want }
"""


def _commit_then(revision, base=BASE):
    """Commit `base`, revise it, and return the variance findings."""
    d = _mod({"m.hew": base})
    decls = hewmod.load(os.path.join(d, "m.hew"))
    c = Checker(decls, "m")
    assert c.check() == [], c.errors
    lock = hewmod.write_lock(os.path.join(d, "hew.lock"), decls, c.sccs())
    open(os.path.join(d, "m.hew"), "w", encoding="utf-8").write(revision)
    decls2 = hewmod.load(os.path.join(d, "m.hew"))
    c2 = Checker(decls2, "m")
    errs = c2.check()
    out = hewmod.variance(c2, decls2, lock) if not errs else [("STATIC", "", str(errs))]
    shutil.rmtree(d, ignore_errors=True)
    return out


def _breaking(findings):
    return [f for f in findings if f[0] != "ok"]


case("an unchanged revision reports nothing", _commit_then(BASE) == [])

for label, frag, rev in [
    ("a strengthened precondition", "precondition STRENGTHENED",
     BASE.replace("requires fits(q, want)", "requires fits(q, want), want > 0")),
    ("a weakened postcondition", "postcondition WEAKENED",
     BASE.replace("ensures  result <= q.cap", "ensures  result <= q.cap + 1")),
    ("a grown `fails` row", "`fails` row grew",
     BASE.replace("{ Over when want > q.cap }",
                  "{ Over when want > q.cap, Denied when true }")),
    ("a grown `uses` row", "`uses` row grew",
     BASE.replace("    fails    { Over when want > q.cap }",
                  "    uses     { clock.deadline }\n    fails    { Over when want > q.cap }")),
    # `room` is not called from specification position in this module, so
    # this compiles locally and breaks only the consumers the author
    # cannot see. That is the case the lockfile exists for.
    ("a fact becoming a fn", "fact became fn",
     BASE.replace("fact room", "fn room")),
    ("a removal", "removed",
     BASE.replace("""fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }
{ q.used + want }""", "")),
    ("a type becoming linear", "became `linear`",
     "linear " + BASE.replace("where used <= cap", "where used <= cap")
     .replace("type Q = { used: u32, cap: u32 }",
              "type Q = { used: u32, cap: u32 } discharged_by drop")
     .replace("fact fits", "fn drop(q: Q) -> bool { true }\nfact fits")
     .replace("{ q.used + want }", "{ let n = drop(q); n }")
     .replace("ensures  result <= q.cap", "")
     .replace("-> u32\n    requires fits(q, want)\n    \n",
              "-> bool\n    requires fits(q, want)\n")),
    ("a changed refinement", "refinement changed",
     BASE.replace("where used <= cap", "where used <= cap, cap > 0")),
    ("losing a body to the host", "trusted set may only shrink",
     BASE.replace("{ q.used + want }", "")),
]:
    f = _commit_then(rev)
    case(f"BREAKING: {label}",
         any(frag in m for sev, _, m in f if sev == "BREAKING"),
         f"{f}")

for label, frag, rev in [
    ("a weakened precondition", "precondition weakened",
     BASE.replace("requires fits(q, want)", "requires want <= q.cap - q.used")),
    ("a strengthened postcondition", "postcondition strengthened",
     BASE.replace("ensures  result <= q.cap",
                  "ensures  result <= q.cap, result >= q.used")),
    ("a shrunk `fails` row", "`fails` row shrank",
     BASE.replace("    fails    { Over when want > q.cap }", "")),
    ("a fn becoming a fact", "fn became fact",
     BASE.replace("""fn take(q: Q, want: u32) -> u32
    requires fits(q, want)
    ensures  result <= q.cap
    fails    { Over when want > q.cap }""",
                  """fact take(q: Q, want: u32) -> u32
    ensures  result <= q.cap""")),
]:
    f = _commit_then(rev)
    case(f"allowed: {label}",
         any(frag in m for _, _, m in f) and not _breaking(f), f"{f}")

# the lock is a promise, so it must be byte-identical for the same source
_d1 = _mod({"m.hew": BASE})
_x = hewmod.load(os.path.join(_d1, "m.hew"))
_c = Checker(_x, "m"); _c.check()
_a = hewmod.snapshot(_x, _c.sccs())
_b = hewmod.snapshot(hewmod.load(os.path.join(_d1, "m.hew")), _c.sccs())
case("the lockfile is deterministic for identical source", _a == _b)
case("and it records the promise, not only a digest",
     all("signature" in v and "requires" in v["signature"]
         for k, v in _a.items() if k == "take"), f"{_a.get('take')}")
shutil.rmtree(_d1, ignore_errors=True)

# rig 11: a measure is private only inside a singleton component
_rec = """
fn a(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { b(n - 1) } }
fn b(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { a(n - 1) } }
"""
_f = _commit_then(_rec.replace("fn a(n: u32) -> u32 decreases n",
                               "fn a(n: u32) -> u32 decreases n + 0"), _rec)
case("BREAKING: a measure changed inside a multi-member component",
     any("multi-member component" in m for sev, _, m in _f if sev == "BREAKING"),
     f"{_f}")

_single = """
fn down(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { down(n - 1) } }
"""
_f = _commit_then(_single.replace("decreases n\n", "decreases n + 0\n"), _single)
case("allowed: a measure changed inside a singleton component",
     not _breaking(_f), f"{_f}")

# ── names are a local view, which is what makes an ecosystem possible
ALPHA = ("type Budget = { left: u32 }\n"
         "fact fits(b: Budget, want: u32) -> bool { want <= b.left }\n")
BETA = ("type Slot = { free: u32 }\n"
        "fact fits(s: Slot, want: u32) -> bool { want <= s.free }\n")
APP = ("use alpha { Budget, fits as fits_budget }\n"
       "use beta  { Slot,   fits as fits_slot }\n"
       "fn both(b: Budget, s: Slot, want: u32) -> bool\n"
       "    requires fits_budget(b, want), fits_slot(s, want)\n"
       "{ fits_budget(b, want) && fits_slot(s, want) }\n")

d = _mod({"alpha.hew": ALPHA, "beta.hew": BETA, "app.hew": APP})
_x = hewmod.load(os.path.join(d, "app.hew"))
_n = sorted(getattr(y, "name", "") for y in _x)
case("two libraries exporting the same name are both usable",
     Checker(_x, "app").check() == [], f"{Checker(_x, 'app').check()}")
case("...disambiguated canonically, and only where they clash",
     "alpha$fits" in _n and "beta$fits" in _n and "Budget" in _n, f"{_n}")

# A clash renames the declaration, and only what refers to it. A local of
# the same name is the local: renaming it too put a name in the body that
# nothing declared, so whether a module checked depended on who else was
# in the program.
SHADOW = ("type Box = { size: u32 } where size <= 9\n"
          "type Opt = | No | Yes(u32)\n"
          "fn size() -> u32 uses { } { 9 }\n"
          "fact small(size: u32) -> bool { size < 5 }\n"
          "fn by_let() -> u32 uses { } { let size = 4; size }\n"
          "fn by_arm(o: Opt) -> u32 uses { }\n"
          "{ match o { No => 0, Yes(size) => size } }\n"
          "fn by_all(b: list<Box>) -> bool\n"
          "    requires all size in b :: size.size <= 3\n"
          "    uses { clock.deadline } { true }\n"
          "fn by_call() -> u32 uses { } { let size = size(); size }\n")
d2 = _mod({"lib.hew": SHADOW, "app.hew":
           "use lib { small, by_let, by_call, by_arm, by_all, Opt }\n"
           "fn size() -> u32 uses { } { 1 }\n"
           "fn go() -> u32 uses { }\n"
           "{ if small(3) { by_let() + by_call() + size() } else { 0 } }\n"})
_s = hewmod.load(os.path.join(d2, "app.hew"))
case("a local is not renamed with the declaration it shadows",
     Checker(_s, "app").check() == [], f"{Checker(_s, 'app').check()}")
case("...and the call still reaches the declaration",
     call(Interp(_s, "app"), "by_call", []) == ("ok", 9)
     and call(Interp(_s, "app"), "go", []) == ("ok", 14),
     f"{call(Interp(_s), 'go', [])}")
shutil.rmtree(d2, ignore_errors=True)

# A constructor belongs to its type, so two modules may each have an
# `Other`. They were left bare, and whichever was declared last was both.
VARS = {"a.hew": "type K = | Art(u32) | Other\n"
                 "fn ka(n: u32) -> K uses { } { if n < 1 { Other } else { Art(n) } }\n"
                 "fn va(k: K) -> u32 uses { } { match k { Art(n) => n, Other => 10 } }\n",
        "b.hew": "type R = | Other(u32) | Lead\n"
                 "fn rb() -> R uses { } { Other(7) }\n"
                 "fn vb(r: R) -> u32 uses { } { match r { Other(n) => n, Lead => 20 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { ka, va }\nuse b { R, rb, vb }\n"
           "fn go() -> u32 uses { }\n"
           "{ va(ka(0)) + vb(rb()) + vb(Other(1)) + vb(Lead) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("two modules may have a constructor of the same name",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 38),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { K, ka, va }\nuse b { R, rb, vb }\n"
           "fn go() -> u32 uses { } { va(Other) }\n"})
try:
    hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
except hewmod.ModuleError as e:
    _why = str(e)
case("...but one that could be either is refused",
     "constructor of two" in _why, _why)
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { ka, va }\nuse b { rb, vb }\n"
           "fn go() -> u32 uses { } { vb(Other(1)) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("...and one whose type was not imported is nobody's",
     Checker(_v, "app").check() != [])
shutil.rmtree(d2, ignore_errors=True)

# `Short(x)` builds a refined integer in one module and is a sum's in the
# next. The second captured the first.
VARS = {"a.hew": "type Short = i32 where this >= -9, this <= 9\n"
                 "fn sa(n: bool) -> i32 uses { } { Short(if n { 3 } else { 4 }) }\n",
        "b.hew": "type R = | Short | Long(u32)\n"
                 "fn rb(n: u32) -> R uses { } { if n < 1 { Short } else { Long(n) } }\n"
                 "fn vb(r: R) -> i32 uses { } { match r { Short => 20, Long(n) => 30 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { sa }\nuse b { R, rb, vb }\n"
           "fn go() -> i32 uses { }\n"
           "{ sa(true) + vb(rb(0)) + vb(Short) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("a constructor does not capture another module's type",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 43),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)
d2 = _mod({**VARS, "app.hew":
           "use a { Short, sa }\nuse b { R, rb, vb }\n"
           "fn go() -> i32 uses { } { vb(Short) }\n"})
try:
    hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
except hewmod.ModuleError as e:
    _why = str(e)
case("...and a name that could be either is refused",
     "both a constructor" in _why, _why)
shutil.rmtree(d2, ignore_errors=True)

# A name somebody else declares is nobody's until it is imported. It used to
# reach whichever declaration had kept its bare name: `deep` found c's `far`,
# until the root had a `far` of its own and `deep` called that instead.
VARS = {"c.hew": "fn far() -> u32 uses { } { 3 }\n",
        "b.hew": "use c { far }\nfn deep() -> u32 uses { } { far() }\n"}
APP = "use b { deep }\nfn far() -> u32 uses { } { 4 }\n" \
      "fn go() -> u32 uses { } { deep() }\n"
d2 = _mod({**VARS, "app.hew": APP})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("an import is the importer's, whatever the root declares",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 3))
shutil.rmtree(d2, ignore_errors=True)
for _what, _b in (("function", "use c { near }\nfn deep() -> u32 uses { } { far() }\n"),
                  ("type", "use c { near }\nfn deep() -> u32 uses { } { let t: Tiny = near(); t }\n")):
    d2 = _mod({"c.hew": VARS["c.hew"] + "type Tiny = u32 where this <= 9\n"
                        "fn near() -> Tiny uses { } { Tiny(1) }\n",
               "b.hew": _b, "app.hew": APP})
    try:
        hewmod.load(os.path.join(d2, "app.hew")); _why = "loaded"
    except hewmod.ModuleError as e:
        _why = str(e)
    case(f"...and a {_what} not imported is refused",
         "and not imported" in _why, _why)
    shutil.rmtree(d2, ignore_errors=True)

# What a constructor holds is renamed with everything else.
VARS = {"a.hew": "type P = { n: u32 }\nfn pa() -> u32 uses { } { P { n: 1 }.n }\n",
        "b.hew": "type P = { n: u32, k: u32 }\ntype O = | One(P) | None\n"
                 "fn ob() -> O uses { } { One(P { n: 2, k: 3 }) }\n"
                 "fn vb(o: O) -> u32 uses { }\n"
                 "{ match o { One(p) => p.n + p.k, None => 0 } }\n"}
d2 = _mod({**VARS, "app.hew":
           "use a { pa }\nuse b { ob, vb }\n"
           "fn go() -> u32 uses { } { pa() + vb(ob()) }\n"})
_v = hewmod.load(os.path.join(d2, "app.hew"))
case("a constructor's payload follows a type two modules both name",
     Checker(_v, "app").check() == []
     and call(Interp(_v, "app"), "go", []) == ("ok", 6),
     f"{Checker(_v, 'app').check()}")
shutil.rmtree(d2, ignore_errors=True)

# THE property: a dependency adding a declaration must not break a
# consumer. With a wildcard import it would, which is the argument
# against wildcards — the variance law says additions are safe.
open(os.path.join(d, "alpha.hew"), "a", encoding="utf-8").write(
    "\nfact both(b: Budget) -> bool { b.left > 0 }\n")
_x2 = hewmod.load(os.path.join(d, "app.hew"))
case("a dependency adding a name the consumer already uses is NOT breaking",
     Checker(_x2, "app").check() == [], f"{Checker(_x2, 'app').check()}")

for label, frag, files in [
    ("importing two clashing names without renaming", "already bound here",
     {"alpha.hew": ALPHA, "beta.hew": BETA,
      "b.hew": "use alpha { fits }\nuse beta { fits }\n"
               "fn f(n: u32) -> u32 { n }\n"}),
    ("importing something the dependency does not export", "declares no",
     {"alpha.hew": ALPHA,
      "b.hew": "use alpha { nosuch }\nfn f(n: u32) -> u32 { n }\n"}),
    ("a module that does not exist", "no module",
     {"b.hew": "use nowhere { f }\nfn f(n: u32) -> u32 { n }\n"}),
]:
    dd = _mod(files)
    try:
        hewmod.load(os.path.join(dd, "b.hew"))
        case(f"rejected: {label}", False, "accepted")
    except hewmod.ModuleError as e:
        case(f"rejected: {label}", frag in str(e), str(e))
    shutil.rmtree(dd, ignore_errors=True)

case("an empty import list is refused at the parse",
     _parse_fails("use alpha { }", "imports nothing"))

# the lock records what you depend on, so a revision's blast radius is
# computable rather than "everything that said `use`"
_lk = hewmod.write_lock(os.path.join(d, "hew.lock"),
                        hewmod.load(os.path.join(d, "app.hew")),
                        None, os.path.join(d, "app.hew"))
case("the lockfile records the dependency edges by name",
     _lk["imports"]["app"]["alpha"] == ["Budget", "fits"]
     and _lk["imports"]["app"]["beta"] == ["Slot", "fits"],
     f"{_lk.get('imports')}")
shutil.rmtree(d, ignore_errors=True)

# ───────────────────────────────────────────────────────────── summary

# ── the standard library
import subprocess as _sp                                             # noqa: E402
import tempfile as _tf                                               # noqa: E402
import hewc as _hc                                                   # noqa: E402
_HEW = os.path.join(ROOT, "interpreter", "hew.py")
_g = _sp.run([sys.executable, os.path.join(ROOT, "tools", "library.py"),
              "--check"], text=True, capture_output=True)
case("docs/LIBRARY.md is what std/ says", _g.returncode == 0, _g.stdout)
_g = _sp.run([sys.executable, _HEW, "check",
              os.path.join(ROOT, "std", "bytes.hew")], text=True,
             capture_output=True)
case("std/bytes is proved", _g.returncode == 0, _g.stdout)
with _tf.TemporaryDirectory() as _t:
    _p = os.path.join(_t, "p.hew")
    with open(_p, "w") as _f:
        _f.write("""use io { Byte, write }
use bytes { read_all, le16, le32, put_le32, put_number, put_byte, inside }
fn main() -> u8 uses { io.read, io.write, clock.deadline }
{ let input = read_all(); let xs = input.bytes; let out: list<Byte> = [];
  if inside(0, 8, len(xs)) {
      put_number(out, le32(xs, 0), 1); put_byte(out, 32);
      put_number(out, le16(xs, 4), 3); put_byte(out, 32);
      put_number(out, 18446744073709551615, 20); put_byte(out, 32);
      put_number(out, 0, 0); put_byte(out, 32);
      put_le32(out, le32(xs, 4)) };
  write(out, 0, len(out)); if input.whole { 0 } else { 1 } }""")
    # A whole file is not copied to give its bytes a name.
    _c = _hc.compile_c(_p, "main")
    case("a field read for the last time is moved, not copied",
         "_copy(&v_xs" not in _c, "")
    _hc.build(_p, "main", os.path.join(_t, "p"))
    for _in in (b"\0" * 8, b"\xff" * 8, bytes(range(1, 9))):
        _a, _b = (int.from_bytes(_in[:4], "little"),
                  int.from_bytes(_in[4:6], "little"))
        _want = b"%d %03d 18446744073709551615 0 " % (_a, _b) + _in[4:]
        for _how, _cmd in (("compiled", [os.path.join(_t, "p")]),
                           ("interpreted", [sys.executable, _HEW, "run", _p,
                                            "main"])):
            _g = _sp.run(_cmd, input=_in, capture_output=True)
            case(f"std/bytes, {_how}, on {_in.hex()}",
                 _g.returncode == 0 and _g.stdout == _want, str(_g.stdout))

# ── a choice on loaded data that feeds an index stays a branch
_src = """type C = { v: u32 }
fn pick(xs: list<C>, k: u32, x: u32) -> u32 requires k < len(xs)
    ensures result <= k uses { } { if xs[k].v < x { k } else { 0 } }
fn go(xs: list<C>, x: u32) -> u32 requires len(xs) >= 1 uses { }
{ let k = pick(xs, 0, x); %s }"""
import hewc as _hewc                                                 # noqa: E402
for _use, _n in (("xs[k].v", 1), ("k", 0)):
    _d = parse(_src % _use, "steer.hew")
    _c = Checker(_d, "steer.hew")
    _c.check()
    _got = len(_hewc.Emitter(_d, _c, "steer.hew").steers)
    case(f"a choice returned to a caller is steered: {_use}", _got == _n,
         str(_got))

# ── neighbouring bytes put together are one load, the low bytes of a number
# appended are one store, and neither changes an answer
def _together():
    rec, one = "type B = { b: u8 }\n", "xs[at + %d].b"
    head = """fn get(xs: list<%s>, at: u32) -> u64
    requires at <= len(xs), len(xs) - at >= 9 uses { } { %s }
"""
    le = "let a: u64 = xs[at].b; let b: u64 = xs[at + 1].b; "
    for label, elem, body, want in (
            ("two", "B", le + "b * 256 + a", "hew_le16("),
            ("the other way round", "B", le + "a * 256 + b",
             "hew_be16("),
            ("bare bytes, from 3 on", "u8", "let a: u64 = xs[at + 3]; "
             "let b: u64 = xs[at + 4]; a + 256 * b", "at + p_at + 3)"),
            ("eight, by way of four", "B",
             "let a: u64 = four(xs, at + 1); let b: u64 = four(xs, at + 5); "
             "b * 4294967296 + a", "hew_le64("),
            ("a gap", "B", "let a: u32 = xs[at].b; "
             "let b: u32 = xs[at + 2].b; b * 256 + a", None),
            ("three", "B", le + "let c: u64 = xs[at + 2].b; "
             "c * 65536 + b * 256 + a", None),
            ("a wrong weight", "B", le + "b * 255 + a", None),
            ("one twice", "B", le + "b * 256 + a + a", None),
            ("something added", "B", le + "b * 256 + a + 1", None)):
        src = rec + head % (elem, body)
        if "four" in body:
            src += """fn four(xs: list<B>, at: u32) -> u32
    requires at <= len(xs), len(xs) - at >= 4 uses { }
{ let a: u32 = xs[at].b; let b: u32 = xs[at + 1].b;
  let c: u32 = xs[at + 2].b; let d: u32 = xs[at + 3].b;
  d * 16777216 + c * 65536 + b * 256 + a }
"""
        src += """fn go(seed: u32, at: u32) -> u64
    requires at <= 11 uses { clock.deadline }
{ let xs: list<%s> = [];
  while len(xs) < 20 invariant len(xs) <= 20 decreases 20 - len(xs)
  { xs = append(xs, %s) }; get(xs, at) }
type Oct = u8 where this <= 255
""" % (elem, "B { b: %s }" % _oct if elem == "B" else _oct)
        _both(f"bytes together: {label}", src, want,
              [(n, at) for n in (1, 2, 3) for at in (0, 1, 7, 11)])
    loop = """use io { Byte }
use bytes { put_byte }
type Oct = u8 where this <= 255
fn low(out: &mut list<Byte>, v: %s, n: u32) -> bool
    requires n <= 12, len(out) <= 100
    ensures len(out) <= old(len(out)) + 13 uses { clock.deadline }
{ let rest = v; let left = n;
  while left > 0
    invariant left <= n, n <= 12, old(len(out)) <= 100,
              len(out) == old(len(out)) + (n - left) decreases left
  { out = append(out, Byte { b: Oct(%s) }); %s };
  put_byte(out, Oct(rest %% 256)); true }
fn go(v: u64, n: u32) -> list<Byte> requires n <= 12 uses { clock.deadline }
{ let out: list<Byte> = []; low(out, %s, n); low(out, %s, 12 - n);
  low(out, 5, n); out }
"""
    down, wide = "rest = rest / 256; left = left - 1", ("v", "v")
    some = "type Half = u32 where this <= 4294967295\n"
    half = ("Half(v % 4294967296)",) * 2
    for label, parts, want in (
            ("eight at most", ("u64", "rest % 256", down, *wide),
             "hew_put64("),
            ("counted first", ("u64", "rest % 256",
                               "left = left - 1; rest = rest / 256", *wide),
             "hew_put64("),
            ("from a u32", ("u32", "rest % 256", down, *half), "hew_put64("),
            ("not the low byte", ("u64", "rest % 255", down, *wide), None),
            ("not a byte down", ("u64", "rest % 256",
                                 "rest = rest / 128; left = left - 1", *wide),
             None)):
        _both(f"bytes appended: {label}", loop % parts + some, want,
              [(v, n) for v in (0, 1, 255, 0x1122334455667788, 2 ** 64 - 1)
               for n in (0, 1, 7, 8, 9, 12)])


_oct = "Oct(scatter(seed, len(xs), 255))"


def _both(label, src, want, args):
    """Proved, with `want` in its C or neither idiom at all, and the same
       compiled as interpreted."""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        code = c[c.index("static uint64_t f") if "static uint64_t f" in c
                 else c.index("static bool f"):]
        case(label, want in code if want else
             "= hew_le" not in code and "= hew_be" not in code
             and "hew_put64(" not in code, "")
        _sp.run(_hc.CC + ["-x", "c", "-", "-o", b, "-lm"], input=c, text=True,
                check=True)
        it, bad = Interp(_hc.program(p)[0], p), []
        for a in args:
            out = _sp.run([b, *map(str, a)], capture_output=True, text=True)
            say = it.call("go", list(a))
            if isinstance(say, list):
                got = [int(x) for x in re.findall(r"b: (\d+)", out.stdout)]
                say = [x.fields["b"] for x in say]
            else:
                got = int(out.stdout.split("=")[1]) if out.stdout else None
            if got != say:
                bad.append((a, got, say, out.stderr))
        case(f"{label}: compiled as interpreted", not bad, str(bad[:2]))


_together()


def _numbers():
    """std's `put_number`, with Python's."""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write("""use io { Byte }
use bytes { put_number, put_byte }
fn go(ns: list<u64>, width: u32) -> list<Byte>
    requires len(ns) <= 1000, width <= 20 uses { clock.deadline }
{ let out: list<Byte> = []; let i = 0;
  while i < len(ns)
    invariant i <= len(ns), len(ns) <= 1000, width <= 20, len(out) <= i * 21
    decreases len(ns) - i
  { put_number(out, ns[i], width); put_byte(out, 32); i = i + 1 }; out }
""")
        _hc.build(p, "go", b)
        near = sorted({n for d in range(20) for k in (1, 2, 9)
                       for n in (k * 10 ** d - 1, k * 10 ** d, k * 10 ** d + 1)
                       if n < 2 ** 64} | {2 ** 64 - 1, 12345678901234567890}
                      | {7 ** k for k in range(22)})
        it = Interp(_hc.program(p)[0], p)
        for w in range(21):
            want = "".join(f"{n:0{w}d} " for n in near)
            o = _sp.run([b, str(near), str(w)],
                        capture_output=True, text=True)
            got = "".join(chr(int(x)) for x in
                          re.findall(r"b: (\d+)", o.stdout))
            case(f"put_number, {w} wide, compiled", got == want,
                 got[:200] + o.stderr)
            if w in (0, 9, 20):         # which is slow, so a few
                few = near[w % 7::7]
                say = "".join(chr(x.fields["b"]) for x in
                              it.call("go", [few, w]))
                case(f"put_number, {w} wide, interpreted",
                     say == "".join(f"{n:0{w}d} " for n in few), say[:200])

        # Its digits are not in its contract, and there are few enough to try.
        with open(p, "w") as f:
            f.write("""use bytes { eight_digits }
fn go(n: u32) -> u32 requires n <= 100000000 uses { clock.deadline }
{ let v = 0; let wrong = 0;
  while v < n invariant v <= n, n <= 100000000, wrong <= v decreases n - v
  { let x = eight_digits(v); let y: u64 = 0; let r = v; let k = 0;
    while k < 8 invariant k <= 8, r <= 99999999 decreases 8 - k
    { y = y % 72057594037927936 * 256 + (48 + r % 10); r = r / 10; k = k + 1 };
    if x != y { wrong = wrong + 1 }; v = v + 1 }; wrong }
""")
        _hc.build(p, "go", b)
        o = _sp.run([b, "100000000"], capture_output=True, text=True).stdout
        case("eight_digits is right for all hundred million",
             o == "go(100000000) = 0\n", o)


_numbers()

# ── a large record is kept in one piece, or each call it is lent to costs a
# copy of all of it
def _whole():
    src = """type C = { v: u32 }
type Big = { xs: list<C>, %s }
fn step(b: &mut Big, i: u32) -> bool requires len(b.xs) == 4
    ensures len(b.xs) == 4 uses { } { %s; b.xs[i %% 4].v = i; true }
fn go(n: u32) -> u32 uses { clock.deadline }
{ let z = C { v: 0 }; let ys = [z, z, z, z]; let b = Big { xs: ys, %s }; let i = 0;
  while i < n invariant i <= n, len(b.xs) == 4 decreases n - i
  { step(b, i); i = i + 1 };
  %s }"""
    fs = [f"f{i}" for i in range(40)]
    src %= (", ".join(f"{f}: u32" for f in fs),
            "; ".join(f"b.{f} = b.{f} ^ i" for f in fs),
            ", ".join(f"{f}: {i}" for i, f in enumerate(fs)),
            " ^ ".join(["b.xs[1].v"] + [f"b.{f}" for f in fs]))
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        case("a record is kept in one piece, if it is large",
             re.search(r"HEW_WHOLE\(v_b_\d+\)", c) is not None
             and re.search(r"HEW_WHOLE\(v_ys_\d+\)", c) is None, "")
        say = Interp(_hc.program(p)[0], p).call("go", [9])
        for split in ("128", "0", "1000000"):
            _sp.run(_hc.CC + [f"-DHEW_SPLIT={split}", "-x", "c", "-", "-o", b,
                              "-lm"], input=c, text=True, check=True)
            o = _sp.run([b, "9"], capture_output=True, text=True).stdout
            case(f"and the answer is the same, over {split}",
                 o == f"go(9) = {say}\n", o)


_whole()

# ── a choice between neighbours that leads to the next is fetched for, and
# is no branch
def _strides():
    src = """type C = { v: u32 }
fn made(n: u32, seed: u64) -> list<C> requires n <= 1000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<C> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, C { v: scatter(seed, len(xs), 7) }) }; xs }
fn go(n: u32, seed: u64) -> u32 requires n >= 1, n <= 1000
    uses { clock.deadline }
{ let xs = made(n, seed); let i = 0; let h: u32 = 0;
  while %s < len(xs) invariant i < len(xs) decreases len(xs) - i
  { let l = %s; let k = if %s;
    i = %s; h = (h %% 65521 * 3 + xs[k].v %% 8 + k) %% 65521 }; h }"""
    less = "l + 1 < len(xs) && xs[l + 1].v < xs[l].v { l + 1 } else { l }"
    more = "l + 1 >= len(xs) || xs[l].v <= xs[l + 1].v { l } else { 1 + l }"
    for label, line, pick, to, want in (
            ("the lesser", "2 * i + 1", less, "k", 1),
            ("the other way up", "2 * i + 1", more, "k", 1),
            ("three apart", "i * 3 + 1", less, "k", 1),
            ("no multiple", "i + 1", less, "k", 0),
            ("it does not go round", "2 * i + 1", less, "l", 0),
            ("not neighbours in the test", "2 * i + 1",
             "l + 1 < len(xs) && xs[l + 1].v < xs[i].v { l + 1 } else { l }",
             "k", 0),
            ("a different neighbour", "2 * i + 1",
             "l + 2 < len(xs) && xs[l + 1].v < xs[l].v { l + 2 } else { l }",
             "k", 0)):
        with _tf.TemporaryDirectory() as t:
            p = os.path.join(t, "p.hew")
            with open(p, "w") as f:
                f.write(src % (line, line, pick, to))
            d, c = _hewc.program(p)
            got = len(_hewc.Emitter(d, c, p).strides)
            case(f"neighbours: {label}", got == want, str(got))
            if want:
                case(f"neighbours: {label}, proved", not [
                    o for o in hewvc.verify(c) if o.result.kind != "PROVED"])
            _sp.run(_hewc.CC + ["-x", "c", "-", "-o", os.path.join(t, "p")],
                    check=True, text=True, input=_hewc.emit(d, c, p, "go"))
            for n in (1, 2, 3, 4, 7, 100):
                for seed in (1, 2, 3):
                    out = _sp.run([os.path.join(t, "p"), str(n), str(seed)],
                                  capture_output=True, text=True)
                    say = Interp(d, p).call("go", [n, seed])
                    if out.stdout != f"go({n}, {seed}) = {say}\n":
                        case(f"neighbours, compiled: {label}, {n} {seed}",
                             False, f"{out.stdout}{out.stderr} not {say}")
                        break


_strides()


# ── a value that is replaced is given back then, not when the function ends
def _replaced():
    src = """use io { Byte }
fn made(n: u32) -> list<Byte> requires n <= 50000000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<Byte> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, Byte { b: 7 }) }; xs }
fn go(n: u32) -> u32 requires n <= 50000000 uses { clock.deadline }
{ let xs = made(n); let a = len(xs); xs = made(1);
  let ys = made(n); let b = len(ys); ys = made(2);
  if a == b { len(xs) + len(ys) } else { 0 } }"""
    with _tf.TemporaryDirectory() as t:
        p = os.path.join(t, "p.hew")
        with open(p, "w") as f:
            f.write(src)
        _hc.build(p, "go", os.path.join(t, "p"))
        # Room for one of the two, which is 64 MB once it has doubled.
        o = _sp.run(["sh", "-c", 'ulimit -v 110000; exec "$0" 50000000',
                     os.path.join(t, "p")], capture_output=True, text=True)
        case("a list that is replaced is given back at once",
             o.stdout == "go(50000000) = 3\n", o.stdout + o.stderr)


_replaced()

# ── what a program held when it held the most, by the line that asked for it
def _held():
    src = """use io { Byte, read }
fn made(n: u32) -> list<Byte> requires n <= 50000000
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<Byte> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, Byte { b: 7 }) }; xs }
fn main() -> u8 uses { io.read, clock.deadline }
{ let small = made(1000000);
  let in: list<Byte> = [];
  read(in, 30000000);
  let big = made(20000000);
  let n = len(big);
  big = made(5);
  if len(small) + len(big) + n + len(in) == 21000008 { 0 } else { 1 } }"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src.replace("let in:", "let got:").replace("read(in", "read(got")
                    .replace("len(in)", "len(got)"))
        _hc.build(p, "main", b, ["-DHEW_MEMORY"])
        o = _sp.run([b], input=b"abc", capture_output=True)
        said = o.stderr.decode()
        rows = {(w[-2], w[-1]): (float(w[0]), float(w[1]), int(w[2])) for w in
                (x.split() for x in said.splitlines()[2:])}
        case("memory by line: the program is not changed by it",
             (o.returncode, o.stdout) == (0, b""), str(o))
        # The small, the large, and the one about to take the large one's place.
        lists = rows.get(("p.hew:6", "made"), (0, 0, 0))
        case("memory by line: what was held at the peak, and what was touched",
             lists[2] == 3 and 19 < lists[0] < 21 and 31 < lists[1] < 34, said)
        case("memory by line: a read is by who called it, and room is not use",
             not any(w == "read" for _, w in rows) and "of 6" in said.split("\n")[0],
             said)
        c = _hc.compile_c(p, "main")
        plain = [_sp.run(_hc.CC + ["-S", "-x", "c", "-", "-o", "-"], text=True,
                         input=x, capture_output=True).stdout
                 for x in (c, re.sub(r"\n *HEW_FOR\(\"[^\n]*", "", c))]
        case("memory by line: nothing is left of it in an ordinary build",
             "HEW_FOR(\"" in c and plain[0] == plain[1] != "", "")


_held()

# ── what no running code reads is not in the compiled program
def _unread():
    import hewdead
    head = """type N = { v: u32 }
type R = { a: u32, b: u32 }
fn bump(n: &mut N) -> u32 requires n.v < 50 ensures n.v == old(n.v) + 1
{ n.v = n.v + 1; n.v }
fn second(a: u32, b: u32) -> u32 { b }
fn mark(xs: &mut list<N>, i: u32, v: u32) -> bool requires i < len(xs)
    ensures len(xs) == old(len(xs)) { xs[i].v = v; true }
fn go(x: u32, y: u32) -> u32 requires x < 9, y < 9 uses { clock.deadline }
{ let n = N { v: x }; let xs = [N { v: 1 }, N { v: 2 }]; """
    # What is asked for, and what the C must say or must not.
    cases = {
        "a field": ("let r = R { a: x, b: y }; r.b", None, "m_a"),
        "a field that takes doing something": (
            "let r = R { a: bump(n), b: y }; r.b * 100 + n.v", "_bump", None),
        "an argument that does": (
            "let k = second(bump(n), y); k % 10 * 100 + n.v % 100", "_bump", None),
        "a variable that does": (
            "let k = bump(n); let k2 = bump(n); n.v", "_bump", None),
        "a write that nobody reads": (
            "let r = R { a: x, b: y }; r.a = 7; r.b", None, "m_a"),
        "a write through what is lent": (
            "let m = mark(xs, 1, y); xs[0].v % 10 * 100 + xs[1].v % 10", "_mark", None),
        "a copy that is written": (
            "let r = R { a: x, b: y }; let q = r; q.a = 7; "
            "r.a * 100 + q.a", "m_a", "m_b"),
        "both arms": (
            "let r = R { a: x, b: y }; "
            "if x < y { let t = bump(n); r = R { a: 1, b: 2 }; true } "
            "else { r.a = 3; true }; r.b * 100 + n.v", "_bump", "m_a"),
        "the same name elsewhere": (
            "let v = 0; let i = 0; while i < x + 1 invariant i <= x + 1, "
            "v <= 9 * i decreases 9 - i { v = v + y; i = i + 1 }; v",
            None, "bump"),
        "a comparison of all of it": (
            "let r = R { a: x, b: y }; let q = R { a: 1, b: y }; "
            "if r == q { 1 } else { 0 }", "m_a", None)}
    with _tf.TemporaryDirectory() as t:
        for i, (what, (body, has, lacks)) in enumerate(cases.items()):
            f, b = os.path.join(t, f"{i}.hew"), os.path.join(t, f"{i}")
            with open(f, "w") as h:
                h.write(head + body + " }\n")
            try:
                c = _hc.compile_c(f, "go")
                _hc.build(f, "go", b)
            except _hc.Refused as e:
                case(f"never read: {what}", False, str(e))
                continue
            decls, _ = _hc.program(f)
            said = [(_sp.run([b, str(x), str(y)], text=True, timeout=10,
                             capture_output=True).stdout.strip(),
                     f"go({x}, {y}) = "
                     f"{Interp(decls, f).call('go', [x, y])}")
                    for x, y in ((0, 0), (1, 5), (8, 3), (4, 4))]
            case(f"never read: {what}",
                 all(g == w for g, w in said) and (has is None or has in c)
                 and (lacks is None or lacks not in c), f"{said}")
    f = os.path.join(_HERE, "benchmarks/vacid/heapsort.hew")
    decls, c = _hc.program(f)
    why = []
    out, _ = hewdead.prune(decls, c, f, "main", why)
    left = {f"{d.name}.{x.name}" for d in out if isinstance(d, _TD)
            for x in d.fields}
    case("never read: which item is which, that only the proof of a heap asks",
         not why and "Item.v" in left and not left & {
             "Item.id", "Heap.at", "Moved.from", "Moved.to"}, f"{why} {left}")


_HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_unread()

# ── a list of a length that its type gives is in the record that has it
def _flat():
    src = """type F = { v: i32 }
type V = { x: list<F> } where len(x) == 3
type M = { r: list<V>, tag: u32 } where len(r) == 2
type G = { x: list<F> } where len(x) == 3
type Three = list<F> where len(this) == 3
type H = { x: Three }
type B = { x: list<F>, y: list<F> } where len(x) == 3, len(y) >= 1
fn put(xs: &mut list<F>, i: u32, v: i32) -> bool requires i < len(xs)
    ensures len(xs) == old(len(xs)) { xs[i].v = v; true }
fn swapped(v: V) -> V { V { x: [v.x[2], v.x[1], v.x[0]] } }
fn sum3(xs: list<F>) -> i64 requires len(xs) == 3
{ let a: i64 = xs[0].v; let b: i64 = xs[1].v; let c: i64 = xs[2].v; a * 100 + b * 10 + c }
fn fresh(a: i32) -> list<F> ensures len(result) == 3 { [F { v: a }, F { v: 8 }, F { v: 9 }] }
fn reset(xs: &mut list<F>) -> bool ensures len(xs) == 3 { xs = fresh(7); true }
fn again(xs: &mut list<F>) -> bool ensures len(xs) == 3 { reset(xs) }
fn wide(v: V, w: &mut V) -> i32 { w.x[0].v = v.x[1].v; v.x[2].v }
type Out = { a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, i: i64, n: u32, m: M, k: H, l: B }
fn go(a: i32, b: i32) -> Out
{ let v = V { x: [F { v: a }, F { v: b }, F { v: 5 }] };
  let w = swapped(v);
  let m = M { r: [v, w], tag: 4 };
  put(m.r[1].x, 0, 42);
  let c = m;
  c.r[0].x[1].v = -1;
  c.r[0].x = m.r[1].x;
  let keep = m.r[0].x;
  put(keep, 2, 77);
  let g = G { x: fresh(a) };
  again(g.x);
  let k = H { x: Three(fresh(b)) };
  k.x[2].v = 3;
  let y = v.x; v.x = w.x; v.x = v.x;
  let u = B { x: y, y: keep };
  u.y = append(u.y, F { v: 1 });
  let z = wide(v, w); let q = if a < b { v } else { w };
  Out { a: sum3(v.x), b: sum3(w.x), c: sum3(m.r[0].x), d: sum3(m.r[1].x), e: sum3(c.r[0].x),
        f: sum3(c.r[1].x), g: sum3(g.x), h: sum3(q.x), i: z, n: len(m.r[0].x) + len(u.y),
        m: m, k: k, l: u } }
"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        with open(p, "w") as f:
            f.write(src)
        c = _hc.compile_c(p, "go")
        case("in place: vectors, lists of them, and by the name of a type",
             set(re.findall(r"at\[\d+\]; \} m_\w+;.*// (\w+)$", c, re.M))
             == set("VMHB"), "")
        case("in place: but not one that is replaced where it is lent",
             re.search(r"typedef struct \{ L\d+ m_x; \} R\d+;   // G$", c, re.M)
             is not None, "")
        _sp.run(["gcc", "-std=gnu11", "-w", "-O1", "-fsanitize=address,"
                 "undefined", "-fno-sanitize-recover=all", "-x", "c", "-",
                 "-o", b, "-lm"], input=c, text=True, check=True)
        for x, y in ((3, -9), (-7, 2000000000)):
            o = _sp.run([b, str(x), str(y)], capture_output=True, text=True)
            say = Interp(_hc.program(p)[0], p).call("go", [x, y])
            case(f"in place: the same as interpreted, of {x} and {y}",
                 o.stdout == f"go({x}, {y}) = {say}\n", o.stdout + o.stderr)


_flat()

# ── a map's entry is a key and a number, and not the row that its proof needs
def _entries():
    src = """type V = { n: u32 }
fn go(a: %s) -> u32 uses { clock.deadline }
{ let m: map<%s, V> = []; let i = 0;
  while i < 40 invariant i <= 40, len(m) <= i decreases 40 - i
  { m = keep(m, i, V { n: i }); if i > 9 { m = forget(m, i - 9) }; i = i + 1 };
  if has(m, a) { m[a].n %% 1000 + 100 * len(m) } else { len(m) } }"""
    with _tf.TemporaryDirectory() as t:
        p, b = os.path.join(t, "p.hew"), os.path.join(t, "p")
        for k, size in (("u64", 12), ("u32", 8)):
            with open(p, "w") as f:
                f.write(src % (k, k))
            c = _hc.compile_c(p, "go")
            name = re.search(r"\} (R\d+);   // Entry@0", c)[1]
            c += f"\n_Static_assert(sizeof({name}) == {size}, \"entry\");\n"
            o = _sp.run(["gcc", "-std=gnu11", "-w", "-O1", "-fsanitize=address,"
                         "undefined", "-fno-sanitize-recover=all", "-x", "c",
                         "-", "-o", b, "-lm"], input=c, text=True,
                        capture_output=True)
            case(f"a map's entry, for a {k}, is {size} bytes",
                 o.returncode == 0, o.stderr[:500])
            it = Interp(_hc.program(p)[0], p)
            got = [_sp.run([b, str(a)], capture_output=True, text=True).stdout
                   for a in (0, 5, 35)]
            case(f"and a map of {k} is as it was", got == [
                f"go({a}) = {it.call('go', [a])}\n" for a in (0, 5, 35)], got)


_entries()

# ── which half to search next is not guessed, and the answer is the same
import bisect                                                        # noqa: E402


def _halves():
    src = """type C = { v: %s }
fn made(n: u32, by: u32) -> list<C> requires n <= 5000, by <= 9
    ensures len(result) == n uses { clock.deadline }
{ let xs: list<C> = [];
  while len(xs) < n invariant len(xs) <= n decreases n - len(xs)
  { xs = append(xs, C { v: len(xs) / 2 * by }) }; xs }
fn below(xs: list<C>, x: %s) -> u32 ensures result <= len(xs)
    uses { clock.deadline }
{ let lo = 0; let left = len(xs);
  while left > 0 invariant left <= len(xs), lo <= len(xs) - left
      decreases left
  { let half = %s; lo = if %s; left = left / 2 }; lo }
fn go(n: u32, by: u32) -> u32 requires n <= 5000, by <= 9
    uses { clock.deadline }
{ let xs = made(n, by); let x: u32 = 0; let h: u32 = 0;
  while x < 200 invariant x <= 200 decreases 200 - x
  { h = (h %% 65521 * 31 + below(xs, x * 113) %% 5001) %% 65521; x = x + 1 };
  h }"""
    rest = "left - left / 2"
    for label, ty, half, pick, want in (
            ("below", "u32", rest,
             "xs[lo + half - 1].v < x { lo + half } else { lo }", 1),
            ("the other way up", "u32", rest,
             "xs[lo + half - 1].v >= x { lo } else { half + lo }", 1),
            ("in 64 bits", "u64", rest,
             "x > xs[half + lo - 1].v { lo + half } else { lo }", 1),
            ("not by halves", "u32", "left - left / 3",
             "xs[lo + half - 1].v < x { lo + half } else { lo }", 0),
            ("not where it looked", "u32", rest,
             "xs[lo].v < x { lo + half } else { lo }", 0),
            ("two looks", "u32", rest,
             "xs[lo + half - 1].v < x && xs[lo].v < x { lo + half } "
             "else { lo }", 0),
            ("another start", "u32", rest,
             "xs[lo + half - 1].v < x { left - half } else { lo }", 0)):
        with _tf.TemporaryDirectory() as t:
            p = os.path.join(t, "p.hew")
            with open(p, "w") as f:
                f.write(src % (ty, ty, half, pick))
            d, c = _hewc.program(p)
            got = len(_hewc.Emitter(d, c, p).halves)
            case(f"halves: {label}", got == want, str(got))
            if not want:
                continue
            case(f"halves: {label}, proved", not [
                o for o in hewvc.verify(c) if o.result.kind != "PROVED"])
            _sp.run(_hewc.CC + ["-x", "c", "-", "-o", os.path.join(t, "p")],
                    check=True, text=True, input=_hewc.emit(d, c, p, "go"))
            wrong = ""
            for n in (0, 1, 2, 3, 4, 7, 8, 9, 255, 256, 257, 5000):
                for by in (0, 1, 9):
                    out = _sp.run([os.path.join(t, "p"), str(n), str(by)],
                                  capture_output=True, text=True)
                    xs, say = [k // 2 * by for k in range(n)], 0
                    for x in range(200):
                        say = (say % 65521 * 31 + bisect.bisect_left(
                            xs, x * 113) % 5001) % 65521
                    if n in (3, 8) and Interp(d, p).call("go", [n, by]) != say:
                        wrong += f"{n} {by}: interpreted, not {say}; "
                    if out.stdout != f"go({n}, {by}) = {say}\n":
                        wrong += f"{n} {by}: {out.stdout}{out.stderr} not {say}; "
            case(f"halves, compiled: {label}", not wrong, wrong)
    p = os.path.join(ROOT, "benchmarks/exchange/entries/hew-1/engine.hew")
    d, c = _hewc.program(p)
    got = len(_hewc.Emitter(d, c, p).halves)
    case("halves: an ordered map's two searches", got == 2, str(got))


_halves()

# ── `return` is the last thing a function does, or is refused
for _label, _want, _body in (
        ("mid-block", False, "if n == 0 { return 1 }; 2"),
        ("in a loop", False, "let i = n; while i > 0 invariant true "
         "decreases i { i = i - 1; return 1 }; 2"),
        ("in an operand", False, "1 + (if n == 0 { return 1 } else { 2 })"),
        ("in a binding", False, "let x = { return 1 }; 2"),
        ("in a one-armed `if` at the end", False, "if n == 0 { return 1 }"),
        ("last", True, "return 2"),
        ("last in both arms", True,
         "if n == 0 { return 1 } else { if n == 1 { return 2 } else { 3 } }")):
    _src = f"fn f(n: u32) -> u32 uses {{ clock.deadline }} {{ {_body} }}"
    try:
        _e = "\n".join(Checker(parse(_src, "ret.hew"), "ret.hew").check())
    except Exception as e:                                           # noqa: BLE001
        _e = f"{type(e).__name__}: {e}"
    case(f"`return` {_label} is {'accepted' if _want else 'refused'}",
         ("last thing it does" not in _e and not _e) if _want
         else "last thing it does" in _e, _e)

# ── the C backend: what it accepts, what it refuses, and that it agrees
import resource                                                      # noqa: E402
import struct                                                        # noqa: E402
import subprocess                                                    # noqa: E402
import tempfile                                                      # noqa: E402
import fuzzc                                                         # noqa: E402
import hewc                                                          # noqa: E402

FANNKUCH = os.path.join(ROOT, "benchmarks", "fannkuch", "fannkuch.hew")
with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "fk")
    hewc.build(FANNKUCH, "fannkuch", _exe)

    def _run(*a, **env):
        return subprocess.run([_exe, *a], text=True, capture_output=True,
                              env={**os.environ, **env})
    _g = _run("7", "5040")
    case("compiled fannkuch gives the game's answer",
         _g.stdout == "fannkuch(7, 5040) = Tally "
                      "{even: 9368, odd: 9140, max: 16}\n", _g.stdout)
    _g = _run("13", "5")
    case("a compiled entry point checks its `requires`",
         _g.returncode == 1 and "precondition" in _g.stderr, _g.stderr)
    _g = _run("-1", "5")
    case("a compiled entry point checks its arguments fit",
         _g.returncode == 1 and "does not fit" in _g.stderr, _g.stderr)
    _g = _run("12", "479001600", HEW_DEADLINE_MS="20")
    case("a compiled loop is interrupted at its back-edge",
         _g.returncode == 1 and "interrupted" in _g.stderr, _g.stderr)

    SUDOKU = os.path.join(ROOT, "benchmarks", "sudoku", "sudoku.hew")
    _s = os.path.join(_t, "sud")
    hewc.build(SUDOKU, "sudoku", _s)

    def _solve(clues, *a):
        return subprocess.run([_s, f"[{', '.join(clues)}]", *a], text=True,
                              capture_output=True)
    _clues = ("1000070900300200080096005000053009000100800026000040003000000"
              "10040000007007000300")
    _want = ("1628574935341296787896435214753129869135867426287941353564782"
             "19241935867897261354")
    for _first in "01":
        _g = _solve(_clues, "2", _first)
        case(f"compiled CDCL solves a hard Sudoku, guessing {_first} first",
             "status: 1" in _g.stdout
             and f"grid: [{', '.join(_want)}]" in _g.stdout, _g.stdout)
    _g = _solve("11" + _clues[2:], "1", "0")
    case("compiled CDCL reports an impossible Sudoku",
         "status: 0" in _g.stdout, _g.stdout + _g.stderr)
    _g = _solve(_clues[:80], "1", "0")
    case("a compiled entry point checks a list's length",
         _g.returncode == 1 and "precondition" in _g.stderr, _g.stderr)
    for _bad in ("[1, 2", "1, 2]", "[1,, 2]", "[1, x]", "[1, 2,]", "[-1]"):
        _g = subprocess.run([_s, _bad, "1", "0"], text=True,
                            capture_output=True)
        case(f"a compiled entry point refuses the list {_bad!r}",
             _g.returncode == 1 and "an argument" in _g.stderr, _g.stderr)

    # The Benchmarks Game programs, on a small FASTA with known answers.
    _fa = (b">ONE a\nGGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGGGAGGCCGAGGCGGGCGGA\n"
           b"TCACC\n>TWO b\ncttBtatcatatgctaKggNcataaaSatg\n>THREE c\n"
           b"GGTATTTTAATTTATAGTGGTATTTTAATTTATAGTGGTACC\n")
    for _name, _expect in (
            ("revcomp", b">ONE a\nGGTGATCCGCCCGCCTCGGCCTCCCAAAGTGCTGGGATTACAGGC"
                        b"GTGAGCCACCGCGCC\nCGGCC\n>TWO b\nCATSTTTATGNCCMTAGCAT"
                        b"ATGATAVAAG\n>THREE c\nGGTACCACTATAAATTAAAATACCACTAT"
                        b"AAATTAAAATACC\n"),
            ("knucleotide", b"3\tGGT\n3\tGGTA\n2\tGGTATT\n2\tGGTATTTTAATT\n"
                            b"2\tGGTATTTTAATTTATAGT\n")):
        _p = os.path.join(ROOT, "benchmarks", _name, _name + ".hew")
        _b = os.path.join(_t, _name)
        hewc.build(_p, "main", _b)
        _c = subprocess.run([_b], input=_fa, capture_output=True)
        _i = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=_fa,
            capture_output=True)
        case(f"{_name}: compiled, the right answer",
             _c.returncode == 0 and _c.stdout.endswith(_expect),
             str(_c.stdout) + str(_c.stderr))
        case(f"{_name}: interpreted, the same bytes",
             _i.stdout == _c.stdout and _i.returncode == 0,
             str(_i.stdout) + str(_i.stderr)[-300:])
    # And longer than they read at a time, so that a header, a sequence and
    # the end of one each fall across two reads somewhere.
    import random as _random
    _r = _random.Random(3)
    _long = [(_h, "".join(_r.choice("ACGTacgtNK") for _ in range(_n)))
             for _h, _n in ((">ONE", 65529), (">TWO", 7), (">TWO b", 131000),
                            (">THREE", 200003), (">FOUR", 65537))]
    _fold = lambda x: "".join(x[i:i + 60] + "\n" for i in range(0, len(x), 60))
    _fa2 = "".join(_h + "\n" + _fold(_x) for _h, _x in _long).encode()
    _turn = str.maketrans("ACGTacgtNK", "TGCATGCANM")
    _d = subprocess.run([os.path.join(_t, "revcomp")], input=_fa2,
                        capture_output=True)
    case("revcomp: longer than one read", _d.stdout.decode() == "".join(
        _h + "\n" + _fold(_x.translate(_turn)[::-1]) for _h, _x in _long),
         str(len(_d.stdout)))
    _d = subprocess.run([os.path.join(_t, "knucleotide")], input=_fa2,
                        capture_output=True)
    # N is read as the G it shares two bits with, and K as C.
    _x = _long[3][1].upper().translate(str.maketrans("NK", "GC"))
    case("knucleotide: longer than one read", [
        _l for _l in _d.stdout.decode().splitlines() if "\t" in _l] == [
        f"{sum(_x.startswith(_q, i) for i in range(len(_x)))}\t{_q}"
        for _q in ("GGT", "GGTA", "GGTATT", "GGTATTTTAATT",
                   "GGTATTTTAATTTATAGT")], _d.stdout)

    # Its counts as tasks print what they print in turn.
    hewc.build(os.path.join(ROOT, "rigs", "threads", "knucleotide.hew"),
               "main", _b)
    _i = subprocess.run([_b], input=_fa, capture_output=True)
    case("knucleotide, a task for each count: the same bytes",
         _i.returncode == 0 and _i.stdout == _c.stdout,
         str(_i.stdout) + str(_i.stderr)[-300:])

    # pidigits, on the game's own sample; and more digits than there are
    # terms for is a failure, not a short answer that looks like success.
    _p = os.path.join(ROOT, "benchmarks", "pidigits", "pidigits.hew")
    _b = os.path.join(_t, "pidigits")
    hewc.build(_p, "main", _b)
    _want = b"3141592653\t:10\n5897932384\t:20\n6264338   \t:27\n"
    _c = subprocess.run([_b], input=b"27\n", capture_output=True)
    case("pidigits: compiled, the right answer",
         _c.returncode == 0 and _c.stdout == _want,
         str(_c.stdout) + str(_c.stderr))
    _i = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=b"27\n",
        capture_output=True)
    case("pidigits: interpreted, the same bytes",
         _i.stdout == _want and _i.returncode == 0,
         str(_i.stdout) + str(_i.stderr)[-300:])
    _c = subprocess.run([_b], input=b"40000\n", capture_output=True)
    case("pidigits: running out of terms is reported", _c.returncode == 1,
         str(_c.returncode))

    # binary-trees, on the published answer for depth 10. The interpreter is
    # given the least there is, which any smaller depth is rounded up to.
    _p = os.path.join(ROOT, "benchmarks", "binarytrees", "binarytrees.hew")
    _b = os.path.join(_t, "binarytrees")
    hewc.build(_p, "main", _b)
    _c = subprocess.run([_b], input=b"10\n", capture_output=True)
    case("binary-trees: compiled, the right answer", _c.stdout ==
         b"stretch tree of depth 11\t check: 4095\n"
         b"1024\t trees of depth 4\t check: 31744\n"
         b"256\t trees of depth 6\t check: 32512\n"
         b"64\t trees of depth 8\t check: 32704\n"
         b"16\t trees of depth 10\t check: 32752\n"
         b"long lived tree of depth 10\t check: 2047\n"
         and _c.returncode == 0, str(_c.stdout) + str(_c.stderr))
    hewc.build(_p, "main", _b + "_pool", ["-DHEW_POOL",
                                          "-fsanitize=address,undefined"])
    _pool = subprocess.run([_b + "_pool"], input=b"10\n", capture_output=True)
    case("binary-trees: with a pool, the same bytes",
         _pool.stdout == _c.stdout and _pool.returncode == 0,
         str(_pool.stderr)[-300:])
    # All of its memory from one block, with a limit.
    hewc.build(_p, "main", _b + "_arena", ["-DHEW_ARENA",
                                           "-fsanitize=address,undefined"])
    for _mb, _want in (("1", (_c.stdout, 0, b"")),
                       ("0", (b"", 1, b"HEW_MEMORY_MB is not a size"))):
        _a = subprocess.run([_b + "_arena"], input=b"10\n", capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": _mb})
        case(f"binary-trees: in an arena of {_mb} MB",
             (_a.stdout, _a.returncode) == _want[:2] and _want[2] in _a.stderr,
             str(_a.returncode) + str(_a.stderr)[-300:])
    _a = subprocess.run([_b + "_arena"], input=b"16\n", capture_output=True,
                        env={**os.environ, "HEW_MEMORY_MB": "1"})
    case("binary-trees: more than its arena holds is refused",
         _a.returncode == 1 and b"out of memory" in _a.stderr,
         str(_a.returncode) + str(_a.stderr)[-300:])
    # Asking for memory, and being told there is none.
    _k = os.path.join(_t, "room.hew")
    with open(_k, "w") as _f:
        _f.write(ROOM)
    for _flag, _mb, _args, _want in (
            ([], "5", ("4000000", "4294967295"), 4000000),
            (["-DHEW_ARENA"], "5", ("500", "9"), 500),
            (["-DHEW_ARENA"], "5", ("4000000", "4294967295"), 1048576),
            (["-DHEW_TASKS"], "5", ("500", "9"), 500),
            (["-DHEW_TASKS"], "5", ("4000000", "4294967295"), 1179648)):
        hewc.build(_k, "go", _b + "_room", _flag + [
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
        _a = subprocess.run([_b + "_room", *_args], capture_output=True,
                            text=True, env={**os.environ, "HEW_MEMORY_MB": _mb})
        case(f"make_room: {_flag} {_args} holds {_want}", _a.returncode == 0
             and _a.stdout.strip() == f"go({', '.join(_args)}) = {_want}",
             _a.stdout + _a.stderr[-300:])
    _a = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _k, "go", "500", "9"],
        capture_output=True, text=True)
    case("make_room: interpreted, the same", "go(500, 9) = 500" in _a.stdout,
         _a.stdout + _a.stderr[-300:])
    with open(os.path.join(_t, "rt.h"), "w") as _f:
        _f.write("#define _GNU_SOURCE" + hewc.RUNTIME)
    for _way in ("-DHEW_ARENA", "-DHEW_TASKS"):
        subprocess.run(["cc", "-O1", "-g", "-w", "-std=gnu11", _way,
                        "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all", "-I", _t, "-pthread",
                        os.path.join(ROOT, "tests", "c", "arena.c"),
                        "-o", _b + "_blocks"], check=True)
        for _mb in ("2", "6", "20"):
            _a = subprocess.run([_b + "_blocks", _mb, "50000"], text=True,
                                capture_output=True,
                                env={**os.environ, "HEW_MEMORY_MB": _mb})
            case(f"{_way} of {_mb} MB: no block is in another, and all come back",
                 _a.returncode == 0 and "whole again yes" in _a.stdout,
                 _a.stdout + _a.stderr[-300:])
    # Every way to end early, in every build. What the program has is discharged
    # with time, stack and memory of its own, and the interpreter says the same.
    def _ended(path, args, ms):
        _d, _ = hewmod.program(path)
        _i, _out = Interp(_d, path), []
        _i.grace_ms = 20000

        def _w(xs, a, b):
            _out.append(bytes(x.fields["b"] for x in xs[a:b]))
            return True
        for _f in _i.fns.values():
            if _f.name.endswith("write") and _f.body is None:
                _i.host[_f.name] = _w
        _i.deadline = _i.now() + ms / 1000
        call(_i, "go", list(args))
        return b"".join(_out).decode()
    for _src, _runs in (
            (ENDS_HOLDING, (((1, 4000000000), "200", "interrupted"),
                            ((3, 5), "200", "interrupted"))),
            (ENDS_BADLY, (((0,), "100", "interrupted"),
                          ((1,), "60000", "out of memory"),
                          ((2,), "60000", "out of stack"),
                          ((3,), "100", "discharging a Slow")))):
        _k = os.path.join(_t, "ends.hew")
        with open(_k, "w") as _f:
            _f.write(_src)
        # A list is copied for each `append` there, so it is given less to do.
        _less = os.path.join(_t, "less.hew")
        with open(_less, "w") as _f:
            _f.write(_src.replace("20000", "300"))
        _says = {x: _ended(_less, x, 200) for x, _, _ in _runs
                 if x in ((1, 4000000000), (3, 5), (0,))}
        for _how in ([], ["-DHEW_ARENA"], ["-DHEW_TASKS"],
                     ["-DHEW_TASKS", "-g", "-O1", "-fsanitize=address,undefined",
                      "-fno-sanitize-recover=all"]):
            hewc.build(_k, "go", _b + "_ends", _how)
            for _x, _ms, _why in _runs:
                if _x == (1,) and not _how:
                    continue            # all that the machine has
                _a = subprocess.run(
                    [_b + "_ends", *map(str, _x)], capture_output=True, text=True,
                    env={**os.environ, "HEW_MEMORY_MB": "4",
                         "HEW_DEADLINE_MS": _ms})
                _want = _says.get(_x, {(1,): "T3\nB2\nT1\n", (3,):
                                       "S4\nT9\nT3\nT1\n"}.get(
                                           _x, "T5\nT3\nB2\nT1\n"))
                case(f"ends early, {_how or 'as it is'}: {_x}",
                     _a.stdout == _want and _why in _a.stderr
                     and _a.returncode == 1, _a.stdout + _a.stderr[-600:])
    # What is held: asked in turn, begun again if a call on it fails, and whole
    # whoever dies in the middle. Its discharge runs at the end, and only then.
    _k = os.path.join(_t, "held.hew")
    with open(_k, "w") as _f:
        _f.write(HELD_TWO)
    _said = "O\nD1\nA\nZ\nB\nZ\n"
    case("held, interpreted", _ended(_k, (0, 5), 60000) == _said + "C1\n",
         _ended(_k, (0, 5), 60000))
    with open(_k + "2.hew", "w") as _f:
        _f.write(HELD_BANK)
    with open(_k + "3.hew", "w") as _f:
        _f.write(HELD_TX)
    def _servers():
        # A server: what is refused, and then the same visitors to each of them.
        _all = "net.serve, net.talk, held.ask, clock.deadline"
        for _what, _in, _row, _frag in (
                ("as it should be", "serve 80 { say(it, n) } else { ok(it) }",
                 _all, None),
                ("not in the row", "serve 80 { ok(it) } else { ok(it) }",
                 "net.talk", "net.serve"),
                ("a port that is too big", "serve 70000 { ok(it) } else { ok(it) }",
                 _all, "overflow"),
                ("a port that may be", "serve n { ok(it) } else { ok(it) }",
                 _all, "expected u16"),
                ("two calls", "serve 80 { ok(it); ok(it) } else { ok(it) }",
                 _all, "one call"),
                ("nobody served", "serve 80 { num(n) } else { ok(it) }",
                 _all, "given `it`"),
                ("`it` given away", "serve 80 { by(it) } else { ok(it) }",
                 _all, "given `it`"),
                ("what all of them write",
                 "let a = a0(); serve 80 { mu(it, a) } else { ok(it) }",
                 _all, "Let a `hold` keep it"),
                ("worked out once", "serve 80 { say(it, num(n)) } else { ok(it) }",
                 _all, "Bind it before"),
                ("one that fails", "serve 80 { bad(it) } else { ok(it) }",
                 _all, "nobody to handle that"),
                ("one that owes", "serve 80 { li(it) } else { ok(it) }",
                 _all, "has to be discharged"),
                ("a server in a server", "serve 80 { rec(it) } else { ok(it) }",
                 _all, "net.serve"),
                ("an `it` of its own",
                 "let it = 1; serve 80 { ok(it) } else { ok(it) }",
                 _all, "`it` of its own"),
                ("what a request needs", "serve 80 { low(it, n) } else { ok(it) }",
                 _all, "call precondition"),
                ("that, and it is so",
                 "if n < 10 { serve 80 { low(it, n) } else { ok(it) } };", _all,
                 None),
                ("what turning away needs",
                 "serve 80 { ok(it) } else { low(it, 11) }", _all,
                 "call precondition"),
                ("who it is", "serve 80 { one1(it) } else { ok(it) }", _all,
                 "call precondition"),
                ("`serve` as a name", "let serve = 3; serve = 4;", _all, None)):
            with open(_k + "6.hew", "w") as _f:
                _f.write(SERVE % (_row, _in) + "fn one1(s: &mut Socket) -> bool "
                         "requires s.id == 1 uses { } { true }")
            _d, _c = hewmod.program(_k + "6.hew")
            _a = list(_c.errors) or [
                o.kind for o in hewvc.verify(_c, {"go"})
                if o.result.kind != "PROVED"]
            case(f"serve: {_what}", any(_frag in x for x in _a) if _frag
                 else not _a, f"{_a}")
        with open(_k + "7.hew", "w") as _f:
            _f.write(SERVES)
        _d = hewmod.program(_k + "7.hew")[0]
        _i = Interp(_d, "<s>")
        for _f in _i.fns.values():
            if hewmod.standard(_f) in ("net.receive", "net.send"):
                _i.provide(_f.name, getattr(_i, hewmod.standard(_f)[4:]))
            elif hewmod.standard(_f) == "io.write":
                _i.provide(_f.name, lambda xs, a, b: True)
        _i.visit_ms = 300
        _i.visits = [b"k5", b"t0", b"l0", b"L5", b"t0", b"k"]
        case("a server, interpreted", _i.call("go", [80]) == 1000 and _i.said == [
            b"Y1007\n", b"Y1007\n", b"N0000\n", b"", b"Y1007\n", b""],
             f"{_i.said}")

        import re as _re
        import signal as _sig
        import socket as _so
        import threading as _th

        def _visit(port, sent):
            with _so.create_connection(("127.0.0.1", port), timeout=30) as s:
                s.sendall(sent)
                got = b""
                while _x := s.recv(100):
                    got += _x
            return got
        for _s in ("address,undefined", "thread"):
            hewc.build(_k + "7.hew", "go", _b + "_serve", [
                "-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"])
            _p = subprocess.Popen(
                ["setarch", "-R", _b + "_serve", "0"], stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, text=True, env={
                    **os.environ, "HEW_MEMORY_MB": "32", "HEW_REQUEST_MS": "2000",
                    "HEW_WORKERS": "40"})
            try:
                _port = int(_re.search(r":(\d+)$", _p.stderr.readline().strip())[1])
                _err = []
                _r = _th.Thread(target=lambda: _err.extend(_p.stderr))
                _r.start()
                # m and l die having done nothing, and M and L once they have.
                for _q, _want in ((b"k5", b"Y1007\n"), (b"m0", b"N0000\n"),
                                  (b"l0", b"N0000\n"), (b"M5", b""), (b"L5", b""),
                                  (b"k", b"N0000\n"), (b"t0", b"Y1007\n")):
                    _a = _visit(_port, _q)
                    case(f"a server, by the {_s} sanitizer: {_q}", _a == _want,
                         f"{_a} {_err}")
                _got = []
                _ts = [_th.Thread(target=lambda q=q: _got.append(_visit(_port, q)))
                       for q in [b"m0" if i % 8 == 0 else b"k%d" % (i % 10)
                                 for i in range(160)]]
                for _x in _ts:
                    _x.start()
                for _x in _ts:
                    _x.join()
                # Some that would have been served may be turned away meanwhile.
                case(f"a crowd is served, or told that it is not, by the {_s} "
                     f"sanitizer", len(_got) == 160
                     and set(_got) == {b"Y1007\n", b"N0000\n"}
                     and _got.count(b"Y1007\n") >= 80,
                     f"{len(_got)} {_got.count(b'N0000')} {set(_got)} {_err[-3:]}")
                # Told to stop with one inside: no more come in, and it is served.
                with _so.create_connection(("127.0.0.1", _port), timeout=30) as _c:
                    _visit(_port, b"t0")
                    _p.send_signal(_sig.SIGTERM)
                    _shut = False
                    for _ in range(200):
                        try:
                            _so.create_connection(("127.0.0.1", _port), 1).close()
                            _time.sleep(0.005)
                        except OSError:
                            _shut = True
                            break
                    _c.sendall(b"t0")
                    _last = _c.recv(100)
                _out = _p.stdout.read()
                _r.join()
                case(f"told to stop, it ends as any function does, by the {_s} "
                     f"sanitizer", _shut and _last == b"Y1007\n"
                     and _p.wait(30) == 0
                     and _out == "O\nE\nC\ngo(0) = 1000\n",
                     f"{_shut} {_last} {_out!r} {_err[-3:]}")
            finally:
                _p.kill()
                _p.wait()
    _servers()

    def _database():
        import re
        import signal
        import socket
        import threading
        for what, body, frag in (
                ("`dial`", "let c = dial(1, 2); hang_up(c)", None),
                ("a made up one", "let c = Connection { id: 5, up: true, "
                 "address: 1, port: 2 }; hang_up(c)", "makes up a Connection"),
                ("changing which", "let c = dial(1, 2); c.id = 5; hang_up(c)",
                 "changes which Connection"),
                ("the library's own", "raw_hang_up(5)", "library's own"),
                ("one not hung up", "let c = dial(1, 2); true",
                 "without consuming")):
            with open(_k + "8.hew", "w") as f:
                f.write("use net { Connection, dial, hang_up, raw_hang_up }\n"
                        "fn go() -> bool uses { net.dial } { " + body + " }")
            errs = hewmod.program(_k + "8.hew")[1].errors
            case(f"a connection: {what}", any(frag in x for x in errs) if frag
                 else not errs, f"{errs}")
        with open(_k + "9.hew", "w") as f:
            f.write(SERVES_DB)
        for san, drop in (("address,undefined", 25), ("thread", 0)):
            hewc.build(_k + "9.hew", "go", _b + "_db", [
                "-g", "-O1", "-fsanitize=" + san, "-DHEW_ASK_MS=300",
                "-fno-sanitize-recover=all"])
            lock, wrong, done, early = threading.Lock(), [], set(), []
            count = {"lines": 0, "balance": 0, "undone": 0}
            log = os.path.join(_t, "a.log")
            if os.path.exists(log):
                os.unlink(log)

            def far(c):
                """What is staged goes with the connection."""
                tx, staged = None, 0
                with c, c.makefile("rwb", buffering=0) as f:
                    for line in f:
                        op, n = line[:1], int(line[1:])
                        with lock:
                            count["lines"] += 1
                            if drop and count["lines"] % drop == 0:
                                break       # as if it had been restarted
                            if op == b"B" and tx is None:
                                tx, staged = n, 0
                            elif tx != n:
                                wrong.append(line)
                            elif op == b"C":
                                with open(log) as a:
                                    if str(n) not in a.read().split():
                                        early.append(n)
                                count["balance"] += staged
                                done.add(n)
                                tx = None
                            elif op == b"R":
                                tx = None
                            else:
                                staged += n if op == b"+" else -n
                        try:
                            f.write(b"Y")
                        except OSError:
                            break
                count["undone"] += tx is not None

            def accept(door):
                while True:
                    try:
                        c = door.accept()[0]
                    except OSError:
                        return
                    threading.Thread(target=far, args=(c,), daemon=True).start()

            def visit(port, sent, got):
                with socket.create_connection(("127.0.0.1", port), 30) as s:
                    s.sendall(sent)
                    out = b""
                    while x := s.recv(100):
                        out += x
                got.append(out)
            door = socket.create_server(("127.0.0.1", 0))
            threading.Thread(target=accept, args=(door,), daemon=True).start()
            p = subprocess.Popen(
                ["setarch", "-R", _b + "_db", "0", str(door.getsockname()[1])],
                cwd=_t, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, env={**os.environ, "HEW_REQUEST_MS": "20000"})
            try:
                port = int(re.search(r":(\d+)$",
                                     p.stderr.readline().strip())[1])
                err, got = [], []
                r = threading.Thread(target=lambda: err.extend(p.stderr))
                r.start()
                ts = [threading.Thread(target=visit, args=(
                    port, b"h" if i % 25 == 7 else b"t", got))
                    for i in range(100)]
                for t in ts:
                    t.start()
                for t in ts:
                    t.join()
                p.send_signal(signal.SIGTERM)
                out = p.stdout.read()
                r.join()
                rc = p.wait(30)
            finally:
                p.kill()
                p.wait()
                door.close()
            yes = {int(x[1:]) for x in got if x[:1] == b"Y"}
            # Four hang with one open: they get no answer, and it is undone.
            case(f"a database, by way of the {san} sanitizer: the money adds "
                 f"up", count["balance"] == 0 and yes == done and not wrong
                 and not early and got.count(b"") == 4
                 and count["undone"] >= 4 and rc == 0 and "True" in out
                 and (len(yes) == 96 if not drop else 60 <= len(yes) < 96),
                 f"{count} {len(yes)} {len(done)} {wrong} {early} "
                 f"{got.count(b'')} {rc} {out} {err[-3:]}")
    _database()
    with open(_k + "4.hew", "w") as _f:
        _f.write(WITHIN)
    for _x, _want in (((0, 50, 0, 60000), 50050), ((0, 5, 100000000, 20), 3),
                      ((1, 9, 0, 0), 36)):
        _a = Interp(hewmod.program(_k + "4.hew")[0], "<w>").call("go", list(_x))
        case(f"within, interpreted: {_x}", _a == _want, f"{_a}")
    for _what, _in, _frag in (
            ("a call", "within 5 { f(n) } else { 0 }", None),
            ("a call for nothing", "within 5 { f(n) } else { 0 } n", None),
            ("two calls", "within 5 { let a = f(n); f(a) } else { 0 }",
             "more than one call"),
            ("a call in what it is given", "within 5 { f(f(n)) } else { 0 }",
             "that is part of what it has the time for"),
            ("what it may write", "let t = T { n: 0 }; "
             "within 5 { g(t) } else { 0 }", "left half written")):
        with open(_k + "5.hew", "w") as _f:
            _f.write("type T = { n: u32 } fn f(n: u32) -> u32 uses { } { n } "
                     "fn g(t: &mut T) -> u32 uses { } { t.n = 1; 1 } "
                     "fn go(n: u32) -> u32 uses { clock.deadline } { "
                     + _in + " }")
        try:
            hewc.build(_k + "5.hew", "go", _b + "_w5", ["-O1"])
            _a = subprocess.run([_b + "_w5", "3"], capture_output=True,
                                text=True).stdout
        except hewc.Refused as _x:
            _a = str(_x)
        case(f"within, compiled: {_what}", (_frag or "go(3) = 3") in _a, _a)
    for _s in ("address,undefined", "thread"):
        _fl = ["-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"]
        hewc.build(_k, "go", _b + "_held", _fl + ["-DHEW_ASK_MS=200"])
        hewc.build(_k + "2.hew", "go", _b + "_bank", _fl)
        hewc.build(_k + "4.hew", "go", _b + "_within", _fl)
        for _x, _want in (("0 50 0 60000", 50050), ("0 50 1000000000 20", 3),
                          ("1 0 0 0", 0), ("2 200 200000 0", 2)):
            _a = subprocess.run(["setarch", "-R", _b + "_within", *_x.split()],
                                capture_output=True, text=True)
            case(f"within, by the {_s} sanitizer: {_x}",
                 _a.stdout.endswith(f" = {_want}\n"),
                 _a.stdout + _a.stderr[-600:])
        for _env, _x, _want in (
                ({"HEW_DEADLINE_MS": "50"}, "0 50 1000000000 60000",
                 "the deadline passed"),
                ({"HEW_MEMORY_MB": "2"}, "0 1000000 0 60000", "out of memory")):
            _a = subprocess.run(["setarch", "-R", _b + "_within", *_x.split()],
                                capture_output=True, text=True,
                                env={**os.environ, **_env})
            case(f"within, not its own to catch, by the {_s} sanitizer: {_want}",
                 _want in _a.stderr and not _a.stdout,
                 _a.stdout + _a.stderr[-600:])
        # Begun, lost with its connection, dialled again, and nothing moved.
        hewc.build(_k + "3.hew", "go", _b + "_tx", _fl + ["-DHEW_ASK_MS=200"])
        for _n, _want in (("0", "D B K L B R L C 100010"),
                          ("4000000000", "D B L C D B R L C 100070")):
            _a = subprocess.run(["setarch", "-R", _b + "_tx", "10", _n],
                                capture_output=True, text=True)
            case(f"a transaction, by the {_s} sanitizer: {_n}",
                 _a.stdout.replace(f"go(10, {_n}) = ", "").split()
                 == _want.split(), _a.stdout + _a.stderr[-600:])
        for _x, _n, _want in (("0", "5", _said + "C1\ngo(0, 5) = 9\n"),
                              ("1", "4000000000", _said + "O\nC1\n")):
            _a = subprocess.run(["setarch", "-R", _b + "_held", _x, _n],
                                capture_output=True, text=True)
            case(f"held, by the {_s} sanitizer: {_x}", _a.stdout == _want and (
                _x == "0" or "it was begun again" in _a.stderr),
                 _a.stdout + _a.stderr[-600:])
        for _x, _ok in ((("8", "10", "0"), lambda s: s.endswith(" = 257\n")),
                        (("7", "40000000", "0"), lambda s: "go(" in s
                         and not s.endswith(" = 0\n"))):
            _a = subprocess.run(["setarch", "-R", _b + "_bank", *_x], text=True,
                                capture_output=True,
                                env={**os.environ, "HEW_MEMORY_MB": "8"})
            case(f"a bank that many share, by the {_s} sanitizer: {_x}",
                 _a.returncode == 0 and _ok(_a.stdout),
                 _a.stdout + _a.stderr[-600:])
    # `together`: a task that runs out has its `else` and spoils no other, whoever
    # began it has the deadline, tasks may begin tasks, and steps keep nothing.
    _k = os.path.join(_t, "together.hew")
    with open(_k, "w") as _f:
        _f.write(TOGETHER)
    for _s in ("address,undefined", "thread"):
        hewc.build(_k, "go", _b + "_tasks",
                   ["-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"])
        for _mb, _ms, _x, _n, _want in (
                ("5", "60000", "0", "4000000", "go(0, 4000000) = 10"),
                ("5", "60000", "0", "100", "go(0, 100) = 110"),
                ("5", "60000", "1", "4000000", "runtime error: out of memory"),
                ("5", "60", "2", "4294967295", "runtime error: interrupted: "
                 "the deadline passed at a back-edge"),
                ("20", "60000", "3", "10", "go(3, 10) = 1024"),
                ("4", "60000", "4", "100", "go(4, 100) = 200")):
            _a = subprocess.run(
                ["setarch", "-R", _b + "_tasks", _x, _n], capture_output=True,
                text=True, env={**os.environ, "HEW_MEMORY_MB": _mb,
                                "HEW_DEADLINE_MS": _ms})
            case(f"together, by the {_s} sanitizer: {_x} {_n}",
                 (_a.stdout + _a.stderr).strip() == _want,
                 _a.stdout + _a.stderr[-600:])
    for _x, _n, _want in (("0", "100", 110), ("3", "3", 8)):
        _a = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "run", _k, "go", _x, _n],
            capture_output=True, text=True)
        case(f"together, interpreted: {_x} {_n}",
             f"go({_x}, {_n}) = {_want}" in _a.stdout, _a.stdout + _a.stderr)
    # A server with too little memory: requests run out, and the rest are right.
    for _s in ("address,undefined", "thread"):
        subprocess.run([sys.executable, os.path.join(
            ROOT, "rigs", "threads", "serve.py"), _t, _s], check=True)
        _a = subprocess.run(["setarch", "-R", os.path.join(_t, "serve"), "2",
                             "1", "2", "20", "900", "10"], text=True,
                            capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": "10"})
        # Requests that die in a transaction, and what holds the connection.
        _g = subprocess.run(["setarch", "-R", os.path.join(_t, "server"),
                             "100", "100", "2", "1000", "10", "1", "5000",
                             "60", "40000", os.path.join(_t, "audit")],
                            text=True, capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": "16"})
        case(f"requests that die lose no money and no record, by the {_s} "
             "sanitizer", _g.returncode == 0
             and "all as it should be" in _g.stdout, _g.stdout + _g.stderr[-600:])
        case(f"tasks that share too little memory, by the {_s} sanitizer",
             _a.returncode == 0 and "pool back whole" in _a.stdout
             and not re.search(r"served 0%|ran out 0", _a.stdout),
             _a.stdout + _a.stderr[-600:])

    # A loop that keeps no tree lets a pass's memory go at once, and one that
    # does keep one must not. The second build is told that none does.
    _k = os.path.join(_t, "kept.hew")
    with open(_k, "w") as _f:
        _f.write(KEPT)
    _keeps, _said = hewc.Emitter.keeps_nothing, []
    for _rule in (_keeps, lambda *_: True):
        hewc.Emitter.keeps_nothing = _rule
        try:
            hewc.build(_k, "go", _b + "_kept",
                       ["-DHEW_ARENA", "-fsanitize=address,undefined"])
            hewc.build(_k, "go", _b + "_kept.c")
        finally:
            hewc.Emitter.keeps_nothing = _keeps
        _a = subprocess.run([_b + "_kept", "5"], capture_output=True, text=True,
                            env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0"})
        _said.append((_a, open(_b + "_kept.c").read().count("HEW_PASSED(")
                          - hewc.RUNTIME.count("HEW_PASSED(")))
    (_a, _n), (_z, _m) = _said
    case("an arena: a pass's trees go, and a kept one stays",
         _a.stdout.strip() == "go(5) = 2162" and _n == 2,
         f"{_n} {_a.stdout}{_a.stderr[-300:]}")
    case("an arena: letting a kept tree go is caught",
         _z.returncode != 0 and "use-after-poison" in _z.stderr and _m > _n,
         f"{_m} {_z.returncode} {_z.stderr[-300:]}")
    _c = subprocess.run([_b], input=b"0\n", capture_output=True)
    _i = subprocess.run([sys.executable, os.path.join(
        ROOT, "interpreter", "hew.py"), "run", _p, "main"], input=b"0\n",
        capture_output=True)
    case("binary-trees: interpreted, the same bytes",
         _i.stdout == _c.stdout and _c.stdout and _i.returncode == 0,
         str(_i.stdout) + str(_i.stderr)[-300:])
    _c = subprocess.run([_b], input=b"26\n", capture_output=True)
    case("binary-trees: too deep is refused", _c.returncode == 1,
         str(_c.returncode))

    # A lookalike beside the program is found first, and is not trusted.
    with open(os.path.join(_t, "io.hew"), "w") as _f:
        _f.write(open(os.path.join(ROOT, "std", "io.hew")).read())
    with open(os.path.join(_t, "u.hew"), "w") as _f:
        _f.write("use io { Byte, read }\nfn main() -> u8 uses { io.read } "
                 "{ let x: list<Byte> = []; read(x, 9); 0 }")
    try:
        hewc.compile_c(os.path.join(_t, "u.hew"), "main")
        case("a lookalike of a standard module is not trusted", False)
    except hewc.Refused as e:
        case("a lookalike of a standard module is not trusted",
             "no body" in str(e), str(e))

    # Assigning to a whole `&mut` parameter reaches the caller, whatever it
    # holds and wherever it was lent from.
    _src = """type C = { v: u32 }
type H = { xs: list<C>, n: u32 }
fn push(o: &mut list<C>, n: u32) -> bool uses { }
{ o = append(o, C { v: n }); true }
fn setr(o: &mut C, n: u32) -> bool uses { } { o = C { v: n }; true }
fn setn(o: &mut u32, n: u32) -> bool uses { } { o = n; true }
fn go(n: u32) -> H uses { }
{ let h = H { xs: [C { v: 0 }], n: 0 };
  push(h.xs, n); setr(h.xs[0], n); setn(h.n, n); h }"""
    _r = Interp(parse(_src, "lend.hew"), "lend.hew").call("go", [7])
    case("a whole `&mut` parameter can be assigned",
         str(_r) == "H {xs: [C {v: 7}, C {v: 7}], n: 7}", str(_r))

    with open(os.path.join(_t, "n.hew"), "w") as _f:
        _f.write("type Any = u32 where this >= 0\n"
                 "fn f(x: u64) -> u32 uses { } { Any(x) }")
    _d = parse(open(_f.name).read(), _f.name)
    try:
        Interp(_d, _f.name).call("f", [5000000000])
        case("narrowing traps when the value does not fit", False, "ran")
    except HewError as e:
        case("narrowing traps when the value does not fit",
             "does not fit" in str(e), str(e))

    for _req, _ok in (("", False), ("requires len(xs) < 4294967295 ", True)):
        with open(os.path.join(_t, "a.hew"), "w") as _f:
            _f.write("type C = { v: u32 }\nfn f(xs: &mut list<C>) -> bool "
                     f"{_req}uses {{ }} {{ xs = append(xs, C {{ v: 0 }}); true }}")
        _g = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "check", _f.name], text=True,
            capture_output=True)
        case(f"append owes room: {'bounded' if _ok else 'unbounded'}",
             (_g.returncode == 0) == _ok
             and ("room to append" in _g.stdout) != _ok, _g.stdout)

    # Proved, then run both ways, compiled under the sanitisers.
    for _label, _src, _args in [
        ("sums and `match`", """type C = { v: u32 }
type In = | A(u32) | B(C, i32) | Z
type S = | P(C, list<u32>, bool) | Q | R(In, list<In>)
type H = { s: S, i: In, all: list<S> }
fn pick(n: u32, xs: list<u32>) -> S uses { }
{ if n == 0 { P(C { v: n }, xs, n > 2) } else { if n == 1 { Q } else {
  R(B(C { v: 7 }, 1), [A(1), Z, B(C { v: n }, -9)]) } } }
fn poke(s: &mut S, k: u32) -> u32 uses { }
{ let was = s; s = P(C { v: k }, [k, k], false);
  match was { P(c, xs, b) => len(xs), Q => 100,
              R(a, l) => match a { A(n) => n, B(c, i) => c.v, _ => 0 } } }
fn f(n: u32) -> H requires n < 9 uses { }
{ let xs: list<u32> = [1, n];
  let h = H { s: pick(n, xs), i: Z, all: [Q, pick(n, xs)] };
  let s = h.s;
  match s { P(c, ys, b) => { c.v = 9; ys = xs; s = P(c, ys, !b) },
            Q => { s = Q }, R(i, l) => { s = P(C { v: 3 }, xs, true) } };
  let q = poke(h.all[1], n);
  h.i = match h.i { Z => B(C { v: q }, 3), _ => Z }; h.s = s; h }""",
         ([0], [1], [2])),
        ("a tree", """type Tree = | Leaf | Node(Tree, u32, Tree)
type Pair = { a: Tree, b: Tree }
fn top(t: Tree) -> u32 uses { }
{ match t { Leaf => 0, Node(l, v, r) => match l { Leaf => v, Node(a, w, b) => w } } }
fn grow(t: &mut Tree, k: u32) -> u32 uses { }
{ t = Node(t, k, Leaf); let u = t; t = Node(u, k, u); top(u) }
fn f(n: u32) -> Pair uses { clock.deadline }
{ let t = Leaf; let i: u32 = 0;
  while i < 3 invariant i <= 3 decreases 3 - i { t = Node(Leaf, i, t); i = i + 1 };
  let u = t; let q = grow(t, n); let p = Pair { a: t, b: u };
  match t { Leaf => 0, Node(l, v, r) => { p.b = l; t = r; v } };
  p.a = Node(p.a, q, p.b);
  p.a = match p.a { Leaf => t, Node(l, v, r) => Node(r, top(t), l) }; p }""",
         ([9],)),
        ("a type inside itself through a record and a list",
         """type J = | Null | Num(u32) | Arr(list<J>) | Obj(list<KV>) | Two(P2)
type KV = { k: u32, v: J, xs: list<u32> }
type P2 = { l: J, r: J }
fn f(n: u32) -> J uses { clock.deadline }
{ let xs: list<J> = [Null, Num(n)]; let j = Arr(xs);
  let ns: list<u32> = [n, 2]; let i: u32 = 0;
  while i < 3 invariant i <= 3, len(xs) == i + 2 decreases 3 - i
  { xs = append(xs, j);
    j = Two(P2 { l: Arr(xs), r: Obj([KV { k: i, v: j, xs: ns }]) }); i = i + 1 };
  let k = j; match k { Two(p) => { p.l = Null; j = p.r; 0 }, _ => 1 };
  Two(P2 { l: j, r: k }) }""", ([4],)),
        ("recursion, alone and in pairs",
         """type T = | Leaf | Node(T, u32, T)
type R = { a: T, b: T, c: list<bool> }
fn make(d: u32) -> T decreases d uses { clock.deadline }
{ if d == 0 { Leaf } else { let l = make(d - 1); Node(l, d, make(d - 1)) } }
fn flip(t: T, d: u32) -> T decreases d uses { clock.deadline }
{ if d == 0 { t } else { match t { Leaf => Leaf,
  Node(l, v, r) => Node(flip(r, d - 1), v, flip(l, d - 1)) } } }
fn put(t: &mut T, d: u32) -> bool decreases d uses { clock.deadline }
{ if d == 0 { false } else { match t {
  Leaf => { t = Node(Leaf, d, Leaf); true },
  Node(l, v, r) => { let k = put(l, d - 1); t = Node(l, v, r); k } } } }
fn even(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { true } else { odd(n - 1) } }
fn odd(n: u32) -> bool decreases n uses { clock.deadline }
{ if n == 0 { false } else { even(n - 1) } }
fn f(n: u32) -> R uses { clock.deadline }
{ let t = make(3); let u = flip(t, 2); let k = put(u, 5);
  R { a: t, b: u, c: [k, even(n), odd(n)] } }""", ([4], [5])),
        ("an argument that is given, and one that is still wanted",
         """type G = { xs: list<u32>, ys: list<u32>, n: u32 }
type R = { a: G, b: G, c: G, d: u32 }
fn on(g: G) -> G uses { }
{ let r = g; r.n = g.n % 100 + 1; r.xs = [g.n, r.n, len(g.xs)]; r }
fn both(g: G) -> G uses { }
{ let r = g; r.xs = [r.n]; r.ys = g.xs; r }
fn pick(g: G, h: G, k: bool) -> G uses { } { if k { g } else { h } }
fn f(n: u32) -> R requires n < 50 uses { }
{ let g = G { xs: [n], ys: [n, 9], n: n }; let a = on(g); let b = both(g);
  let c = pick(on(on(b)), pick(a, b, n > 4), n > 3); g = both(g);
  R { a: pick(g, g, true), b: a, c: c, d: len(g.ys) % 100 + len(b.xs) % 100 } }""", ([3], [4], [5])),
        ("the lowest value, and what is left of it by -1",
         """type R = { a: i64, b: i64, c: i32 }
fn f(x: i64, y: i64, z: i32) -> R requires y != 0, z != 0 uses { }
{ R { a: x % y, b: if y == -1 { 0 } else { x / y }, c: z % z } }""",
         ([-9223372036854775808, -1, -1], [-9223372036854775808, 3, -2147483648], [-7, -1, 5])),
        ("division and comparing at the ends of a type",
         """type R = { a: i64, b: i64, c: i64, d: i32, e: bool, f: bool, g: i64, h: bool }
fn f(x: i64, y: i64, u: u32, w: u64) -> R
    requires y != 0, y >= -9, y <= 9, u > 0, x > -9223372036854775807, x < 9000000000000000000 uses { }
{ let v: i32 = -7; let one_: i64 = x;
  R { a: x / y, b: x % y, c: x / 3, d: v / 2, e: x < -7, f: u > 4294967290, g: one_ % -4, h: w > 18446744073709551600 } }""",
         ([-9223372036854775806, -1, 3, 18446744073709551610], [-7, 2, 4294967295, 5],
          [8999999999999999999, -3, 1, 8999999999999999999])),
    ]:
        _p, _b = os.path.join(_t, "b.hew"), os.path.join(_t, "b")
        with open(_p, "w") as _f:
            _f.write(_src)
        hewc.build(_p, "f", _b, fuzzc.SAN)
        for _a in _args:
            _want = f"f({', '.join(map(str, _a))}) = " \
                    f"{Interp(parse(_src, _p), _p).call('f', list(_a))}\n"
            _g = subprocess.run([_b, *map(str, _a)], text=True,
                                capture_output=True)
            case(f"compiled as interpreted: {_label} {_a}",
                 _g.stdout == _want and not _g.returncode,
                 f"want {_want}got  {_g.stdout}{_g.stderr[:900]}")

    # What is copied, by the C. `on` may take what `f` gives it, and must not
    # take what `f` still wants.
    for _more, _copies in (("n", 0), ("len(g.xs)", 1)):
        with open(_p, "w") as _f:
            _f.write(f"""type G = {{ xs: list<u32>, n: u32 }}
fn on(g: G) -> G uses {{ }} {{ let r = g; r.n = 7; r }}
fn f(n: u32) -> u32 requires n < 100 uses {{ }}
{{ let g = G {{ xs: [n], n: n }}; let h = on(g); let k = {_more}; h.n % 9 + len(h.xs) % 9 + k % 9 }}""")
        _gd, _gc = hewc.program(_p)
        _c = hewc.emit(_gd, _gc, _p, "f")
        _c = _c[_c.index("_on("):]
        _n = len(re.findall(r"\w+_copy\(", _c))
        case(f"compiled: {_copies} copies where `{_more}` is wanted after", _n == _copies, f"{_n}\n{_c}")

    # A million deep, on half a megabyte of stack. A dead value that
    # is copied, not moved, makes this quadratic, and it times out.
    _p, _b = os.path.join(_t, "deep.hew"), os.path.join(_t, "deep")
    with open(_p, "w") as _f:
        _f.write("""type T = | Leaf | Node(T, T)
fn deep(n: u32) -> T uses { clock.deadline }
{ let t = Leaf; let i: u32 = 0;
  while i < n invariant i <= n decreases n - i
  { t = if i % 2 == 0 { Node(t, Leaf) } else { Node(Leaf, t) }; i = i + 1 }; t }
fn full(t: T) -> bool uses { } { match t { Leaf => false, Node(l, r) => true } }
fn f(n: u32) -> bool uses { clock.deadline }
{ let a = deep(n); let b = a; a = Node(b, a); full(a) && full(b) }""")

    def _small():
        resource.setrlimit(resource.RLIMIT_STACK, (1 << 19, 1 << 19))
    for _fn, _good in (("f", lambda g: g.stdout == "f(1000000) = True\n"),
                       ("deep", lambda g: g.returncode == 1
                        and "out of stack" in g.stderr)):
        hewc.build(_p, _fn, _b)
        try:
            _g = subprocess.run([_b, "1000000"], text=True, timeout=20,
                                capture_output=True, preexec_fn=_small)
            _ok, _why = _good(_g), f"{_g.returncode} {_g.stderr}"
        except subprocess.TimeoutExpired:
            _ok, _why = False, "timed out"
        case("a deep tree is " + ("copied and freed" if _fn == "f" else
             "refused printing") + " without overflowing the stack", _ok, _why)

    # Recursion that runs out of stack says so, at any size of stack, and
    # polls for the deadline on the way. `wide` has a frame of kilobytes.
    _p, _b = os.path.join(_t, "rec.hew"), os.path.join(_t, "rec")
    with open(_p, "w") as _f:
        _f.write("""type W = { a: u64, b: u64, c: u64, d: u64 }
type X = { a: W, b: W, c: W, d: W }
type Y = { a: X, b: X, c: X, d: X }
fn turn(y: Y, n: u64) -> Y uses { } { let q = y; q.a.a.a = n; q.b = y.a; q }
fn wide(y: Y, n: u32) -> Y decreases n uses { clock.deadline }
{ if n == 0 { y } else { let k = turn(y, n); let j = wide(k, n - 1); j.d = k.a; j } }
fn g(n: u32) -> u64 uses { clock.deadline }
{ let w = W { a: 1, b: 2, c: 3, d: 4 }; let x = X { a: w, b: w, c: w, d: w };
  wide(Y { a: x, b: x, c: x, d: x }, n).d.a.a }
fn slim(n: u32) -> u32 decreases n uses { clock.deadline }
{ if n == 0 { 0 } else { slim(n - 1) % 7 ^ n % 5 } }""")
    for _fn, _small_n in (("g", "9"), ("slim", "9")):
        hewc.build(_p, _fn, _b)
        for _pre in (None, _small):
            _g = subprocess.run([_b, _small_n], text=True, preexec_fn=_pre,
                                capture_output=True)
            _h = subprocess.run([_b, "4000000000"], text=True, preexec_fn=_pre,
                                capture_output=True)
            case(f"{_fn} recurses, and stops cleanly out of stack"
                 + " on a small one" * bool(_pre),
                 _g.returncode == 0 and _h.returncode == 1
                 and "out of stack" in _h.stderr,
                 f"{_g.stderr} {_h.returncode} {_h.stderr}")

    def _endless_stack():
        resource.setrlimit(resource.RLIMIT_STACK, (
            resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)
    _g = subprocess.run([_b, "4000000000"], text=True, capture_output=True,
                        preexec_fn=_endless_stack,
                        env={**os.environ, "HEW_DEADLINE_MS": "1"})
    case("a compiled recursive call is interrupted", _g.returncode == 1
         and "interrupted" in _g.stderr, _g.stderr)

    # The cache, against a few lines of Python that cannot be wrong the same way.
    from collections import OrderedDict as _OD
    _b = os.path.join(_t, "lru")
    hewc.build(os.path.join(ROOT, "benchmarks", "lru", "lru.hew"), "main", _b)
    for _size, _n in ((1, 50), (2, 999), (77, 7777), (1000, 30000)):
        _m, _r, _hit = _OD(), [0, 1], 0
        for _ in range(_n):
            _k = []
            for _i in (0, 1):
                _r[_i] = (_r[_i] * 1103515245 + 12345) % 2**31
                _k.append(_r[_i] % (10 * _size))
            if _k[0] in _m:
                del _m[_k[0]]
            elif len(_m) == _size:
                _m.popitem(last=False)
            _m[_k[0]] = True
            if _k[1] in _m:
                _m.move_to_end(_k[1])
                _hit += 1
        _g = subprocess.run([_b], input=f"{_size} {_n}\n", text=True,
                            capture_output=True)
        case(f"lru, {_size} entries: the same hits as a Python model",
             _g.stdout == f"{_hit}\n{_n - _hit}\n", _g.stdout + _g.stderr)
    # The exchange, against its models. The rivals' tests are too big for here.
    for _name, _src, _dir, _cases in (
            ("exchange", "hew-2", "", "right-mixed-3 right-checks "
             "right-amend-full hard-largest-value hard-bad-later 3"),
            ("exchange, changed", "hew-changed", "change", "changed-mixed-3 "
             "changed-thin changed-queue changed-amend-ice changed-kill 5")):
        _x = os.path.join(ROOT, "benchmarks", "exchange")
        _b = os.path.join(_t, _src)
        hewc.build(os.path.join(_x, "entries", _src, "engine.hew"), "main", _b)
        _d = os.path.join(_t, "in_" + _src)
        subprocess.run([sys.executable, os.path.join(_x, _dir, "cases.py"), _d,
                        *_cases.split()], check=True)
        for _c in _cases.split():
            with open(os.path.join(_d, _c + ".in"), "rb") as _f:
                _in = _f.read()
            _g = subprocess.run([_b], input=_in, capture_output=True)
            _m = subprocess.run([sys.executable, os.path.join(
                _x, _dir, "model.py")], input=_in, capture_output=True)
            case(f"{_name}, {_c}: what the model says", _m.returncode == 0
                 and _g.returncode == 0 and _g.stdout == _m.stdout,
                 str(_g.stdout[-200:]) + str(_g.stderr))
    # Each of these is a cache that is wrong, and must not prove.
    import shutil                                                    # noqa: E402
    for _why, _f, _a, _z, _fn in (
            ("evicts the newest", "cache", "let i = first(o);\n    rekey",
             "let i = o.links[0].prev;\n    rekey", "evict"),
            ("forgets a link back", "order", "    o.links[q].prev = p;\n", "",
             "unlink"),
            ("stops a lookup one short", "table", "while p < n && found == 0",
             "while p + 1 < n && found == 0", "scan")):
        _d = os.path.join(_t, "m_" + _f)
        os.makedirs(_d)
        for _x in ("order", "table", "cache"):
            shutil.copy(os.path.join(ROOT, "benchmarks", "lru", _x + ".hew"), _d)
        _p = os.path.join(_d, _f + ".hew")
        _s = open(_p).read()
        assert _s.count(_a) == 1, _why
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        import hewmod as _hm                                         # noqa: E402
        _, _c = _hm.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"a cache that {_why} does not prove",
             any(o.result.kind != "PROVED" for o in _v))

    # What an `ordered` is compiled to, against a sorted list.
    import bisect as _bis                                            # noqa: E402
    _map, _core = (os.path.join(ROOT, *d) for d in (("rigs", "map"), ("core",)))
    _b = os.path.join(_t, "replay")
    hewc.build(os.path.join(_map, "replay.hew"), "main", _b)

    def _replayed(steps, span):
        ks, vs, r, h = [], {}, 1, 0
        for k in range(steps):
            r = (r * 1103515245 + 12345) % 2**31
            kind = r // 65536 % 8
            r = (r * 1103515245 + 12345) % 2**31
            key = k % span if k // 1024 % 4 == 0 else r // 256 % span
            i = _bis.bisect_left(ks, key)
            held = i < len(ks) and ks[i] == key
            if kind < (4 if k // 4096 % 2 == 0 else 1):
                if not held:
                    ks.insert(i, key)
                vs[key] = k
            elif kind < 5:
                if held:
                    del ks[i]
            else:
                j = i + held
                for x in (vs[key] if held else 7,
                          ks[j] if j < len(ks) else 8, ks[i - 1] if i else 9,
                          len(ks)):
                    h = (h * 31 + x) % 1000000007
        return "".join(f"{x}\n" for x in [h, *ks])

    for _steps, _span in ((0, 1), (500, 3), (9000, 200), (30000, 5000),
                          (200000, 1000000)):
        _g = subprocess.run([_b], input=f"{_steps} {_span}\n", text=True,
                            capture_output=True)
        case(f"an ordered map, {_steps} steps over {_span} keys: as a Python model",
             _g.returncode == 0 and _g.stdout == _replayed(_steps, _span),
             _g.stdout[:60] + _g.stderr)
    for _why, _a, _z, _fn in (
            ("loses an item in a split", "from[half].k, n - half);",
             "from[half].k, n - half - 1);", "split"),
            ("forgets a new least key",
             "    dir[d].lo = if i == 0 { key } else { dir[d].lo };\n", "",
             "put_in"),
            ("splits a block and puts the key where it would have gone",
             "        i = rank(pool[dir[d].b].at, dir[d].n, key);\n", "",
             "put_new"),
            ("reuses a block in use", "    dir[d].b = b;\n    dir[d].n = n;\n",
             "    dir[d].n = n;\n", "enter"),
            ("in one arm of an `if`, builds no block",
             "{ more(dir, nd, pool, p, q, w) }", "{ true }", "grow"),
            ("in one arm of an `if`, keeps the old value",
             "        set_in(dir, nd, pool, s.d, s.i, val, q, w);\n", "",
             "set_key"),
            ("in one arm of an `if`, does not count a new key",
             "Size { nd: p.nd, n: n + 1 }", "Size { nd: p.nd, n: n }",
             "set_key")):
        _s = open(os.path.join(_core, "ordered.hew")).read()
        assert _s.count(_a) == 1, _why
        _p = os.path.join(_t, "broken_ordered.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"an ordered map that {_why} does not prove",
             bool(_v) and any(o.result.kind != "PROVED" for o in _v))

    # And what a `map` is, against a dict and the slots its keys are in.
    _b = os.path.join(_t, "replay_hashed")
    hewc.build(os.path.join(_map, "replay_hashed.hew"), "main", _b)

    def _rehashed(steps, span, stride):
        ks, vs, r, h = [], {}, 1, 0
        at = {}
        for k in range(steps):
            r = (r * 1103515245 + 12345) % 2**31
            kind = r // 65536 % 8
            r = (r * 1103515245 + 12345) % 2**31
            key = stride * (k % span if k // 1024 % 4 == 0 else r // 256 % span)
            if kind < (4 if k // 4096 % 2 == 0 else 1):
                if key not in at:
                    at[key] = len(ks)
                    ks.append(key)
                vs[key] = k
            elif kind < 5:
                if key in at:
                    i, last = at.pop(key), ks.pop()
                    if last != key:
                        ks[i], at[last] = last, i
            else:
                for x in (vs[key] if key in at else 7, len(ks)):
                    h = (h * 31 + x) % 1000000007
        return [h, *ks]

    for _steps, _span, _stride, _changes in (
            (0, 1, 1, 0), (500, 3, 1, 0), (30000, 5000, 1, 0),
            (30000, 5000, 1048576, 1), (200000, 1000000, 1, 0),
            (200000, 1000000, 65536, 1)):
        _g = subprocess.run([_b], input=f"{_steps} {_span} {_stride}\n",
                            text=True, capture_output=True)
        _got = [int(x) for x in _g.stdout.split()]
        case(f"a map, {_steps} steps over {_span} keys {_stride} apart: as a "
             "Python model", _g.returncode == 0
             and _got[:1] + _got[2:] == _rehashed(_steps, _span, _stride),
             _g.stdout[:60] + _g.stderr)
        case(f"and its hash {'changes' if _changes else 'does not change'}",
             _got[1:2] == [_changes], f"{_got[:2]}")
    # Nor does the proof of either know what a key is: the other sorts do.
    for _n, _all, _what, _id in (
            (_n, _all, *_x) for _n, _all in (("hashed", 600), ("ordered", 1400))
            for _x in (("a record", "{ a: u64, b: i64, n: u32 }"),
                       ("a u32", "u32"))):
        _s = open(os.path.join(_core, _n + ".hew")).read()
        assert _s.count("type Id    = u64") == 1
        _p = os.path.join(_t, f"other_{_n}.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace("type Id    = u64", "type Id    = " + _id))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c)          # as `check` asks: the quick way gives up
        case(f"{_n}.hew proves with {_what} for a key, all of it",
             len(_v) > _all and all(o.result.kind == "PROVED" for o in _v))
    for _why, _a, _z, _fn in (
            ("changes its hash and leaves its entries",
             "        rehash(es, hs, i, len(hs), fresh)\n", "        true\n",
             "insert"),
            ("in one arm of an `if`, puts a key and does not count it",
             "key, val, fresh, q, w)\n    }", "key, val, fresh, q, w);\n"
             "        n\n    }", "set_key"),
            ("deletes a key and keeps its value", "    vs[i].v = vs[n].v;\n",
             "", "take"),
            ("stops a lookup early", "while i != 0 && es[i].key != key",
             "while i > 1 && es[i].key != key", "seek")):
        _s = open(os.path.join(_core, "hashed.hew")).read()
        assert _s.count(_a) == 1, _why
        _p = os.path.join(_t, "broken_hashed.hew")
        with open(_p, "w") as _o:
            _o.write(_s.replace(_a, _z))
        _, _c = hewmod.program(_p)
        _v = hewvc.verify(_c, only={_fn}, written=False)
        case(f"a map that {_why} does not prove",
             bool(_v) and any(o.result.kind != "PROVED" for o in _v))

    # Maps, compiled and interpreted: held in each other and in lists, copied,
    # changed in place, and with keys that make a `map` change its hash.
    _p = os.path.join(_t, "maps.hew")
    with open(_p, "w") as _o:
        _o.write(MAPS_RUN)
    for _fn, _argss in (("f", ([4], [5], [9])), ("g", ([],)),
                        ("h", ([4], [40])),
                        ("names", ([10], [333])), ("nest", ([4],)),
                        ("alike", ([4, 4], [4, 5])), ("high", ([10], [200])),
                        ("plan", ([10], [400])), ("diary", ([4],)),
                        ("order", ([-1, 5, -1, 5], [-1, 5, 1, 2],
                                   [3, 5, 3, 4])),
                        ("hashed", ([0, 77, -5, 3, 1023],
                                    [99, 2**64 - 1, -5, 200, 2**32 - 1])),
                        ("far", ([40, 1], [400, 1048576], [400, 4294967296]))):
        _d, _c = hewmod.program(_p)
        assert not _c.errors, _c.errors
        _src, _b = os.path.join(_t, "maps.c"), os.path.join(_t, "maps")
        with open(_src, "w") as _o:
            _o.write(hewc.emit(_d, _c, _p, _fn))
        _g = subprocess.run([*hewc.CC, "-fsanitize=address,undefined", _src,
                             "-o", _b], text=True, capture_output=True)
        assert _g.returncode == 0, _g.stderr
        for _a in _argss:
            _g = subprocess.run([_b, *map(str, _a)], text=True,
                                capture_output=True)
            _want = repr(Interp(_d, _p).call(_fn, list(_a)))
            case(f"maps, compiled and interpreted, agree: {_fn}{tuple(_a)}",
                 _g.stdout.split(" = ", 1)[-1].strip() == _want and not _g.stderr,
                 (_g.stdout + _g.stderr)[:300] + " | " + _want[:200])

    # The hash is written twice, once for each way to run.
    _p = os.path.join(_t, "scatter.hew")
    with open(_p, "w") as _o:
        _o.write("fn f(s: u64, k: u64, m: u32) -> u32 uses { } "
                 "{ scatter(s, k, m) }")
    hewc.build(_p, "f", _b := os.path.join(_t, "scatter"))
    _diff = []
    for _a in ((s, k, m) for s in (0, 1, 2**64 - 1, 11400714819323198485)
               for k in (0, 1, 128, 2**32 - 1, 2**32, 2**63 + 12345, 2**64 - 1)
               for m in (0, 6, 1023, 2**32 - 1)):
        _g = subprocess.run([_b, *map(str, _a)], text=True, capture_output=True)
        if _g.stdout.split(" = ")[-1].strip() != str(hewrun.scatter(*_a)):
            _diff.append((_a, _g.stdout))
    case("scatter, compiled and interpreted, is one hash", not _diff,
         f"{_diff[:2]}")

    for _label, _frag, _src in [
        ("an unproved program", "not proved",
         "fn f(n: u32) -> u32 uses { } { n + 1 }"),
        ("recursion whose measure does not fall", "recursive measure falls",
         "fn f(n: u32) -> u32 decreases n uses { clock.deadline } "
         "{ if n == 0 { 0 } else { f(n) } }"),
        ("comparing sums", "`==` on S and S",
         "type S = | A | B(u32) fn f(n: u32) -> bool uses { } { B(n) == A }"),
        ("a record inside itself with no sum between", "no sum type between",
         "type R = { kids: list<R>, v: u32 } fn f(n: u32) -> R uses { } "
         "{ let e: list<R> = []; R { kids: e, v: n } }"),
        ("a type with no finite value", "no finite value",
         "type T = | N(T, T) fn f(n: u32) -> u32 uses { } { n }"),
        ("a host function", "no body",
         "fn h() -> u32 fn f(n: u32) -> u32 uses { } { h() }"),
        ("a function that can fail", "can fail",
         "fn f(n: u32) -> u32 uses { } fails { Z when n == 0 } "
         "{ if n == 0 { raise Z } else { n } }"),
    ]:
        _p = os.path.join(_t, "r.hew")
        with open(_p, "w") as _f:
            _f.write(_src)
        try:
            hewc.compile_c(_p, "f")
            case(f"the backend refuses {_label}", False, "accepted")
        except hewc.Refused as e:
            case(f"the backend refuses {_label}", _frag in str(e), str(e))

# The sparse array of VACID-0: proved, refuted when broken, and run.
import random                                                        # noqa: E402

VACID = os.path.join(ROOT, "benchmarks", "vacid")
SPARSE = os.path.join(VACID, "sparse.hew")
REPLAY = os.path.join(VACID, "replay.hew")


def replayed(n, ops):
    """What `replay` must return, by a dictionary with default 0."""
    a, reads = {}, []
    for op in ops:
        i, w = op // 2 % n, op // 65536 % 1000
        if op % 2:
            a[i] = w if w < 500 else 500 - w
        else:
            reads.append(a.get(i, 0))

    def ints(xs):
        return "[" + ", ".join(f"Int {{v: {x}}}" for x in xs) + "]"
    return (f"Out {{reads: {ints(reads)}, "
            f"last: {ints(a.get(i, 0) for i in range(n))}}}",
            len(a) == n)


for _path, _least, _most in ((SPARSE, 150, 1_700_000),
                             (REPLAY, 150, 3_000_000)):
    _obs = hewvc.verify(hewc.program(_path)[1])
    _name = os.path.basename(_path)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case(f"{_name}: every obligation is proved", not _bad, f"{_bad}")
    case(f"{_name}: and there are enough of them", len(_obs) >= _least,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case(f"{_name}: and cheaply", _spent < _most, f"{_spent} steps")

with tempfile.TemporaryDirectory() as _t:
    _b = os.path.join(_t, "h")
    hewc.build(SPARSE, "harness", _b)
    _g = subprocess.run([_b, "5"], text=True, capture_output=True)
    case("sparse array: the paper's harness holds, compiled",
         _g.stdout == "harness(5) = True\n", _g.stdout + _g.stderr)

    # `put` broken three ways: each refuted, and each trapping when run.
    _src = open(SPARSE, encoding="utf-8").read()
    _write = "            s.back[s.n].p = i;\n"
    _broken = os.path.join(_t, "sparse.hew")
    for _label, _old, _new in (
            ("skips a write", _write, ""),
            ("writes the wrong index", _write, "            s.back[i].p = i;\n"),
            ("forgets n", "            s.n = s.n + 1;\n", "")):
        case(f"sparse array: the text to break, to make `put` that {_label}, "
             "occurs once", _src.count(_old) == 1, str(_src.count(_old)))
        with open(_broken, "w") as _f:
            _f.write(_src.replace(_old, _new))
        _d, _c = hewc.program(_broken)
        _kinds = [o.result.kind for o in hewvc.verify(_c, {"put"})]
        case(f"sparse array: `put` that {_label} is refuted",
             "REFUTED" in _kinds, f"{_kinds}")
        try:
            _r = Interp(_d, _broken).call("harness", [9])
            case(f"sparse array: `put` that {_label} traps", False, f"{_r}")
        except HewError:
            case(f"sparse array: `put` that {_label} traps", True)
    try:
        hewc.compile_c(_broken, "harness")
        case("sparse array: a broken one is not compiled", False, "accepted")
    except hewc.Refused as e:
        case("sparse array: a broken one is not compiled",
             "not proved" in str(e), str(e))

    # That there is always room rests on `full`, and on nothing else.
    case("sparse array: the lemma is used once",
         _src.count("            full(s, i)\n") == 1)
    with open(_broken, "w") as _f:
        _f.write(_src.replace("            full(s, i)\n", "            true\n"))
    _kinds = [o.result.kind for o in hewvc.verify(
        hewc.program(_broken)[1], {"put"})]
    case("sparse array: without the counting argument `put` does not prove",
         any(k != "PROVED" for k in _kinds), f"{_kinds}")

    # Compiled, against the model, on arrays of junk.
    _b = os.path.join(_t, "replay")
    hewc.build(REPLAY, "replay", _b)
    _r = random.Random(2010)
    _runs = [(n, _r.randrange(2 ** 32),
              [_r.randrange(2 ** 32) for _ in range(600)])
             for n in (1, 2, 7, 32, 100) for _ in range(3)]

    def _differs(exe):
        bad = []
        for n, seed, ops in _runs:
            g = subprocess.run([exe, str(n), str(seed), str(ops)], text=True,
                               capture_output=True)
            want = replayed(n, ops)[0]
            if g.returncode or g.stdout.partition(" = ")[2] != want + "\n":
                bad.append((n, seed))
        return bad
    _wrong = _differs(_b)
    case("sparse array: compiled as the model",
         not _wrong, f"(n, seed): {_wrong}")
    case("sparse array: and some of those runs fill the array",
         any(replayed(n, ops)[1] for n, _, ops in _runs))
    _n, _seed, _ops = 3, 1, _runs[0][2][:40]
    _d, _ = hewc.program(REPLAY)
    _got = str(Interp(_d, REPLAY).call("replay", [_n, _seed, list(_ops)]))
    case("sparse array: interpreted as the model",
         _got == replayed(_n, _ops)[0], _got)

    # The comparison can fail: a broken `put`, compiled without its proof.
    with open(_broken, "w") as _f:
        _f.write(_src.replace(_write, "            s.back[i].p = i;\n"))
    _p = os.path.join(_t, "replay.hew")
    with open(_p, "w") as _f:
        _f.write(open(REPLAY, encoding="utf-8").read())
    _d, _c = hewc.program(_p)
    _x = os.path.join(_t, "wrong")
    subprocess.run(hewc.CC + ["-x", "c", "-", "-o", _x], check=True,
                   input=hewc.emit(_d, _c, _p, "replay"), text=True)
    case("sparse array: the comparison catches a broken `put`", _differs(_x))

# The heap of VACID-0, and the sort: the same again. That the output holds the
# input's items is claimed apart from its being in order, and tested apart.
HEAP = os.path.join(VACID, "heap.hew")
HEAPSORT = os.path.join(VACID, "heapsort.hew")

# heapsort.hew uses heap.hew, so this is every obligation in both, once.
_hd, _hc = hewc.program(HEAPSORT)
_obs = hewvc.verify(_hc)
_bad = [(o.owner, o.kind, o.result.kind) for o in _obs
        if o.result.kind != "PROVED"]
case("heap: every obligation is proved", not _bad, f"{_bad}")
case("heap: and there are enough of them", len(_obs) >= 600,
     f"{len(_obs)} obligations")
_spent = sum(max(o.result.cost, 0) for o in _obs)
case("heap: and cheaply", _spent < 25_000_000, f"{_spent} steps")
_top = max(o.result.cost for o in _obs)
case("heap: and none is near the limit", _top < hewvc.RLIMIT // 4,
     f"{_top} steps")


def compiled(d, c, path, entry, out):
    """Compile without asking again whether it is proved."""
    subprocess.run(hewc.CC + ["-x", "c", "-", "-o", out], check=True,
                   input=hewc.emit(d, c, path, entry), text=True)


with tempfile.TemporaryDirectory() as _t:
    _d, _c = hewc.program(HEAP)
    case("heap: nothing in it is trusted",
         not [f for f in _c.fns.values() if f.body is None])
    _b = os.path.join(_t, "h")
    compiled(_d, _c, HEAP, "harness", _b)
    _g = subprocess.run([_b], text=True, capture_output=True)
    case("heap: the paper's harness holds, compiled",
         _g.stdout == "harness() = True\n", _g.stdout + _g.stderr)

    _src = open(HEAP, encoding="utf-8").read()
    _broken = os.path.join(_t, "heap.hew")
    _arr = [5, 3, 9, 3, 8, 1, 7, 2]

    def _break(old, new, what, only):
        """The program with that change, and what does not prove of the
           functions it could matter to: the rest see contracts."""
        case(f"heap: the text to break, to {what}, occurs once",
             _src.count(old) == 1, str(_src.count(old)))
        with open(_broken, "w") as f:
            f.write(_src.replace(old, new))
        d, c = hewc.program(_broken)
        return d, c, {(o.owner, o.kind, o.result.kind)
                      for o in hewvc.verify(c, only)
                      if o.result.kind != "PROVED"}

    def _traps(d):
        try:
            Interp(d, _broken).call(
                "heap_sort", [[Record("Int", {"v": v}) for v in _arr]])
            return False
        except HewError:
            return True

    _zero = ("    h.cells[c].v = v;\n", "    h.cells[c].v = 0;\n")
    _contract = "body satisfies its contract"
    for _what, _owner, _old, _new in (
            ("lose the values, and sort to all zeros", "put", *_zero),
            ("sink past the greater child", "below",
             "h.cells[l + 1].v < h.cells[l].v",
             "h.cells[l + 1].v > h.cells[l].v"),
            ("stop rising below the root", "insert",
             "while hole > 1 && e < h.cells[hole / 2].v",
             "while hole > 1 && e < h.cells[hole / 2].v && hole > 3")):
        _d, _c, _bad = _break(_old, _new, _what, {_owner})
        case(f"heap: to {_what} is refuted, in `{_owner}`",
             _bad == {(_owner, _contract, "REFUTED")}, f"{_bad}")
        case(f"heap: to {_what} traps", _traps(_d))
    try:
        hewc.compile_c(_broken, "harness")
        case("heap: a broken one is not compiled", False, "accepted")
    except hewc.Refused as e:
        case("heap: a broken one is not compiled", "not proved" in str(e),
             str(e))

    # In order is not enough. A sort that writes one item twice, and so
    # drops another, is caught though what it leaves is in order; the solver
    # finds no counterexample, but it does not pass.
    _d, _c, _bad = _break(
        "        arr[i].v = x.v;\n",
        "        arr[i].v = if i == 1 { arr[0].v } else { x.v };\n",
        "write an item twice", {"heap_sort"})
    case("heap: a sort that writes an item twice does not prove", bool(_bad))
    case("heap: a sort that writes an item twice traps", _traps(_d))
    # And the harness needs to be told that the items are the same ones.
    _d, _c, _bad = _break(
        "             same_items(old(arr), arr, result)\n",
        "             len(arr) == old(len(arr))\n",
        "promise order alone", {"heap_sort", "harness"})
    case("heap: without the same items, the paper's harness is refuted",
         _bad == {("harness", _contract, "REFUTED")}, f"{_bad}")

    # Compiled, against Python's sort: the values, and the pairing itself.
    def _sorts(exe):
        """The inputs it gets wrong, and whether any output was disordered."""
        r, bad, tangled = random.Random(2010), [], False
        for n in (0, 1, 2, 3, 8, 31, 200, 1000):
            for top in (2, n + 1, 2 ** 31 - 1):
                xs = [r.randint(-top - (top > 2 ** 30), top)
                      for _ in range(n)]
                g = subprocess.run([exe, str(xs)], text=True,
                                   capture_output=True)
                now, sep, how = g.stdout.partition(" = ")[2].partition("how:")
                frm, _, to = how.partition("to:")
                now, frm, to = ([int(x) for x in re.findall(
                    r": (-?\d+)}", part)] for part in (now, frm, to))
                tangled |= now != sorted(now)
                if g.returncode or not sep or now != sorted(xs) \
                        or sorted(frm) != list(range(n)) \
                        or [xs[j] for j in frm] != now \
                        or [frm[i] for i in to] != list(range(n)):
                    bad.append(n)
        return bad, tangled
    _b = os.path.join(_t, "sorted")
    compiled(_hd, _hc, HEAPSORT, "sorted", _b)
    _wrong, _ = _sorts(_b)
    case("heap: compiled as Python sorts, and paired as it says", not _wrong,
         f"{_wrong}")
    # The comparison can fail, and on items alone: compiled without its
    # proof, the one that loses the values is in order every time.
    _break(*_zero, "lose the values again", {"put"})
    _p = os.path.join(_t, "heapsort.hew")
    with open(_p, "w") as _f:
        _f.write(open(HEAPSORT, encoding="utf-8").read())
    _d, _c = hewc.program(_p)
    _x = os.path.join(_t, "wrong")
    compiled(_d, _c, _p, "sorted", _x)
    _wrong, _tangled = _sorts(_x)
    case("heap: the comparison catches wrong items that are in order",
         bool(_wrong) and not _tangled, f"{_wrong} {_tangled}")

# The LRAT checker. That it is right is proved, about any assignment. That
# the assignment is any at all rests on no code reading it, which is not
# something hew can state, so it is settled here from the syntax tree.
LRAT = os.path.join(ROOT, "benchmarks", "lrat", "lrat.hew")


def read_by_code(decls, ghost="a", of="Flag"):
    """Where the body of a function does anything with its ghost parameter
       but hand it to another function as that one's ghost."""
    fns = {f.name: f for f in decls if isinstance(f, hewast.FnDecl)}
    place = {n: i for n, f in fns.items() if f.kind == "fn"
             for i, p in enumerate(f.params)
             if p.name == ghost and of in str(p.ty)}

    def visit(n):
        if isinstance(n, hewast.While):
            return visit(n.cond) + visit(n.body)
        if isinstance(n, hewast.Name):
            return [n] if n.id == ghost else []
        out = []
        for c in hewrun.children(n):
            if isinstance(n, hewast.Call) and isinstance(n.fn, hewast.Name) \
                    and n.fn.id in place and isinstance(c, hewast.Name) \
                    and c is n.args[place[n.fn.id]]:
                continue
            out += visit(c)
        return out
    return place, [(n, x.line) for n in place for x in visit(fns[n].body)]


def tree_proof(clauses, nvars):
    """An LRAT proof by splitting on every variable in turn, or None if some
       assignment satisfies the clauses."""
    steps, free = [], [len(clauses) + 1]

    def go(lits):
        for i, c in enumerate(clauses):
            if all(-x in lits for x in c):
                return i + 1
        if len(lits) == nvars:
            return None
        kids = [go(lits + [s * (len(lits) + 1)]) for s in (1, -1)]
        if None in kids:
            return None
        me, free[0] = free[0], free[0] + 1
        steps.append([me, [-x for x in lits], kids])
        return me
    return None if go([]) is None else steps


def lrat_text(steps):
    return "".join(f"{i} {''.join(f'{x} ' for x in c)}0 "
                   f"{''.join(f'{h} ' for h in hs)}0\n" for i, c, hs in steps)


def cnf_text(nvars, clauses):
    return f"p cnf {nvars} {len(clauses)}\n" + "".join(
        "".join(f"{x} " for x in c) + "0\n" for c in clauses)


def lrat_says(exe, cnf, proof, size=None):
    g = subprocess.run([exe], text=True, capture_output=True,
                       input=f"{len(cnf) if size is None else size}\n{cnf}"
                             f"{proof}")
    said = g.stdout.rstrip("\n")
    return said if g.returncode == (said != "VERIFIED") else \
        f"{said!r}, exit {g.returncode}"


def solvable(nvars, clauses):
    return any(all(any((x > 0) == bool(m >> abs(x) - 1 & 1) for x in c)
                   for c in clauses) for m in range(2 ** nvars))


_ld, _lc = hewc.program(LRAT)
_obs = hewvc.verify(_lc)
_bad = [(o.owner, o.kind, o.result.kind) for o in _obs
        if o.result.kind != "PROVED"]
case("lrat: every obligation is proved", not _bad, f"{_bad}")
case("lrat: and there are enough of them", len(_obs) >= 460,
     f"{len(_obs)} obligations")
_spent = sum(max(o.result.cost, 0) for o in _obs)
case("lrat: and cheaply", _spent < 25_000_000, f"{_spent} steps")
_top = max(o.result.cost for o in _obs)
case("lrat: and none is near the limit", _top < hewvc.RLIMIT // 3,
     f"{_top} steps")
case("lrat: nothing is trusted but reading and writing",
     {f.name for f in _lc.fns.values() if f.body is None}
     == {"read", "write"})
_place, _reads = read_by_code(parse(open(LRAT, encoding="utf-8").read(), LRAT))
case("lrat: the assignment goes to `check`, and on to what it calls",
     set(_place) == {"check", "hints", "step"}, f"{_place}")
case("lrat: and no code reads it", not _reads, f"{_reads}")

with tempfile.TemporaryDirectory() as _t:
    _src = open(LRAT, encoding="utf-8").read()
    _broken = os.path.join(_t, "lrat.hew")
    for _what, _old, _new in (
            ("its length is taken", "    let now: u32 = 0;\n",
             "    let now: u32 = len(a);\n"),
            ("a fact is asked in code", "    let now: u32 = 0;\n",
             "    let now: u32 = if holds(a, 0) { 1 } else { 0 };\n"),
            ("it is bound to another name", "    let now: u32 = 0;\n",
             "    let now: u32 = 0;\n    let b = a;\n")):
        assert _src.count(_old) == 1
        _, _reads = read_by_code(parse(_src.replace(_old, _new), LRAT))
        case(f"lrat: that no code reads it can fail: {_what}",
             [n for n, _ in _reads] == ["check"], f"{_reads}")

    # Checkers that accept too much. None may prove.
    _any = ("why = if found { fine() } else { no_conflict() };",
            "why = fine();")
    for _what, _owner, _old, _new in (
            ("needs no conflict", "hints", *_any),
            ("takes a RAT step on trust", "hints", "why = rat_step();",
             "why = fine();"),
            ("marks the literal and not its negation", "step",
             "mark[neg(u)].v = now", "mark[u].v = now"),
            ("overlooks a second literal", "unit", "{ l } else { stuck() }",
             "{ l } else { u }"),
            ("keeps the marks of the last clause", "check",
             "now = now + 1;", "now = max(now, 1);"),
            ("stops at any clause", "check", "if from == to {",
             "if from <= to {")):
        case(f"lrat: the text to break, so that it {_what}, occurs once",
             _src.count(_old) == 1, str(_src.count(_old)))
        with open(_broken, "w") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = [o.result.kind for o in hewvc.verify(
            hewc.program(_broken)[1], {_owner})]
        case(f"lrat: one that {_what} is refuted", "REFUTED" in _kinds,
             f"{set(_kinds)}")

    _exe = os.path.join(_t, "lrat")
    compiled(_ld, _lc, LRAT, "main", _exe)
    with open(_broken, "w") as _f:
        _f.write(_src.replace(*_any))
    _wrong = os.path.join(_t, "wrong")
    compiled(*hewc.program(_broken), _broken, "main", _wrong)

    _four = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"
    _two, _end = "5 2 0 1 2 0\n", "6 0 5 3 4 0\n"
    for _what, _cnf, _proof, _want in (
            ("a proof", _four, _two + _end, "VERIFIED"),
            ("one that deletes what is done with", _four,
             _two + "5 d 1 2 0\n" + _end, "VERIFIED"),
            ("one whose numbers skip", _four, _two + "90 0 5 3 4 0\n",
             "VERIFIED"),
            ("one with more hints than it needs", _four,
             _two + "6 0 5 3 4 1 0\n", "VERIFIED"),
            ("an empty clause in the CNF", "p cnf 1 1\n0\n", "2 0 1 0\n",
             "VERIFIED"),
            ("comments, and a clause over two lines",
             "c x\n" + _four.replace("1 2 0", "1\n2 0", 1) + "%\n0\n",
             _two + _end, "VERIFIED"),
            ("a wrong hint", _four, "5 2 0 1 3 0\n" + _end,
             "step 5: hint not unit"),
            ("a dropped hint", _four, "5 2 0 1 0\n" + _end,
             "step 5: no conflict"),
            ("a dropped step", _four, _end, "step 6: missing clause"),
            ("a clause deleted too soon", _four, _two + "5 d 3 0\n" + _end,
             "step 6: missing clause"),
            ("a deletion of nothing", _four, _two + "5 d 7 0\n" + _end,
             "step 5: missing clause"),
            ("a clause that uses itself", _four, "5 2 0 5 0\n",
             "step 5: missing clause"),
            ("a number used twice", _four, _two + "5 0 5 3 4 0\n",
             "step 5: bad clause number"),
            ("a RAT step", _four, "5 2 0 -3 1 0\n" + _end,
             "step 5: RAT step"),
            ("a step with no hints", _four, "5 0 0\n",
             "step 5: no conflict"),
            ("a new variable", _four, "5 3 0 1 0\n",
             "step 5: unknown variable"),
            ("a proof cut short", _four, _two, "step 5: no empty clause"),
            ("a proof cut in a step", _four, _two + "6 0 5 3",
             "step 6: bad syntax"),
            ("no proof", _four, "", "step 0: no empty clause"),
            ("a word", _four, "5 2 0 one 0\n", "step 5: bad syntax"),
            ("fewer clauses than the header says",
             _four.replace("2 4", "2 5"), _two + _end, "bad CNF"),
            ("more clauses than the header says",
             _four.replace("2 4", "2 3"), _two + _end, "bad CNF"),
            ("a variable over the header's", _four.replace("2 4", "1 4"),
             _two + _end, "bad CNF"),
            ("a clause with no end", _four[:-2], _two + _end, "bad CNF"),
            ("no header", _four.partition("\n")[2], _two + _end, "bad CNF"),
            ("a word in the CNF", _four + "x 0\n", _two + _end, "bad CNF")):
        _got = lrat_says(_exe, _cnf, _proof)
        case(f"lrat: {_what}", _got == (
            _want if _want == "VERIFIED" else f"NOT VERIFIED: {_want}"), _got)
    _got = lrat_says(_exe, _four, "", 999)
    case("lrat: a CNF shorter than it says", _got == "NOT VERIFIED: bad CNF",
         _got)

    # Small formulas, whose assignments can all be tried. A proof is made for
    # one with no solution, then the formula, the proof or both are damaged.
    _r = random.Random(2017)

    def _damage(steps):
        steps = [[i, list(c), list(h)] for i, c, h in steps]
        s = _r.choice(steps)
        how = _r.randrange(6)
        if how == 0:
            s[2][_r.randrange(2)] = _r.randrange(1, steps[-1][0])
        elif how == 1:
            s[2].pop(_r.randrange(2))
        elif how == 2 and len(steps) > 1:
            steps.remove(s)
        elif how == 3 and s[1]:
            s[1].pop(_r.randrange(len(s[1])))
        elif how == 4 and s[1]:
            k = _r.randrange(len(s[1]))
            s[1][k] = -s[1][k]
        else:
            s[2].reverse()
        return steps

    def _fuzz(exe, tries):
        """Proofs refused that are good; formulas said to have no solution
           that have one; and how many damaged ones had, and had not."""
        refused = lies = open_ = shut = 0
        while open_ < tries:
            n = _r.randrange(2, 5)
            cs = [[x * _r.choice((1, -1)) for x in
                   _r.sample(range(1, n + 1), _r.randrange(1, min(n, 3) + 1))]
                  for _ in range(_r.randrange(4, 24))]
            if solvable(n, cs):
                continue
            # Without what it can spare, so that damage is felt.
            for c in list(cs):
                if not solvable(n, [x for x in cs if x is not c]):
                    cs = [x for x in cs if x is not c]
            steps = tree_proof(cs, n)
            if not steps:
                continue
            refused += lrat_says(exe, cnf_text(n, cs), lrat_text(steps)) \
                != "VERIFIED"
            worse = [list(c) for c in cs]
            k = _r.randrange(len(cs))
            if _r.randrange(2):
                worse[k] = [1, -1]
            else:
                worse[k][0] = -worse[k][0]
            for c, p in ((worse, steps), (cs, _damage(steps)),
                         (worse, _damage(steps))):
                yes = lrat_says(exe, cnf_text(n, c), lrat_text(p)) \
                    == "VERIFIED"
                can = solvable(n, c)
                open_, shut = open_ + can, shut + (not can)
                lies += yes and can
        return refused, lies, open_, shut
    _refused, _lies, _open, _shut = _fuzz(_exe, 300)
    case("lrat: good proofs are accepted", _refused == 0, f"{_refused}")
    case("lrat: nothing with a solution is said to have none", _lies == 0,
         f"{_lies} of {_open}")
    _, _lies, _, _ = _fuzz(_wrong, 40)
    case("lrat: and a checker that needs no conflict is caught at it",
         _lies > 0)

    # What the theorem does not reach: that the clauses are the file's.
    _it, _differ = Interp(_ld, LRAT), []
    for _ in range(40):
        _n = _r.randrange(1, 40)
        _cs = [[_r.randrange(1, _n + 1) * _r.choice((1, -1))
                for _ in range(_r.randrange(0, 5))]
               for _ in range(_r.randrange(0, 9))]
        _text = "".join(_r.choice(("", "c 1 0\n", "\n", " \t\r\n"))
                        for _ in range(3)) + f"p cnf {_n}  {len(_cs)}\n"
        for _c in _cs:
            _text += "".join(f"{x}{_r.choice((' ', '  ', chr(10), chr(9)))}"
                             for x in [*_c, 0]) + _r.choice(("", "\nc 5 0\n"))
        _text += _r.choice(("", "%\n0\n"))
        _f = _it.call("cnf", [[Record("Byte", {"b": b})
                               for b in _text.encode()], 0, len(_text)]).fields
        _ls = [x.fields["x"] for x in _f["lits"]]
        _back = [[(x // 2 + 1) * (-1 if x % 2 else 1) for x in
                  _ls[s.fields["from"]:s.fields["to"]]] for s in _f["spans"]]
        if _f["why"] or _back != _cs or _f["nlits"] != 2 * _n:
            _differ.append(_text)
    case("lrat: the CNF is read as Python reads it", not _differ,
         f"{_differ[:1]}")

# The solver that checks its own proofs. It is not proved right, so what
# matters is that a wrong one is not believed.
SATLIBS = os.path.join(ROOT, "benchmarks", "satlib")
CHECKED = os.path.join(SATLIBS, "checked.hew")
with tempfile.TemporaryDirectory() as _t:
    _exe, _chk = os.path.join(_t, "checked"), os.path.join(_t, "lrat")
    hewc.build(CHECKED, "main", _exe)
    compiled(_ld, _lc, LRAT, "main", _chk)

    def _solved(exe, cnf):
        g = subprocess.run([exe], text=True, input=cnf, capture_output=True)
        said, _, rest = g.stdout.partition("\n")
        return said, rest

    _r, _bad, _both = random.Random(250), [], set()
    _some = []
    for _ in range(300):
        _n = _r.randrange(1, 13)
        _cs = [[x * _r.choice((1, -1)) for x in
                _r.choices(range(1, _n + 1), k=_r.choice((1, 2, 3, 3, 3, 3)))]
               for _ in range(_r.randrange(1, 5 * _n + 2))]
        if not _r.randrange(40):
            _cs.append([])
        _some.append((_n, _cs, solvable(_n, _cs)))
        _said, _rest = _solved(_exe, cnf_text(_n, _cs))
        _both.add(_said)
        if _said != ("s SATISFIABLE" if _some[-1][2] else "s UNSATISFIABLE") \
                or not _some[-1][2] and lrat_says(
                    _chk, cnf_text(_n, _cs), _rest) != "VERIFIED":
            _bad.append((_cs, _said))
    case("satlib: answers as trying every assignment does, with a proof",
         not _bad and len(_both) == 2, f"{_bad[:1]}")

    # Broken solvers, compiled as they are: none is claimed to be proved.
    for _f in ("checked.hew", "lrat.hew"):
        shutil.copy(os.path.join(SATLIBS, _f), _t)
    _src = open(os.path.join(SATLIBS, "satlib.hew"), encoding="utf-8").read()
    for _what, _old, _new in (
            ("finds a solution and says there is none",
             "status = if s.bad { 3 } else { 1 };", "status = 0;"),
            ("learns the wrong literal", "out.ls[0].x = neg(l);",
             "out.ls[0].x = l;"),
            ("leaves out the reasons", "p.used[l / 2].on = p.on;", "")):
        case(f"satlib: the text to break, so that it {_what}, occurs once",
             _src.count(_old) == 1, str(_src.count(_old)))
        with open(os.path.join(_t, "satlib.hew"), "w") as _f:
            _f.write(_src.replace(_old, _new))
        _x = os.path.join(_t, "wrong")
        _p = os.path.join(_t, "checked.hew")
        compiled(*hewc.program(_p), _p, "main", _x)
        _said = [(_solved(_x, cnf_text(n, cs))[0], can)
                 for n, cs, can in _some]
        case(f"satlib: one that {_what} is found out",
             ("s UNSATISFIABLE", True) not in _said
             and any(x == "s UNKNOWN" for x, _ in _said),
             f"{[(x, _said.count(x)) for x in set(_said)]}")

# The Duke Nukem 3D asset readers. No game data is in this repository, so
# the archive is made here, one of each thing; ref.py reads it with none of
# the same code, and the two have to print the same.
DUKE = os.path.join(ROOT, "examples", "duke")
REPORT = os.path.join(DUKE, "report.hew")


def _grp(files):
    return (b"KenSilverman" + struct.pack("<I", len(files))
            + b"".join(struct.pack("<12sI", n, len(b)) for n, b in files)
            + b"".join(b for _, b in files))


def _level(point2=0, wall_x=-512, walls=3, sector=0, start=0, version=7,
           around=3):
    """One triangle, with a sprite where E1L6 has one: off the map."""
    return (struct.pack("<iiiihH", version, 64, -64, -8192, 512, start)
            + struct.pack("<H", 1)
            + struct.pack("<HHiiHHHhb3BHhb3BBxhhh", 0, around, -9000, 9000, 1, 64,
                          89, -300, -5, 1, 2, 3, 181, 300, 7, 4, 5, 6, 239,
                          -1, 32767, -1)
            + struct.pack("<H", walls)
            + b"".join(struct.pack("<iiHhhHHHb5Bhhh", x, y, p, -1, -1, 1, 2, 3,
                                   -1, 5, 6, 7, 8, 9, -2, 10, -1)
                       for x, y, p in ((wall_x, 0, 1), (512, 0, 2),
                                       (0, 131072, point2)))
            + struct.pack("<H", 1)
            + struct.pack("<iiiHHbBBxBBbbH6hhhh", 536868862, -7, 8, 32768, 1405,
                          -3, 4, 32, 40, 41, -1, 1, sector, 0, 2047, -1, 1, 2,
                          -3, 4, 5, -1))


def _tiles(last=2, w=(3, 0, 2)):
    return (struct.pack("<4i", 1, 2816, 0, last)
            + struct.pack("<3h3h3I", *w, 5, 9, 4, 0, 1, 0x80000001)
            + bytes(range(100, 123)))


_colours = (bytes(i % 64 for i in range(768)) + struct.pack("<H", 2)
            + bytes(range(256)) * 2 + bytes(65536))
_whole = [(b"E1L1.MAP", _level()), (b"TILES000.ART", _tiles()),
          (b"PALETTE.DAT", _colours), (b"A.MID", b"MThd"), (b"NONE.VOC", b"")]
with tempfile.TemporaryDirectory() as _t:
    _rd, _rc = hewc.program(REPORT)
    _obs = hewvc.verify(_rc)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case("duke: every obligation is proved", not _bad, f"{_bad}")
    case("duke: and there are enough of them", len(_obs) >= 700,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case("duke: and cheaply", _spent < 6_000_000, f"{_spent} steps")
    _b, _g = os.path.join(_t, "report"), os.path.join(_t, "x.grp")
    compiled(_rd, _rc, REPORT, "main", _b)

    def _report(blob):
        r = subprocess.run([_b], input=blob, capture_output=True)
        return r.returncode, r.stdout.decode()
    with open(_g, "wb") as _f:
        _f.write(_grp(_whole))
    _want = subprocess.run([sys.executable, os.path.join(DUKE, "ref.py"), _g],
                           capture_output=True, text=True).stdout
    _got = _report(_grp(_whole))
    case("duke: a report is what the reference reads",
         _got == (0, _want) and _want.count("\n") == 271, f"{_got[0]}")

    # Files that lie, each about one thing.
    # The Atomic Edition's E4L1 has three of these, and E3L4 one.
    _two = _grp([(b"M.MAP", _level(around=2))])
    with open(_g, "wb") as _f:
        _f.write(_two)
    _want = subprocess.run([sys.executable, os.path.join(DUKE, "ref.py"), _g],
                           capture_output=True, text=True).stdout
    case("duke: a sector may have two walls and no room between them",
         _report(_two) == (0, _want) and "S 0 0 0 2 " in _want,
         f"{_report(_two)}")
    _all = _grp(_whole)
    for _label, _blob, _says in [
            ("not a GRP", b"PWAD" + _all[4:], (1, "")),
            ("cut short", _all[:-1], (1, "")),
            ("more files than it holds",
             _all[:12] + b"\xff\xff\xff\xff" + _all[16:], (1, "")),
            ("a size that wraps",
             _all[:28] + b"\xf0\xff\xff\xff" + _all[32:], (1, ""))]:
        case(f"duke: refused, {_label}", _report(_blob) == _says,
             f"{_report(_blob)[0]}")
    for _label, _name, _body, _says in [
            ("a version it does not know", b"M.MAP", _level(version=6), "E 0 2 6"),
            ("more walls than there are", b"M.MAP", _level(walls=4), "E 0 3 0"),
            ("more walls than the engine holds", b"M.MAP", _level(walls=8193),
             "E 0 3 0"),
            ("a start in no sector", b"M.MAP", _level(start=1), "E 0 4 1"),
            ("a sector with one wall", b"M.MAP", _level(around=1), "E 0 5 0"),
            ("a wall leading nowhere", b"M.MAP", _level(point2=3), "E 0 6 2"),
            ("a wall off the grid", b"M.MAP", _level(wall_x=-131073), "E 0 6 0"),
            ("a sprite in no sector", b"M.MAP", _level(sector=1), "E 0 7 0"),
            ("a tile past the end", b"T.ART", _tiles(w=(3, 1, 2)), "X 0"),
            ("a negative width", b"T.ART", _tiles(w=(3, -1, 2)), "X 0"),
            ("more tiles than the engine holds", b"T.ART", _tiles(last=6144),
             "X 0"),
            ("a palette cut short", b"PALETTE.DAT", _colours[:-1], "X 0")]:
        _got = _report(_grp([(_name, _body)]))
        case(f"duke: refused, {_label}",
             _got[0] == 2 and _says in _got[1].splitlines(), f"{_got}")

    # Without its check the read is refuted, not merely untested.
    for _file, _old, _new, _fn in [
            ("grp.hew", "size > len(xs) - at", "size > len(xs)", "entries"),
            ("art.hew", "t.size > stop - p", "t.size > stop", "tiles"),
            ("map.hew", "go = wall_ok(v, sectors, n)", "go = true", "walls")]:
        _dir = os.path.join(_t, _fn)
        shutil.copytree(DUKE, _dir)
        _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
        with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = {o.result.kind for o in hewvc.verify(
            hewc.program(os.path.join(_dir, _file))[1], {_fn})}
        case(f"duke: `{_fn}` without its check is refuted",
             _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")

# The live synthesiser. FluidSynth and scipy are what it is really held
# against, by synthcheck.py, songcheck.py, dspcheck.py and stripcheck.py,
# which need both and a font; here a font of one square wave, recorded in
# stereo, says whether what those found is still so.
def _chunk(tag, b):
    return tag + struct.pack("<I", len(b)) + b + b"\0" * (len(b) % 2)


def _font(mods=b"", gens=b""):
    n = 100                                     # 441 Hz, right half as loud
    wave = [v * k for k in (2, 1) for v in ([4000] * 50 + [-4000] * 50) * 3 + [0] * 46]
    zone = struct.pack("<Hh", 54, 1) + gens
    shdr = b"".join(struct.pack("<20s5IBbHH", b"s", k * 346, k * 346 + 300,
                                k * 346 + n, k * 346 + 2 * n, 44100, 60, 0, 0, 1)
                    for k in (0, 1, 2))
    igen = b"".join(zone + struct.pack("<HhHh", 17, p, 53, k)
                    for k, p in ((0, -500), (1, 500)))
    each = len(igen) // 8
    pdta = b"".join([
        _chunk(b"phdr", b"".join(struct.pack("<20s3H3I", b"p", 0, 0, z, 0, 0, 0)
                                 for z in (0, 1))),
        _chunk(b"pbag", struct.pack("<4H", 0, 0, 1, 0)),
        _chunk(b"pmod", b"\0" * 10),
        _chunk(b"pgen", struct.pack("<HhHh", 41, 0, 0, 0)),
        _chunk(b"inst", b"".join(struct.pack("<20sH", b"i", z) for z in (0, 2))),
        _chunk(b"ibag", struct.pack("<6H", 0, 0, each, len(mods) // 10,
                                    2 * each, 2 * len(mods) // 10)),
        _chunk(b"imod", mods * 2 + b"\0" * 10),
        _chunk(b"igen", igen + b"\0" * 4), _chunk(b"shdr", shdr)])
    return _chunk(b"RIFF", b"sfbk" + _chunk(b"LIST", b"sdta" + _chunk(
        b"smpl", struct.pack(f"<{len(wave)}h", *wave)))
        + _chunk(b"LIST", b"pdta" + pdta))


def _song(*events):
    """(ticks, bytes); 480 ticks are half a second."""
    e = b"".join(bytes([t >> 7 | 128, t & 127]) + b for t, b in events)
    e += b"\0\xff\x2f\0"
    return (b"MThd" + struct.pack(">IHHH", 6, 0, 1, 480) + b"MTrk"
            + struct.pack(">I", len(e)) + e)


with tempfile.TemporaryDirectory() as _t:
    _mp = os.path.join(DUKE, "music.hew")
    _md, _mc = hewc.program(_mp)
    _obs = hewvc.verify(_mc)
    _bad = [(o.owner, o.kind, o.result.kind) for o in _obs
            if o.result.kind != "PROVED"]
    case("duke: every obligation of the player is proved", not _bad, f"{_bad}")
    case("duke: and there are enough of those", len(_obs) >= 4000,
         f"{len(_obs)} obligations")
    _spent = sum(max(o.result.cost, 0) for o in _obs)
    case("duke: and cheaply too", _spent < 40_000_000, f"{_spent} steps")
    _x = os.path.join(DUKE, "dry.hew")
    _dd, _dc = hewc.program(_x)
    _bad = [o.owner for o in hewvc.verify(_dc, {
        d.name for d in hewast.parse(open(_x, encoding="utf-8").read(), _x)
        if hasattr(d, "name")}) if o.result.kind != "PROVED"]
    case("duke: the synthesiser alone is proved", not _bad, f"{_bad}")
    _dry = os.path.join(_t, "dry")
    compiled(_dd, _dc, _x, "main", _dry)

    def _play(song, font=_font()):
        r = subprocess.run([_dry], capture_output=True, input=b"HSY1"
                           + struct.pack("<I", len(song)) + song + font)
        v = struct.unpack(f"<{len(r.stdout) // 4}i", r.stdout)
        return v[::2], v[1::2]

    def _loud(v, a, b):
        """Root mean square between two times, over full scale."""
        w = v[int(a * 44100):int(b * 44100)]
        return (sum(q * q for q in w) / len(w)) ** .5 / 2 ** 24

    def _hz(v, a, b):
        w = v[int(a * 44100):int(b * 44100)]
        return sum(p < 0 <= q for p, q in zip(w, w[1:])) / (b - a)
    _on, _off = b"\x90\x3c\x7f", b"\x80\x3c\0"
    _l, _r = _play(_song((0, _on), (960, _off)))
    _a, _b = _loud(_l, .2, .8), _loud(_r, .2, .8)
    case("duke: both sides of a stereo sample sound", 1.9 < _a / _b < 2.1,
         f"{_a} {_b}")
    case("duke: at the pitch it was recorded", abs(_hz(_l, .2, .8) - 441) < 4,
         f"{_hz(_l, .2, .8)}")
    case("duke: and it ends", _loud(_l, 1.1, 1.2) == 0 if len(_l) > 53000
         else len(_l) < 53000)
    _l, _r = _play(_song((0, _on), (480, b"\xb0\x07\x32"),
                         (480, b"\xe0\0\x60"), (480, _off)))
    _a, _b = _loud(_l, .2, .45), _loud(_l, .6, .95)
    case("duke: the volume moves under a held note", 3.9 < _a / _b < 4.1,
         f"{_a / _b}")
    case("duke: and so does the pitch", abs(_hz(_l, 1.05, 1.45) - 467) < 4,
         f"{_hz(_l, 1.05, 1.45)}")
    _soft = b"\x90\x3c\x40"
    _a = _loud(_play(_song((0, _soft), (960, _off)))[0], .2, .8)
    _b = _loud(_play(_song((0, _soft), (960, _off)), _font(
        struct.pack("<HHhHH", 1282, 48, 0, 0, 0)))[0], .2, .8)
    case("duke: a font may say that velocity does not matter",
         3.8 < _b / _a < 4.2, f"{_b / _a}")
    # Fonts that lie. It says so or it plays; it does not go anywhere else.
    _f, _r = _font(), random.Random(3)
    _codes = set()
    for _ in range(60):
        _x = bytearray(_f)
        for _ in range(3):
            _x[_r.randrange(12, len(_x))] = _r.choice((0, 1, 127, 128, 255))
        _s = _song((0, _on), (96, _off))
        _codes.add(subprocess.run([_dry], capture_output=True, timeout=30, input=b"HSY1"
                                  + struct.pack("<I", len(_s)) + _s + bytes(_x)).returncode)
    case("duke: a damaged font is refused or played", _codes <= {0, 1, 2, 3},
         f"{_codes}")
    # Without its check the read is refuted.
    for _file, _old, _new, _fn in [
            ("song.hew", " && vs[i].v.p.stop <= sf.smpl_b / 2", "", "sing"),
            ("song.hew", "if stop - p < need { over(stop) } else",
             "if false { over(stop) } else", "read_event"),
            ("voice.hew", "if a1 - a2 < 268435456 && a1 + a2 > -268435456",
             "if a1 - a2 < 268435456", "low_pass")]:
        _dir = os.path.join(_t, _fn)
        shutil.copytree(DUKE, _dir)
        _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
        with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = {o.result.kind for o in hewvc.verify(
            hewc.program(os.path.join(_dir, _file))[1], {_fn})}
        case(f"duke: `{_fn}` without its check is refuted",
             _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")

# What `std/screen` and `std/sound` promise is all a program has to go on, so
# what matters is that a program is held to it. None of this opens a window or
# makes a noise.
_shown = """use io { Byte }
use screen { Screen, Word, Corner, screen, open, close, program, view, corners, clear, draw, show }
fn main() -> u8
    uses { screen.screen }
{
    let s = open(320, 200, false);
    let xs = [Byte { b: 1 }, Byte { b: 2 }];
    program(s, xs, 0, 1, 2);
    program(s, xs, 0, 1, 2);
    let z = Corner { a0: 0, a1: 0, a2: 0, a3: 0, b0: 0, b1: 0, b2: 0, b3: 0,
                     c0: 0, c1: 0, c2: 0, c3: 0, d0: 0, d1: 0, d2: 0, d3: 0 };
    corners(s, [z, z, z]);
    clear(s);
    draw(s, 0, 3, 0);
    show(s);
    close(s);
    0
}
"""
_heard = """use io { Byte }
use sound { Speaker, sound, speaker, silence, ahead, queue }
fn main() -> u8
    uses { sound.sound }
{
    let p = speaker(44100);
    let z = Byte { b: 0 };
    if ahead(p) < 100 { queue(p, [z, z, z, z]) } else { true };
    silence(p);
    0
}
"""


def _held(src, d):
    """What the checker says, and what does not prove."""
    p = os.path.join(d, "it.hew")
    with open(p, "w", encoding="utf-8") as f:
        f.write(src)
    decls, checker = hewc.program(p)
    if checker.errors:
        return checker.errors[0]
    bad = [f"{o.kind} {o.note}" for o in hewvc.verify(checker)
           if o.result.kind != "PROVED"]
    return bad[0] if bad else "C" if "hew_s" in hewc.emit(decls, checker, p, "main") else ""


with tempfile.TemporaryDirectory() as _t:
    case("std: a program that draws is proved, and compiled", _held(_shown, _t) == "C",
         _held(_shown, _t))
    case("std: and one that plays", _held(_heard, _t) == "C", _held(_heard, _t))
    for _label, _src, _old, _new, _says in [
            ("drawing more corners than were given", _shown, "0, 3, 0)", "0, 6, 0)", "call"),
            ("drawing part of a triangle", _shown, "0, 3, 0)", "0, 2, 0)", "call"),
            ("drawing before both programs are there", _shown,
             "    program(s, xs, 0, 1, 2);\n    let", "    let", "call"),
            ("a shader outside what was read", _shown,
             "program(s, xs, 0, 1, 2);\n    program(s, xs, 0, 1, 2)",
             "program(s, xs, 0, 1, 2);\n    program(s, xs, 0, 1, 3)", "call"),
            ("more memory than a card need have", _shown.replace("    program(s, xs, 0, 1, 2);\n    let",
             "    lent(s, xs);\n    program(s, xs, 0, 1, 2);\n    let").replace("clear, draw", "clear, memory, draw")
             + """fn lent(s: &mut Screen, xs: list<Byte>) -> bool
    ensures s.programs == old(s.programs), s.corners == old(s.corners)
    uses { screen.screen }
{ if len(xs) >= 1 && len(xs) <= 67108864 { memory(s, xs) } else { true } }
""", "len(xs) <= 67108864", "len(xs) <= 67108865", "call"),
            ("showing a picture after closing", _shown, "    show(s);\n    close(s);",
             "    close(s);\n    show(s);", "was moved"),
            ("writing past what the card was given", _shown.replace("    program(s, xs, 0, 1, 2);\n    let",
             "    memory(s, xs);\n    patch(s, 1, [Byte { b: 3 }]);\n    program(s, xs, 0, 1, 2);\n    let").replace(
             "clear, draw", "clear, memory, patch, draw"), "patch(s, 1,", "patch(s, 2,", "call"),
            ("reading more of the picture than there is", _shown.replace("    show(s);", "    let got: list<Byte> = [];\n    pixels(s, 320, 200, got);\n    show(s);").replace(
             "clear, draw", "clear, pixels, draw"), "320, 200, got", "321, 200, got", "call"),
            ("a window left open", _shown, "    show(s);\n    close(s);", "    show(s);", "without consuming"),
            ("half a frame", _heard, "[z, z, z, z]", "[z, z]", "call"),
            ("a rate no speaker has", _heard, "44100", "4410", "call"),
            ("a speaker left on", _heard, "    silence(p);\n", "", "without consuming")]:
        _got = _held(_src.replace(_old, _new), _t)
        case(f"std: refused, {_label}",
             _src.count(_old) == 1 and _held(_src, _t) == "C" and _got not in ("C", "") and _says in _got, _got)

# The game. All of it is proved before it is compiled, which takes some
# minutes; here is that it still hangs together, and proofs of the parts that
# read what a file says or keep something within bounds. Whether it is the
# same game is `worldcheck.py`'s to say, which needs the original.
with tempfile.TemporaryDirectory() as _t:
    for _main in ("duke", "worldcheck", "menucheck", "tallycheck", "filmcheck", "tapecheck", "wordcheck", "reelcheck"):
        _gd, _gc = hewc.program(os.path.join(DUKE, _main + ".hew"))
        case(f"duke: `{_main}` is well formed", not _gc.errors, f"{_gc.errors[:1]}")
    for _file, _least in (("small", 100), ("seen", 150), ("ears", 450), ("mixer", 550),
                          ("overlay", 150), ("things", 100), ("menu", 240), ("front", 65), ("tally", 115),
                          ("film", 250), ("cinema", 120), ("fixtures", 1000), ("monitor", 190), ("mirror", 500), ("cut", 250), ("thrift", 180), ("stack", 400), ("sight", 200),
                          ("tape", 250), ("words", 150), ("chart", 800), ("ink", 550), ("shoulder", 100),
                          ("glass", 240), ("gear", 600), ("keys", 800), ("cheat", 600), ("hud", 1000), ("slime", 1700),
                          ("con", 1000), ("load", 200), ("keep", 700), ("save", 100),
                          ("options", 30), ("pane", 200), ("dash", 150), ("settled", 110), ("pcx", 90), ("lock", 50),
                          ("dials", 50), ("coarse", 80), ("amp", 170), ("reel", 350), ("board", 65),
                          ("bots", 1000), ("club", 380), ("talk", 230), ("totals", 140), ("contest", 35), ("shouts", 70), ("wire", 400)):
        _x = os.path.join(DUKE, _file + ".hew")
        _own = {d.name for d in hewast.parse(open(_x, encoding="utf-8").read(), _x)
                if hasattr(d, "name")}
        _obs = hewvc.verify(hewc.program(_x)[1], _own)
        _bad = [(o.owner, o.kind) for o in _obs if o.result.kind != "PROVED"]
        case(f"duke: `{_file}` is proved", not _bad and len(_obs) >= _least,
             f"{len(_obs)} {_bad[:3]}")
    for _file, _old, _new, _fn in [
            ("settled.hew", "if size <= 64 { Fit(size) } else { Fit(8) }", "Fit(size)", "settling"),
            ("settled.hew", "while i < 19 && Letter", "while i < 20 && Letter", "spelt"),
            ("pcx.hew", "a < len(xs) && b < len(xs)", "a < len(xs)", "alike"),
            ("dials.hew", "if n > 28 { Dial(0) } else {", "if false { Dial(0) } else {", "brighter"),
            ("board.hew", "while on && i < 12", "while on && i < 13", "called"),
            ("menu.hew", "p.way == 2 && a + 15 < n", "p.way == 2", "browsed"),
            ("save.hew", "while i < 12 && Pos(i) < n", "while Pos(i) < n", "get_name"),
            ("lock.hew", "if i < len(w.m.walls)", "if true", "walls_locked"),
            ("reel.hew", "if len(d) <= 16384", "if true", "developed"),
            ("reel.hew", "if i + 1 >= len(xs) { on = false; true } else {", "if false { true } else {", "longest"),
            ("tape.hew", "while i < end && len(out) < 65536", "while len(out) < 65536", "as_it_was"),
            ("ears.hew", "len(e.voices) > 15 || ", "", "starts"),
            ("save.hew", " || n == 0 || n > 19 {", " || n == 0 {", "entry"),
            ("save.hew", "back < 0 || back > 11 {", "back < 0 {", "unpacked"),
            ("keep.hew", "if !r.ok || r.at >= len(xs) || most == 0", "if !r.ok || most == 0", "sevens"),
            ("menu.hew", "p.sign < 127 && n < 19", "p.sign < 127", "keyed"),
            ("mixer.hew", "let n = if left < 32768 { left } else { 32768 };", "let n = left;", "chunk"),
            ("mixer.hew", "sort == 1 && n >= 2", "sort == 1", "block"),
            ("menu.hew", "ours && e > i + 4", "ours", "about_one"),
            ("menu.hew", "if a < volumes(m) && (a == 0 || m.full)", "if a == 0 || m.full", "chosen"),
            ("world.hew", "if room == 0 { w.o.ss[i].x_repeat = 0; w.o.ss[i].y_repeat = 0; true } else {", "if false { true } else {", "drop_litter"),
            ("tally.hew", "n / 1560 % 60", "n / 1560", "timed"),
            ("film.hew", "while i < n && d + i < 64000", "while i < n", "painted"),
            ("film.hew", "if d + n > 64000 { 64000 } else { d + n }", "d + n", "along"),
            ("fixtures.hew", "if room > 0 { r % room } else { 0 }", "r % room", "melts"),
            ("monitor.hew", "if at > s.bytes || len(ys) > s.bytes - at { false } else { patch(s, at, ys) }", "patch(s, at, ys)", "pictured"),
            ("cut.hew", "a.point2 >= r.wall && a.point2 - r.wall < r.walls", "a.point2 >= r.wall", "knots"),
            ("thrift.hew", "while i <= z && i < len(bs)", "while i <= z", "wants"),
            ("thrift.hew", " && len(ns) < 4194304", "", "went"),
            ("thrift.hew", "min(m - at, 2048 - at % 2048)", "2048 - at % 2048", "poured"),
            ("font.hew", "|| f.at > a ||", "||", "placed"),
            ("cut.hew", "if n > MOST() { none } else {", "if false { none } else {", "cut"),
            ("mirror.hew", "if !old_one && len(r) < 64", "if !old_one", "added"),
            ("mirror.hew", "else { point(cs, a, b, c) } }", "else { stump(cs, a, b, c) } }", "trimmed"),
            ("stack.hew", "while i < 4096 && !is_marker", "while i <= 4096 && !is_marker", "marker"),
            ("stack.hew", "ok: q.sector < len(m.sectors), e: r", "ok: true, e: r", "beyond"),
            ("con.hew", "k == 107 && n >= 0 && n <= 3", "k == 107 && n >= 0", "aside"),
            ("words.hew", " || was.n > 5000000000000", "", "typed"),
            ("ink.hew", "&& len(ls) < 2048", "", "flats"),
            ("slime.hew", "if k > 4095 { true } else {", "if false { true } else {", "eats"),
            ("hud.hew", "let n = if q > 100 { 100 } else { q };", "let n = q;", "tripper"),
            ("chart.hew", "to >= len(m.sectors) || k >=", "k >=", "opening"),
            ("bots.hew", "if seen_[j].on || len(ss) >= 1025", "if seen_[j].on", "added"),
            ("bots.hew", "if j < 1024 { got = added", "if true { got = added", "walls_of"),
            ("club.hew", "if n + 1 < len(w.seats) { n + 1 } else { 0 }", "n + 1", "next_eyes"),
            ("totals.hew", "if n < len(names) { names[n].cs } else { none }", "names[n].cs", "standing"),
            ("talk.hew", "while i < len(t.lines) && i < 3", "while i < len(t.lines)", "utter"),
            ("talk.hew", "sign < 127 && len(t.typed) < 30", "sign < 127", "told_to"),
            ("shouts.hew", "if end - from < 104 {", "if false {", "before_maps"),
            ("shouts.hew", "if from <= size && n <= size - from {", "if from <= size {", "shout"),
            ("wire.hew", "while len(cs) < n && len(cs) < 44", "while len(cs) < n", "opened"),
            ("wire.hew", "clip(Pos(v) - 128, most)", "Pos(v) - 128", "signed_"),
            ("wire.hew", "len(rows) < many && (len(rows) + 1) * 8 * PACKET() <= len(xs)", "len(rows) < many", "exchanged"),
            ("wire.hew", "is_in(set_, n) || set_ + BIT(n) > 255", "is_in(set_, n)", "and_one"),
            ("works.hew", "if m_ > 1023 { false } else {", "if false { false } else {", "all_across"),
            ("works.hew", "if o > 4095 { false } else {\n        let q = w.o.ss[o].sector;", "if false { false } else {\n        let q = w.o.ss[o].sector;", "lit_as"),
            ("works.hew", "if q < len(m.walls) { unforced(m, q) } else { true }", "unforced(m, q)", "no_force"),
            ("machine.hew", "if by > 4095 || i > 4095 {", "if by > 4095 {", "warps"),
            ("contest.hew", "if c.level >= last { 0 } else { c.level + 1 }", "c.level + 1", "changed"),
            ("menu.hew", "if m.at == 0 { n - 1 } else { m.at - 1 }", "m.at - 1", "pointed")]:
        _dir = os.path.join(_t, _file + _fn)
        shutil.copytree(DUKE, _dir)
        _src = open(os.path.join(_dir, _file), encoding="utf-8").read()
        with open(os.path.join(_dir, _file), "w", encoding="utf-8") as _f:
            _f.write(_src.replace(_old, _new))
        _kinds = {o.result.kind for o in hewvc.verify(
            hewc.program(os.path.join(_dir, _file))[1], {_fn})}
        case(f"duke: `{_fn}` without its check is refuted",
             _src.count(_old) == 1 and "REFUTED" in _kinds, f"{_kinds}")

# A saved game. That all of it comes back is `KEEP=1 worldcheck.py`'s to say;
# here is that nothing has been added to it and left out, that numbers come back,
# and what is not one is not taken for one.
_r = subprocess.run([sys.executable, os.path.join(DUKE, "keep.py"), "--check"], capture_output=True, text=True)
case("duke: a saved game has everything there is in it", _r.returncode == 0, _r.stdout + _r.stderr)
with tempfile.TemporaryDirectory() as _t:
    _p = os.path.join(shutil.copytree(DUKE, os.path.join(_t, "duke")), "keep.hew")
    with open(_p, "a", encoding="utf-8") as _f:
        _f.write("""
fn there_and_back(v: i64) -> i64
    uses { clock.deadline }
{
    let o: list<Byte> = [];
    put(o, v);
    let r = Reader { at: 0, ok: true };
    let n = whole(o, r);
    if r.ok && r.at == len(o) { n } else { 12345 }
}
""")
    _it = Interp(hewc.program(_p)[0], _p)
_bytes = lambda b: [hewrun.Record("Byte", {"b": _k}) for _k in b]
_odd = [0, 1, -1, 63, -64, 64, 2 ** 31 - 1, -2 ** 31, 2 ** 63 - 1, -2 ** 63]
_back = [_it.call("there_and_back", [_n]) for _n in _odd]
case("duke: a number saved is the number loaded", _back == _odd, f"{_back}")
_r = hewrun.Record("Reader", {"at": 0, "ok": True})
_it.call("whole", [_bytes([128, 128]), _r])
case("duke: a number cut short is not one", _r.fields["ok"] is False)
_p = os.path.join(DUKE, "save.hew")
_it = Interp(hewc.program(_p)[0], _p)
_save = lambda mark=b"HEWS", n=3: mark + struct.pack("<6I", 1, 2, 1, 4, 3, n) + b"TOP".ljust(20, b"\0") + bytes(16000)
_said = [_it.call("entry", [_bytes(_b)]) for _b in (_save(), _save(b"HEWT"), _save(n=0), _save(n=20), _save()[:-1])]
case("duke: a saved game says what it is, and what is not one says nothing",
     [_e.fields["there"] for _e in _said] == [True, False, False, False, False]
     and [_c.fields["d"] for _c in _said[0].fields["name"]] == list(b"TOP")
     and [_said[0].fields[_k] for _k in ("episode", "level", "skill")] == [1, 3, 3], f"{_said[0]}")

# What was set comes back as it was, whatever it was, and what is not that is
# what it all is to begin with.
_p = os.path.join(DUKE, "settled.hew")
_it = Interp(hewc.program(_p)[0], _p)
_r = random.Random(7)
_plain = [_k.fields["b"] for _k in _it.call("settled", [_it.call("options", [])])]
_good, _kept = [], []
for _k in range(12):
    _b = list(b"HEWC") + [_r.randrange(2) for _ in range(3)] + [_r.randrange(65), _r.randrange(64), _r.randrange(64)]
    _b += [_r.randrange(2) for _ in range(3)] + [_r.randrange(64), _r.randrange(64)]
    _b += [_r.randrange(2) for _ in range(8)] + [0]
    _n = _r.randrange(20)
    _good.append(_b + [_n] + [_r.randrange(32, 127) for _ in range(_n)] + [0] * (20 - _n))
    _kept.append([_x.fields["b"] for _x in _it.call("settled", [_it.call("settling", [_bytes(_good[-1])])])])
case("duke: what was set comes back", _kept == _good, f"{[i for i in range(12) if _kept[i] != _good[i]]}")
_bad = [_good[0][:-1], _good[0] + [0], [0] + _good[0][1:], []]
case("duke: and what is not that is as it is to begin with",
     all([_x.fields["b"] for _x in _it.call("settled", [_it.call("settling", [_bytes(_b)])])] == _plain for _b in _bad))

# A picture of the screen is a PCX: read here as any program would.
_p = os.path.join(DUKE, "pcx.hew")
_it = Interp(hewc.program(_p)[0], _p)
for _wide, _high in ((7, 5), (130, 3)):
    _dots = [_r.choice((3, 3, 3, 3, 200, _r.randrange(256))) if _k > 100 else 9 for _k in range(_wide * _high)]
    _hues = [_r.randrange(64) for _ in range(768)]
    _b = [_k.fields["b"] for _k in _it.call("pictured", [_bytes(_dots), _wide, _high, _bytes([1] + _hues), 1])]
    _lx, _ly, _hx, _hy = struct.unpack_from("<4H", bytes(_b), 4)
    _row, _at, _got = struct.unpack_from("<H", bytes(_b), 66)[0], 128, []
    while len(_got) < _row * _high:
        _n = 1
        if _b[_at] >= 192:
            _n, _at = _b[_at] - 192, _at + 1
        _got += [_b[_at]] * _n
        _at += 1
    case(f"duke: a picture of the screen {_wide} wide is one others can read",
         _b[:4] == [10, 5, 1, 8] and (_lx, _ly, _hx, _hy) == (0, 0, _wide - 1, _high - 1) and _row == _wide + _wide % 2
         and [_got[_y * _row + _x] for _y in range(_high) for _x in range(_wide)] == _dots
         and _b[_at:] == [12] + [_k * 4 for _k in _hues], f"{len(_b)} {_at}")

# Maps of somebody's own come in an archive of their own, and are known by name.
_p = os.path.join(DUKE, "board.hew")
_it = Interp(hewc.program(_p)[0], _p)
_arc = b"KenSilverman" + struct.pack("<I", 2) + b"ONE.MAP".ljust(12, b"\0") + struct.pack("<I", 3) + b"LONGNAME.MAP" + struct.pack("<I", 5) + b"abcdefgh"
_all = _bytes(b"??" + _arc + b"?")
_name = lambda b: [hewrun.Record("Digit", {"d": _k}) for _k in b]
_bs = _it.call("boards", [_all, 2, len(_arc)])
_got = [(bytes(_d.fields["d"] for _d in _b.fields["name"]), _b.fields["at"], _b.fields["size"]) for _b in _bs]
case("duke: maps of somebody's own are found, and where", _got == [(b"ONE.MAP", 50, 3), (b"LONGNAME.MAP", 53, 5)], f"{_got}")
_got = [_it.call("board_called", [_bs, _name(_n)]) for _n in (b"LONGNAME.MAP", b"ONE.MAP", b"ONE.MA", b"")]
case("duke: and by their names, or not at all", _got == [1, 0, 90, 90], f"{_got}")
case("duke: and there are none in what is not an archive", _it.call("boards", [_all, 3, len(_arc) - 1]) == [])

# The lock: what it hides, and that what it hid comes back.
_p = os.path.join(DUKE, "lock.hew")
_it = Interp(hewc.program(_p)[0], _p)
_pic = lambda n: _it.call(n, [])
_fem = [_pic("FEMPIC1"), _pic("FEMPIC2"), _pic("FEMPIC3")]
_shut = [_it.call("in_place_of", [_k, 0, True]) for _k in _fem + [77]]
case("duke: the lock covers a wall and nothing else",
     _shut == [_pic("BLANKSCREEN"), _pic("SCREENBREAK6"), _pic("SCREENBREAK6"), 77], f"{_shut}")
_open = [_it.call("in_place_of", [_k, _w, False]) for _k, _w in zip(_shut, _fem + [0])]
case("duke: and gives it back", _open == _fem + [77], f"{_open}")

_p = os.path.join(DUKE, "dials.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [_it.call("brighter", [_k, _less]) for _k, _less in ((0, False), (28, False), (0, True), (28, True))]
case("duke: it gets brighter by steps, and round again", _got == [4, 0, 28, 24], f"{_got}")

# What covers a window however the picture in it is rolled, and a picture
# turned into a tile. How it looks is `framecheck.py`'s to say.
_p = os.path.join(DUKE, "monitor.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = _it.call("on_end", [[hewrun.Record("Byte", {"b": _k}) for _k in range(6)], 3, 2])
case("duke: rows are stood on end", [d.fields["b"] for d in _got] == [0, 3, 1, 4, 2, 5], f"{_got}")
case("duke: a leaning picture covers the window",
     [_it.call("covers", [320, 200, _c, _s]) for _c, _s in ((16384, 0), (0, 16384), (11585, 11585))] == [324, 204, 370],
     f"{[_it.call('covers', [320, 200, _c, _s]) for _c, _s in ((16384, 0), (0, 16384), (11585, 11585))]}")

# A font is kept only as far as the songs go. What a note plays is moved to
# where that is, and one that is not all there is not played.
_p = os.path.join(DUKE, "thrift.hew")
_it = Interp(hewc.program(_p)[0], _p)
_rec = hewrun.Record
_bs = [_rec("Block", {"on": _k in (2, 3, 6), "at": 0}) for _k in range(8)]
_it.call("numbered", [_bs])
_sf = _it.call("no_sf2", [])
_shape = _rec("Shape", dict(delay=0, attack=1, hold=0, decay=1, release=1))
_whole = {_k: 0 for _k in ("cents", "atten", "pan", "drop", "sag", "resonance", "bend_env", "open_env", "bend_lfo",
                           "open_lfo", "loud_lfo", "lfo", "vibrato", "vib", "lfo_after", "vib_after", "group")}


def _placed(a, b, c, d):
    _pt = _rec("Patch", dict(_whole, start=a, lstart=b, lend=c, stop=d, loops=True, until=False, rate=44100,
                             cutoff=13500, amp=_shape, shape=_shape))
    _r = _it.call("placed", [_sf, _pt])
    return [list(_r.payload.values())[0].fields[_k] for _k in ("start", "lstart", "lend", "stop")] if _r.payload else None


_got = [_placed(2100, 2200, 4000, 4096)]
_sf.fields["blocks"] = _bs
_got += [_placed(*_a) for _a in ((2100, 2200, 4000, 4096), (6144, 6200, 6300, 7168), (2100, 2200, 4000, 4097),
                                 (3000, 3100, 6200, 6300), (0, 1, 2, 3), (7000, 7100, 9000, 9001))]
case("duke: a sample is looked for where it was kept, and not played if it was not",
     _got == [[2100, 2200, 4000, 4096], [52, 152, 1952, 2048], [2048, 2104, 2204, 3072], None, None, None, None], f"{_got}")

# A drum is hit, an instrument is chosen, and a note of it is played twice and let
# go. The song is gone through twice as well, so each is met more than once.
_track = bytes((0, 0x99, 38, 90, 0, 0xC0, 5, 0, 0x90, 60, 100, 0, 60, 100, 0, 60, 0, 0, 0xFF, 0x2F, 0))
_song = b"MThd" + struct.pack(">I3H", 6, 0, 1, 96) + b"MTrk" + struct.pack(">I", len(_track)) + _track
_xs = [_rec("Byte", {"b": _b}) for _b in b"KenSilverman" + struct.pack("<I12sI", 1, b"A.MID", len(_song)) + _song]
_ns = _it.call("every_song", [_xs, _it.call("grp_open", [_xs])])
_got = sorted(tuple(_k.fields[_f] for _f in ("bank", "prog", "key", "vel")) for _k in _ns.keys())
case("duke: which notes the songs play, each once", _got == [(0, 5, 60, 100), (128, 0, 38, 90)], f"{_got}")

sys.path.insert(0, DUKE)
import duke as _duke                                                 # noqa: E402
_chunk = lambda n, b: struct.pack("<4sI", n, len(b)) + b + bytes(len(b) % 2)
_list = lambda n, b: _chunk(b"LIST", n + b)
_pdta, _smpl = _list(b"pdta", _chunk(b"phdr", bytes(76))), bytes(range(100))
_font = _chunk(b"RIFF", b"sfbk" + _list(b"INFO", _chunk(b"INAM", b"odd")) + _list(b"sdta", _chunk(b"smpl", _smpl)) + _pdta)
with tempfile.TemporaryDirectory() as _t:
    _p = os.path.join(_t, "a.sf2")
    with open(_p, "wb") as _f:
        _f.write(_font)
    _head, _at, _size = _duke.tables(_p)
    case("duke.py: a font is its tables, and where its samples are",
         _font[_at:_at + _size] == _smpl and _pdta in _head and _smpl not in _head
         and struct.unpack_from("<I", _head, 4)[0] == len(_head) - 8, f"{_at} {_size} {_head}")
    with open(_p, "wb") as _f:
        _f.write(b"RIFF and nothing else of the kind")
    case("duke.py: what is not a font is none", _duke.tables(_p) == (b"", 0, 0), f"{_duke.tables(_p)}")
_grp = b"KenSilverman" + struct.pack("<I12sI12sI", 2, b"A.ART", 5, b"B.MID", 6) + b"12345MThd.."[:11]
case("duke.py: the songs are sent by themselves",
     _duke.songs(_grp) == b"KenSilverman" + struct.pack("<I12sI", 1, b"B.MID", 6) + b"MThd..", f"{_duke.songs(_grp)}")
sys.path.remove(DUKE)

# A room's outline in triangles. Every one must turn as the room does, and
# between them come to its area: then they cover it, and nothing twice.
_p = os.path.join(DUKE, "cut.hew")
_it = Interp(hewc.program(_p)[0], _p)


def _cut(*rings):
    _w = []
    for _ring in rings:
        _at = len(_w)
        _w += [(x, y, _at + (k + 1) % len(_ring)) for k, (x, y) in enumerate(_ring)]
    return _cut_walls(_w)


def _cut_walls(_w):
    _m = hewrun.Record("Map", dict(
        sectors=[hewrun.Record("Sector", dict(wall=0, walls=len(_w)))],
        walls=[hewrun.Record("Wall", dict(x=x, y=y, point2=p)) for x, y, p in _w]))
    _of = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return [_of(*(_w[t.fields[k]] for k in "abc")) for t in _it.call("cut", [_m, 0])]


_square = [(0, 0), (900, 0), (900, 900), (0, 900)]
_pillar = lambda x, y: [(x, y), (x, y + 100), (x + 100, y + 100), (x + 100, y)]
for _what, _rings, _area in (
        ("a square", [_square], 1620000),
        ("a room with a corner in it", [[(0, 0), (900, 0), (100, 100), (0, 900)]], 180000),
        ("a room round a pillar", [_square, _pillar(400, 400)], 1600000),
        ("a room round two pillars", [_square, _pillar(200, 400), _pillar(600, 500)], 1580000),
        ("a shut door, that doubles back", [[(0, 0), (0, 576), (0, 30), (-64, 0), (-128, 30), (-128, 576), (-128, 0)]], 3840)):
    _got = _cut(*_rings)
    case(f"duke: {_what} is cut into triangles",
         abs(sum(_got)) == _area and (min(_got) >= 0 or max(_got) <= 0), f"{_got}")
for _what, _got in (("a room that crosses itself", _cut([(0, 0), (900, 900), (900, 0), (0, 900)])),
                    ("a room with a pillar outside it", _cut(_square, [(5, -200), (5, -100), (100, -100)])),
                    ("a room with no end", _cut_walls([(0, 0, 1), (900, 0, 2), (900, 900, 1)])),
                    ("a room whose walls are another's", _cut_walls([(0, 0, 1), (900, 0, 2), (900, 900, 7)]))):
    case(f"duke: {_what} is not cut wrongly", _got == [], f"{_got}")

# What is in a mirror is seen from as far behind it. Whether it is what the
# original shows is `framecheck.py`'s to say.
_p = os.path.join(DUKE, "mirror.hew")
_it = Interp(hewc.program(_p)[0], _p)
_rec = hewrun.Record
_e = _rec("Eye", dict(x=0, y=0, z=0, sector=0, angle=0, cos=16384, sin=0, width=640, height=400, horizon=200,
                      across=640, down=400, lean=0))
_v = _it.call("turned_round", [_e, _rec("Pane", dict(wall=0, sector=3, lo=100, hi=200))])
case("duke: a mirror's columns come the other way round",
     [_v.fields[_k] for _k in ("sector", "lo", "hi")] == [3, 439, 541], f"{_v}")
_corner = lambda x, y, u: _rec("Corner", dict(a0=x, a1=y, a2=0, a3=u, b0=0, b1=7, b2=0, b3=0, c0=0, c1=0, c2=0, c3=0,
                                              d0=0, d1=0, d2=0, d3=0))
_end = lambda x, y, u, d: _rec("End", {"c": _corner(x, y, u), "off": d})
_c = _it.call("cut", [_end(0, 0, 0, 30), _end(400, -80, 2048, -10)])
case("duke: what crosses the glass is cut where it does",
     [_c.fields[_k] for _k in ("a0", "a1", "a3", "b1")] == [300, -60, 1536, 7], f"{_c}")

# Rooms one over the other. What they look like is `framecheck.py`'s again.
_p = os.path.join(DUKE, "stack.hew")
_it = Interp(hewc.program(_p)[0], _p)
case("duke: a floor out of the way is past the eye by whole steps, and a ceiling too",
     [_it.call("past", _a) for _a in ([20480, 10240, False], [0, 100000, False], [0, 10240, True], [90000, 10240, True])]
     == [53248, 131072, -32768, -8304], str([_it.call("past", [90000, 10240, True])]))
_seen = lambda x, y: _rec("Seen", dict(across=x * 16384, ahead=y * 16384))
case("duke: how far a wall is where it is looked at",
     [_it.call("away", [_e, _seen(-1000, 1000), _seen(1000, 3000), _c]) for _c in (0, 320, 640)] == [16000, 32000, 4194304],
     str([_it.call("away", [_e, _seen(-1000, 1000), _seen(1000, 3000), _c]) for _c in (0, 320, 640)]))
case("duke: a floor out of sight below the picture does not count",
     [_it.call("edge_shows", [_e, _seen(-1000, 1000), _seen(1000, 1000), 320, _z]) for _z in (12000, 13000, -12000, -13000)]
     == [True, False, True, False])

# What the later edition changed. Whether it plays the same is `worldcheck.py`'s
# to say. Its scripts have four more settings among the 26, and are known by it.
_p = os.path.join(DUKE, "level.hew")
_it = Interp(hewc.program(_p)[0], _p)
_first = list(range(100, 126))
_later = _first[:7] + [211] + _first[7:23] + [37] + _first[23:] + [9, 2]
for _label, _has, _want in (("the first edition's", _first, _first + [176, 0, 64, 0]),
                            ("the later one's", _later, _first + [211, 37, 9, 2])):
    _got = [d.fields["n"] for d in _it.call("settled", [[hewrun.Record("Cell", {"n": _n}) for _n in _has]])]
    case(f"duke: {_label} settings are each in their place", _got == _want, f"{_got}")
_p = os.path.join(DUKE, "menu.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [[_it.call("goes_to", [100, _k, _last, _own]) for _k in (30, 31, 32, 33, 34, 24)]
        for _last, _own in ((3, False), (4, False), (4, True), (5, True))]
case("duke: the later edition has a fourth episode to choose, and there may be maps after it",
     _got == [[0, 1, 2, 10, 10, 10], [0, 1, 2, 3, 10, 10], [0, 1, 2, 10, 10, 3], [0, 1, 2, 3, 10, 4]], f"{_got}")
_p = os.path.join(DUKE, "front.hew")
_it = Interp(hewc.program(_p)[0], _p)
_fade = _it.call("FADE", [])
_got = [[_it.call("bangs", [_fade + _k, _new]) for _k in (120, 121, 221, 279, 280, 395)] for _new in (False, True)]
case("duke: and more to its title", _got == [[0, 1, 2, 2, 2, 2], [0, 1, 2, 2, 3, 4]], f"{_got}")

# How a level was done: to the second, and never by the hour. What it looks
# like is `tallycheck.py`'s to say, which needs the original.
_p = os.path.join(DUKE, "tally.hew")
_it = Interp(hewc.program(_p)[0], _p)
for _n, _want in ((0, "00:00"), (25, "00:00"), (26, "00:01"), (1559, "00:59"), (1560, "01:00"),
                  (1560 * 61 + 26 * 5, "01:05"), (2147483647, None)):
    _said = "".join(chr(d.fields["d"]) for d in _it.call("timed", [_n]))
    case(f"duke: {_n} ticks are {_want or 'something'}", _said == _want or _want is None and len(_said) == 5, _said)
case("duke: and the sums come up a part at a time",
     [_it.call("rung", [t]) for t in (0, 180, 181, 240, 241, 361, 421, 541, 601, 99999)] == [0, 0, 1, 1, 2, 3, 4, 5, 6, 6])

# What only the whole game's maps have moving in them. Whether it moves as the
# original's does is `MACHINES=17,26 worldcheck.py`'s to say.
_p = os.path.join(DUKE, "works.hew")
_it = Interp(hewc.program(_p)[0], _p)
_side = lambda pic, stat, back: _rec("Wall", dict(dict.fromkeys(
    "x y point2 next_sector pic shade pal x_repeat y_repeat x_pan y_pan lotag hitag extra".split(), 0),
    next_wall=back, stat=stat, over_pic=pic))
_m = _rec("Map", {"sectors": [_rec("Sector", dict(dict.fromkeys(
    "ceil_z floor_z ceil_stat floor_stat ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y floor_pic floor_slope "
    "floor_shade floor_pal floor_x floor_y visibility lotag hitag extra".split(), 0), wall=0, walls=3))],
    "walls": [_side(230, 85, 3), _side(230, 255, 4294967295), _side(7, 85, 4), _side(230, 85, 0), _side(7, 85, 2)]})
_it.call("no_force", [_m, 0])
case("duke: a shield that is down is down from both sides, and nothing else is",
     [(_w.fields["over_pic"], _w.fields["stat"]) for _w in _m.fields["walls"]]
     == [(0, 4), (0, 174), (7, 85), (0, 4), (7, 85)], f"{[_w.fields for _w in _m.fields['walls']]}")
case("duke: which way is which", [_it.call("sign", [_k]) for _k in (-9, 0, 9)] == [-1, 0, 1])

# A body in a door that has shut on it is not seen through the door.
_p = os.path.join(DUKE, "props.hew")
_it = Interp(hewc.program(_p)[0], _p)
_room = lambda ceil, floor, a, b: _rec("Sector", dict(dict.fromkeys(
    "wall walls ceil_pic ceil_slope ceil_shade ceil_pal ceil_x ceil_y floor_pic floor_slope floor_shade floor_pal "
    "floor_x floor_y visibility lotag hitag extra".split(), 0), ceil_z=ceil, floor_z=floor, ceil_stat=a, floor_stat=b))
case("duke: nothing is seen in a place that is shut, but one that slopes may be open",
     [_it.call("crushed", [_room(*_q)]) for _q in ((0, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (9, 0, 1, 1))]
     == [True, False, False, False, True])

# Whose voice is one's own, and whose is not heard at all.
_p = os.path.join(DUKE, "ears.hew")
_it = Interp(hewc.program(_p)[0], _p)
_body = lambda pic, who: _rec("Sprite", dict(dict.fromkeys(
    "x y z stat shade pal clip x_repeat y_repeat x_off y_off sector status angle owner x_vel z_vel lotag hitag extra".split(), 0),
    pic=pic, y_vel=who))
_o = _rec("Things", {"ss": [_body(1405, 0), _body(1405, 1), _body(1680, 1)] + [_body(0, 0)] * 4093, "sects": None, "stats": None})
_ear = lambda who, rivals: _rec("Listener", dict(x=0, y=0, z=0, sector=0, angle=0, leaving=0, who=who, rivals=rivals))
case("duke: whoever is looked through is who one is",
     [[_it.call("the_player", [_o, _ear(_w, False), _k]) for _k in (0, 1, 2, 4294967295)] for _w in (0, 1)]
     == [[True, False, False, False], [False, True, False, False]])
case("duke: what the others say is only heard on the same side",
     [[_it.call("a_rival", [_o, _ear(0, _r), _k]) for _k in (0, 1, 2, 4294967295)] for _r in (False, True)]
     == [[False] * 4, [False, True, False, False]])

# The later edition's rules have words the shareware's never use, and a word
# that nothing does ends whatever says it. What reads them and what does them
# have to agree on how many numbers follow.
_c = os.path.join(DUKE, "con.hew")
_a = os.path.join(DUKE, "act.hew")
_con, _act = Interp(hewc.program(_c)[0], _c), Interp(hewc.program(_a)[0], _a)
_odd = [_k for _k in range(112) if _k not in (7, 14, 24, 32, 51, 64, 67, 68, 81)     # which are read some other way, or by nobody
        and (_con.call("asks", [_k]) != _act.call("asked", [_k]) if _con.call("conditional", [_k])
             else _con.call("operands", [_k]) != _act.call("given_to", [_k]))]
case("duke: a word of the rules is read as it is done", _odd == [], f"{_odd}")
_nul = _rec("Name", dict(a=0, b=0, c=0, n=0))
_numbers = lambda n, v=0: [_rec("Cell", {"n": v}) for _ in range(n)]
_foes = []
for _word in (b"1 1975 ", b"2 1975 ", b"0 1975 "):
    _got = _rec("Con", dict(at=0, end=len(_word) + 7, ptr=1, code=_numbers(1, 98), labels=[], keys=_con.call("KEYS", []),
                            actors=_numbers(6144, -1), foes=_numbers(6144), quotes=[_nul] * 128, noises=[_nul] * 450, stages=[_nul] * 44,
                            volumes=[_nul] * 4, skills=[_nul] * 5, songs=[_nul] * 44, theme=_nul, limits=[], actor=-1, state=False,
                            ifs=0, open=0, fault=0, whence=0))
    _con.call("ruled", [[_rec("Byte", {"b": _b}) for _b in _word + b"5 enda "], _got, True])
    _foes.append([(_i, _x.fields["n"]) for _i, _x in enumerate(_got.fields["foes"]) if _x.fields["n"]] + [_got.fields["fault"]])
case("duke: the rules can make a monster of what the game has none for", _foes == [[(1975, 1), 0], [(1975, 2), 0], [0]], f"{_foes}")

# Several players. Whether those nobody is playing do as the original's is
# `BOTS=1 worldcheck.py`'s to say, and how the table looks `tallycheck.py`'s.
_p = os.path.join(DUKE, "bots.hew")
_it = Interp(hewc.program(_p)[0], _p)
_got = [[_it.call("reaches", [_k, _e]) for _e in range(12)] for _k in (0, 1, 2, 4, 5, 7, 11)]
case("duke: how far off somebody fights depends on what both of them hold",
     _got == [[128] * 12, [1024] * 4 + [2560, 128, 2560, 2560, 1024] + [2560] * 3,
              [512] * 4 + [2560, 128, 2560, 2560, 1024] + [2560] * 3, [2560] * 12,
              [512] * 4 + [2048, 512, 2560, 2560, 512] + [2560] * 3, [1536] * 4 + [2560] + [1536] * 7,
              [128] * 4 + [2560, 128, 2560, 2560] + [128] * 4], f"{_got}")
_p = os.path.join(DUKE, "talk.hew")
_it = Interp(hewc.program(_p)[0], _p)
_line = lambda n, left: _rec("Line", {"cs": [_rec("Digit", {"d": n})], "left": left})
_talk = lambda *ls: _rec("Talk", {"lines": list(ls), "bot": 155, "mode": 0, "typed": [], "hoarse": 0})
_t = _talk(*[_line(_k, 9 - _k) for _k in range(4)])
_it.call("utter", [_t, [_rec("Digit", {"d": 77})]])
case("duke: four things said are kept, and the oldest goes",
     [_l.fields["cs"][0].fields["d"] for _l in _t.fields["lines"]] == [77, 0, 1, 2], f"{_t}")
_t = _talk()
_it.call("speaks", [_t])
_says = lambda keys, n: [_it.call("told_to", [_t, _k, _c, n]) for _k, _c in keys]
_got = _says([(11, 104), (12, 105), (30, 33), (42, 8), (40, 13)], 4)
case("duke: what is typed is in capitals, and one can go back",
     _got == [9] * 5 and [_d.fields["d"] for _d in _t.fields["typed"]] == [72, 73] and _t.fields["mode"] == 2, f"{_got} {_t}")
_got = []
for _k, _c in ((40, 13), (4, 97), (31, 50), (38, 57), (39, 48), (44, 32), (41, 27)):
    _t.fields["mode"] = 2
    _got.append((_it.call("told_to", [_t, _k, _c, 4]), _t.fields["mode"]))
case("duke: and is for all, for one, or for nobody after all",
     _got == [(8, 0), (8, 0), (1, 0), (8, 0), (9, 2), (9, 0), (9, 0)], f"{_got}")
_t.fields["mode"] = 1
case("duke: with two playing nobody is asked", _says([(40, 13)], 2) == [8] and _t.fields["mode"] == 0)
_p = os.path.join(DUKE, "contest.hew")
_it = Interp(hewc.program(_p)[0], _p)


def _round(line, full, atomic, c, *fields):
    out = []
    for _ in range(12):
        c = _it.call("changed", [c, line, full, atomic])
        out.append(tuple(c.fields[f] for f in fields))
    return out


_c = _it.call("contest", [])
_got = [_round(0, False, False, _c, "kind")[:4], _round(1, False, False, _c, "episode")[:2], _round(1, True, True, _c, "episode")[:5],
        _round(2, False, False, _c, "level")[4:7], _round(2, True, False, _c, "level")[5:8],
        _round(3, False, False, _c, "monsters", "skill")[:6]]
case("duke: a game for several is chosen a line at a time, and round again",
     _got == [[(1,), (2,), (0,), (1,)], [(0,), (0,)], [(1,), (2,), (3,), (0,), (1,)], [(5,), (0,), (1,)], [(6,), (0,), (1,)],
              [(True, 0), (True, 1), (True, 2), (True, 3), (False, 0), (True, 0)]], f"{_got}")
case("duke: hurting friends is only for those who have some",
     _round(5, False, False, _c, "friendly")[:2] == [(True,), (True,)])
_p = os.path.join(DUKE, "shouts.hew")
_it = Interp(hewc.program(_p)[0], _p)
_wad = b"IWAD" + struct.pack("<2I", 4, 17) + b"abcde" + struct.pack("<2I8s", 0, 0, b"") + b"".join(
    struct.pack("<2I8s", _a, _n, b"") for _a, _n in ((12, 3), (15, 2), (15, 900)))
_file = lambda fs: [(_f.fields["at"], _f.fields["size"]) for _f in fs]
_xs = [_rec("Byte", {"b": _k}) for _k in b"zz" + _wad]
_got = _file(_it.call("shouts", [_xs, 2, len(_wad), []]))
case("duke: what can be shouted is found, but for its first and what is not there",
     _got == [(14, 3), (17, 2)] + [(0, 0)] * 8, f"{_got}")
_xs[2] = _rec("Byte", {"b": 0})
case("duke: and nothing is, in what is not such a file", _file(_it.call("shouts", [_xs, 2, len(_wad), []])) == [(0, 0)] * 10)
# Several machines: what goes between them, and who carries it. That they stay
# the same is `netcheck.py`'s to say.
_p = os.path.join(DUKE, "wire.hew")
_it = Interp(hewc.program(_p)[0], _p)
_wish = lambda *a: _rec("Wish", dict(zip(("ahead", "aside", "turn", "look", "keys", "aiming", "told", "east", "south"), a + (False, 0, 0))))
_sent = _rec("Packet", {"here": True, "wish": _wish(-80, 90, -127, 5, 4026531877, True), "locked": True, "done": 70000, "sum": 4000000000, "lag": 3,
                        "tiding": _rec("Tiding", {"deed": 1, "to": 5, "n": 9, "cs": [_rec("Digit", {"d": _k}) for _k in b"HELLO"]})})
_xs = _it.call("sealed", [[], _sent])
_got = _it.call("opened", [_xs, 0])
case("duke: what is sent is what comes", len(_xs) == 72 and str(_got).replace("hud$", "") == str(_sent), f"{_got}")
_got = _it.call("opened", [[_rec("Byte", {"b": 255})] * 80, 8])
case("duke: and what no machine would send is made into something that can be done",
     [_got.fields["wish"].fields[_k] for _k in ("ahead", "aside", "turn", "look")] == [90, 90, 127, 127]
     and [_d.fields["d"] for _d in _got.fields["tiding"].fields["cs"]] == [32] * 44, f"{_got}")
_c = _it.call("as_contest", [2 + 1 * 4 + 10 * 16 + 3 * 256 + 1024 + 4096])
case("duke: a game is told as a number", _it.call("in_one", [_c]) == 2 + 1 * 4 + 10 * 16 + 3 * 256 + 1024 + 4096 and _c.fields["level"] == 10, f"{_c}")
_w = _it.call("unwired", [True])
_w.fields["sent"] = 5
_got = [_it.call("early", [_w]) for _ in range(33)]
case("duke: whose ticks wait the longest lets one go by", _got == [False] * 32 + [True], f"{_got}")
_w.fields["theirs"] = 5
case("duke: but not if everybody's do", not any(_it.call("early", [_w]) for _ in range(33)))
_row = lambda *ps: _rec("Turns", {"ps": [_it.call("opened", [_xs, 0]) for _k in range(8)]})
_t = _row()
for _k, _q in enumerate(_t.fields["ps"]):
    _q.fields.update(here=_k < 2, done=7, sum=99)
_w.fields["sums"][7].fields.update(at=7, sum=99)
_it.call("compares", [_w, _t, 0])
_same = _w.fields["apart"]
_t.fields["ps"][1].fields["sum"] = 98
_it.call("compares", [_w, _t, 0])
case("duke: two that come to differ are found out", (_same, _w.fields["apart"]) == (False, True))
case("duke: and all have to be ready", [_it.call("all_of_them", [_t, _k]) for _k in (0, 1, 2, 3)] == [False, False, False, True])
sys.path.insert(0, DUKE)
import relay, socket, time                                          # noqa: E402
_a, _b = socket.socketpair()
_c, _d = socket.socketpair()
_ts = [relay.Table(_k, 3) for _k in range(3)]
_ts[0].link(1, _a), _ts[1].link(0, _b), _ts[0].link(2, _c), _ts[2].link(0, _d)
_p72 = lambda n, t: bytes([128] * 4) + struct.pack("<IBBBB", 0, 4, 0, 0, 0) + bytes([n, t]) + bytes(58)
for _t in _ts:
    _t.start()


def _come(t, n):
    out, end = b"", time.time() + 10
    while len(out) < n * 576 and time.time() < end:
        out += t.ticks()[4:]
        time.sleep(.005)
    return out


for _t in _ts:
    _t.mine(_p72(_t.me, 0) + _p72(_t.me, 1))
_got = [_come(_t, 2) for _t in _ts]
case("duke: everybody gets everybody's ticks, in order",
     _got[0] == _got[1] == _got[2] and [_got[0][576 * _t + 72 * _n + 12:][:2] for _t in range(2) for _n in range(3)]
     == [bytes([_n, _t]) for _t in range(2) for _n in range(3)])
_ts[1].mine(_p72(1, 2))
time.sleep(.1)
_ts[1].close()
for _t in (_ts[0], _ts[2]):
    _t.mine(b"".join(_p72(_t.me, _k) for _k in (2, 3, 4)))
_got = [_come(_t, 3) for _t in (_ts[0], _ts[2])]
case("duke: and somebody who goes is gone at the same one for all",
     _got[0] == _got[1] and [(_got[0][576 * _t + 72 + 8], _got[0][576 * _t + 72 + 9]) for _t in range(3)] == [(4, 0), (4, 255), (0, 0)])
_ts[0].close()
_p = os.path.join(DUKE, "totals.hew")
_it = Interp(hewc.program(_p)[0], _p)
_row = lambda ts, slips: _rec("Row", {"name": [], "pal": 9, "tally": [_rec("Score", {"n": _n}) for _n in ts + [0] * 5], "slips": slips})
_rows = [_row([0, 5, 2], 1), _row([3, 0, 0], 0), _row([0, 0, 0], 4)]
case("duke: killing oneself is taken from those one has killed",
     [_it.call("earned", [_rows, _k]) for _k in range(3)] == [6, 3, -4], f"{[_it.call('earned', [_rows, _k]) for _k in range(3)]}")
case("duke: and is a death like another", [_it.call("died", [_rows, _k]) for _k in range(3)] == [4, 5, 6])

# A recording is unpacked as it was packed, and a damaged one is refused or
# read, and does no more harm than that.
def _packed(b):
    """One block, as the original packs it: codes for the longest it has seen."""
    seen, codes, at = {bytes([i]): i for i in range(256)}, [], 0
    while at < len(b):
        n = 1
        while at + n < len(b) and b[at:at + n + 1] in seen:
            n += 1
        codes.append(seen[b[at:at + n]])
        seen[b[at:at + n + 1]] = 256 + len(codes) - 1
        at += n
    bits, wide, v, now = 0, 9, 0, 256
    for c in codes:
        v |= c << bits
        bits += wide
        now += 1
        wide += now >= 1 << wide
    v |= codes[-1] << bits                       # the last is said again
    size = (bits + wide) // 8                    # and cut short
    b = struct.pack("<HH", len(b), now) + (v & (1 << 8 * size) - 1).to_bytes(size, "little")
    return struct.pack("<H", len(b)) + b


with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "tapecheck")
    hewc.build(os.path.join(DUKE, "tapecheck.hew"), "main", _exe)
    _r = random.Random(3)
    _want, _said = [], b""
    for _i in range(3000):
        _want.append((0 if _i < 900 else _r.randrange(-9, 9), _i // 40 % 5, _i % 700, -(_i // 7), _r.choice((0, 0, 4, 1 << 29))))
    _raw = [struct.pack("<bbhhI", *w) for w in _want]
    for _from in range(0, 3000, 2520):
        _last, _d = bytes(10), b""
        for _x in _raw[_from:_from + 2520]:
            _d += bytes(a - b & 255 for a, b in zip(_x, _last))
            _last = _x
        for _k in range(0, len(_d), 16380):
            _said += _packed(_d[_k:_k + 16380])
    _tape = struct.pack("<I4BH14x", 3000, 1, 10, 3, 0, 1) + _said
    _out = subprocess.run([_exe], input=_tape, capture_output=True)
    case("duke: a recording is unpacked as it was packed",
         _out.returncode == 0 and _out.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
             struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _want), f"{_out.returncode} {len(_out.stdout)}")
    # Ours are packed as the original's are, by either edition's way, and read
    # back. That they are its own to the byte needs its own source to say.
    _put = os.path.join(_t, "reelcheck")
    hewc.build(os.path.join(DUKE, "reelcheck.hew"), "main", _put)
    _wild = [(_r.randrange(-127, 128), _r.randrange(-127, 128), _r.randrange(-32767, 32768),
              _r.randrange(-32767, 32768), _r.randrange(1 << 32)) for _ in range(1700)]
    for _label, _rows in (("a game", _want), ("one tick", _want[:1]), ("what will not pack", _wild)):
        for _new in (0, 1):
            _made = subprocess.run([_put], input=bytes([_new, 1, 11, 3, 1, 0, 0]) + b"".join(struct.pack("<bbhhI", *_w) for _w in _rows),
                                   capture_output=True).stdout
            _got = subprocess.run([_exe], input=_made, capture_output=True)
            case(f"duke: a recording of {_label} is one that can be read, {'later' if _new else 'first'} edition",
                 _got.returncode == 0 and _got.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
                     struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _rows), f"{_got.returncode} {len(_made)}")
            if _new == 0 and _rows is _want:
                case("duke: and is as the original packs it", _made[24:] == _said, f"{len(_made)}")
    # The later edition's, whose head has the players' names and a map's in it.
    _new_said = subprocess.run([_put], input=bytes([1, 1, 11, 3, 1, 0, 0]) + b"".join(_raw), capture_output=True).stdout[675:]
    def _later(ver=116, players=1, calm=0, board=b""):
        _h = struct.pack("<I6BHH16x", 3000, ver, 1, 10, 3, 0, 0, players, calm)
        return _h.ljust(546, b"\0") + board.ljust(128, b"\0") + b"\1" + _new_said
    _new = subprocess.run([_exe], input=_later(), capture_output=True)
    case("duke: and so is one of the later edition's",
         _new.returncode == 0 and _new.stdout == _out.stdout, f"{_new.returncode} {len(_new.stdout)}")
    case("duke: and with the monsters off", subprocess.run([_exe], input=_later(calm=1), capture_output=True).returncode == 0)
    # Several players: each one's is how it differs from the same one's before,
    # and the head says how many, by what rules, and what they are called.
    for _n in (2, 3, 4, 5, 7, 8):
        _rows = [_r.choice(_wild[:9]) if _r.random() < .1 else _want[_k % 3000] for _k in range(_n * 5300 // _n)]
        _rows = _rows[:len(_rows) // _n * _n]
        _raw = [struct.pack("<bbhhI", *_w) for _w in _rows]
        _said, _each = b"", 16384 // (10 * _n) * 10 * _n
        for _from in range(0, len(_rows), 2520):
            _part = b"".join(_raw[_from:_from + 2520])
            _d = bytes(_a - _b & 255 for _a, _b in zip(_part, bytes(10 * _n) + _part))
            _said += b"".join(_packed(_d[_k:_k + _each]) for _k in range(0, len(_d), _each))
        for _new in (0, 1):
            _made = subprocess.run([_put], input=bytes([_new, 1, 11, 3, _n, 2, 0]) + b"".join(_raw), capture_output=True).stdout
            _got = subprocess.run([_exe], input=_made, capture_output=True)
            case(f"duke: what {_n} did is read as it was written, {'later' if _new else 'first'} edition",
                 _got.returncode == 0 and _got.stdout == struct.pack("<3I", 1, 11, 3) + b"".join(
                     struct.pack("<4iI", x, y, t, l, k) for t, l, x, y, k in _rows), f"{_got.returncode} {len(_made)}")
            if _new == 0:
                case(f"duke: and what {_n} did is as the original packs it", _made[24:] == _said, f"{len(_made)} {len(_said)}")
            else:
                case(f"duke: with a head as the original's for {_n}", _made[:674 + _n] ==
                     struct.pack("<I6BHHiiii", len(_rows), 116, 1, 10, 3, 2, 1, _n, 0, 0, 0, 1, 0)
                     + b"".join(bytes([65 + _k]).ljust(32, b"\0") if _k < 8 else bytes(32) for _k in range(16)) + bytes(4 + 128) + b"\1" * _n)
    for _label, _bad in (("nine players", _later(players=9)), ("none", _later(players=0)), ("ticks for some of them only", _later(players=7)),
                         ("somebody's own map, where one of the game's should be", _later(board=b"MINE.MAP")), ("a later version yet", _later(ver=118))):
        _got = subprocess.run([_exe], input=_bad, capture_output=True)
        case(f"duke: but not with {_label}", _got.returncode == 2, f"{_got.returncode}")
    _codes = set()
    for _k in range(60):
        _b = bytearray(_tape)
        for _ in range(_r.randrange(1, 9)):
            _b[_r.randrange(len(_b))] = _r.randrange(256)
        _codes.add(subprocess.run([_exe], input=bytes(_b[:_r.randrange(len(_b))] if _k % 3 == 0 else _b),
                                  capture_output=True).returncode)
    case("duke: a damaged one is refused or read", _codes <= {0, 2} and 2 in _codes, f"{_codes}")

# A film: every picture is the one before and what has changed, said in all six
# ways. That it is what the original makes of it is `filmcheck.py`'s to say.
def _unwound(b, i, px):
    """The `i`th picture's changes, as the format has them."""
    k = next(k for k in range(256) if sum(struct.unpack_from("<2H", b, 1280 + 6 * k)) > i)
    p = 2816 + 65536 * k
    first, many = struct.unpack_from("<2H", b, p)
    sizes = struct.unpack_from(f"<{many}H", b, p + 8)
    s, d = p + 8 + 2 * many + sum(sizes[:i - first]), 0
    more = struct.unpack_from("<H", b, s + 2)[0] if b[s + 1] else 0
    s += 4 + more + more % 2
    while True:
        c, s = b[s], s + 1
        if c == 0:
            px[d:d + b[s]] = b[s + 1:s + 2] * b[s]
            d, s = d + b[s], s + 2
        elif c < 128:
            px[d:d + c], d, s = b[s:s + c], d + c, s + c
        elif c > 128:
            d += c - 128
        else:
            w, s = struct.unpack_from("<H", b, s)[0], s + 2
            if w == 0:
                return
            if w < 32768:
                d += w
            elif w < 49152:
                px[d:d + w - 32768], d, s = b[s:s + w - 32768], d + w - 32768, s + w - 32768
            else:
                px[d:d + w - 49152], d, s = b[s:s + 1] * (w - 49152), d + w - 49152, s + 1


with tempfile.TemporaryDirectory() as _t:
    sys.path.insert(0, DUKE)
    import filmcheck
    _exe = os.path.join(_t, "filmcheck")
    hewc.build(os.path.join(DUKE, "filmcheck.hew"), "main", _exe)
    _r, _ways = random.Random(11), set()
    _film = filmcheck.film(_r, 40, _ways)
    _px, _want = bytearray(64000), b""
    for _i in range(39):
        _unwound(_film, _i, _px)
        _want += _px
    _out = subprocess.run([_exe], input=_film, capture_output=True)
    case("duke: a film is unwound a picture at a time",
         _out.returncode == 0 and _out.stdout[768:] == _want and len(_px) == 64000 and len(_ways) == 6,
         f"{_out.returncode} {len(_out.stdout)}")
    _codes = set()
    for _k in range(40):
        _b = bytearray(_film)
        for _ in range(_r.randrange(1, 40)):
            _b[_r.choice((_r.randrange(8, 64), _r.randrange(1280, 1400), _r.randrange(2816, len(_b))))] = _r.randrange(256)
        _b[10:12] = b"\0\0"                             # not sixteen million pictures
        _b[9] = 0
        _codes.add(subprocess.run([_exe], input=bytes(_b[:_r.randrange(len(_b))] if _k % 3 == 0 else _b),
                                  capture_output=True).returncode)
    case("duke: a damaged one is refused or shown", _codes <= {0, 1} and 0 in _codes, f"{_codes}")

# Typing the words that make it easier, against the original's way of it: a
# letter at a time, laid beside each word in turn.
_WORDS = ("cornholio stuff scotty## coords view time . cashman items rate skill# beta hyper monsters . . todd "
          "showmap kroz allen clip weapons inventory keys debug").split()
# The whole game has one more, and two digits for a level.
_MORE = [{"scotty##": "scotty###"}.get(w, w) if k != 6 else "unlock" for k, w in enumerate(_WORDS)]


def _typing(keys, hardest, words):
    state, buf, out = "", "", bytearray()
    for c in keys:
        said = 26
        if state != "dn":
            if c == "d":
                state = "d"
            elif state == "d" and c == "n":
                state, buf, said = "" if hardest else "dn", "", 27 if hardest else 26
            else:
                state = ""
        else:
            buf += c
            fits = [k for k, w in enumerate(words) if len(w) >= len(buf) and all(
                a == b or b == "#" and a.isdigit() for a, b in zip(buf, w))]
            if c == " " or not fits:
                state = ""
            elif len(words[fits[0]]) == len(buf):
                state, said = "", fits[0]
        out.append(said)
    return bytes(out)


def _key(c):
    return 44 if c == " " else 39 if c == "0" else 29 + int(c) if c.isdigit() else ord(c) - 93


with tempfile.TemporaryDirectory() as _t:
    _exe = os.path.join(_t, "wordcheck")
    hewc.build(os.path.join(DUKE, "wordcheck.hew"), "main", _exe)
    _r = random.Random(5)
    _keys = []
    for _i in range(4000):
        _w = "".join(_r.choice("0123456789") if c == "#" else c for c in _r.choice(_WORDS + _MORE).replace(".", ""))
        if _i % 3 == 0 and _w:
            _k = _r.randrange(len(_w))
            _w = _w[:_k] + _r.choice(["", _r.choice("abcdeinostw019 ")]) + _w[_k + _r.randrange(2):]
        _keys.append(_r.choice(("dn", "dn", "dn", "dn", "ddn", "d n", "n")) + _w)
    _keys = "".join(_keys)
    for _hard, _which, _says in ((0, _WORDS, "duke: a word is known when it is typed"),
                                 (1, _WORDS, "duke: and none is at the hardest"),
                                 (2, _MORE, "duke: and so are those of the whole game")):
        _want = _typing(_keys, _hard % 2, _which)
        _out = subprocess.run([_exe], input=bytes([_hard]) + bytes(map(_key, _keys)), capture_output=True)
        case(_says,
             _out.returncode == 0 and _out.stdout == _want
             and set(_want) == ({26, 27} if _hard % 2 else {26} | {k for k, w in enumerate(_which) if w != "."}),
             f"{_out.returncode} {next((i for i, (a, b) in enumerate(zip(_out.stdout, _want)) if a != b), None)}")
    # A pipe hands over what it has: one that is slow to fill is not the end.
    with subprocess.Popen([_exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as _p:
        try:
            _p.stdin.write(bytes(100))
            _p.stdin.flush()
            _time.sleep(.2)
            _p.stdin.write(bytes(901))
            _p.stdin.close()
        except BrokenPipeError:
            pass
        _got = len(_p.stdout.read())
    case("duke: and what is typed slowly is all heard", _got == 1000, f"{_got}")

_tally, _bad = fuzzc.fuzz(30, "suite")
case("compiled and interpreted programs agree",
     not _bad and _tally.get("agree", 0) >= 10,
     f"{_tally} {_bad[0][2] if _bad else ''}")

passed = sum(1 for _, ok, _ in results if ok)
print(f"\n{passed}/{len(results)} passed")
sys.exit(0 if passed == len(results) else 1)
