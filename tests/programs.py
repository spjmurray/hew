"""hew programs that more than one case, or more than one part, is made of."""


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
