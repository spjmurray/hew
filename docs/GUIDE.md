# hew, for someone who has not written it

`GRAMMAR.md` is the surface syntax. `CLAUDE.md` is the law. This teaches
the language, then what it demands of you, then how to get a hard proof
through.

Every example is lifted from `examples/tour.hew`, which checks and
proves. If the guide and the tool disagree, the tool is right and the
guide is a bug.

---

## 1. A first program

```hew
type Point = { x: u32, y: u32 }

fact in_bounds(p: Point) -> bool
{
    p.x <= 1920 && p.y <= 1080
}

fn shift(p: &mut Point, dx: u32) -> bool
    requires p.x <= 4294967295 - dx
    ensures  p.x == old(p.x) + dx,
             p.y == old(p.y)
    uses     { }
{
    p.x = p.x + dx;
    true
}
```

Three things are already unusual. `uses { }` is mandatory and says this
function performs no effects. The `requires` is not documentation — the
compiler refuses any call it cannot discharge. And `p.x + dx` is legal
only because that `requires` proves it fits in `u32`.

A block is an expression and its last expression is its value.
Comments are `//` to end of line; there is no block comment.
`let` binds, and a `let` binding can be reassigned — there is no
`let mut`, and writing one is a parse error.
The specification words are reserved everywhere, so `all`, `any`, `one`,
`the` and `count` cannot name a variable.

### If you have written another language

What stopped the first authors, most often first. Each of these was met by
several of them and cost a round of checking every time.

| you write | what happens | write |
|---|---|---|
| `a + b <= n` | the sum is owed to fit, in a contract as in code | `b <= n && a <= n - b` |
| `invariant k <= n` where `k` starts at a parameter | refuted on entry: nothing says the start is within `n` | bound it in the guard, or in `requires` |
| `let count = ..`, `one`, `all`, `any`, `the` | a word of the language | `many`, `first`, `every` .. |
| `fn keep(..)`, `has`, `keys`, `append`, `set`, `pair` | a builtin of that name is called instead | another name |
| `f(4)` where `f` takes a `Side`, a `u32` with a `where` | such a value is built, which owes the `where` | `f(Side(4))` |
| `u64(x)` of a `u32` | that takes a float. Widening needs nothing | `let n: u64 = x;` |
| `x + 1` for a `u32` going to an `i64` | signs do not mix | `type Wide = i64 where this >= 0`, `Wide(x)` |
| `if c { x = 1 } else { true }` | an assignment is worth what it assigns, so the arms differ | end both with `true` |
| `xs[i] = v` | only a field can be written | a list of records, `xs[i].v = v` |
| `let m = xs[i]; m.v = 1` | `m` is a copy | write through `xs[i].v` |
| `old(x)` in a body | it is for contracts and invariants | a `let` before the loop |
| `let w = [95, 76]` for a name | a list of literals is not a `list<u8>`, and a `string` does not compile | a list of `Byte { b: 95 }`, or packed in a `u64` |
| several writes to `xs[i]` in a loop with an `all` over `xs` | each is a new list to the prover | build a new list with `append`, or one record |

And the shapes most programs are made of, which prove as they stand:

```hew
type Byte = { b: u8 }
type Wide = i64 where this >= 0

// Part of a list. The invariant is true before the first turn too, whatever
// `from` is, because nothing is said of `from` but in the guard. An index is a
// u32, and `i * 255` would not fit one: an invariant is arithmetic, and owes
// what code does. So `wide` is `i` again, with room.
fn sum(xs: list<Byte>, from: u32, n: u32) -> u64
    uses { clock.deadline }
{
    let total: u64 = 0;
    let wide: u64 = 0;
    let i: u32 = 0;
    while i < n && from < len(xs) && i < len(xs) - from
        invariant i <= n, wide == i, total <= wide * 255
        decreases n - i
    {
        total = total + xs[from + i].b;
        wide = wide + 1;
        i = i + 1
    };
    total
}

// Stop early. The measure is 0 on the turn that stops. Each arm ends in
// `true`, because `go = false` is a bool and `i = i + 1` is not.
fn find(xs: list<Byte>, want: u8) -> u32
    ensures result <= len(xs)
    uses    { clock.deadline }
{
    let i: u32 = 0;
    let go = true;
    while go && i < len(xs)
        invariant i <= len(xs)
        decreases if go { len(xs) - i } else { 0 }
    {
        if xs[i].b == want { go = false; true } else { i = i + 1; true }
    };
    i
}

// Write into the caller's list. `append` gives a new one, and owes that there
// is room.
fn put(out: &mut list<Byte>, c: u8) -> bool
    uses { }
{
    if len(out) < 4294967295 { out = append(out, Byte { b: c }); true }
    else { false }
}

// Unsigned to signed is a construction. u32 to u64 is nothing: `let n: u64 = x`.
fn signed(x: u32) -> i64
    uses { }
{
    Wide(x)
}
```

---

## 2. Types

**Records** name and type every field. Nothing is inferred.

```hew
type Point = { x: u32, y: u32 }
```

**Sums** list variants, which may carry values.

```hew
type Shape = | Dot | Line(u32) | Box(u32, u32)
```

**Aliases** are interchangeable with what they name.

```hew
type Count = u32
```

**Refinements** attach a `where`: something true of *every* value of the
type, checked wherever one is built. In a record you name the fields; in
a scalar the binder is `this`.

```hew
type Pixel = { x: u32, y: u32 }
    where x <= 1920,
          y <= 1080

type Small = u32 where this <= 100
```

A refinement is one-way. Forgetting it is free — a `Small` *is* a `u32`
— but a `u32` becomes a `Small` only through `Small(n)`, which owes the
`where`. The check lands where data enters, once, instead of at every
use. An `if` or a `match` is a `Small` only if every arm is.

**Linear types** are consumed exactly once on every path, by the named
function. Whoever holds one owes that: what a function is given, what it
makes, and what it is handed back, alone or inside a record, a sum or a
list. Reading a field of one, or lending it, consumes nothing; one made
where nothing takes it is refused there.

```hew
linear type Handle = { fd: u32 } discharged_by close
```

**Collections** are `list<T>`, and a list is a *value*: binding one
copies it.

```hew
type Cell = { v: u32 }
type Bag  = list<Cell> where all i in 0 .. len(this) :: this[i].v <= 1000
```

`map<K, V>` and `ordered<K, V>` hold a value for each key, and are values too:
see §6.

Integers are `u8`, `u32`, `u64`, `i32` and so on; there is also `bool`
and `string`.

**Arithmetic is done at the width of its operands**, not of what the
result is assigned to, and a literal takes the other operand's width. So
`let x: u64 = 200000 * n` multiplies as a `u32` when `n` is one. Widen
first:

```hew
fn scaled(n: u32) -> u64
    uses { }
{
    let wide: u64 = n;      // 200000 * n would have to fit a u32
    200000 * wide
}
```

Widening is implicit. **Narrowing is a construction**: `let i: u32 = h`
is a type error when `h` is a `u64`, and a refinement is the way through,
owing that the value fits. A list index is a `u32`, so this comes up:

```hew
type Index = u32 where this <= 4294967295

fn bucket(b: Bag, h: u64) -> u32
    requires len(b) >= 1
    uses     { }
{
    b[Index(h & (len(b) - 1))].v
}
```

**Integer literals are decimal**: there is no `0xff`. In a list literal they have
no width of their own, so `let w: list<u8> = [1, 2]` is refused. `append` them to
an empty list, or bind each as a `u8` first.

**Floats are `f32` and `f64`**, and a literal says which: `0.5f` is an f32, and
`0.5` and `1.0e-6` are f64s. The two do not mix, with each other or with an
integer: convert, as `f64(x)`.

```hew
type Body = { x: f32, speed: f32, hits: u32 }

fn step(b: &mut Body, ms: u32) -> u32
    ensures b.hits == old(b.hits)
    uses    { }
{
    b.x = b.x + b.speed * (f32(ms) * 0.001f);
    if b.x < 0.0f { b.x = -b.x; b.speed = sqrt(b.speed * b.speed) } else { b.x };
    u32(b.x)
}
```

| | |
|---|---|
| `+ - * /`, unary `-`, `sqrt(x)` | on two of one width, giving that width. None owes anything: `x / 0.0` is an infinity |
| `< <= > >= == !=` | a `bool`. A NaN is in no order, and is not equal to itself |
| `f32(x)`, `f64(x)` | from the other width, or from an integer |
| `i32(x)`, `u8(x)`, .. | to an integer: towards zero, held to the ends of the range, 0 for a NaN |
| `to_bits(x)`, `f32_from_bits(n)`, `f64_from_bits(n)` | its bits, as a `u32` or a `u64` |

**A proof knows nothing of a float**, not even that `x == x`, which is false of a
NaN. So a specification may not read one, two records that hold one cannot be
compared, and both arms of `if x < y` are proved. What comes of `u32(x)` is any
`u32`: before it is an index, ask `if i < len(xs)`. A loop that runs until a float is
small enough needs a count as well, to be its measure.

`(a + b) + c` is not `a + (b + c)`, so the compiler never reorders one.

A list whose type gives its length, as `type Vec = { at: list<F> } where len(at) == 3`,
is kept in the record when compiled: a list of a thousand of them is one piece of
memory. That is if its elements hold no lists of their own, it is no more than 4 KB, and
nothing it is lent to appends to it or replaces it. A program with tasks does without.

---

## 3. Functions

**`fn` with a body** is ordinary code.

**`fact`** is total, pure and effect-free. Its body *is* its contract —
it is unfolded wherever used — and it is the only thing a specification
may call. It declares `ensures` and nothing else.

```hew
fact area(s: Shape) -> u32
    ensures s == Dot ==> result == 1
{
    match s {
        Dot => 1,
        Line(n) => n,
        Box(w, h) => if w > 65535 || h > 65535 { 0 } else { w * h },
    }
}
```

**`fn` with no body** is host-provided. Nobody verifies it, so its
signature is the entire trusted surface — and one that declares nothing
promises nothing.

```hew
fn now() -> u32
    ensures result >= 1
```

No list holds a name twice: not a file's types or functions, nor a type's
fields or variants, a function's parameters, or a match's arms. It is refused.

**Look in `docs/LIBRARY.md` before writing a helper.** It lists everything in
`std/` with its contract, and all but what is marked trusted is proved. If
you find yourself writing something twice, it belongs there.

`std/` holds the ones that ship with hew: `io` for bytes in and out,
`screen` for a window drawn by the graphics card, `canvas` for one in full
colour, `sound` for a loudspeaker, `file` for a file added to or read,
`inflate` for DEFLATE, `zip` for archives. `use io { Byte, read, write }`
gives bytes in and out; `std/io.hew` is their contract. A file beside
your own of the same name is found first, and is not trusted.

**`fn main() -> u8`** is a whole program: standard output is its own, and
its result is the exit status.

### Clauses, in this order

`requires`, `ensures`, `decreases`, `uses`, `fails`, `budget`, `lemmas`.
Out of order or repeated is a parse error: one spelling per meaning.

```hew
fn scale(p: Point, k: u32) -> Pixel
    requires k >= 1,
             k <= 2,
             p.x <= 960,
             p.y <= 540
    ensures  result.x == p.x * k,
             result.y == p.y * k
    uses     { }
    budget   20_000
{
    Pixel { x: p.x * k, y: p.y * k }
}
```

**Order matters within a clause too.** Each conjunct may assume only the
ones before it, so a bound precedes what needs it:

```hew
requires g < s.m,          // the bound
         2 * g + 1 < s.m   // ...which keeps this inside u32
```

Written the other way round, the multiplication is unbounded and
refuted. This is one of the commonest mistakes.

**There is no early return.** A function's value is its last expression,
and a `return` anywhere else is refused. Write `if c { early } else { rest }`,
and leave a loop by clearing a flag its condition tests.

**`result`** names the return value in an `ensures`. **`old(e)`** names
what `e` was on entry; legal in an `ensures` and in a loop invariant,
never in a `fact`.

`budget` is a run-time bound on the function. It does **not** change the
solver's limit.

---

## 4. Control flow

```hew
let total = 0;                           // bind
let seen: list<Cell> = [];               // with a declared type
let base = if flag { 10 } else { 20 };   // `if` is an expression
```

A declared type on a `let` is optional and is what gives an empty
collection its element type. It is checked, so it cannot lie.

**`if`** is an expression and both arms must agree in type. An
assignment has the type of its right-hand side, so an `if` whose arms
end in assignments of *different* types is an error — end them the same
way. A one-armed `if` with no `else` is fine.

**`while`** names an invariant and a measure. Every back-edge owes both,
and the row must admit `clock.deadline`.

```hew
let i = 0;
while i < n
    invariant i <= n,
              base <= 20,
              total < 1000
    decreases n - i
{
    total = (total + base) % 1000;
    i = i + 1
};
```

A loop is summarised by its invariant and nothing else. Anything the
body writes is forgotten unless the invariant carries it — and a fact
established *outside* the loop must be restated inside if the body needs
it. That is why `base <= 20` is there.

**The measure is owed on every path out of the body**, including the
ones that set a stop flag. If a branch leaves without moving the
measure, that branch is what fails. It is evaluated as a pass is about to
start, so nothing is owed after the last one, and a stop flag can be the
thing that falls:

```hew
fn halt_at(n: u32, stop: u32) -> u32
    requires n <= 1000
    uses     { clock.deadline }
{
    let i = n;
    let go = true;
    while go && i > 0
        invariant i <= n
        decreases if go { i } else { 0 }
    {
        if i == stop { go = false } else { i = i - 1; go = true }
    };
    i
}
```

**`match`** on a sum type, binding payloads:

```hew
let a = match shp {
    Dot => 0,
    Line(k) => k % 1000,
    Box(w, h) => w % 100 + h % 100,
};
```

**`within`** opens a budget in milliseconds; the `else` arm runs if it is
exhausted. It is the only deadline an author may catch.

```hew
let guarded = within 50 { slow(n) } else { 0 };
```

To be compiled it is one call, which returns what it makes and is lent nothing to write. With `hold`, below, it says how
long to wait: `within 0 { tally(t, 1) } else { 0 }` is dropped if somebody else is being answered.

**`together`** runs calls at the same time, and goes on when all have ended:

```hew
together {
    low = slow(n),
    high = slow(n / 2) else { 0 },
}
```

Each is a task, with memory of its own that goes when it ends. If one runs out of memory it
ends and its `else` stands for it; with no `else`, whoever began it runs out too. The others
go on either way. No `else` catches the deadline of whoever began it.

A task is a call of a function, and may only read what it is given: it cannot write what it is lent,
use anything but `clock.deadline`, or fail. So it makes no odds which runs first,
and the program means what it would if they ran in turn. What one answers is not there for the others.
Lists are not copied going in, and are coming out: keep answers small beside the work.

**`hold`** begins a task that keeps something, for others to ask, until this function returns:

```hew
hold { log = open_log(1), db = dial(49) }
```

Each line is a call that returns a record. `log` is then a `held<Log>`: it can be given to other functions and to
tasks, and lent to one that takes a `&mut Log` or a `&Log`. That is a question. One at a time is answered, whoever
asks waits, and says so with `uses { held.ask }`:

```hew
fn request(db: held<Conn>, log: held<Log>, n: u8) -> u32
    uses { io.write, held.ask }
{ query(db, log, n) % 1000 + record(log, 25) }
```

- Another may ask between your two questions. So nothing is known of what is held but what its type says: put what is
  always so in its `where`, and do in one call what has to be done as one.
- A call on it ends by a time of its own and not by the asker's, so that a late asker leaves nothing half done. If it
  does fail, what is held is discharged and begun again, by the same call, and only the asker ends.
- Whoever has one thing that is held may ask for another, and never in a circle.

A transaction is one such function. Make what `begin` returns linear, and end it in `commit` and in `rollback`: then no
path can return with it open. If the function dies, the connection is discharged with it.

```hew
fn transfer(c: &mut Conn, n: u32) -> bool
    uses { io.write }
{
    let t = begin(c);
    if t.a < n { rollback(c, t); false } else { t.a = t.a - n; commit(c, t); true }
}
```

**`serve`** runs a function for whoever connects, until the program is told to stop:

```hew
use net { Socket }

fn go(port: u16) -> bool
    uses { net.serve, net.talk, held.ask, clock.deadline }
{
    hold { db = dial(49) }
    serve port { request(it, db) } else { busy(it) }
    true
}
```

- What comes before it is done first, and only then is the port open. What comes after is done once the last request ends.
- `it` is who connected, a `&mut Socket`: `receive` and `send` bytes. It is closed when the request ends.
- Each request has its own memory and 10 s (`HEW_REQUEST_MS`). One that runs out ends alone.
- The `else` is for one that there is no room for, or that ended before it had done anything, so it can say to try again.
  One that ends early after that is told nothing.
- It listens on this machine alone unless `HEW_LISTEN` says otherwise, for example `0.0.0.0`.

**Recursion** owes a measure exactly as a loop does:

```hew
fn slow(n: u32) -> u32
    requires  n <= 1000
    ensures   result == 0
    decreases n
    uses      { clock.deadline }
{
    if n == 0 { 0 } else { slow(n - 1) }
}
```

**A type may contain itself**, as long as some variant ends it. A measure
is an integer, so `decreases t` on a tree is a type error: carry a number
that falls. Make it one that bounds the answer too and the arithmetic
proves with it. Here `room` halves at each step, so two halves and one more
still fit:

```hew
type Tree = | Leaf | Node(Tree, Tree)

fn nodes(t: Tree, room: u32) -> u32
    requires  room >= 1
    ensures   result < room
    decreases room
    uses      { clock.deadline }
{
    match t {
        Leaf => 0,
        Node(l, r) => if room < 2 { 0 } else {
            1 + nodes(l, room / 2) + nodes(r, room / 2)
        },
    }
}
```

A `fact` cannot recurse, so a claim about every subtree cannot be written.

---

## 5. Failure

`fails` is the **complete** list of what may be raised, each with the
condition under which it can happen. Nothing is implied, and a variant
the contract makes impossible is refused.

```hew
fn take(b: Bag, i: u32) -> u32
    ensures result <= 1000
    uses    { clock.deadline }
    fails   { Empty when len(b) == 0,
              OutOfRange { want: u32 } when i >= len(b) }
{
    if len(b) == 0 {
        raise Empty
    } else {
        if i >= len(b) { raise OutOfRange { want: i } } else { b[i].v }
    }
}
```

Every call must handle every variant the callee can raise, or declare it
— at *every* call. `let ... else` turns failures into a value:

```hew
let v = take(b, i) else {
    Empty => 0,
    OutOfRange { want } => if want > 1000 { 1000 } else { 0 },
};
```

**Interruption is not failure.** It cannot be declared or caught, and is
not a variant.

---

## 6. Collections

`len(xs)` is the length. `xs[i]` is the element and **owes
`i < len(xs)`**.

There is no `set_at`. To write an element in place, hold *records* in
the list and write their fields — `xs[i] = v` is not an assignable
place, `xs[i].f = v` is. Nor is it for a list of records: write each field.
That is why a list you intend to update holds
`Cell` rather than `u32`.

```hew
fn bump(b: &mut Bag, i: u32) -> bool
    requires i < len(b),
             b[i].v < 1000
    ensures  len(b) == old(len(b))
    uses     { clock.deadline }
{
    b[i].v = b[i].v + 1;
    true
}
```

The builtins for a list are `len(xs)`, `append(xs, x)` and `make_room(xs, n)`,
and that is all of them: **nothing removes or truncates**. A bounded collection is
therefore a fixed backing store plus a live count, not a list you
shorten. The integer builtins are `min`, `max`, `abs`, `popcount`, and
`shl` and `shr`, which are `u32` only; `&`, `|` and `^` are operators.

**`make_room(xs, n)` asks for the memory** for `n` more, and is `false` if there is
none. `xs` is the same list either way. Running out anywhere else ends the program, so ask
where there is something else to do, such as forgetting what can be worked out
again. Yes also proves that `n` more is not too long for a list:

```hew
fn remember(seen: &mut list<Cell>, c: Cell) -> bool
    uses { }
{
    if make_room(seen, 1) { seen = append(seen, c); true } else { false }
}
```

It is for the list alone. If what you append holds a list, that is asked for
separately.

`scatter(seed, key, mask)` is a hash: a `u32` no more than `mask`, which is one
less than the number of rows, a power of two. `key` is anything a `map` can have
for one. A proof knows that, and that the
same three give the same row, and nothing else. Seed 0 is quick and keeps
neighbouring keys together, and is poor on some patterns. Any other stirs every
bit.

**`append` owes room for one more**, because a length is a `u32`. A loop
that grows a list therefore says how long it is, and usually already does:

```hew
type Log = { cells: list<Cell>, high: u32 } where len(cells) >= 1

fn note(q: &mut Log, c: Cell) -> bool
    requires len(q.cells) < 4294967295
    ensures  len(q.cells) == old(len(q.cells)) + 1
    uses     { }
{
    q.cells = append(q.cells, c);
    true
}
```

**`append` puts its element last and moves nothing**: `result[len(xs)] == x`,
and `result[i] == xs[i]` for every `i` before it. So a list can be built in
order, with an invariant over the positions so far:

```hew
fn count_up(n: u32) -> list<Cell>
    ensures len(result) == n,
            all i in 0 .. n :: result[i].v == i
    uses    { clock.deadline }
{
    let xs: list<Cell> = [];
    while len(xs) < n
        invariant len(xs) <= n,
                  all i in 0 .. len(xs) :: xs[i].v == i
        decreases n - len(xs)
    {
        xs = append(xs, Cell { v: len(xs) })
    };
    xs
}
```

An empty `[]`, of a list or a map, has an element type only from a `let` that
declares one. Inside a record literal, or assigned to a field, it is refused:
bind it first.

`append(xs, x)` returns a new list. Binding a list copies it, so
`let xs = h.cells` then writing `xs[i].v` does not touch `h`; write back
explicitly.

**To look things up by key there are two maps, and you pick.** `map<K, V>` is a
hash: the one to reach for. `ordered<K, V>` is a tree, several times slower, for
when the order of the keys is part of the question. Numbers that are dense, or a
few hundred things, are better in a list.

| | owes | gives |
|---|---|---|
| `let m: map<u64, Seen> = []` | | an empty one. Its type is written |
| `has(m, k)` | | is `k` held |
| `m[k]`, `m[k].n = v` | `has(m, k)` | its value |
| `m = keep(m, k, v)` | `has(m, k)`, or `len(m) < 4294967294` | `k` reads `v`; all else as before |
| `m = forget(m, k)` | | `k` is not held; all else as before |
| `len(m)` | | how many |
| `keys(m)` | | a `list<K>`, each once. Needs `clock.deadline` |
| `lowest(m)`, `highest(m)` | `len(m) > 0` | `ordered` only |
| `key_above(m, k)` | `len(m) > 0`, `k < highest(m)` | `ordered` only: the next one held |
| `key_below(m, k)` | `len(m) > 0`, `lowest(m) < k` | `ordered` only: the one before |

`all q in keys(m) :: ..` says something of every key held, and is how a
specification speaks of a whole map.

```hew
type Seen = { n: u32 }
type Item = { k: u64 }

fn note_all(xs: list<Item>) -> map<u64, Seen>
    requires len(xs) < 4294967294
    ensures  all i in 0 .. len(xs) :: has(result, xs[i].k)
    uses     { clock.deadline }
{
    let m: map<u64, Seen> = [];
    let i = 0;
    while i < len(xs)
        invariant i <= len(xs), len(xs) < 4294967294,
                  len(m) <= i,
                  all q in keys(m) :: m[q].n <= i,
                  all j in 0 .. i :: has(m, xs[j].k)
        decreases len(xs) - i
    {
        let k = xs[i].k;
        if has(m, k) { m[k].n = m[k].n + 1; true } else {
            m = keep(m, k, Seen { n: 1 });
            true
        };
        i = i + 1
    };
    m
}
```

- A key is any integer type, or a record of nothing but integers. That is how to
  look something up by name: pack the letters into `u64`s, and have fields enough
  for the longest, since two keys are one only if every field is.
- **Records of integers can be compared with `<`**, and `ordered` goes by that. The
  first field that differs decides, in the order the type declares them: so
  `{ day: i32, slot: u8 }` is in order of day, and of slot within one. To have
  names in alphabetical order, put the first letter in the top byte.
- A value is anything but a linear one, which `forget` would lose.
- `m[k] = v` is not an assignable place. Use `keep`, or write a field.
- `keys` of an `ordered` is ascending, and a proof may lean on it. That of a
  `map` is in no order that a proof may lean on, though every run gives the same.
- `m = keep(m, ..)` and `m = forget(m, ..)` change `m` where it is. Any other
  use of them copies.
- An `ordered` moves its values about, so one that holds lists copies them.
- `==` of two maps is for specifications. Compiled code refuses it.

**Calling a function that takes `&mut`, the argument is passed bare.**
The `&mut` belongs to the parameter's type, not to the call:

```hew
fn move_twice(p: &mut Point) -> bool
    requires p.x <= 4294967293
    ensures  p.x == old(p.x) + 2
    uses     { }
{
    shift(p, 1);        // not `shift(&mut p, 1)` — that is a parse error
    shift(p, 1)
}
```

**A field write is a construction** and owes the `where` of every type
on the path, including records that merely *contain* what you wrote. A
structure that passes through states its own invariant forbids cannot
hold that invariant in its type — so arrange not to be in such a state.
A heap sifted by moving a *hole* satisfies its ordering at every write;
sifted by *swapping*, it does not.

### What is slow

A proof says nothing of speed. Nearly all that has been slow in a big hew program
was one of these, and none of it shows in the source as work:

**Binding a record copies all of it, lists and all.** `let f = fonts[i];` to read
`f.scale` copies every glyph, and so does a function whose answer is the record. One
such line, asked 420 times a frame, was half of all the memory a game copied.
Sometimes the compiler sees that you want one field and copies that alone, but do
not lean on it. Read a field where it is, pass the record to a function as it is,
which copies nothing, or answer with a small record of what is wanted:

```hew
type Glyph = { wide: f32 }
type Font = { glyphs: list<Glyph>, scale: f32 }

fn width(fonts: list<Font>, i: u32, c: u32) -> f32
    uses { }
{
    if i < len(fonts) {
        if c < len(fonts[i].glyphs) { fonts[i].glyphs[c].wide * fonts[i].scale } else { 0.0f }
    } else { 0.0f }
}
```

A record with no lists in it is cheap to bind.

**A list grows by doubling, from room for one.** Filling one of 512 asks for memory
ten times. Where you know how long it will be, say `make_room(out, n)` before the
loop. It proves nothing you need and you may ignore the answer.

**A list grows where it is only when it is given back to itself**, as in
`h.xs = append(h.xs, a)`. That copies nothing, and nor does
`h.xs = append(append(h.xs, a), b)`. `let ys = append(h.xs, a)` copies all of it, and
so does a function that is lent the list and answers with it longer: hand it over as
`&mut` and grow it there.

**A lookup by name in a loop** compares strings each time. Look once, keep the number.
What does not change inside a loop is worked out before it.

To find them, use a profiler on the C, and count **cycles**, not instructions:
copying is few instructions and much time. `-fno-omit-frame-pointer` gives it the
callers, and a function's name in the C is its name in hew with a number before.
A copy is charged to `memmove`, so look at who called it. When you time two builds,
do each several times by turns and look at the spread before the difference, and
leave out what your own harness does, such as reading a picture back.

---

## 7. Quantifiers

Over a collection's **elements**:

```hew
all c in b :: c.v <= 1000
any c in b :: c.v == 0
one c in b :: c.v == 0        // exactly one
```

`the x in xs :: P` is the elimination form of `one`, and owes existence
*and* uniqueness.

Over **positions**, with a half-open range — `lo .. hi` runs from `lo`
up to but **not including** `hi`:

```hew
all i in 1 .. len(b) :: b[i - 1].v <= b[i].v
```

Element quantifiers say nothing about where a value sits, so any claim
about order or position needs a range. Ranges take `all` and `any` only.

**An indexed write relates positions, not membership**, so an
element-quantified invariant cannot be re-established after one. If a
type's `where` must survive writes through an index, state it over a
range.

`count` is in the grammar and the prover cannot express it, so anything
using it is UNMODELLED — never a pass.

A quantifier is a back-edge, so a quantified `ensures` forces
`clock.deadline` into the row of even a leaf function, and is evaluated
at run time. A quantified `where` is re-checked on **every field write**
to that record: a dozen operations can run several hundred dynamic
checks.

**An element is a value of its type**, under a quantifier as anywhere
else, so `n == 0` rules out `b[i].v < n` when `v` is a u32:

```hew
fact under(b: Bag, i: u32, n: u32) -> bool
{
    i < len(b) && b[i].v < n
}

fn none_under(b: Bag, n: u32) -> bool
    requires n == 0
    ensures  all i in 0 .. len(b) :: !under(b, i, n)
    uses     { clock.deadline }
{
    true
}
```

An `ensures` that says only that is a tautology, and refused as one.

---

## 8. Effects

```hew
effect store {
    put(key: u32, value: u32) -> bool
        requires key > 0
    get(key: u32) -> u32
}
```

Every operation a function may reach is in its `uses` row, and the row
is the whole truth — a caller never reads the body. That goes for `std/` too: what
calls `read` or `write` has `io.read` or `io.write` in its row, and so does its
caller, up to `main`.

```hew
fn record(k: u32, v: u32) -> bool
    requires k > 0
    uses     { store.put }
{
    store.put(k, v)
}
```

`clock.deadline` is the row entry for anything interruptible: a loop, a
recursive call, or a quantifier.

---

## 9. Why your program does not prove

Law 1 is the whole prover: **every operation is a call — it owes its
precondition, replaces whatever it may write, and assumes its
postcondition on that path.**

| operation | owes |
|---|---|
| `a + b`, `a * b` | the result fits the width |
| `a - b` | `a >= b` (unsigned) |
| `a / b` | `b != 0`; in a specification, a non-zero *literal* |
| `xs[i]` | `i < len(xs)` |
| `append(xs, x)` | `len(xs) < 4294967295` |
| `f(x)` | `f`'s `requires`; a measure, if recursive |
| `T { .. }`, `T(x)`, `p.f = v` | the `where` of every type involved |
| `the x in xs :: P` | exactly one match |
| a back-edge | the invariant, and that the measure fell |

Three consequences cover most refutations:

- **What an operation owes, you must have stated** — usually in a type,
  sometimes in a `requires`. A refutation is a question about the
  specification, not the algorithm.
- **A fact lives only on the path that made it.** A callee's `ensures`
  is not available in the branch where the call did not happen.
- **What a call may write, it has written**, as far as the caller knows,
  unless the contract says otherwise. Hence frame conditions:

```hew
ensures s.decisions == old(s.decisions),
        s.limit == old(s.limit)
```

Without those, a caller cannot call `propagate` and then `decide`: as
far as the prover knows, `propagate` rewrote everything it could reach.

**A conditional `ensures` gives the caller nothing until the caller
establishes the condition.** `push` promising
`ensures result ==> s.n == old(s.n) + 1` tells a caller that pushed and
ignored the result precisely nothing, so a following `pop` cannot
discharge `s.n >= 1`. Either test the result, or guard the use:

```hew
if s.n >= 1 { pop(s) } else { 0 }
```

**A write to any part of a record forgets the whole record.** This is
the most common reason a loop will not prove. Granularity is the
record, not the field: a body that writes `q.cells[i].v` loses `q.n`
too, even though nothing touched it, so a postcondition about `q.n` is
REFUTED until the invariant pins it:

```hew
while i < q.n
    invariant i <= q.n,
              q.n == old(q.n)     // without this, `ensures q.n == old(q.n)` fails
    decreases q.n - i
{
    q.cells[i].v = 0;
    i = i + 1
}
```

A body that writes nothing of `q` needs no such invariant — the rule
costs you only where you actually write.

**`fact` is transparent, `fn` is opaque.** This decides loop guards:
`while more(s, k)` tells the prover nothing if `more` is a `fn` with no
`ensures`, and everything if it is a `fact`.

---

## 10. What you will see

| diagnostic | cause | what to do |
|---|---|---|
| `overflow` refuted | an unstated bound, often a `requires` conjunct in the wrong order | state it, earlier |
| `overflow` refuted on a product you gave a wide type | the operands are narrow, and they decide | widen one first; in an invariant there is no `let`, so declare the counter wide: `let i: u64 = 0` |
| `room to append` refuted | nothing bounds the list | relate its length to the loop: `len(out) == i` |
| `index in range` refuted | nothing bounds the index | `requires i < len(xs)`, or an invariant |
| `call precondition` refuted | the callee owes what the caller never established | add it to the caller's contract, or carry it in the invariant |
| `refinement after write` refuted | the write breaks a `where` on the path | restore the invariant before the write, or hold it outside the type |
| `loop measure falls` refuted | some path out of the body does not move the measure | find that path; often a stop-flag branch |
| `loop invariant preserved` refuted | the body can leave a state the invariant forbids | strengthen the guard or weaken the invariant |
| `postcondition non-trivial` refuted | the `ensures` is a tautology | say something |
| `variant reachable` refuted | a `fails` row names a variant the contract makes impossible | delete it |
| `not an assignable place` (static) | `xs[i] = v` on a list of scalars | hold records: `xs[i].f = v` |
| `two live borrows` (static) | one call takes the same place twice, one `&mut` | read the value into a local first |
| `a later argument of the same call writes` (static) | a borrow starts where its argument is evaluated, so the arguments after it are inside it | bind that argument first |
| `branches of 'if' have types … and …` (static) | an `if` with an `else` whose arms end in assignments of different types | end both arms the same way |
| ``cannot compile `==` on`` | it is of two sums, or of records of more than integers: it proves, but the backend has no code for it | `match` on it |
| ``cannot compile `one` over`` | only `all` and `any`, over a list or a range, compile as a condition of the program's own, as in `if all i in xs :: i.n < n { … }` | write the loop |
| `UNKNOWN` / `canceled` | the query exceeded the solver's step budget | see below |
| `UNMODELLED` | the prover cannot express it | isolate it in a one-line `fn` |

---

## 11. Getting a hard proof through

The solver's limit is 2,000,000 steps per query (`RLIMIT` in
`hewvc.py`), and nothing in the language raises it — not the `budget`
clause, which bounds the program at run time, and not any flag. What it
does not settle is then asked three more times in another way
(`AGAIN`). The `r…` figure beside each proved obligation is what that query
cost. The same question always costs the same, and what else is in the
program does not come into it. But a hard one can cost ten times as much
for a change that means nothing, so a proof near the limit is one to make
simpler, and `UNKNOWN` says nothing of whether the claim is true.

What works, in rough order of how often:

- **Split a function that does a lot.** Many writes to one record, or a loop
  body with many arms, can run out of steps or time as one function and prove at
  once as several. The exchange in `benchmarks/` needed it in two of the three
  times it was written or changed.
- **Respell the obligation.** Where it is one hard claim that fails, extraction
  into a helper usually does *not* help, because it loses the store relation the
  caller needs.
- **Give the hypothesis the goal's shape.** A quantified goal discharges
  from a quantified hypothesis over the same range, and generally not
  from the equivalent named facts — even with the index lemma supplied,
  and even when the solver will prove that lemma standalone.
- **Keep index arithmetic simple, and prefer 1-based.** `c / 2` as a
  parent index discharges where the 0-based `(c - 1) / 2` does not: the
  subtraction is what breaks it. Reason child→parent rather than
  parent→child; the reverse direction needs a multiplication under a
  quantifier and generally will not go.
- **Keep structures apart that are only used together.** Two lists with
  rules of their own, held in one record, are both in question at every
  step. As two parameters, a change to one says nothing about the other:
  `benchmarks/lru` is an order and a table for this reason.
- **Store what is dear to compute.** An entry that records which row it is
  in leaves the hash to the one function that needs it.
- **Never put a quantifier under an `if`.** The prover will not
  instantiate it. Move the guard inside the antecedent:
  `all c in … :: guard ==> claim`.
- **Carry a computed index in a variable** rather than calling inside a
  loop guard, so the guard is plain and the measure stays simple.
- **One store per step.** Splitting a two-store swap into two
  single-store operations is often the difference between provable and
  not.
- **Delete `where` conjuncts you are not using.** Two conjuncts that
  each cost nothing alone can together lose the proof. Put a bound where
  it is needed, not on the type that happens to be nearby.

When probing whether the prover can establish a candidate lemma at all,
write it as an `ensures` and look for `postcondition non-trivial`
REFUTED. That reads like a failure and is the confirmation you wanted —
though it also means the solver will not take that lemma as a free
hypothesis.

---

## 12. The workflow

1. Write the signature, including the bounds you expect to need.
2. `python3 interpreter/hew.py check FILE` — fix static errors.
3. `python3 interpreter/hewc.py FILE FN OUT` compiles it, once proved.
   `python3 interpreter/hew.py run FILE FN ARGS…` to execute one
   function — proving says it meets its contract, running says what it
   does.
   With `-DHEW_MEMORY` after OUT, the program says when it ends what it held
   when it held the most, by the line that asked: how much was asked for, how
   much was ever written to, and in how many blocks. A list asks for twice as
   much as it needs to grow, but only what is touched costs anything. Not yet
   for a program with tasks. For time, `perf` does: a function is `f12_name`.
4. `python3 interpreter/hewprove.py FILE` when you want the detail.
   `check` runs the prover too and prints `proved` or the obligations
   that are not; `hewprove` lists every obligation with its verdict and
   cost, and prints the tally. Use `check` as the gate and `hewprove`
   to see why. Both `check` and `hewc.py` keep what they prove, in
   `~/.cache/hew`, and ask again only for what a change could affect: a
   body for itself, a contract, fact or type for whatever used it. What
   is kept is believed, so `hewprove` never looks at it: use that before
   relying on a proof that matters. **Read the tally first.** A
   function you expected to generate ten obligations and that generated
   none is UNMODELLED — worse than a refutation, and far quieter.
4. For each refutation, ask what you assumed and never wrote. The
   witness is built from the case your callers never produce.
5. Run the program too. The prover and the interpreter check different
   things.
6. **Reduce before you reason.** A twenty-line reproduction beats an
   hour of staring at a large file. Both times this guide was wrong, a
   probe found it in one run.
