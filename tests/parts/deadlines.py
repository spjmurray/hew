"""Whatever is stopped by a deadline, or says how soon it was."""
import sys

from common import acc_mix, call, case, expect_static, load
import hewrun
from hewast import parse
from hewrun import Checker, Interp, Interrupted, Raised, Record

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
