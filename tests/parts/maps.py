"""What the two maps refuse."""

from common import call, case, deep_stack
from programs import MAP_OWES
import hewrun
from hewast import parse
from hewrun import Checker, Interp

deep_stack()          # as it was when these ran after recurse.hew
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


for _does, _ps, _need, _t in MAP_OWES:
    _d = parse(f"fn f({_ps}) -> {_t} uses {{ }} {{ {_does} }}", "<maps>")
    case(f"maps: checked, {_does}", Checker(_d, "<maps>").check() == [])
    _a = [hewrun.Table(_ps.startswith("m: ordered"))]
    _r = call(Interp(_d, "<maps>"), "f", _a + ([1] if ", k" in _ps else []))
    case(f"maps: traps on an empty one, {_does}",
         _r[0] == ("ok" if "keep" in _does else "error"), f"{_r}")

# Run both ways, below.
