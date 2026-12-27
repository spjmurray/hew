"""False programs, floats, and claims about lists."""
import os
import sys

from common import ROOT, call, case, have_z3
from programs import MAP_OWES
import hewvc
from hewast import parse
from hewrun import Checker, Interp, Record

if have_z3():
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
