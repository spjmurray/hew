"""Writes `keep.hew`: every type a saved game is made of, into bytes and back.

    keep.py [--check]

It is worked out from the types as they are declared, so that a field cannot be
forgotten. With --check it says whether `keep.hew` is what it would write.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = [("world", "World"), ("chart", "Chart"), ("load", "Backdrop")]
# What is as it is found, not as it was: the sounds, which all stop, and what the rules say.
LEFT = {"World": ["ears", "noise", "foes"]}
WHOLE = {"i32", "u32", "i64", "bool"}


class Types:
    def __init__(self):
        self.modules, self.order, self.found = {}, [], {}
        for m, n in ROOTS:
            self.find(m, n)

    def module(self, m):
        if m not in self.modules:
            s = re.sub(r"//[^\n]*", "", open(os.path.join(HERE, m + ".hew"), encoding="utf-8").read())
            uses = {(a.split(" as ")[-1].strip()): (f, a.split(" as ")[0].strip())
                    for f, names in re.findall(r"^use (\w+) \{([^}]*)\}", s, re.M) for a in names.split(",")}
            types = {n: " ".join(b.split()) for n, b in
                     re.findall(r"^type (\w+) *= (.*?)(?=^(?:type|fn|fact|use) |\Z)", s, re.M | re.S)}
            self.modules[m] = uses, types
        return self.modules[m]

    def find(self, m, n):
        """The type `m` calls `n`, and those it is made of before it."""
        uses, types = self.module(m)
        if n not in types:
            return self.find(*uses[n])
        if n in self.found:
            assert self.found[n][0] == m, f"two types are called {n}"
            return n
        body = types[n]
        r = re.fullmatch(r"\{(.*?)\}(?: where (.*))?", body)
        self.found[n] = m, None
        if r:
            fields = [tuple(x.strip() for x in f.split(":")) for f in r[1].split(",")]
            fields = [(f, t if f in LEFT.get(n, []) else self.kind(m, t)) for f, t in fields]
            self.found[n] = m, ("record", fields, r[2])
        else:
            base, _, where = body.partition(" where ")
            assert base in WHOLE and where, f"{n} is {body}"
            self.found[n] = m, ("number", base, where)
        self.order.append(n)
        return n

    def kind(self, m, t):
        if t in WHOLE:
            return t
        r = re.fullmatch(r"list<(\w+)>", t)
        return f"list<{self.find(m, r[1])}>" if r else self.find(m, t)


HEAD = '''// Written by `keep.py` out of the types themselves, and not by hand: a game
// into bytes and back. A number is seven bits to a byte, the lowest first and
// its sign before that. What comes back wrong leaves what there was, and `ok`
// false.

use io {{ Byte }}
{uses}

// Where in the bytes is next, and whether all has been well.
type Reader = {{ at: u32, ok: bool }}

type U64 = u64 where this <= 18446744073709551615
type I64 = i64 where this >= -9223372036854775808, this <= 9223372036854775807

// Which types these are. It changes when they do.
fact made_of() -> u32 {{ {sum_} }}

fn put(o: &mut list<Byte>, v: i64) -> bool
    uses {{ clock.deadline }}
{{
    let n: u64 = if v < 0 {{ U64(0 - (v + 1)) * 2 + 1 }} else {{ U64(v) * 2 }};
    while n >= 128 && len(o) < 67108864
        invariant true
        decreases n
    {{
        o = append(o, Byte {{ b: U8(n % 128 + 128) }});
        n = n / 128
    }};
    if len(o) < 67108864 {{ o = append(o, Byte {{ b: U8(n % 128) }}); true }} else {{ false }}
}}

type U8 = u8 where this <= 255

// The sevens of bits from here on.
fn sevens(xs: list<Byte>, r: &mut Reader, most: u32) -> u64
    decreases most
    uses      {{ clock.deadline }}
{{
    if !r.ok || r.at >= len(xs) || most == 0 {{ r.ok = false; 0 }} else {{
        let b: u64 = xs[r.at].b;
        r.at = r.at + 1;
        let rest = if b >= 128 {{ sevens(xs, r, most - 1) }} else {{ 0 }};
        if rest > 144115188075855871 {{ r.ok = false; 0 }} else {{ rest * 128 + b % 128 }}
    }}
}}

fn whole(xs: list<Byte>, r: &mut Reader) -> i64
    uses {{ clock.deadline }}
{{
    let n = sevens(xs, r, 10);
    if n % 2 == 1 {{ 0 - I64(n / 2) - 1 }} else {{ I64(n / 2) }}
}}
'''


def snake(n):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", n).lower()


def names(t):
    r = re.fullmatch(r"list<(\w+)>", t)
    return snake(r[1]) + "_list" if r else snake(t)


def simple(ts, t):
    """Whether any numbers will do for one of these."""
    if t in WHOLE:
        return True
    if t.startswith("list<"):
        return simple(ts, t[5:-1])
    _, d = ts.found[t]
    return d[0] == "record" and not d[2] and all(simple(ts, x) for _, x in d[1])


def putting(t, v):
    if t == "bool":
        return f"put(o, if {v} {{ 1 }} else {{ 0 }})"
    if t in ("i32", "u32"):
        return f"put(o, I64({v}))"
    return f"put(o, {v})" if t in WHOLE else f"put_{names(t)}(o, {v})"


def getting(ts, t, was):
    if t == "i64":
        return "whole(xs, r)"
    return f"{'get_' + names(t)}(xs, r{'' if simple(ts, t) else ', ' + was})"


def number(base, low, high):
    return f'''
fn get_{base}(xs: list<Byte>, r: &mut Reader) -> {base}
    uses {{ clock.deadline }}
{{
    let v = whole(xs, r);
    if v >= {low} && v <= {high} {{ {base.upper()}(v) }} else {{ r.ok = false; 0 }}
}}

type {base.upper()} = {base} where {'this >= ' + str(low) + ', ' if low else ''}this <= {high}
'''


def split(s):
    """The parts of a `where`, at the commas that are in no brackets."""
    parts, deep = [""], 0
    for c in s:
        deep += (c in "([") - (c in ")]")
        if c == "," and not deep:
            parts.append("")
        else:
            parts[-1] += c
    return parts


def every(name, said, fields):
    """A function that says whether `all i in 0 .. len(xs) :: ...`, and the
       call of it."""
    var, xs, what = re.fullmatch(r"all (\w+) in 0 \.\. len\((\w+)\) :: (.*)", said).groups()
    used = [f for f in fields if re.search(rf"\bf_{f}\b", said)]
    return f'''
fn all_{name}({", ".join(f"f_{f}: {fields[f]}" for f in used)}) -> bool
    ensures result ==> {said}
    uses    {{ clock.deadline }}
{{
    let good = true;
    let {var}: u32 = 0;
    while good && {var} < len({xs})
        invariant {var} <= len({xs}), good ==> all j in 0 .. {var} :: {re.sub(rf"\b{var}\b", "j", what)}
        decreases if good && {var} < len({xs}) {{ len({xs}) - {var} }} else {{ 0 }}
    {{
        good = {what};
        {var} = {var} + 1
    }};
    good
}}
''', f"all_{name}({', '.join('f_' + f for f in used)})"


def write():
    ts = Types()
    said = "".join(f"{n}{ts.found[n]}" for n in ts.order)
    by = {}
    for n in ts.order:
        m, d = ts.found[n]
        facts = re.findall(r"^fact (\w+)", open(os.path.join(HERE, m + ".hew"), encoding="utf-8").read(), re.M)
        by.setdefault(m, []).extend([n] + [f for f in facts if d[2] and re.search(rf"\b{f}\(", d[2])])
    out = [HEAD.format(uses="\n".join(f"use {m} {{ {', '.join(ns)} }}" for m, ns in by.items()),
                       sum_=int(hashlib.sha256(said.encode()).hexdigest()[:8], 16)),
           number("i32", -2147483648, 2147483647), number("u32", 0, 4294967295), '''
fn get_bool(xs: list<Byte>, r: &mut Reader) -> bool
    uses { clock.deadline }
{
    whole(xs, r) != 0
}
''']
    lists = {t for n in ts.order if ts.found[n][1][0] == "record"
             for f, t in ts.found[n][1][1] if t.startswith("list<") and f not in LEFT.get(n, [])}
    for n in ts.order:
        _, d = ts.found[n]
        k = snake(n)
        extra = "" if simple(ts, n) else f", was: {n}"
        if d[0] == "number":
            test = " && ".join(re.sub(r"\bthis\b", "v", x.strip()) for x in d[2].split(","))
            wide = "whole(xs, r)" if d[1] == "i64" else f"get_{d[1]}(xs, r)"
            out.append(f'''
fn put_{k}(o: &mut list<Byte>, v: {n}) -> bool
    uses {{ clock.deadline }}
{{
    put(o, I64(v))
}}

fn get_{k}(xs: list<Byte>, r: &mut Reader{extra}) -> {n}
    uses {{ clock.deadline }}
{{
    let v = {wide};
    if {test} {{ {n}(v) }} else {{ r.ok = false; was }}
}}
''')
        else:
            kept = [(f, t) for f, t in d[1] if f not in LEFT.get(n, [])]
            lets = "".join(f"    let f_{f} = {getting(ts, t, 'was.' + f)};\n" for f, t in kept)
            made = ", ".join(f"{f}: {'was.' + f if f in LEFT.get(n, []) else 'f_' + f}" for f, _ in d[1])
            made = f"{n} {{ {made} }}"
            if d[2]:
                tests = [re.sub(r"(?<!\.)\b(" + "|".join(f for f, _ in d[1]) + r")\b(?!\()", r"f_\1", x.strip())
                         for x in split(d[2])]
                for i, x in enumerate(tests):
                    if x.startswith("all "):
                        text, tests[i] = every(f"{k}_{i}", x, dict(d[1]))
                        out.append(text)
                test = " && ".join(re.sub(r"\bf_(" + "|".join(LEFT.get(n, ["_"])) + r")\b", r"was.\1", x) for x in tests)
                made = f"if {test} {{ {made} }} else {{ r.ok = false; was }}"
            puts = ";\n    ".join(putting(t, "v." + f) for f, t in kept)
            out.append(f'''
fn put_{k}(o: &mut list<Byte>, v: {n}) -> bool
    uses {{ clock.deadline }}
{{
    {puts}
}}

fn get_{k}(xs: list<Byte>, r: &mut Reader{extra}) -> {n}
    uses {{ clock.deadline }}
{{
{lets}    {made}
}}
''')
        if f"list<{n}>" in lists:
            # One that not any numbers will do for falls back on one there was.
            plain = simple(ts, n)
            more, on, one = ("", "", "") if plain else (f", was: list<{n}>", " && len(was) > 0", ", was[0]")
            none = "" if plain else "    if len(was) == 0 {{ r.ok = false }};\n".format()
            out.append(f'''
fn put_{k}_list(o: &mut list<Byte>, vs: list<{n}>) -> bool
    uses {{ clock.deadline }}
{{
    put(o, I64(len(vs)));
    let i: u32 = 0;
    while i < len(vs)
        invariant i <= len(vs)
        decreases len(vs) - i
    {{
        put_{k}(o, vs[i]);
        i = i + 1
    }};
    true
}}

fn get_{k}_list(xs: list<Byte>, r: &mut Reader{more}) -> list<{n}>
    ensures len(result) <= 65536
    uses    {{ clock.deadline }}
{{
    let n = get_u32(xs, r);
    let out: list<{n}> = [];
    if n > 65536 {{ r.ok = false }};
{none}    while r.ok && len(out) < n && len(out) < 65536{on}
        invariant len(out) <= 65536
        decreases 65536 - len(out)
    {{
        let v = get_{k}(xs, r{one});
        out = append(out, v)
    }};
    out
}}
''')
    return "".join(out)


if __name__ == "__main__":
    path, new = os.path.join(HERE, "keep.hew"), write()
    if "--check" in sys.argv:
        raise SystemExit(open(path, encoding="utf-8").read() != new and "keep.hew is not what keep.py writes")
    open(path, "w", encoding="utf-8").write(new)
