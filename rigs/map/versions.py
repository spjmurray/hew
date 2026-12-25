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
    t = Text(source("knucleotide/knucleotide.hew"))
    t.cut("type Slot  =", "type Index")
    t.cut("fn empty_table", "// Every frame of `k` letters", '''type Count = { n: u32 }

fn add(t: &mut map<u64, Count>, key: u64) -> bool uses { clock.deadline }
{
    if has(t, key) { t[key].n = t[key].n + 1; true } else {
        t = keep(t, key, Count { n: 1 });
        true
    }
}

''')
    return t


