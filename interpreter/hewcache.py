"""hew — what is proved already, so as not to prove it again.

A proof is about one declaration, and it depends on what the prover looked
at to find it: the contract of each thing called, each type, each fact.
Those are not worked out here, where one could be forgotten. The prover is
given the program only through a `Sight`, which writes down everything it
is asked for, what was not there as well as what was, and has nothing else
to give. A proof stands while all of that is as it was.

So a body that changes is proved again and its callers are not: the prover
is never shown the body of what is called, which is law 9. Moving a
declaration down the file changes nothing.

Only what is PROVED is kept. It is kept for one prover, by the text of it,
and for one solver. And it is TRUSTED: whoever can write to the directory
can say that anything is proved. It is therefore the user's own, and a
program cannot name one or bring one with it. `hewprove.py` never looks at
it, and is how to have everything asked again.
"""
from __future__ import annotations
import dataclasses
import glob
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile

from hewfloat import F32, F64

KEEP = 4                           # provers whose proofs are kept
WAYS = 4                           # proofs of one text, each having seen other things
# What comes after a proof and has no part in one: the compiler can change and
# no proof is asked for again.
AFTER = {"hewc.py", "hewcore.py", "hewdead.py", "hewlock.py", "hewpart.py"}
NAME = re.compile(r"[\w$.]+")


class Unseen:
    """The body of a function that is called. There is nothing to run."""


class Looked:
    """A table, and a note of whatever is asked of it. It cannot be gone
       through, because then what it does not have would matter too."""
    __iter__ = None

    def __init__(self, what, table, log):
        self.what, self.table, self.log = what, table, log

    def get(self, k, default=None):
        self.log.add((self.what, k))
        return self.table.get(k, default)

    def __getitem__(self, k):
        self.log.add((self.what, k))
        return self.table[k]

    def __contains__(self, k):
        self.log.add((self.what, k))
        return k in self.table


def tables(checker):
    """All of a program that a proof may depend on."""
    return {
        "types": checker.types,
        "fns": {n: f if f.is_fact else dataclasses.replace(f, body=Unseen())
                for n, f in checker.fns.items()},
        "effects": checker.effects, "variant_owner": checker.variant_owner,
        "op_of": checker.op_of, "sccs": checker.sccs(),
        "fn_sig": checker.tc.fn_sig, "field_ty": checker.tc.field_ty,
        "variant_payload": checker.tc.variant_payload}


class Sight:
    """A program as the prover sees it."""

    def __init__(self, checker):
        self.log = set()
        for what, table in tables(checker).items():
            setattr(self, what, Looked(what, table, self.log))
        self.tc = self

    def sorts(self, datatypes):
        """The solver's own types, one for each of the program's."""
        return Looked("types", datatypes, self.log)


# ── the text of a thing ─────────────────────────────────────────────────

def text(x, out):
    """Everything about it but where it stands. Two that differ in anything
       else have different texts, and what is not known here has none."""
    if x is None or type(x) in (bool, int, str, F32, F64):
        s = repr(x)
        out.append(f"{type(x).__name__}{len(s)}:{s}")
    elif isinstance(x, (list, tuple)):
        out.append(f"[{len(x)}")
        for y in x:
            text(y, out)
    elif isinstance(x, frozenset):
        out.append(f"{{{len(x)}")
        for y in sorted(x):
            text(y, out)
    elif isinstance(x, Unseen):
        out.append("unseen")
    elif dataclasses.is_dataclass(x) and not isinstance(x, type):
        fields = {k: v for k, v in vars(x).items() if k != "line"}
        out.append(f"{type(x).__name__}({len(fields)}")
        for k in sorted(fields):
            out.append(k)
            text(fields[k], out)
    else:
        raise TypeError(f"no text for a {type(x).__name__}")
    return out


def digest(*xs):
    return hashlib.sha256("\n".join(text(xs, [])).encode()).hexdigest()


def prover():
    """This prover and its solver, exactly."""
    import z3
    import hewvc
    here = os.path.dirname(os.path.abspath(__file__))
    h = hashlib.sha256()
    for p in sorted(glob.glob(os.path.join(here, "*.py"))):
        if os.path.basename(p) in AFTER:
            continue
        with open(p, "rb") as f:
            h.update(hashlib.sha256(f.read()).digest())
    h.update(digest(z3.get_full_version(), sys.version, hewvc.RLIMIT,
                    hewvc.SMOKE_RLIMIT, hewvc.SEED,
                    hewvc.AGAIN, hewvc.AGAIN_RLIMIT).encode())
    return h.hexdigest()


def home():
    return os.path.join(os.environ.get("XDG_CACHE_HOME") or
                        os.path.expanduser("~/.cache"), "hew", "proofs")


class Proofs:
    """What has been proved of this program's declarations."""

    def __init__(self, checker):
        self.checker, self.tables, self.now = checker, tables(checker), {}
        self.dir = os.path.join(home(), prover())
        try:
            os.makedirs(self.dir, mode=0o700, exist_ok=True)
            os.utime(self.dir)
            others = sorted((os.path.join(home(), d)
                             for d in os.listdir(home())),
                            key=os.path.getmtime, reverse=True)
            for d in others[KEEP:]:
                shutil.rmtree(d, ignore_errors=True)
        except OSError:
            self.dir = None             # nowhere to keep them: prove it all

    def content(self, what, k):
        """What the program has under this name, as a digest."""
        if (what, k) not in self.now:
            table = self.tables[what]
            self.now[what, k] = digest(k in table, (
                None if k not in table else
                self.reach(k) if what == "types" else table[k]))
        return self.now[what, k]

    def reach(self, name):
        """A type, and every type it is made of: how the solver sees one
           goes all the way down."""
        types, out, todo = self.checker.types, {}, [name]
        while todo:
            n = todo.pop()
            if n in out:
                continue
            out[n] = types[n]
            if not NAME.fullmatch(n):
                raise TypeError(f"an odd name for a type: {n}")
            todo += [w for s in text(types[n], []) for w in NAME.findall(s)
                     if w in types]
        return [(n, out[n]) for n in sorted(out)]

    def place(self, job):
        what, name = job
        if self.dir is None:
            raise OSError("nowhere to keep a proof")
        own = self.checker.types[name] if what == "type" \
            else self.checker.fns[name]
        return os.path.join(self.dir, digest(what, name, own))

    def holds(self, job):
        """Whether it was proved, and all that one proof saw is the same."""
        try:
            return any(all(self.content(w, tuple(k) if isinstance(k, list)
                                        else k) == d for w, k, d in saw)
                       for saw in self.kept(job))
        except (ValueError, KeyError, TypeError):
            return False                # not what this wrote

    def kept(self, job):
        """What each proof of it saw, the newest first. Two copies of a
           program that differ in what this calls each have their own."""
        try:
            with open(self.place(job), encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return []

    def keep(self, job, log):
        """It is proved, having seen this."""
        saw = json.loads(json.dumps(
            [(w, k, self.content(w, k)) for w, k in sorted(log, key=repr)]))
        all_ = [saw] + [s for s in self.kept(job) if s != saw]
        try:
            to = self.place(job)
            fd, new = tempfile.mkstemp(dir=self.dir)
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(all_[:WAYS], f)
            os.replace(new, to)
        except OSError:
            pass                        # it is only proved again
