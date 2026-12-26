"""hew — static ownership: moves, exclusivity, must-consume.

Linearity was tracked at run time: a `moved` flag on the record, an
`owned` list per frame, and a check at frame exit. That caught a double
move when it happened, which for a language whose author may be
adversarial is a test away from being missed.

**hew makes this far smaller than Rust's problem, and for a reason worth
stating.** There are no reference values: `&T` and `&mut T` appear only
as parameter types, the borrow is created implicitly at the call site,
and it ends when the call returns. So there are no lifetimes to infer and
no borrow can outlive its owner. Exclusivity reduces to one rule about a
single call's arguments, and the whole analysis is a flow pass over
places.

Five rules:

  MOVE        a linear value passed by value is moved; using the place
              afterwards is an error, on every path that can reach it
  RECEIVE     every value has one receiver. A binding, a field, an
              argument passed by value and a result all take what they are
              given; anything else only looks, so a linear value made
              where nothing takes it is refused there
  EXCLUSIVE   within one call, no two arguments may alias if either is
              `&mut` — the only way two live borrows can exist
  CONSUME     on the normal exit path, every linear value the frame owns
              has been moved out. Raise paths are the discharge's job

Three states, not two, because the two rules want opposite answers at a
branch join: a value moved on SOME path may not be used afterwards, and a
value consumed on SOME path is not consumed. So `maybe` is its own state
and both rules reject it.
  NO BORROW   a reference may not be returned: hew has no lifetimes, so
              a returned borrow has nothing to be scoped to
"""
from __future__ import annotations
from hewast import (Name, FieldGet, Index, Call, RecordLit, Block, If, Let,
                    Match, While, Assign, Raise, Return, Try, Within, Task,
                    Hold, Serve, Bin,
                    Un, Quant, Lit)
import hewtype as T


def place(n):
    """The path an expression names, or None if it names no place.
       `x` is a place; `x.inner.fd` is a place; `f(x)` and `xs[i]` are
       not."""
    if isinstance(n, Name):
        return (n.id,)
    if isinstance(n, FieldGet):
        p = place(n.obj)
        return p + (n.name,) if p else None
    return None


def reach(n):
    """What lending an expression lends. As `place`, but through an index:
       `xs[0]` and `xs[1]` are disjoint, and an index that is not a literal
       could be any, so it lends the whole list."""
    if isinstance(n, Name):
        return (n.id,)
    if isinstance(n, FieldGet):
        p = reach(n.obj)
        return p and (p if whole(n.obj) else p + (n.name,))
    if isinstance(n, Index):
        p = reach(n.obj)
        return p and (p + (f"[{n.key.value}]",) if isinstance(n.key, Lit)
                      and not whole(n.obj) else p)
    return None


def whole(n):
    """Is there an index in this path that could be any?"""
    while isinstance(n, (FieldGet, Index)):
        if isinstance(n, Index) and not isinstance(n.key, Lit):
            return True
        n = n.obj
    return False


def named(n):
    """The names that decide which place an expression is: its indices'."""
    from hewrun import walk
    out = set()
    while isinstance(n, (FieldGet, Index)):
        if isinstance(n, Index):
            out |= {(x.id,) for x in walk(n.key) if isinstance(x, Name)}
        n = n.obj
    return out


def overlaps(a, b):
    """Two paths alias when one is a prefix of the other. `x.a` and `x.b`
       are disjoint; `x` and `x.a` are not."""
    n = min(len(a), len(b))
    return a[:n] == b[:n]


def show(p):
    return ".".join(p)


# A path is a non-empty tuple of names, so the empty tuple cannot collide
# with one. It marks a state as DIVERGED: this path raises and never
# reaches the normal exit, so there is no normal exit on which to have
# consumed anything — the discharge handles the unwind. Without this, a
# function whose body is `raise X` while holding a resource looked like a
# leak, which is how the gap was found.
DIVERGED = ()


class BorrowChecker:
    def __init__(self, c):
        self.c = c
        self.errs = []

    def err(self, line, msg):
        self.errs.append((line, msg))

    def check(self):
        for fn in self.c.fns.values():
            self.check_ret(fn)
            if fn.body is None or fn.is_fact:
                continue
            self.check_fn(fn)
        return self.errs

    def check_ret(self, fn):
        r = fn.ret
        if r is not None and r.name.startswith("&"):
            self.err(fn.line,
                     f"{fn.kind} {fn.name} returns {r.name}. A reference "
                     f"cannot be returned: hew has no lifetimes, so there "
                     f"is nothing for the borrow to be scoped to.\n"
                     f"        Return the value, or take `&mut` and write "
                     f"through it")

    # ── per function
    def check_fn(self, fn):
        self.tc = getattr(self.c, "tc", None)
        if self.tc is None:
            return
        self.fn, self.catch = fn, []
        self.what, self.lent, self.held = {}, set(), 0
        state = {}
        for p, t in zip(fn.params, self.tc.fn_sig[fn.name][0]):
            if p.ty.name.startswith("&"):
                self.lent.add(p.name)
            state = self.own(p.name, t, state)
        end = self.walk(fn.body, state, self.linear(self.tc.fn_sig[fn.name][1]))
        if DIVERGED in end:
            return                  # no normal exit; the unwind discharges
        # A discharge is the terminal consumer of its first parameter: it
        # owes nobody anything further. That is true at EXIT, not at
        # entry — marking it moved on the way in made its own body read a
        # moved place, which is how this was found.
        discharging = any(t.linear and t.discharge == fn.name
                          for t in self.c.types.values())
        exempt = {(fn.params[0].name,)} if discharging and fn.params else set()
        self.owed(end, fn.line, lambda p: p not in exempt)

    def owed(self, state, line, which):
        """Everything of the frame's that `which` picks has been moved out."""
        for p, st in sorted(state.items()):
            if st in ("live", "maybe") and p[0] not in self.lent and which(p):
                how = "" if st == "live" else " on at least one path"
                self.err(line,
                         f"{self.fn.name} returns{how} without consuming the "
                         f"linear {self.what[p]} at `{show(p)}`.\n"
                         f"        A linear value is passed on, stored, or "
                         f"discharged — on the normal exit path, every time")

    # ── what holds a linear value
    def linear(self, t):
        """May a value of this type hold a linear one?"""
        return t is not None and bool(self.tc.linear_reachable(t))

    def owns(self, n):
        return self.linear(self.tc.found.get(id(n)))

    def leaves(self, path, t):
        """The places inside a `t` that are linear, each with its type. A
           record is looked into. A list or a sum that may hold one is one
           place, since which of it is there is not known here."""
        t = T.underlying(T.strip(t), self.c.types)
        if not self.linear(t):
            return
        d = self.c.types.get(t.name) if isinstance(t, T.Named) else None
        if d is None or d.kind != "record":
            yield path, str(t)
            return
        if d.linear:
            yield path, t.name
        for f in d.fields:
            yield from self.leaves(path + (f.name,),
                                   self.tc.field_ty.get((t.name, f.name)))

    def own(self, name, t, state):
        """`name` now holds a value of type `t`, and owes for it."""
        if not self.linear(t):
            return state
        state = dict(state)
        for p, ty in self.leaves((name,), t):
            self.what[p] = ty
            state[p] = "live"
        return state

    # ── flow
    def walk(self, n, state, take=False):
        """The state after `n`. Every value has one receiver: `take` is that
           whatever asked for `n` now owns it, and otherwise it was only
           looked at. So a new linear value that nobody takes is lost here,
           wherever it was made. A path moved on ANY branch is moved after
           the join: the conservative direction is the one that refuses a
           use, not the one that permits it."""
        if n is None:
            return state
        if isinstance(n, (Name, FieldGet)) and place(n):
            if take and self.owns(n):
                return self.move(n, state)
            self.use(n, state)
            return state
        if isinstance(n, Block):
            return self.walk_block(n, state, take)
        if isinstance(n, Let):
            before = len(self.catch)
            self.catch.append([])
            # A binding owns, so what it is given is taken.
            after = self.walk(n.value, state, self.owns(n))
            stops = self.catch.pop()
            assert len(self.catch) == before
            if n.handler is None:
                self.snap(*stops)
            else:
                # It is reached from wherever the value may raise, and
                # nothing there is released: the frame goes on.
                at = self.caught(stops, state, n.line)
                after = self.join([after] + [
                    self.walk(body, dict(at), self.owns(n))
                    for _, _, body in n.handler])
            self.owed(after, n.line, lambda p: p[0] == n.name)
            return self.own(n.name, self.tc.found.get(id(n)), after)
        if isinstance(n, If):
            state = self.walk(n.cond, state)
            a = self.walk(n.then, dict(state), take and n.els is not None)
            b = self.walk(n.els, dict(state), take)
            return self.join([a, b])
        if isinstance(n, Match):
            return self.walk_match(n, state, take)
        if isinstance(n, Serve):
            state = self.walk(n.port, state)
            for part in (n.body, n.els):    # neither writes, or keeps
                self.walk(part, dict(state))
            return state
        if isinstance(n, Hold):
            return self.walk(n.call, state, True)
        if isinstance(n, Task):
            a = self.walk(n.call, dict(state), take)
            return a if n.els is None else \
                self.join([a, self.walk(n.els, dict(state), take)])
        if isinstance(n, Within):
            state = self.walk(n.ms, state)
            self.catch.append([dict(state)])
            a = self.walk(n.body, dict(state), take)
            at = self.caught(self.catch.pop(), state, n.line)
            return self.join([a, self.walk(n.els, at, take)])
        if isinstance(n, While):
            state = self.walk(n.cond, state)
            self.snap(state)
            after = self.walk(n.body, dict(state))
            self.snap(after)
            for p in sorted(state):
                if DIVERGED not in after and p in after \
                        and state[p] == "live" and after[p] != "live":
                    self.err(n.line,
                             f"{self.fn.name} moves the linear "
                             f"{self.what[p]} at "
                             f"`{show(p)}` out of a loop body.\n"
                             f"        The next iteration would use it "
                             f"again; move it after the loop, or into a "
                             f"value the loop rebuilds")
            return self.join([state, after])
        if isinstance(n, Assign):
            return self.walk_assign(n, state)
        if isinstance(n, Call):
            state = self.walk_call(n, state)
        elif isinstance(n, RecordLit):
            state = self.walk_all([(v, True) for _, v in n.fields], state)
        elif isinstance(n, Return):
            return self.walk(n.e, state, take)
        elif isinstance(n, Try):
            return self.walk(n.inner, state, take)
        elif isinstance(n, Raise):
            for _, v in n.payload:
                state = self.walk(v, state)
                if self.owns(v):
                    self.err(n.line,
                             f"{self.fn.name} raises {n.variant} with a "
                             f"linear value in it.\n"
                             f"        Raising releases what the frame owns, "
                             f"so whoever caught it would hold one released")
            self.snap(state)
            return {**state, DIVERGED: True}
        elif isinstance(n, Bin) and n.op in ("&&", "||", "==>"):
            state = self.walk(n.l, state)
            return self.join([state, self.walk(n.r, dict(state))])
        else:
            for ch in self.sub(n):
                state = self.walk(ch, state)
            if take and self.owns(n):       # `xs[i]`, `f().s`, `the`
                self.err(getattr(n, "line", self.fn.line),
                         f"{self.fn.name} takes a linear value out of the "
                         f"middle of another.\n"
                         f"        What it was in would still hold it. Bind "
                         f"the whole, or `match` on it")
            return state
        if not take and self.owns(n):
            self.err(n.line,
                     f"{self.fn.name} makes a linear "
                     f"{self.tc.found[id(n)]} and drops it.\n"
                     f"        Nothing holds it, so nothing can release it: "
                     f"bind it, and consume it")
        return state

    def walk_block(self, n, state, take):
        mine = set()
        for i, s in enumerate(n.stmts):
            state = self.walk(s, state, take and i == len(n.stmts) - 1)
            if isinstance(s, Let):
                mine.add(s.name)
        return self.leave(mine, state, n)

    def leave(self, names, state, n):
        """The end of a scope: what it named is gone, and owes."""
        if DIVERGED not in state:
            self.owed(state, getattr(n, "line", 0) or self.fn.line,
                      lambda p: p[0] in names)
        return {p: st for p, st in state.items()
                if p == DIVERGED or p[0] not in names}

    def walk_match(self, n, state, take):
        """Matching on what holds a linear value takes it apart if any arm
           names the piece, and then every arm owes for its own."""
        pay = {vn: self.tc.variant_payload.get(vn, []) for vn, _, _ in n.arms}
        arms = []
        for vn, binds, body in n.arms:
            got = {}
            for i, b in enumerate(binds or []):
                slot, name = b if isinstance(b, tuple) else (b, b)
                k = int(slot[1:]) if isinstance(slot, str) \
                    and slot.startswith("_") and slot[1:].isdigit() else i
                if k < len(pay[vn]) and self.linear(pay[vn][k]):
                    got[k] = (name, pay[vn][k])
            arms.append((vn, got, body))
        apart = self.owns(n.scrut) and (any(g for _, g, _ in arms)
                                        or not place(n.scrut))
        state = self.walk(n.scrut, state, apart)
        outs = []
        for vn, got, body in arms:
            s = dict(state)
            if apart and (vn == "_" or any(
                    self.linear(t) and k not in got
                    for k, t in enumerate(pay[vn]))):
                self.err(n.line,
                         f"{self.fn.name} takes a linear value apart, and "
                         f"the arm for {vn} does not name what it drops.\n"
                         f"        Bind it, and consume it")
            for name, t in got.values():
                s = self.own(name, t, s)
            s = self.walk(body, s, take)
            outs.append(self.leave({name for name, _ in got.values()}, s, n))
        return self.join(outs or [state])

    def walk_assign(self, n, state):
        state = self.walk(n.value, state, self.owns(n.value))
        t, p = n.target, place(n.target)
        while isinstance(t, (FieldGet, Index)):
            if isinstance(t, Index):
                state = self.walk(t.key, state)
            t = t.obj
        if not self.owns(n.value):
            if p is not None and len(p) > 1:
                self.use(n.target, state)
            return state
        over = [q for q in state if p is not None and q[:len(p)] == p]
        for q in over:
            if state[q] != "moved" or q[0] in self.lent:
                self.err(n.line,
                         f"{self.fn.name} writes over the linear "
                         f"{self.what[q]} at `{show(q)}`, which nothing has "
                         f"consumed")
                break
        if not over:
            self.err(n.line,
                     f"{self.fn.name} puts a linear value where what was "
                     f"there cannot be shown to be consumed")
        elif len(p) > 1:
            self.use(n.target.obj, {q: st for q, st in state.items()
                                    if q not in over})
        return {**state, **{q: "live" for q in over}}

    def sub(self, n):
        from hewrun import children
        return list(children(n))

    def join(self, states):
        """`live` only if live everywhere, `moved` only if moved
           everywhere, `maybe` in between. Collapsing `maybe` into either
           one loses a real error: into `moved` and a path that never
           consumes passes; into `live` and a conditional use after move
           passes."""
        live = [s for s in states if DIVERGED not in s]
        if not live:
            return dict(states[0]) if states else {}
        states = live
        out, keys = {}, set()
        for s in states:
            keys |= set(s)
            keys.discard(DIVERGED)
        for k in keys:
            vs = {s.get(k, "live") for s in states}
            out[k] = vs.pop() if len(vs) == 1 else "maybe"
        return out

    # ── leaving in the middle, to somewhere in the same frame
    def snap(self, *states):
        """Control may leave here for whatever would catch it."""
        if self.catch:
            self.catch[-1] += [dict(s) for s in states if DIVERGED not in s]

    def caught(self, stops, before, line):
        """How things stand where it is caught. The frame is not unwound, so
           nothing begun since `before` has been released."""
        for s in stops:
            lost = sorted(p for p, st in s.items()
                          if p not in before and st != "moved")
            if lost:
                self.err(line,
                         f"{self.fn.name} may leave here still holding the "
                         f"linear {self.what[lost[0]]} at "
                         f"`{show(lost[0])}`, and goes on without it.\n"
                         f"        Only leaving the function releases it: "
                         f"put this in one of its own")
                break
        return self.join([{p: s[p] for p in before if p in s}
                          for s in stops] or [before])

    # ── one value
    def use(self, n, state):
        p = place(n)
        for q, st in state.items():
            if q != DIVERGED and st in ("moved", "maybe") and overlaps(p, q):
                when = "was moved" if st == "moved" \
                    else "was moved on some path to here"
                self.err(getattr(n, "line", 0) or self.fn.line,
                         f"{self.fn.name} uses `{show(p)}` after the linear "
                         f"{self.what[q]} at `{show(q)}` {when}.\n"
                         f"        A linear value has exactly one consumer, "
                         f"and this is not it")
                return

    def move(self, n, state):
        p = place(n)
        line = getattr(n, "line", 0) or self.fn.line
        if p[0] in self.lent:
            self.err(line,
                     f"{self.fn.name} moves `{show(p)}`, which it was only "
                     f"lent")
            return state
        self.use(n, state)
        mine = [q for q in state if q != DIVERGED and q[:len(p)] == p]
        if not mine and DIVERGED not in state:
            self.err(line,
                     f"{self.fn.name} moves `{show(p)}`, which holds a "
                     f"linear value nobody here owns")
        return {**state, **{q: "moved" for q in mine}}

    def walk_all(self, args, state):
        """Left to right. One that is taken is held, by nobody with a name,
           until the last of them is there."""
        held = []
        for i, (a, take) in enumerate(args):
            take = take and self.owns(a)
            state = self.walk(a, state, take)
            if take and i < len(args) - 1:
                self.held += 1
                p = (f"argument {i + 1}", str(self.held))
                self.what[p] = str(self.tc.found[id(a)])
                state = {**state, p: "live"}
                held.append(p)
        return {p: st for p, st in state.items() if p not in held}

    def writes(self, nodes):
        """The places evaluating these may write."""
        from hewrun import walk
        for x in (x for n in nodes for x in walk(n)):
            if isinstance(x, Assign):
                yield reach(x.target)
            elif isinstance(x, Call) and isinstance(x.fn, Name) \
                    and x.fn.id in self.c.fns:
                yield from filter(None, (
                    reach(a) for a, p in zip(
                        x.args, self.c.fns[x.fn.id].params)
                    if p.ty.name.startswith("&mut ")))
            elif isinstance(x, Call) and isinstance(x.fn, Name) \
                    and x.fn.id == "make_room" and x.args:
                yield from filter(None, [reach(x.args[0])])

    def exclusive(self, n, callee):

        # EXCLUSIVE. The only way two live borrows exist in hew is two
        # arguments of one call, because a borrow is created at the call
        # site and dies when the call returns.
        if callee is not None:
            kinds = [p.ty.name for p in callee.params]
            for i in range(len(n.args)):
                for j in range(i + 1, len(n.args)):
                    pi, pj = reach(n.args[i]), reach(n.args[j])
                    if pi is None or pj is None or not overlaps(pi, pj):
                        continue
                    ki = kinds[i] if i < len(kinds) else ""
                    kj = kinds[j] if j < len(kinds) else ""
                    mi, mj = ki.startswith("&mut "), kj.startswith("&mut ")
                    if not (mi or mj) and any(
                            k.startswith("&") and not o.startswith("&")
                            and self.owns(x) for k, o, x in (
                                (ki, kj, n.args[j]), (kj, ki, n.args[i]))):
                        self.err(n.line,
                                 f"{n.fn.id} is lent `{show(pi)}` and given "
                                 f"`{show(pj)}` in one call, and they "
                                 f"are the same place.\n"
                                 f"        What was lent is gone before the "
                                 f"call is over")
                    if mi or mj:
                        self.err(n.line,
                                 f"{self.fn.name} passes `{show(pi)}` and "
                                 f"`{show(pj)}` to {callee.name} in one "
                                 f"call, and at least one is `&mut`.\n"
                                 f"        Two live borrows of the same "
                                 f"place, one of them exclusive")

            # A borrow starts where its argument is evaluated, which is
            # before the arguments after it. Those are inside it.
            for i, a in enumerate(n.args[:len(kinds)]):
                p = reach(a)
                if p is None or not kinds[i].startswith("&"):
                    continue
                for w in self.writes([a]):
                    self.err(n.line,
                             f"{self.fn.name} lends `{show(p)}` to {callee.name}, "
                             f"and finding it writes `{show(w)}`.\n"
                             f"        Bind the index first")
                    break
                for w in self.writes(n.args[i + 1:]):
                    if any(overlaps(q, w) for q in {p} | named(a)):
                        self.err(n.line,
                                 f"{self.fn.name} lends `{show(p)}` to "
                                 f"{callee.name}, and a later argument of the "
                                 f"same call writes `{show(w)}`.\n"
                                 f"        Bind that argument first")
                        break

    def walk_call(self, n, state):
        callee = self.c.fns.get(n.fn.id) if isinstance(n.fn, Name) else None
        # MOVE. A linear argument passed by value leaves this frame. Of what
        # is built in, a list may be given one to hold; the rest only look.
        if isinstance(n.fn, FieldGet):
            sig = self.tc.fn_sig.get(f"{n.fn.obj.id}.{n.fn.name}")
            takes = [not isinstance(t, T.Ref) for t in sig[0]] if sig else []
        elif callee is not None:
            takes = [not p.ty.name.startswith("&") and not callee.is_fact
                     for p in callee.params]
        else:
            name = n.fn.id
            takes = [name in ("append", "__list") or name in self.c.types
                     or name in self.tc.variant_payload] * len(n.args)
            if self.owns(n) and not all(takes):
                self.err(n.line,
                         f"{self.fn.name} calls {name} on what holds a linear "
                         f"value, and there would be two of it")
        state = self.walk_all(list(zip(n.args, takes)), state)
        if callee is not None:
            self.exclusive(n, callee)
        self.snap(state)
        return state
