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

Four rules:

  MOVE        a linear value passed by value is moved; using the place
              afterwards is an error, on every path that can reach it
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
                    Match, While, Assign, Raise, Return, Try, Within, Bin,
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
        tc = getattr(self.c, "tc", None)
        if tc is None:
            return
        owned = {}                       # path -> type name, linear only
        for p in fn.params:
            if p.ty.name.startswith("&"):
                continue
            for ty in tc.linear_reachable(T.Named(p.ty.name)):
                for path in self.paths_to(p.name, p.ty.name, ty, tc):
                    owned[path] = ty
        # the discharge of a type consumes its first parameter by being
        # the terminal consumer; it owes nobody anything further
        discharging = {t.discharge for t in self.c.types.values()
                       if t.linear and t.discharge == fn.name}
        state = {p: "live" for p in owned}
        end = self.walk(fn.body, state, fn, owned)
        # Handed on by being returned. The tail expression of the body and
        # every `Return` are consumers, exactly as the runtime treats them.
        for r in self.returned_places(fn.body):
            for q in list(end):
                if overlaps(r, q):
                    end[q] = "moved"
        # A discharge is the terminal consumer of its first parameter: it
        # owes nobody anything further. That is true at EXIT, not at
        # entry — marking it moved on the way in made its own body read a
        # moved place, which is how this was found.
        exempt = {(fn.params[0].name,)} if discharging and fn.params else set()
        if DIVERGED in end:
            return                  # no normal exit; the unwind discharges
        for p, st in sorted(end.items()):
            if st in ("live", "maybe") and p not in exempt:
                how = "" if st == "live" else " on at least one path"
                self.err(fn.line,
                         f"{fn.name} returns{how} without consuming the "
                         f"linear {owned[p]} at `{show(p)}`.\n"
                         f"        A linear value is passed on, stored, or "
                         f"discharged — on the normal exit path, every time")

    def returned_places(self, body):
        out = []
        if isinstance(body, Block) and body.stmts:
            p = place(body.stmts[-1])
            if p:
                out.append(p)
            for sub in (body.stmts[-1],):
                out += self.tail_of(sub)
        from hewrun import walk as _w
        for n in _w(body):
            if isinstance(n, Return):
                p = place(n.e)
                if p:
                    out.append(p)
        return out

    def tail_of(self, n):
        """The places an expression could evaluate to, through branches."""
        out = []
        if isinstance(n, If):
            for b in (n.then, n.els):
                if b is not None:
                    p = place(b)
                    out += [p] if p else self.tail_of(b)
        elif isinstance(n, Block) and n.stmts:
            p = place(n.stmts[-1])
            out += [p] if p else self.tail_of(n.stmts[-1])
        elif isinstance(n, Match):
            for _, _, b in n.arms:
                p = place(b)
                out += [p] if p else self.tail_of(b)
        return [p for p in out if p]

    def paths_to(self, root, from_ty, want, tc, depth=0):
        """Every place inside a parameter that holds a `want`."""
        if depth > 6:
            return
        if from_ty == want:
            yield (root,)
            return
        d = self.c.types.get(from_ty)
        if d is None:
            return
        for f in d.fields:
            ft = tc.field_ty.get((from_ty, f.name))
            ft = T.underlying(T.strip(ft) if ft else None, self.c.types)
            if isinstance(ft, T.Named):
                for sub in self.paths_to(f.name, ft.name, want, tc, depth + 1):
                    yield (root,) + sub

    # ── flow
    def walk(self, n, state, fn, owned):
        """Returns the state after `n`. A path moved on ANY branch is
           moved after the join: the conservative direction is the one
           that refuses a use, not the one that permits it."""
        if n is None:
            return state
        if isinstance(n, Block):
            for s in n.stmts:
                state = self.walk(s, state, fn, owned)
            return state
        if isinstance(n, Let):
            state = self.walk(n.value, state, fn, owned)
            if n.handler is not None:
                outs = [self.walk(body, dict(state), fn, owned)
                        for _, _, body in n.handler]
                state = self.join([state] + outs)
            return state
        if isinstance(n, If):
            state = self.walk(n.cond, state, fn, owned)
            a = self.walk(n.then, dict(state), fn, owned)
            b = self.walk(n.els, dict(state), fn, owned) if n.els is not None \
                else dict(state)
            return self.join([a, b])
        if isinstance(n, Match):
            state = self.walk(n.scrut, state, fn, owned)
            outs = [self.walk(body, dict(state), fn, owned)
                    for _, _, body in n.arms]
            return self.join(outs or [state])
        if isinstance(n, Within):
            state = self.walk(n.ms, state, fn, owned)
            a = self.walk(n.body, dict(state), fn, owned)
            b = self.walk(n.els, dict(state), fn, owned)
            return self.join([a, b])
        if isinstance(n, While):
            state = self.walk(n.cond, state, fn, owned)
            after = self.walk(n.body, dict(state), fn, owned)
            for p in sorted(owned):
                if state.get(p) == "live" and after.get(p) != "live":
                    self.err(n.line,
                             f"{fn.name} moves the linear {owned[p]} at "
                             f"`{show(p)}` out of a loop body.\n"
                             f"        The next iteration would use it "
                             f"again; move it after the loop, or into a "
                             f"value the loop rebuilds")
            return self.join([state, after])
        if isinstance(n, Assign):
            state = self.walk(n.value, state, fn, owned)
            tp = place(n.target)
            if tp is not None:
                for p in list(state):
                    if overlaps(p, tp):
                        state[p] = "live"      # written afresh
            return state
        if isinstance(n, Call):
            return self.walk_call(n, state, fn, owned)
        if isinstance(n, RecordLit):
            for _, v in n.fields:
                state = self.walk(v, state, fn, owned)
                state = self.consume(v, state, fn, owned, n.line,
                                     f"stored in {n.ty}")
            return state
        if isinstance(n, (Raise, Return, Try, Un, Bin, Index, FieldGet,
                          Quant, Lit, Name)):
            for ch in self.sub(n):
                state = self.walk(ch, state, fn, owned)
            if isinstance(n, (Name, FieldGet)):
                self.use(n, state, fn, owned)
            if isinstance(n, Raise):
                state = dict(state)
                state[DIVERGED] = True
            return state
        for ch in self.sub(n):
            state = self.walk(ch, state, fn, owned)
        return state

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

    def use(self, n, state, fn, owned):
        p = place(n)
        if p is None:
            return
        for q, st in state.items():
            if st in ("moved", "maybe") and overlaps(p, q):
                when = "was moved" if st == "moved" \
                    else "was moved on some path to here"
                self.err(getattr(n, "line", fn.line),
                         f"{fn.name} uses `{show(p)}` after the linear "
                         f"{owned.get(q, '?')} at `{show(q)}` {when}.\n"
                         f"        A linear value has exactly one consumer, "
                         f"and this is not it")
                return

    def consume(self, arg, state, fn, owned, line, why):
        p = place(arg)
        if p is None:
            return state
        for q in list(state):
            if overlaps(p, q):
                if state[q] in ("moved", "maybe"):
                    self.err(line,
                             f"{fn.name} moves `{show(p)}` ({why}) after the "
                             f"linear {owned.get(q, '?')} at `{show(q)}` was "
                             f"already moved")
                state[q] = "moved"
        return state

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

    def walk_call(self, n, state, fn, owned):
        for a in n.args:
            state = self.walk(a, state, fn, owned)
        callee = self.c.fns.get(n.fn.id) if isinstance(n.fn, Name) else None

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
                    if mi or mj:
                        self.err(n.line,
                                 f"{fn.name} passes `{show(pi)}` and "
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
                             f"{fn.name} lends `{show(p)}` to {callee.name}, "
                             f"and finding it writes `{show(w)}`.\n"
                             f"        Bind the index first")
                    break
                for w in self.writes(n.args[i + 1:]):
                    if any(overlaps(q, w) for q in {p} | named(a)):
                        self.err(n.line,
                                 f"{fn.name} lends `{show(p)}` to "
                                 f"{callee.name}, and a later argument of the "
                                 f"same call writes `{show(w)}`.\n"
                                 f"        Bind that argument first")
                        break

        # MOVE. A linear argument passed by value leaves this frame.
        if callee is not None:
            for a, p in zip(n.args, callee.params):
                if p.ty.name.startswith("&"):
                    continue
                state = self.consume(a, state, fn, owned, n.line,
                                     f"passed to {callee.name}")
        return state
