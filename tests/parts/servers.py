"""Compiled: ending early, `serve`, `hold`, `within` and `together`."""
import time as _time
import os
import re
import subprocess
import sys
import tempfile

from common import ROOT, call, case
from programs import (
    ENDS_BADLY, ENDS_HOLDING, HELD_BANK, HELD_TWO, HELD_TX, SERVE, SERVES,
    SERVES_DB, TOGETHER, WITHIN)
import hewc
import hewmod
import hewvc
from hewrun import Interp

with tempfile.TemporaryDirectory() as _t:
    _b = os.path.join(_t, "b")             # what is built is named from it
    # Every way to end early, in every build. What the program has is discharged
    # with time, stack and memory of its own, and the interpreter says the same.
    def _ended(path, args, ms):
        _d, _ = hewmod.program(path)
        _i, _out = Interp(_d, path), []
        _i.grace_ms = 20000

        def _w(xs, a, b):
            _out.append(bytes(x.fields["b"] for x in xs[a:b]))
            return True
        for _f in _i.fns.values():
            if _f.name.endswith("write") and _f.body is None:
                _i.host[_f.name] = _w
        _i.deadline = _i.now() + ms / 1000
        call(_i, "go", list(args))
        return b"".join(_out).decode()
    for _src, _runs in (
            (ENDS_HOLDING, (((1, 4000000000), "200", "interrupted"),
                            ((3, 5), "200", "interrupted"))),
            (ENDS_BADLY, (((0,), "100", "interrupted"),
                          ((1,), "60000", "out of memory"),
                          ((2,), "60000", "out of stack"),
                          ((3,), "100", "discharging a Slow")))):
        _k = os.path.join(_t, "ends.hew")
        with open(_k, "w") as _f:
            _f.write(_src)
        # A list is copied for each `append` there, so it is given less to do.
        _less = os.path.join(_t, "less.hew")
        with open(_less, "w") as _f:
            _f.write(_src.replace("20000", "300"))
        _says = {x: _ended(_less, x, 200) for x, _, _ in _runs
                 if x in ((1, 4000000000), (3, 5), (0,))}
        for _how in ([], ["-DHEW_ARENA"], ["-DHEW_TASKS"],
                     ["-DHEW_TASKS", "-g", "-O1", "-fsanitize=address,undefined",
                      "-fno-sanitize-recover=all"]):
            hewc.build(_k, "go", _b + "_ends", _how)
            for _x, _ms, _why in _runs:
                if _x == (1,) and not _how:
                    continue            # all that the machine has
                _a = subprocess.run(
                    [_b + "_ends", *map(str, _x)], capture_output=True, text=True,
                    env={**os.environ, "HEW_MEMORY_MB": "4",
                         "HEW_DEADLINE_MS": _ms})
                _want = _says.get(_x, {(1,): "T3\nB2\nT1\n", (3,):
                                       "S4\nT9\nT3\nT1\n"}.get(
                                           _x, "T5\nT3\nB2\nT1\n"))
                case(f"ends early, {_how or 'as it is'}: {_x}",
                     _a.stdout == _want and _why in _a.stderr
                     and _a.returncode == 1, _a.stdout + _a.stderr[-600:])
    # What is held: asked in turn, begun again if a call on it fails, and whole
    # whoever dies in the middle. Its discharge runs at the end, and only then.
    _k = os.path.join(_t, "held.hew")
    with open(_k, "w") as _f:
        _f.write(HELD_TWO)
    _said = "O\nD1\nA\nZ\nB\nZ\n"
    case("held, interpreted", _ended(_k, (0, 5), 60000) == _said + "C1\n",
         _ended(_k, (0, 5), 60000))
    with open(_k + "2.hew", "w") as _f:
        _f.write(HELD_BANK)
    with open(_k + "3.hew", "w") as _f:
        _f.write(HELD_TX)
    def _servers():
        # A server: what is refused, and then the same visitors to each of them.
        _all = "net.serve, net.talk, held.ask, clock.deadline"
        for _what, _in, _row, _frag in (
                ("as it should be", "serve 80 { say(it, n) } else { ok(it) }",
                 _all, None),
                ("not in the row", "serve 80 { ok(it) } else { ok(it) }",
                 "net.talk", "net.serve"),
                ("a port that is too big", "serve 70000 { ok(it) } else { ok(it) }",
                 _all, "overflow"),
                ("a port that may be", "serve n { ok(it) } else { ok(it) }",
                 _all, "expected u16"),
                ("two calls", "serve 80 { ok(it); ok(it) } else { ok(it) }",
                 _all, "one call"),
                ("nobody served", "serve 80 { num(n) } else { ok(it) }",
                 _all, "given `it`"),
                ("`it` given away", "serve 80 { by(it) } else { ok(it) }",
                 _all, "given `it`"),
                ("what all of them write",
                 "let a = a0(); serve 80 { mu(it, a) } else { ok(it) }",
                 _all, "Let a `hold` keep it"),
                ("worked out once", "serve 80 { say(it, num(n)) } else { ok(it) }",
                 _all, "Bind it before"),
                ("one that fails", "serve 80 { bad(it) } else { ok(it) }",
                 _all, "nobody to handle that"),
                ("one that owes", "serve 80 { li(it) } else { ok(it) }",
                 _all, "has to be discharged"),
                ("a server in a server", "serve 80 { rec(it) } else { ok(it) }",
                 _all, "net.serve"),
                ("an `it` of its own",
                 "let it = 1; serve 80 { ok(it) } else { ok(it) }",
                 _all, "`it` of its own"),
                ("what a request needs", "serve 80 { low(it, n) } else { ok(it) }",
                 _all, "call precondition"),
                ("that, and it is so",
                 "if n < 10 { serve 80 { low(it, n) } else { ok(it) } };", _all,
                 None),
                ("what turning away needs",
                 "serve 80 { ok(it) } else { low(it, 11) }", _all,
                 "call precondition"),
                ("who it is", "serve 80 { one1(it) } else { ok(it) }", _all,
                 "call precondition"),
                ("`serve` as a name", "let serve = 3; serve = 4;", _all, None)):
            with open(_k + "6.hew", "w") as _f:
                _f.write(SERVE % (_row, _in) + "fn one1(s: &mut Socket) -> bool "
                         "requires s.id == 1 uses { } { true }")
            _d, _c = hewmod.program(_k + "6.hew")
            _a = list(_c.errors) or [
                o.kind for o in hewvc.verify(_c, {"go"})
                if o.result.kind != "PROVED"]
            case(f"serve: {_what}", any(_frag in x for x in _a) if _frag
                 else not _a, f"{_a}")
        with open(_k + "7.hew", "w") as _f:
            _f.write(SERVES)
        _d = hewmod.program(_k + "7.hew")[0]
        _i = Interp(_d, "<s>")
        for _f in _i.fns.values():
            if hewmod.standard(_f) in ("net.receive", "net.send"):
                _i.provide(_f.name, getattr(_i, hewmod.standard(_f)[4:]))
            elif hewmod.standard(_f) == "io.write":
                _i.provide(_f.name, lambda xs, a, b: True)
        _i.visit_ms = 300
        _i.visits = [b"k5", b"t0", b"l0", b"L5", b"t0", b"k"]
        case("a server, interpreted", _i.call("go", [80]) == 1000 and _i.said == [
            b"Y1007\n", b"Y1007\n", b"N0000\n", b"", b"Y1007\n", b""],
             f"{_i.said}")

        import re as _re
        import signal as _sig
        import socket as _so
        import threading as _th

        def _visit(port, sent):
            with _so.create_connection(("127.0.0.1", port), timeout=30) as s:
                s.sendall(sent)
                got = b""
                while _x := s.recv(100):
                    got += _x
            return got
        for _s in ("address,undefined", "thread"):
            hewc.build(_k + "7.hew", "go", _b + "_serve", [
                "-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"])
            _p = subprocess.Popen(
                ["setarch", "-R", _b + "_serve", "0"], stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, text=True, env={
                    **os.environ, "HEW_MEMORY_MB": "32", "HEW_REQUEST_MS": "2000",
                    "HEW_WORKERS": "40"})
            try:
                _port = int(_re.search(r":(\d+)$", _p.stderr.readline().strip())[1])
                _err = []
                _r = _th.Thread(target=lambda: _err.extend(_p.stderr))
                _r.start()
                # m and l die having done nothing, and M and L once they have.
                for _q, _want in ((b"k5", b"Y1007\n"), (b"m0", b"N0000\n"),
                                  (b"l0", b"N0000\n"), (b"M5", b""), (b"L5", b""),
                                  (b"k", b"N0000\n"), (b"t0", b"Y1007\n")):
                    _a = _visit(_port, _q)
                    case(f"a server, by the {_s} sanitizer: {_q}", _a == _want,
                         f"{_a} {_err}")
                _got = []
                _ts = [_th.Thread(target=lambda q=q: _got.append(_visit(_port, q)))
                       for q in [b"m0" if i % 8 == 0 else b"k%d" % (i % 10)
                                 for i in range(160)]]
                for _x in _ts:
                    _x.start()
                for _x in _ts:
                    _x.join()
                # Some that would have been served may be turned away meanwhile.
                case(f"a crowd is served, or told that it is not, by the {_s} "
                     f"sanitizer", len(_got) == 160
                     and set(_got) == {b"Y1007\n", b"N0000\n"}
                     and _got.count(b"Y1007\n") >= 80,
                     f"{len(_got)} {_got.count(b'N0000')} {set(_got)} {_err[-3:]}")
                # Told to stop with one inside: no more come in, and it is served.
                with _so.create_connection(("127.0.0.1", _port), timeout=30) as _c:
                    _visit(_port, b"t0")
                    _p.send_signal(_sig.SIGTERM)
                    _shut = False
                    for _ in range(200):
                        try:
                            _so.create_connection(("127.0.0.1", _port), 1).close()
                            _time.sleep(0.005)
                        except OSError:
                            _shut = True
                            break
                    _c.sendall(b"t0")
                    _last = _c.recv(100)
                _out = _p.stdout.read()
                _r.join()
                case(f"told to stop, it ends as any function does, by the {_s} "
                     f"sanitizer", _shut and _last == b"Y1007\n"
                     and _p.wait(30) == 0
                     and _out == "O\nE\nC\ngo(0) = 1000\n",
                     f"{_shut} {_last} {_out!r} {_err[-3:]}")
            finally:
                _p.kill()
                _p.wait()
    _servers()

    def _database():
        import re
        import signal
        import socket
        import threading
        for what, body, frag in (
                ("`dial`", "let c = dial(1, 2); hang_up(c)", None),
                ("a made up one", "let c = Connection { id: 5, up: true, "
                 "address: 1, port: 2 }; hang_up(c)", "makes up a Connection"),
                ("changing which", "let c = dial(1, 2); c.id = 5; hang_up(c)",
                 "changes which Connection"),
                ("the library's own", "raw_hang_up(5)", "library's own"),
                ("one not hung up", "let c = dial(1, 2); true",
                 "without consuming")):
            with open(_k + "8.hew", "w") as f:
                f.write("use net { Connection, dial, hang_up, raw_hang_up }\n"
                        "fn go() -> bool uses { net.dial } { " + body + " }")
            errs = hewmod.program(_k + "8.hew")[1].errors
            case(f"a connection: {what}", any(frag in x for x in errs) if frag
                 else not errs, f"{errs}")
        with open(_k + "9.hew", "w") as f:
            f.write(SERVES_DB)
        for san, drop in (("address,undefined", 25), ("thread", 0)):
            hewc.build(_k + "9.hew", "go", _b + "_db", [
                "-g", "-O1", "-fsanitize=" + san, "-DHEW_ASK_MS=300",
                "-fno-sanitize-recover=all"])
            lock, wrong, done, early = threading.Lock(), [], set(), []
            count = {"lines": 0, "balance": 0, "undone": 0}
            log = os.path.join(_t, "a.log")
            if os.path.exists(log):
                os.unlink(log)

            def far(c):
                """What is staged goes with the connection."""
                tx, staged = None, 0
                with c, c.makefile("rwb", buffering=0) as f:
                    for line in f:
                        op, n = line[:1], int(line[1:])
                        with lock:
                            count["lines"] += 1
                            if drop and count["lines"] % drop == 0:
                                break       # as if it had been restarted
                            if op == b"B" and tx is None:
                                tx, staged = n, 0
                            elif tx != n:
                                wrong.append(line)
                            elif op == b"C":
                                with open(log) as a:
                                    if str(n) not in a.read().split():
                                        early.append(n)
                                count["balance"] += staged
                                done.add(n)
                                tx = None
                            elif op == b"R":
                                tx = None
                            else:
                                staged += n if op == b"+" else -n
                        try:
                            f.write(b"Y")
                        except OSError:
                            break
                count["undone"] += tx is not None

            def accept(door):
                while True:
                    try:
                        c = door.accept()[0]
                    except OSError:
                        return
                    threading.Thread(target=far, args=(c,), daemon=True).start()

            def visit(port, sent, got):
                with socket.create_connection(("127.0.0.1", port), 30) as s:
                    s.sendall(sent)
                    out = b""
                    while x := s.recv(100):
                        out += x
                got.append(out)
            door = socket.create_server(("127.0.0.1", 0))
            threading.Thread(target=accept, args=(door,), daemon=True).start()
            p = subprocess.Popen(
                ["setarch", "-R", _b + "_db", "0", str(door.getsockname()[1])],
                cwd=_t, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, env={**os.environ, "HEW_REQUEST_MS": "20000"})
            try:
                port = int(re.search(r":(\d+)$",
                                     p.stderr.readline().strip())[1])
                err, got = [], []
                r = threading.Thread(target=lambda: err.extend(p.stderr))
                r.start()
                ts = [threading.Thread(target=visit, args=(
                    port, b"h" if i % 25 == 7 else b"t", got))
                    for i in range(100)]
                for t in ts:
                    t.start()
                for t in ts:
                    t.join()
                p.send_signal(signal.SIGTERM)
                out = p.stdout.read()
                r.join()
                rc = p.wait(30)
            finally:
                p.kill()
                p.wait()
                door.close()
            yes = {int(x[1:]) for x in got if x[:1] == b"Y"}
            # Four hang with one open: they get no answer, and it is undone.
            case(f"a database, by way of the {san} sanitizer: the money adds "
                 f"up", count["balance"] == 0 and yes == done and not wrong
                 and not early and got.count(b"") == 4
                 and count["undone"] >= 4 and rc == 0 and "True" in out
                 and (len(yes) == 96 if not drop else 60 <= len(yes) < 96),
                 f"{count} {len(yes)} {len(done)} {wrong} {early} "
                 f"{got.count(b'')} {rc} {out} {err[-3:]}")
    _database()
    with open(_k + "4.hew", "w") as _f:
        _f.write(WITHIN)
    for _x, _want in (((0, 50, 0, 60000), 50050), ((0, 5, 100000000, 20), 3),
                      ((1, 9, 0, 0), 36)):
        _a = Interp(hewmod.program(_k + "4.hew")[0], "<w>").call("go", list(_x))
        case(f"within, interpreted: {_x}", _a == _want, f"{_a}")
    for _what, _in, _frag in (
            ("a call", "within 5 { f(n) } else { 0 }", None),
            ("a call for nothing", "within 5 { f(n) } else { 0 } n", None),
            ("two calls", "within 5 { let a = f(n); f(a) } else { 0 }",
             "more than one call"),
            ("a call in what it is given", "within 5 { f(f(n)) } else { 0 }",
             "that is part of what it has the time for"),
            ("what it may write", "let t = T { n: 0 }; "
             "within 5 { g(t) } else { 0 }", "left half written")):
        with open(_k + "5.hew", "w") as _f:
            _f.write("type T = { n: u32 } fn f(n: u32) -> u32 uses { } { n } "
                     "fn g(t: &mut T) -> u32 uses { } { t.n = 1; 1 } "
                     "fn go(n: u32) -> u32 uses { clock.deadline } { "
                     + _in + " }")
        try:
            hewc.build(_k + "5.hew", "go", _b + "_w5", ["-O1"])
            _a = subprocess.run([_b + "_w5", "3"], capture_output=True,
                                text=True).stdout
        except hewc.Refused as _x:
            _a = str(_x)
        case(f"within, compiled: {_what}", (_frag or "go(3) = 3") in _a, _a)
    for _s in ("address,undefined", "thread"):
        _fl = ["-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"]
        hewc.build(_k, "go", _b + "_held", _fl + ["-DHEW_ASK_MS=200"])
        hewc.build(_k + "2.hew", "go", _b + "_bank", _fl)
        hewc.build(_k + "4.hew", "go", _b + "_within", _fl)
        for _x, _want in (("0 50 0 60000", 50050), ("0 50 1000000000 20", 3),
                          ("1 0 0 0", 0), ("2 200 200000 0", 2)):
            _a = subprocess.run(["setarch", "-R", _b + "_within", *_x.split()],
                                capture_output=True, text=True)
            case(f"within, by the {_s} sanitizer: {_x}",
                 _a.stdout.endswith(f" = {_want}\n"),
                 _a.stdout + _a.stderr[-600:])
        for _env, _x, _want in (
                ({"HEW_DEADLINE_MS": "50"}, "0 50 1000000000 60000",
                 "the deadline passed"),
                ({"HEW_MEMORY_MB": "2"}, "0 1000000 0 60000", "out of memory")):
            _a = subprocess.run(["setarch", "-R", _b + "_within", *_x.split()],
                                capture_output=True, text=True,
                                env={**os.environ, **_env})
            case(f"within, not its own to catch, by the {_s} sanitizer: {_want}",
                 _want in _a.stderr and not _a.stdout,
                 _a.stdout + _a.stderr[-600:])
        # Begun, lost with its connection, dialled again, and nothing moved.
        hewc.build(_k + "3.hew", "go", _b + "_tx", _fl + ["-DHEW_ASK_MS=200"])
        for _n, _want in (("0", "D B K L B R L C 100010"),
                          ("4000000000", "D B L C D B R L C 100070")):
            _a = subprocess.run(["setarch", "-R", _b + "_tx", "10", _n],
                                capture_output=True, text=True)
            case(f"a transaction, by the {_s} sanitizer: {_n}",
                 _a.stdout.replace(f"go(10, {_n}) = ", "").split()
                 == _want.split(), _a.stdout + _a.stderr[-600:])
        for _x, _n, _want in (("0", "5", _said + "C1\ngo(0, 5) = 9\n"),
                              ("1", "4000000000", _said + "O\nC1\n")):
            _a = subprocess.run(["setarch", "-R", _b + "_held", _x, _n],
                                capture_output=True, text=True)
            case(f"held, by the {_s} sanitizer: {_x}", _a.stdout == _want and (
                _x == "0" or "it was begun again" in _a.stderr),
                 _a.stdout + _a.stderr[-600:])
        for _x, _ok in ((("8", "10", "0"), lambda s: s.endswith(" = 257\n")),
                        (("7", "40000000", "0"), lambda s: "go(" in s
                         and not s.endswith(" = 0\n"))):
            _a = subprocess.run(["setarch", "-R", _b + "_bank", *_x], text=True,
                                capture_output=True,
                                env={**os.environ, "HEW_MEMORY_MB": "8"})
            case(f"a bank that many share, by the {_s} sanitizer: {_x}",
                 _a.returncode == 0 and _ok(_a.stdout),
                 _a.stdout + _a.stderr[-600:])
    # `together`: a task that runs out has its `else` and spoils no other, whoever
    # began it has the deadline, tasks may begin tasks, and steps keep nothing.
    _k = os.path.join(_t, "together.hew")
    with open(_k, "w") as _f:
        _f.write(TOGETHER)
    for _s in ("address,undefined", "thread"):
        hewc.build(_k, "go", _b + "_tasks",
                   ["-g", "-O1", "-fsanitize=" + _s, "-fno-sanitize-recover=all"])
        for _mb, _ms, _x, _n, _want in (
                ("5", "60000", "0", "4000000", "go(0, 4000000) = 10"),
                ("5", "60000", "0", "100", "go(0, 100) = 110"),
                ("5", "60000", "1", "4000000", "runtime error: out of memory"),
                ("5", "60", "2", "4294967295", "runtime error: interrupted: "
                 "the deadline passed at a back-edge"),
                ("20", "60000", "3", "10", "go(3, 10) = 1024"),
                ("4", "60000", "4", "100", "go(4, 100) = 200")):
            _a = subprocess.run(
                ["setarch", "-R", _b + "_tasks", _x, _n], capture_output=True,
                text=True, env={**os.environ, "HEW_MEMORY_MB": _mb,
                                "HEW_DEADLINE_MS": _ms})
            case(f"together, by the {_s} sanitizer: {_x} {_n}",
                 (_a.stdout + _a.stderr).strip() == _want,
                 _a.stdout + _a.stderr[-600:])
    for _x, _n, _want in (("0", "100", 110), ("3", "3", 8)):
        _a = subprocess.run([sys.executable, os.path.join(
            ROOT, "interpreter", "hew.py"), "run", _k, "go", _x, _n],
            capture_output=True, text=True)
        case(f"together, interpreted: {_x} {_n}",
             f"go({_x}, {_n}) = {_want}" in _a.stdout, _a.stdout + _a.stderr)
    # A server with too little memory: requests run out, and the rest are right.
    for _s in ("address,undefined", "thread"):
        subprocess.run([sys.executable, os.path.join(
            ROOT, "rigs", "threads", "serve.py"), _t, _s], check=True)
        _a = subprocess.run(["setarch", "-R", os.path.join(_t, "serve"), "2",
                             "1", "2", "20", "900", "10"], text=True,
                            capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": "10"})
        # Requests that die in a transaction, and what holds the connection.
        _g = subprocess.run(["setarch", "-R", os.path.join(_t, "server"),
                             "100", "100", "2", "1000", "10", "1", "5000",
                             "60", "40000", os.path.join(_t, "audit")],
                            text=True, capture_output=True,
                            env={**os.environ, "HEW_MEMORY_MB": "16"})
        case(f"requests that die lose no money and no record, by the {_s} "
             "sanitizer", _g.returncode == 0
             and "all as it should be" in _g.stdout, _g.stdout + _g.stderr[-600:])
        case(f"tasks that share too little memory, by the {_s} sanitizer",
             _a.returncode == 0 and "pool back whole" in _a.stdout
             and not re.search(r"served 0%|ran out 0", _a.stdout),
             _a.stdout + _a.stderr[-600:])
