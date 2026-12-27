# Hand-off: concurrency, 26 December 2026

Where the work on tasks, memory and servers stopped, and what to pick up. DESIGN §10 and §11 say how each part works
and why. This says only what is next. Delete it once it is out of date.

## What is there

| | in DESIGN | commit |
|---|---|---|
| `together`: calls run at once | §11 | `6fa0f9f` |
| whoever ends early discharges what they have | §10 | `a0f4461` |
| `hold`: what outlives a request, asked by one at a time | §11 | `2e00a28` |
| a transaction is a function with a linear value in it, and needs no form | §11 | `a2d2763` |
| `within`, compiled: one call, which writes nothing of its caller's | §9 | `b9683ee` |
| `serve`: a task for whoever connects, and a door that shuts when memory is short | §11 | `1b980ee` |
| `dial`, `redial` and `std/file.hew`: a real database and an audit | §11 | `b71eafb` |

The largest example is `SERVES_DB` in `tests/programs.py`: a server, a database in another process, transactions and
an audit.

## What is next, in order

1. **Several connections behind one `held`.** There is one for each line of a `hold` now, so transactions queue, and one
   that hangs stops all of them for as long as a question may take, 10 s (`HEW_ASK_MS`, set when building). Whoever asks
   should have whichever is free. It adds no proof rule: what is held is already any value of its type.
2. **Many lines of audit to one `sync`.** Each waits for its own now. `rigs/threads/server.c` shows the shape.
3. **Measure requests a second.** Nobody has. `serve` has a thread for each connection, 400 of them (`HEW_WORKERS`).
4. **Wait without a thread.** Only if 3 says that threads are what limits it.
5. HTTP as a library in hew, names in place of addresses, and TLS.

## What needs a decision

- Whether a signature says how much memory a function takes. The entries in `benchmarks/exchange/entries` are fixed as
  written, and would have no such clause.
- How long a question may take should perhaps be the program's to say, and not a flag of the build.

## What is known to be wrong or missing

- The fuzzers do not write `hold`, `within` or `serve`. Those rest on the tests in `tests/parts/servers.py`.
- `let a: list<u32> = [5, 5]` is refused: the list is typed before the name is looked at.
- `fails` and strings are not compiled.
- The interpreter runs a `serve` only for visitors that a test gives it. It is there to check the compiler against.
- One that is told nothing may have been done. A request needs a name of its own, so that it can be sent again.

## Before pushing

    .venv/bin/python benchmarks/regress.py HEAD      # early, on a quiet machine
    .venv/bin/python tests/fuzz.py 40 SEED
    .venv/bin/python tests/fuzzc.py 12 SEED --tasks
    .venv/bin/python tests/run_tests.py              # about 9 minutes on a busy machine; in parts, with a bar

`docs/LIBRARY.md` is generated: run `tools/library.py` after any change to `std/`. In the runtime in `hewc.py`, look for
a `hew_` name before taking it. Names in a part of the tests are global to it, so put a new test in a function.
