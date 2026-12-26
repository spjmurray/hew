# Threads, by hand, before hew has any

**hew cannot do this.** Concurrency is designed (DESIGN §11) and not built. These are
the C that `hewc.py` writes, with threads put in by hand, and one program that is
all by hand. They say what the design could be worth, and are not hew's results.

25 December 2026, i7-1270P held at 2.2 GHz, on one, two and four fast cores, a thread
to a core. All answers are right, and gcc's thread sanitizer finds no race in the
first two.

## The same work, shared out

Seconds.

| | 1 core | 2 | 4 |
|---|---|---|---|
| binary-trees, depth 18, `malloc` | 1.56 | **1.69** | 0.92 |
| the same, a pool for each thread | 0.86 | 0.45 | 0.25 |
| C #2, Zerfas, pool | 0.52 | 0.29 | 0.16 |
| Go #2 | 4.52 | 2.27 | 1.22 |
| binary-trees, depth 21, a pool for each thread | 7.63 | 3.99 | 2.19 |
| C #2, Zerfas, pool | 4.55 | 2.51 | 1.55 |
| k-nucleotide, a count to a thread | 5.30 | 3.02 | 1.94 |
| C, Zerfas | 5.40 | 2.95 | 2.47 |
| Go #7 | 13.96 | 7.25 | 4.28 |

- **With `malloc`, two threads are slower than one**: the processor time doubles, 1.56 s
  to 3.24. glibc skipping its locks while there is one thread is the likely reason,
  and was not checked. A pool for each thread does not have it.
- The pool is `-DHEW_POOL`. A thread that ends loses its spare nodes, so here they live
  to the end. A request's own memory (DESIGN §10) would go all at once.
- **What had to be a thread's own**: the list that freeing and copying use, the
  stack's limit, and the pool. `__thread` cost nothing measurable. The hash's seed has
  to be picked before a second thread starts. The interrupt flag stays shared.
- k-nucleotide's seven counts share nothing but what they read. It stops at the
  longest count and the reading, which are not split.

## Memory that goes all at once

binary-trees at depth 21 on one core, with one thread. In the last, a round's nodes
are cut from one block and nobody frees them: the next round starts at the same place,
which is what DESIGN §10 has for a request.

| | s | MB |
|---|---|---|
| `malloc` | 13.8 | 257 |
| a pool, `-DHEW_POOL` | 7.6 | 130 |
| C #2, Zerfas, pool | 4.55 | 163 |
| **a block, dropped each round** | **4.32** | 129 |

By hand: `hewc.py` does not know that a round's trees die with it, and here somebody
told it.

## A task that runs out, beside others that do not

`task.c` runs hew's own C as tasks, each with 5 MB, thread by thread. One in three
wants more than it has and does not ask first. On four threads, 2,400 tasks: 800
ran out, 1,600 finished with the right answer, and none was taken for the other. The
address and thread sanitizers find nothing in 240.

Starting and ending a task that does nothing takes **11 ns** when its thread keeps the
block for the next one: what the last one had is forgotten, not freed. Turbo was on for this.

It was made by making the arena, the work list and the stack's limit a thread's own, and by
having what ends a program end the task. Not done: a deadline for each task, as the
flag that a timer sets is still the process's; handing an answer that holds memory to who
asked; and any way to say this in hew.

    .venv/bin/python rigs/threads/task.py DIR && DIR/task 4 600

## Messages

A prime sieve, 4,000 primes: a task for each, passing about 8 million messages through
channels that hold one.

| | 1 core | 4 |
|---|---|---|
| `sieve.c` | 0.083 | |
| Rust, flume and tokio | 2.17 | 0.44 |
| Rust, tokio | 2.22 | 2.22 |
| Go | 2.26 | 0.63 |
| Rust, async-executor | 4.26 | 4.25 |

`sieve.c` is DESIGN §11's shape: a task is a state machine, and one scheduler runs
whoever is ready. About 10 ns a message. **Discount it**: it knows its two kinds of
task, and has no deadlines, no order by deadline and no second thread. The rivals'
schedulers do far more. Rivals are `1.go`, `3.rs`, `4.rs` and `5.rs` in
`coro-prime-sieve` of `hanabi1224/Programming-Language-Benchmarks`.

## To do it again

    python3 interpreter/hewc.py benchmarks/binarytrees/binarytrees.hew main DIR/bt.c
    python3 interpreter/hewc.py benchmarks/knucleotide/knucleotide.hew main DIR/kn.c
    python3 rigs/threads/by_hand.py DIR
    gcc -O3 -march=native -std=gnu11 -pthread [-DHEW_POOL] DIR/bt_thr.c -o DIR/bt
    echo 21 | THREADS=4 taskset -c 0,2,4,6 DIR/bt
