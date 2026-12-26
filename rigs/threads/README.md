# Threads

**`together` is hew's own**, and the first section is what it does. The rest was done by hand before
hew had any: the C that `hewc.py` writes, with threads put in, and one program that is
all by hand. Those say what the design could be worth, and are not hew's results.

## `together`

`knucleotide.hew` is `benchmarks/knucleotide` with a task for each of its seven counts, on 50 MB of
input. 26 December 2026, i7-1270P held at 2.2 GHz, the middle of nine runs.

| fast cores | s | processor s | MB |
|---|---|---|---|
| 1 | 1.07 | 1.07 | 81 |
| 2 | 0.63 | 1.08 | 89 |
| 4 | 0.40 | 1.09 | 91 |

- **On one core the tasks cost nothing that shows**: the same counts in turn, without `together`, take 1.06.
- **Four cores are near the most this split can give.** Reading takes 0.11 s and the longest count
  0.28, and neither is shared out.
- All sixteen threads of the machine take 0.44, more than four fast cores. A long count on a slow core is
  the likely reason, and was not checked.

## By hand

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

## A server with too little memory

`serve.c` is hew's own C with real threads and one pool of 100 MB. Requests come at
random, each a task that grows a list ten times and waits between. Load 1 is
where what they would hold, on average, is the pool. In a hundred:

| served, in a hundred | load ½ | 1 | 2 | 4 |
|---|---|---|---|---|
| ordinary sizes | 100 | 72 | 26 | 9 |
| ordinary, letting none in after one runs out | 100 | 74 | 32 | 14 |
| uneven sizes | 99 | 92 | 50 | 10 |
| uneven, letting none in after one runs out | 99 | 91 | 54 | 25 |

"Uneven" is where a few are far larger than the rest. A list that doubles holds
three times what it had while it is copied, so even load 1 is more than the pool has. What was tried,
and what it showed:

- **Blocks that a list has outgrown must go back to the pool, not be kept for the task.** Kept, far fewer
  were served at every load.
- **Growing by just what is needed, when there is not twice as much, serves almost nobody** from load 1 up. Each
  append copies the list.
- **A door that is always shut below some level turns away more than it saves** at load 1: 48
  against 61. One that shuts only when a request has run out does not.
- Requests that never finish are ended by their deadline. The address and thread sanitizers find nothing.

    .venv/bin/python rigs/threads/serve.py DIR
    HEW_MEMORY_MB=100 DIR/serve 2 0 6 0 0 10

`serve` accepts requests in hew itself now: DESIGN §11.

## A server, and what outlives a request

`server.c` accepts on a real socket and gives each request a task, around one hew function that grows a
list. Tasks that start first and never end hold what requests share: each connection to a pretend
database, telemetry, and an audit on the disk. A request moves money in a transaction, says so in the
audit, commits and answers. 26 December 2026, one run of three or four seconds each, 200 requests a second.

| | served, in a hundred | money lost |
|---|---|---|
| nothing wrong | 100 | 0 |
| one in ten stops partway until its deadline | 87 | 0 |
| the same, and the holder is not told | 87 | **2,826** |
| memory for about what they hold, 32 MB | 92 | 0 |
| half that | 50 | 0 |
| queries of 40 ms, 16 threads | **24** | 0 |
| the same, 400 threads | 100 | 0 |

- **What holds a connection has to be told when whoever had it ends.** Otherwise the next request to have it
  commits half of a dead one's transfer.
- **A request that waits must not keep one of a few threads.** Many threads will do.
- Telemetry that sends at half the speed it is given dropped 504 of 2,983 and said so, and nobody waited.
- No commit was without its record on the disk, and every request that died has one.
- **One that is late just after its commit is told that it was late**, 26 of 596 in the second row. Nothing here can mend
  that: a request needs a name, so that it can be sent again.

    HEW_MEMORY_MB=200 DIR/server 400 200 3 1000 10 1 0 40 2000 DIR/audit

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

    python3 interpreter/hewc.py rigs/threads/knucleotide.hew main DIR/kt
    taskset -c 0,2,4,6 DIR/kt < INPUT
    python3 interpreter/hewc.py benchmarks/binarytrees/binarytrees.hew main DIR/bt.c
    python3 interpreter/hewc.py benchmarks/knucleotide/knucleotide.hew main DIR/kn.c
    python3 rigs/threads/by_hand.py DIR
    gcc -O3 -march=native -std=gnu11 -pthread [-DHEW_POOL] DIR/bt_thr.c -o DIR/bt
    echo 21 | THREADS=4 taskset -c 0,2,4,6 DIR/bt
