// The reviewer measured the safepoint with clock_gettime and got 57x.
// Real runtimes do not read the clock at a safepoint. Go checks a word in
// the g struct (stackguard) that another thread writes; the check is a load
// and a branch. Measure the three candidates honestly.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdatomic.h>
#include <time.h>
#include <pthread.h>
#include <unistd.h>

static double now_s(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec / 1e9;
}

// written by a timer thread, read at every safepoint
static _Atomic(uint64_t) preempt_flag = 0;
static volatile int stop_timer = 0;

static void *timer(void *_) {
    while (!stop_timer) {
        struct timespec ts = {0, 1000000};   // 1 ms tick
        nanosleep(&ts, NULL);
        atomic_store_explicit(&preempt_flag, 0, memory_order_relaxed);
    }
    return NULL;
}

#define N 200000000ULL

int main(void) {
    pthread_t th; pthread_create(&th, NULL, timer, NULL);
    volatile uint64_t sink = 0;
    double t0, dt[4];

    // 1. bare loop
    t0 = now_s();
    for (uint64_t i = 0, acc = 0; i < N; i++) { acc += i * i; sink = acc; }
    dt[0] = now_s() - t0;

    // 2. + decreases measure (a subtraction the compiler must not elide)
    t0 = now_s();
    for (uint64_t i = 0, acc = 0; i < N; i++) {
        volatile uint64_t m = N - i; (void)m;
        acc += i * i; sink = acc;
    }
    dt[1] = now_s() - t0;

    // 3. + deadline via clock_gettime  (what the reviewer measured)
    t0 = now_s();
    double deadline = t0 + 1e9;
    for (uint64_t i = 0, acc = 0; i < N; i++) {
        if (now_s() > deadline) break;
        acc += i * i; sink = acc;
    }
    dt[2] = now_s() - t0;

    // 4. + deadline via a relaxed flag load  (what a runtime actually does)
    t0 = now_s();
    for (uint64_t i = 0, acc = 0; i < N; i++) {
        if (atomic_load_explicit(&preempt_flag, memory_order_relaxed)) break;
        acc += i * i; sink = acc;
    }
    dt[3] = now_s() - t0;

    stop_timer = 1; pthread_join(th, NULL);

    const char *lbl[4] = {"bare loop", "+ decreases measure",
                          "+ deadline (clock_gettime)", "+ deadline (relaxed flag load)"};
    printf("%-34s %10s %10s\n", "per back-edge", "ns/iter", "vs bare");
    for (int i = 0; i < 4; i++)
        printf("%-34s %10.2f %9.1fx\n", lbl[i], dt[i] / N * 1e9, dt[i] / dt[0]);
    return 0;
}
