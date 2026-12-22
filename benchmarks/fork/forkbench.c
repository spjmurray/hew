// What does fork actually cost, and how does it scale with the parent's
// address space? This decides whether "arena per request" can be "process
// per request", or whether fork belongs only at trust boundaries.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/wait.h>

static double now_us(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}

static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

// fork + immediate exit, child touches `touch_pages` pages first (COW faults)
static void bench_fork(size_t rss_mb, int touch_pages, int iters) {
    size_t bytes = rss_mb * 1024 * 1024;
    char *base = NULL;
    if (bytes) {
        base = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (base == MAP_FAILED) { perror("mmap"); exit(1); }
        memset(base, 1, bytes);           // resident, so page tables are real
    }

    double *s = malloc(iters * sizeof(double));
    for (int i = 0; i < iters; i++) {
        double t0 = now_us();
        pid_t p = fork();
        if (p == 0) {
            for (int k = 0; k < touch_pages; k++) base[(size_t)k * 4096] = 2;
            _exit(0);
        }
        int st; waitpid(p, &st, 0);
        s[i] = now_us() - t0;
    }
    qsort(s, iters, sizeof(double), cmp);
    printf("  fork+exit, parent RSS %4zu MB, child touches %4d pages:"
           "  p50 %8.1f us   p99 %8.1f us\n",
           rss_mb, touch_pages, s[iters / 2], s[(int)(iters * 0.99)]);
    free(s);
    if (base) munmap(base, bytes);
}

// the in-process alternative: bump-allocate a request's worth, then reset
static void bench_arena(size_t kb, int iters) {
    size_t bytes = kb * 1024;
    char *arena = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memset(arena, 1, bytes);              // pre-faulted, as the design requires
    double *s = malloc(iters * sizeof(double));
    volatile size_t cursor = 0;
    for (int i = 0; i < iters; i++) {
        double t0 = now_us();
        for (int k = 0; k < 64; k++) {    // 64 allocations of 1 KiB
            cursor += 1024;
            if (cursor >= bytes) cursor = 0;
            arena[cursor - 1] = (char)k;
        }
        cursor = 0;                       // teardown: a pointer reset
        s[i] = now_us() - t0;
    }
    qsort(s, iters, sizeof(double), cmp);
    printf("  arena: 64 allocs + reset, %zu KB arena:"
           "                p50 %8.3f us   p99 %8.3f us\n",
           kb, s[iters / 2], s[(int)(iters * 0.99)]);
    free(s); munmap(arena, bytes);
}

int main(void) {
    printf("fork cost vs parent address space\n");
    bench_fork(0, 0, 400);
    bench_fork(1, 0, 400);
    bench_fork(16, 0, 400);
    bench_fork(128, 0, 200);
    bench_fork(512, 0, 100);

    printf("\ncopy-on-write: same fork, child writes to shared pages\n");
    bench_fork(128, 0, 200);
    bench_fork(128, 64, 200);
    bench_fork(128, 1024, 200);
    bench_fork(128, 8192, 100);

    printf("\nthe in-process alternative\n");
    bench_arena(256, 2000);
    return 0;
}
