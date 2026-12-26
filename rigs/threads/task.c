// A task with memory of its own, before hew has a way to say one. The program is
// what hewc.py writes for the ROOM test in run_tests.py, with its globals made a
// thread's own by task.py. Every way that a program ends itself ends the task.
#include <setjmp.h>
#include <pthread.h>
#include <time.h>
static __thread jmp_buf *hew_edge;
static __thread const char *hew_why;
__attribute__((noreturn, cold)) static void hew_end_task(const char *why);
#define main hew_main
#include "room_task.c"
#undef main
__attribute__((noreturn, cold)) static void hew_end_task(const char *why) {
    if (!hew_edge) { fprintf(stderr, "runtime error: %s\n", why); exit(1); }
    hew_why = why;
    longjmp(*hew_edge, 1);
}

typedef struct { char *at, *end; } task;
static task task_open(size_t bytes) {
    char *p = mmap(0, bytes, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) abort();
    HEW_HIDE(p, bytes);
    return (task){p, p + bytes};
}
// Null if it finished, or why it did not. Either way its memory is as it began.
static const char *task_run(task *t, void (*f)(void *), void *a) {
    jmp_buf edge;
    hew_at = t->at; hew_end = t->end; hew_spares = hew_first;
    memset(hew_first, 0, sizeof hew_first);
    hew_njobs = 0; hew_why = 0; hew_edge = &edge;
    if (!_setjmp(edge)) f(a);
    hew_edge = 0;
    HEW_HIDE(t->at, (size_t)(hew_at - t->at));
    hew_at = hew_end = 0;
    return hew_why;
}

typedef struct { uint32_t most, more, got; } ask;
static void go(void *a) { ask *q = a; q->got = GO(q->most, q->more); }
static void nothing(void *a) { (void)a; }
static int rounds;
static _Atomic long finished, ended, wrong;
static void *worker(void *v) {
    long me = (long)v;
    hew_stack();
    task t = task_open(5u << 20);
    for (int i = 0; i < rounds; i++) {
        // Every third is too big for what it has, and does not ask.
        bool big = (i + me) % 3 == 0;
        ask q = {big ? 4000000 : 1000 + i % 5000, big ? 1 : 9, 0};
        const char *why = task_run(&t, go, &q);
        if (why) ended++; else finished++;
        if (big ? !why || strcmp(why, "out of memory") : why || q.got != q.most) wrong++;
    }
    munmap(t.at, 5u << 20);
    return 0;
}
static double now(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9;
}
int main(int c, char **v) {
    int n = atoi(v[1]); rounds = atoi(v[2]);
    pthread_t th[64];
    double from = now();
    for (long i = 0; i < n; i++) pthread_create(&th[i], 0, worker, (void *)i);
    for (int i = 0; i < n; i++) pthread_join(th[i], 0);
    printf("%d threads: %ld finished, %ld ran out, %ld wrong, %.2f s\n",
           n, finished, ended, wrong, now() - from);
    task t = task_open(5u << 20);
    int k = 2000000;
    from = now(); for (int i = 0; i < k; i++) task_run(&t, nothing, 0);
    printf("a task that does nothing: %.0f ns\n", (now() - from) / k * 1e9);
    return wrong != 0;
}
