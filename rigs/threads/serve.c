// A server with too little memory, for real: requests come at random, each a task on a
// thread of its own that grows a hew list ten times with a wait between, and all of
// them share one pool. Whoever asks for more than there is, ends.
//     serve LOAD HEAVY SECONDS IDLE DUE_MS DOOR
// LOAD 1 is where what they would hold, on average, is the pool. IDLE in a hundred
// more take a little and then never finish. DUE_MS is each one's deadline.
// When one runs out, no more are let in until DOOR in a hundred of the pool is free.
#define main hew_main
#include "serve_hew.c"
#undef main
#include <math.h>
#define STEPS 10
#define STEP_US 50000
#define MEAN (256 << 10)                     // u32s, so 1 MB
typedef struct { double at; uint32_t size; bool idle; } req;
static req *all;
static int n, idle_ones;
static int64_t from, due_ns;
static size_t door;
static _Atomic bool shut;
static _Atomic int next, turned, served, ran_out, late, other, small, small_ok, big, big_ok, live, most;
static void body(void *v) {
    req *q = v;
    L0 xs = {0};
    uint32_t each = q->idle ? 1000 : q->size / STEPS;
    for (int i = 0; i < STEPS; i++) {
        GROW(&xs, each);
        usleep(STEP_US);
    }
    // One in thirty of the idle is busy instead, in a loop of hew's.
    if (q->idle && q->size % 30 == 0) SPIN(4294967295u);
    while (q->idle) { usleep(1000); HEW_SAFEPOINT(); }
    if (xs.len != each * STEPS || xs.at[xs.len - 1] != each - 1) abort();
}
static void *worker(void *v) {
    hew_stack(); hew_watch();
    for (int i; (i = next++) < n;) {
        req *q = &all[i];
        int64_t wait = from + (int64_t)(q->at * 1e9) - hew_now_ns();
        if (wait > 0) nanosleep(&(struct timespec){wait / 1000000000, wait % 1000000000}, 0);
        if (shut && hew_pool.left >= door) shut = false;
        bool in = !shut;
        int l = ++live; if (l > most) most = l;
        const char *why = !in ? "door" : hew_task(body, q, due_ns ? hew_now_ns() + due_ns : 0, 0);
        live--;
        if (in && why && !strcmp(why, "out of memory")) shut = true;
        if (q->idle) continue;
        bool is_big = q->size > MEAN * 3 / 2;
        if (is_big) big++; else small++;
        if (!why) { served++; if (is_big) big_ok++; else small_ok++; }
        else if (!in) turned++;
        else if (!strcmp(why, "out of memory")) ran_out++;
        else if (!strncmp(why, "interrupted", 11)) late++;
        else other++;
    }
    return v;
}
int main(int c, char **v) {
    double load = atof(v[1]), secs = atof(v[3]), idle = atof(v[4]) / 100;
    bool heavy = atoi(v[2]);
    due_ns = atoll(v[5]) * 1000000;
    door = hew_pool.n * (size_t)atoi(v[6]) / 100;
    double mb = hew_pool.n * (double)HEW_CHUNK / (1 << 20);
    // Held on average: 5.5 tenths of its size, for ten steps.
    double rate = load * mb / (0.55 * STEPS * STEP_US / 1e6);
    all = calloc((size_t)(rate * secs * 1.3) + 100, sizeof *all);
    srand48(7);
    for (double t = 0; (t += -log(1 - drand48()) / rate) < secs; n++) {
        double s = 0;
        if (heavy) do s = .358 * pow(1 - drand48(), -1 / 1.5); while (s > mb / 4);
        else for (int i = 0; i < 4; i++) s -= .25 * log(1 - drand48());
        all[n] = (req){t, (uint32_t)(s * MEAN), drand48() < idle};
        if (all[n].size < STEPS) all[n].size = STEPS;
    }
    static pthread_t th[1500];
    pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, 512 << 10);
    from = hew_now_ns() + 100000000;
    int k = sizeof th / sizeof *th;
    for (int i = 0; i < k; i++) if (pthread_create(&th[i], &a, worker, 0)) abort();
    for (int i = 0; i < k; i++) pthread_join(th[i], 0);
    int done = served + ran_out + late + other + turned;
    printf("load %.2f %s: %d requests, served %d%% (small %d%%, big %d%%), turned away %d, ran out %d, "
           "late %d, other %d, most at once %d, pool back %s\n", load, heavy ? "uneven  " : "ordinary",
           done, 100 * served / done, 100 * small_ok / (small + !small), 100 * big_ok / (big + !big), turned, ran_out, late,
           other, most, hew_pool.left == hew_pool.n ? "whole" : "NOT WHOLE");
    return hew_pool.left != hew_pool.n || other;
}
