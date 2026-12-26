// A server: a loop that accepts, a task for each request, and tasks that outlive them and hold
// what they share: connections to a pretend database, telemetry, and an audit on the disk.
//     server WORKERS RATE SECS DUE_MS KILL CLEAN TELE_US CONNS QUERY_US AUDIT
// Each request moves money in a transaction, growing a hew list as it goes. KILL in a hundred stop
// partway until their deadline. CLEAN 0 does not tell a holder that whoever had it has ended.
// TELE_US is how long a record of telemetry takes to send, and AUDIT the file to write.
#define main hew_main
#include "serve_hew.c"
#undef main
#include <sys/socket.h>
#include <sys/wait.h>
#include <sys/mman.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <fcntl.h>
#include <math.h>
#define MAXREQ 200000
#define DIE(x) do { if (x) { perror(#x); abort(); } } while (0)
typedef struct { uint32_t id, size, kill; } req;       // kill: 0 none, 1..3 where it spins
typedef struct { uint32_t id, status; } rep;
static int WORKERS, CONNS, QUERY_US, TELE_US; static bool CLEAN; static int64_t due_ns; static size_t door;
static pthread_condattr_t mono;
#define LOCK pthread_mutex_lock
#define UNLOCK pthread_mutex_unlock
// Wait, but not past the request's own deadline. False if that came first. Lock held.
static bool wait_due(pthread_cond_t *c, pthread_mutex_t *m) {
    int64_t d = atomic_load(&hew_due);
    if (!d) { pthread_cond_wait(c, m); return true; }
    struct timespec t = {d / 1000000000, d % 1000000000};
    return pthread_cond_timedwait(c, m, &t) != ETIMEDOUT;
}
static void late(void) { hew_die("interrupted: the deadline passed while waiting"); }

// ---- the pretend database: a thread at the far end of each connection's socket
enum { BEGIN, ADD, COMMIT, ROLLBACK };
typedef struct { int op; int64_t v; uint32_t id; } query;
static pthread_mutex_t db_lock = PTHREAD_MUTEX_INITIALIZER;
static int64_t db_sum; static int db_commits, db_rollbacks, db_nested; static uint8_t committed[MAXREQ];
static void *db_far(void *v) {
    int fd = (int)(intptr_t)v; query q; int64_t staged = 0; bool in = false;
    while (read(fd, &q, sizeof q) == sizeof q) {
        usleep(QUERY_US);
        LOCK(&db_lock);
        if (q.op == BEGIN) { db_nested += in; in = true; }
        if (q.op == ADD) staged += q.v;
        if (q.op == COMMIT) { db_sum += staged; staged = 0; in = false; db_commits++; committed[q.id] = 1; }
        if (q.op == ROLLBACK) { staged = 0; in = false; db_rollbacks++; }
        UNLOCK(&db_lock);
        DIE(write(fd, &q, sizeof q) != sizeof q);
    }
    return 0;
}
// ---- its holders, one a connection. A request has one to itself from `take` to `give`.
typedef struct holder { pthread_mutex_t m; pthread_cond_t ask, ans; int fd; query q; bool asked, answered, gone, in; struct holder *next; } holder;
static holder *holders, *idle; static pthread_mutex_t idle_m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t idle_c;
static __thread holder *mine;
static void give(holder *h) { LOCK(&idle_m); h->next = idle; idle = h; pthread_cond_signal(&idle_c); UNLOCK(&idle_m); }
static void far(holder *h, query q) { DIE(write(h->fd, &q, sizeof q) != sizeof q); DIE(read(h->fd, &q, sizeof q) != sizeof q);
    if (q.op == BEGIN) h->in = true; if (q.op == COMMIT || q.op == ROLLBACK) h->in = false; }
static void *holder_run(void *v) {
    holder *h = v;
    LOCK(&h->m);
    for (;;) {
        while (!h->asked && !h->gone) pthread_cond_wait(&h->ask, &h->m);
        if (h->asked) { query q = h->q; h->asked = false; UNLOCK(&h->m); far(h, q); LOCK(&h->m);
                        h->answered = true; pthread_cond_signal(&h->ans); }
        if (h->gone) {                         // whoever had this has ended, whatever it was doing
            h->gone = h->asked = h->answered = false;
            if (h->in && CLEAN) { UNLOCK(&h->m); far(h, (query){ROLLBACK}); LOCK(&h->m); }
            UNLOCK(&h->m); give(h); LOCK(&h->m);
        }
    }
}
static void take(void) {
    LOCK(&idle_m);
    while (!idle) if (!wait_due(&idle_c, &idle_m) && !idle) { pthread_cond_signal(&idle_c); UNLOCK(&idle_m); late(); }
    holder *h = idle; idle = h->next; UNLOCK(&idle_m); mine = h;
}
static void let_go(void) { if (!mine) return; LOCK(&mine->m); mine->gone = true; pthread_cond_signal(&mine->ask); UNLOCK(&mine->m); mine = 0; }
static void ask(int op, int64_t v, uint32_t id) {
    holder *h = mine; LOCK(&h->m);
    h->q = (query){op, v, id}; h->asked = true; h->answered = false; pthread_cond_signal(&h->ask);
    while (!h->answered) if (!wait_due(&h->ans, &h->m) && !h->answered) { UNLOCK(&h->m); late(); }
    UNLOCK(&h->m);
}
// ---- telemetry: never waits, drops when full, and counts it
typedef struct { uint32_t id; int status; } note;
#define TELE 1024
static note tq[TELE]; static uint32_t t_in, t_out; static long t_drop, t_wrote; static pthread_mutex_t t_m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t t_c;
static void tell(note n) { LOCK(&t_m); if (t_in - t_out == TELE) t_drop++; else { tq[t_in++ % TELE] = n; pthread_cond_signal(&t_c); } UNLOCK(&t_m); }
static void *t_run(void *v) { LOCK(&t_m); for (;;) { while (t_in == t_out) pthread_cond_wait(&t_c, &t_m);
    t_out++; UNLOCK(&t_m); if (TELE_US) usleep(TELE_US); LOCK(&t_m); t_wrote++; } }
// ---- audit: on the disk before it answers, many to a sync
#define AUD 4096
typedef struct { uint32_t id; int what; } line;
static line aq[AUD]; static uint64_t a_in, a_out, a_safe; static pthread_mutex_t a_m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t a_c, a_done; static int a_fd; static _Atomic int a_syncs;
static bool audit(uint32_t id, int what, bool can_die) {
    LOCK(&a_m);
    if (a_in - a_out == AUD) { UNLOCK(&a_m); return false; }
    uint64_t at = a_in++; aq[at % AUD] = (line){id, what}; pthread_cond_signal(&a_c);
    while (a_safe <= at) { if (!can_die) pthread_cond_wait(&a_done, &a_m); else if (!wait_due(&a_done, &a_m) && a_safe <= at) { UNLOCK(&a_m); late(); } }
    UNLOCK(&a_m); return true;
}
static void *a_run(void *v) {
    static line b[AUD]; LOCK(&a_m);
    for (;;) {
        while (a_in == a_out) pthread_cond_wait(&a_c, &a_m);
        uint64_t to = a_in; int n = 0; for (uint64_t i = a_out; i < to; i++) b[n++] = aq[i % AUD];
        UNLOCK(&a_m);
        DIE(write(a_fd, b, n * sizeof *b) != (ssize_t)(n * sizeof *b)); DIE(fdatasync(a_fd));
        LOCK(&a_m); a_out = a_safe = to; a_syncs++; pthread_cond_broadcast(&a_done);
    }
}
// ---- a request
static void maybe_spin(req *q, uint32_t at) { if (q->kill == at) SPIN(4294967295u); }
static __thread bool refused, did;
static void handle(void *v) {
    req *q = v; L0 xs = {0};
    GROW(&xs, q->size / 2); maybe_spin(q, 1);
    take(); ask(BEGIN, 0, q->id); ask(ADD, -(int64_t)q->id - 1, q->id);
    GROW(&xs, q->size / 2); maybe_spin(q, 2);
    ask(ADD, (int64_t)q->id + 1, q->id);
    if (!audit(q->id, 1, true)) { refused = true; return; }
    ask(COMMIT, 0, q->id); did = true; let_go();
    maybe_spin(q, 3);
}
typedef struct { int fd; int64_t at; } conn;
#define WAITING 256
static conn cq[WAITING]; static uint32_t c_in, c_out; static pthread_mutex_t c_m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t c_c;
static _Atomic bool shut_; static _Atomic long ok, no_mem, too_late, turned, full, other, sent_tele; static _Atomic int busy, most; static uint8_t answered[MAXREQ];
static void reply(int fd, uint32_t id, int s) { rep r = {id, s}; if (send(fd, &r, sizeof r, MSG_NOSIGNAL) < 0) {} close(fd); }
static void *worker(void *v) {
    hew_stack(); hew_watch();
    for (;;) {
        LOCK(&c_m); while (c_in == c_out) pthread_cond_wait(&c_c, &c_m);
        conn c = cq[c_out++ % WAITING]; UNLOCK(&c_m);
        req q; if (recv(c.fd, &q, sizeof q, MSG_WAITALL) != sizeof q) { close(c.fd); continue; }
        int b = ++busy; if (b > most) most = b;
        refused = did = false;
        const char *why = hew_task(handle, &q, c.at + due_ns, 0);
        atomic_store(&hew_stop, 0);
        let_go();
        int s = !why && !refused ? 200 : why && !strcmp(why, "out of memory") ? 503 : why && !strncmp(why, "interrupted", 11) ? 504 : refused ? 503 : 500;
        if (s == 200) { ok++; answered[q.id] = 1; } else if (s == 504) { too_late++; answered[q.id] = 2; } else if (s == 503) { no_mem++; shut_ = true; answered[q.id] = 3; } else other++;
        sent_tele++; tell((note){q.id, s});
        if (s != 200) while (!audit(q.id, 2, false)) usleep(1000);   // the record of how it ended outlives it
        reply(c.fd, q.id, s); busy--;
    }
}
static int lfd, stop_p[2];
static void *accepter(void *v) {
    for (;;) {
        int fd = accept(lfd, 0, 0); if (fd < 0) return 0;
        if (shut_ && hew_pool.left >= door) shut_ = false;
        if (shut_) { turned++; req q; recv(fd, &q, sizeof q, MSG_WAITALL); reply(fd, q.id, 503); continue; }
        LOCK(&c_m); bool f = c_in - c_out == WAITING; if (!f) { cq[c_in++ % WAITING] = (conn){fd, hew_now_ns()}; pthread_cond_signal(&c_c); } UNLOCK(&c_m);
        if (f) { full++; req q; recv(fd, &q, sizeof q, MSG_WAITALL); reply(fd, q.id, 503); }
    }
}
// ---- the client, another process
static struct sockaddr_in where; static double RATE, SECS; static int KILL; static req *all; static double *at; static float *took; static int n; static _Atomic int nxt, got[600], lost; static int64_t t0;
static void *client(void *v) {
    for (int i; (i = nxt++) < n;) {
        int64_t w = t0 + (int64_t)(at[i] * 1e9) - hew_now_ns(); if (w > 0) nanosleep(&(struct timespec){w / 1000000000, w % 1000000000}, 0);
        int fd = socket(AF_INET, SOCK_STREAM, 0); rep r;
        if (connect(fd, (void *)&where, sizeof where) || send(fd, &all[i], sizeof *all, MSG_NOSIGNAL) < 0 || recv(fd, &r, sizeof r, MSG_WAITALL) != sizeof r || r.id != all[i].id) lost++;
        else { got[r.status]++; took[i] = r.status == 200 ? (hew_now_ns() - t0 - (int64_t)(at[i] * 1e9)) / 1e6 : -1; }
        close(fd);
    }
    return 0;
}
static int cmp(const void *a, const void *b) { float x = *(float *)a, y = *(float *)b; return (x > y) - (x < y); }
int main(int c, char **v) {
    WORKERS = atoi(v[1]); RATE = atof(v[2]); SECS = atof(v[3]); due_ns = atoll(v[4]) * 1000000; KILL = atoi(v[5]); CLEAN = atoi(v[6]); TELE_US = atoi(v[7]); CONNS = atoi(v[8]); QUERY_US = atoi(v[9]);
    int one = 1; lfd = socket(AF_INET, SOCK_STREAM, 0); setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    where = (struct sockaddr_in){.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)}; socklen_t l = sizeof where;
    DIE(bind(lfd, (void *)&where, l)); DIE(getsockname(lfd, (void *)&where, &l)); DIE(listen(lfd, 1024));
    srand48(7); all = calloc(MAXREQ, sizeof *all); at = calloc(MAXREQ, sizeof *at);
    took = mmap(0, MAXREQ * sizeof *took, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    for (double t = 0; (t += -log(1 - drand48()) / RATE) < SECS && n < MAXREQ; n++) {
        double s = 0; for (int i = 0; i < 4; i++) s -= .25 * log(1 - drand48());
        at[n] = t; all[n] = (req){n, (uint32_t)(s * (256 << 10)) + 10, drand48() * 100 < KILL ? 1 + (uint32_t)(drand48() * 3) : 0};
    }
    pid_t p = fork(); pthread_attr_t sm; pthread_attr_init(&sm); pthread_attr_setstacksize(&sm, 512 << 10);
    if (!p) {
        close(lfd); usleep(300000); t0 = hew_now_ns(); static pthread_t th[1500];
        for (int i = 0; i < 1500; i++) DIE(pthread_create(&th[i], &sm, client, 0)); for (int i = 0; i < 1500; i++) pthread_join(th[i], 0);
        int k = 0; for (int i = 0; i < n; i++) if (took[i] > 0) took[k++] = took[i]; qsort(took, k, sizeof *took, cmp);
        printf("  client: %d sent, 200 %d (%.0f%%), 503 %d, 504 %d, 500 %d, lost %d; of the served, middle %.0f ms, 99th %.0f ms\n", n, got[200], 100. * got[200] / n, got[503], got[504], got[500], lost, k ? took[k / 2] : 0, k ? took[k * 99 / 100] : 0);
        fflush(stdout); _exit(lost != 0);
    }
    door = hew_pool.n / 10; size_t whole = hew_pool.left;
    pthread_condattr_init(&mono); pthread_condattr_setclock(&mono, CLOCK_MONOTONIC);
    pthread_cond_t *cs[] = {&idle_c, &t_c, &a_c, &a_done, &c_c}; for (int i = 0; i < 5; i++) pthread_cond_init(cs[i], &mono);
    a_fd = open(v[10], O_CREAT | O_TRUNC | O_WRONLY, 0600); DIE(a_fd < 0);
    pthread_t t; holders = calloc(CONNS, sizeof *holders);
    for (int i = 0; i < CONNS; i++) { int s[2]; DIE(socketpair(AF_UNIX, SOCK_STREAM, 0, s)); holder *h = &holders[i]; h->fd = s[0]; pthread_mutex_init(&h->m, 0); pthread_cond_init(&h->ask, &mono); pthread_cond_init(&h->ans, &mono);
        DIE(pthread_create(&t, &sm, db_far, (void *)(intptr_t)s[1])); give(h); DIE(pthread_create(&t, &sm, holder_run, h)); }
    DIE(pthread_create(&t, &sm, t_run, 0)); DIE(pthread_create(&t, &sm, a_run, 0));
    for (int i = 0; i < WORKERS; i++) DIE(pthread_create(&t, &sm, worker, 0));
    DIE(pthread_create(&t, &sm, accepter, 0));
    int st; waitpid(p, &st, 0); usleep(300000);
    for (int i = 0; i < 400; i++) { LOCK(&t_m); bool e = t_wrote + t_drop == sent_tele; UNLOCK(&t_m); if (e) break; usleep(10000); }
    int free_ = 0; LOCK(&idle_m); for (holder *h = idle; h; h = h->next) free_++; UNLOCK(&idle_m);
    static uint8_t intent[MAXREQ], ended[MAXREQ]; int fd = open(v[10], O_RDONLY); line x; while (read(fd, &x, sizeof x) == sizeof x) (x.what == 1 ? intent : ended)[x.id] = 1;
    int unaudited = 0, false_ok = 0, late_did = 0, lost_end = 0, false_no = 0;
    for (int i = 0; i < n; i++) { unaudited += committed[i] && !intent[i]; false_ok += answered[i] == 1 && !committed[i]; late_did += answered[i] == 2 && committed[i]; false_no += answered[i] == 3 && committed[i]; lost_end += answered[i] > 1 && !ended[i]; }
    LOCK(&t_m); LOCK(&db_lock);
    printf("  server: ok %ld, out of memory %ld, late %ld, door %ld, queue full %ld, other %ld; at once %d\n", ok, no_mem, too_late, turned, full, other, most);
    printf("  money that appeared or vanished %ld, commits %d, rollbacks %d, begun inside another %d\n", db_sum, db_commits, db_rollbacks, db_nested);
    printf("  committed unaudited %d, said yes and was not %d, endings unaudited %d; said late but had committed %d; syncs %d\n", unaudited, false_ok, lost_end, late_did, a_syncs);
    printf("  telemetry: %ld wrote + %ld dropped of %ld; connections free %d of %d; pool %s\n", t_wrote, t_drop, sent_tele, free_, CONNS, hew_pool.left == whole ? "whole" : "NOT WHOLE");
    bool bad = db_sum || unaudited || false_ok || false_no || lost_end || db_nested || other || t_wrote + t_drop != sent_tele || free_ != CONNS || hew_pool.left != whole || st;
    printf("  %s\n", bad ? "BROKEN" : "all as it should be"); fflush(stdout); _exit(bad);
}
