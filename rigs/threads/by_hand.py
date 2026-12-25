"""Put threads into the C that hewc writes for two benchmarks, by hand.

    python3 rigs/threads/by_hand.py DIR

DIR holds bt.c and kn.c, from hewc.py; bt_thr.c, kn_thr.c and bt_ar.c are
written there. Set THREADS to run the first two. It edits text, so it breaks when hewc's output changes.
"""
import os
import re
import sys

D = sys.argv[1]


def tls(s):
    n=0
    for a,b in (("static struct hew_job {","static __thread struct hew_job {"),
        ("static size_t hew_njobs, hew_maxjobs;","static __thread size_t hew_njobs, hew_maxjobs;"),
        ("static intptr_t hew_floor;","static __thread intptr_t hew_floor;"),
        ("static union T##_slot {","static __thread union T##_slot {"),
        ("static uint32_t T##_left;","static __thread uint32_t T##_left;")):
        n+=s.count(a); s=s.replace(a,b)
    return s,n


def put(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
# binary-trees: `churn`'s rounds shared out among threads that live to the end
s,_=tls(open(os.path.join(D, 'bt.c')).read())
s=put(s,'static uint64_t f4_churn(uint32_t p_depth, uint32_t p_times) {','static uint64_t churn_one(uint32_t p_depth, uint32_t p_times) {')
i=s.index('static uint64_t churn_one'); e=s.index('\n}\n',i)+3
s=s[:e]+'''
static int nthr; static pthread_barrier_t go_, done_;
static uint32_t j_depth, j_times; static _Alignas(64) struct { uint64_t v; char pad[56]; } part[64];
static uint32_t share(int k) { return j_times / nthr + ((uint32_t)k < j_times % nthr); }
static void *worker(void *p) {
    int k = (int)(intptr_t)p;
    hew_stack();
    for (;;) { pthread_barrier_wait(&go_); part[k].v = churn_one(j_depth, share(k)); pthread_barrier_wait(&done_); }
}
static uint64_t f4_churn(uint32_t d, uint32_t t) {
    if (nthr == 1 || t == 1) return churn_one(d, t);
    j_depth = d; j_times = t; pthread_barrier_wait(&go_);
    part[0].v = churn_one(d, share(0)); pthread_barrier_wait(&done_);
    uint64_t sum = 0; for (int k = 0; k < nthr; k++) sum += part[k].v; return sum;
}
'''+s[e:]
s=put(s,'int main(int argc, char **argv) {','''int main(int argc, char **argv) {
    nthr = atoi(getenv("THREADS")); pthread_barrier_init(&go_, 0, nthr); pthread_barrier_init(&done_, 0, nthr);
    for (int k = 1; k < nthr; k++) { pthread_t t; if (pthread_create(&t, 0, worker, (void *)(intptr_t)k)) hew_die("thread"); }''')
open(os.path.join(D, 'bt_thr.c'), 'w').write(s)
# k-nucleotide: the seven counts, longest first; each keeps what it writes
s,_=tls(open(os.path.join(D, 'kn.c')).read())
m=re.search(r'static bool (f\d+_io_write)\(const L1 \*a, uint32_t from, uint32_t to\) \{\n',s)
s=s[:m.start()]+'#include <pthread.h>\nstatic __thread char *say_; static __thread size_t said_;\n'+m[0]+'    if (say_) { if (said_ + (to - from) > 65536) hew_die("too much said"); memcpy(say_ + said_, a->at + from, to - from); said_ += to - from; return true; }\n'+s[m.end():]
calls=re.findall(r'    t_\d+ = (f\d+_(?:frequencies|occurrences)\([^;]*\));\n',s[s.index('static uint8_t f0_main'):])
assert len(calls)==7
j=s.index('static uint8_t f0_main'); body=s[j:]
for k,c in enumerate(calls): body=re.sub(r'    t_\d+ = '+re.escape(c)+';\n','    run_all(&v_cs_6, &v_q_26);\n' if k==0 else '',body)
cases=''.join('case %d: (void)%s; break; '%(k,c.replace('&v_cs_6','c_').replace('&v_q_26','q_')) for k,c in enumerate(calls))
s=s[:j]+'''static const L4 *c_, *q_; static _Atomic int next_ = 7; static char out_[7][65536]; static size_t len_[7];
static void *work(void *p) { (void)p; int k;
    while ((k = --next_) >= 0) { say_ = out_[k]; said_ = 0; switch (k) { %s } len_[k] = said_; say_ = 0; } return 0; }
static void run_all(const L4 *c, const L4 *q) { c_ = c; q_ = q; hew_seed(); int n = atoi(getenv("THREADS")); pthread_t t[64];
    for (int i = 1; i < n; i++) if (pthread_create(&t[i], 0, work, 0)) hew_die("thread");
    work(0); for (int i = 1; i < n; i++) pthread_join(t[i], 0);
    for (int k = 0; k < 7; k++) if (write(1, out_[k], len_[k]) != (ssize_t)len_[k]) hew_die("write"); }
'''%cases+body
open(os.path.join(D, 'kn_thr.c'), 'w').write(s)
# binary-trees again, on one thread, with its nodes in memory that goes all at once:
# nothing is freed, and each round starts where the last one did
s = open(os.path.join(D, 'bt.c')).read()
i = s.index('#ifdef HEW_POOL')
j = s.index('#endif\n', i) + 7
s = s[:i] + '''#include <sys/mman.h>
static char *ar_at, *ar_end;
static void ar_open(void) { size_t n = (size_t)1 << 30; ar_at = mmap(0, n, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0); if (ar_at == MAP_FAILED) hew_die("arena"); ar_end = ar_at + n; }
#define HEW_POOL_OF(T)
static inline void *hew_node(size_t size) { char *p = ar_at; if ((size_t)(ar_end - p) < size) hew_die("out of memory"); ar_at = p + size; return p; }
#define HEW_NODE(T) hew_node(sizeof(struct T##_node))
#define HEW_NODE_FREE(T, a) ((void)0)
''' + s[j:]
k = s.index('static uint64_t f4_churn(uint32_t p_depth, uint32_t p_times) {\n')
e = s.index('\n}\n', k)
c = put(s[k:e], 'S3_free(&t_5);', 't_5 = 0; ar_at = mark;', 2)
c = c.replace('    uint32_t t_1;\n', '    char *mark = ar_at;\n    uint32_t t_1;\n', 1)
s = s[:k] + c + s[e:]
s = put(s, 'int main(int argc, char **argv) {', 'int main(int argc, char **argv) { ar_open();')
open(os.path.join(D, 'bt_ar.c'), 'w').write(s)
