// The arena in hewc.py's RUNTIME, by itself: take, grow and give back at random with
// too little memory, and look for a block that is part of another. At the end
// everything is given back and must join into the one block it was cut from.
//     arena SEED STEPS, with rt.h the RUNTIME and HEW_MEMORY_MB set
#include "rt.h"
#define N 3000
typedef struct { unsigned char *p; size_t n; unsigned char b; } it;
static uint64_t x; static uint64_t r(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
static size_t sz(void) { uint64_t k = r() % 100; return k < 70 ? 1 + r() % 200 : k < 95 ? 1 + r() % 5000 : 1 + r() % 300000; }
static void ok(it *a) { for (size_t i = 0; i < a->n; i++) if (a->p[i] != a->b) { printf("OVERLAP\n"); abort(); } }
static unsigned long said_no, joined_ok;
static void churn(int steps, int depth) {
    static it all[4][N]; it *a = all[depth]; memset(a, 0, sizeof all[0]);
    for (int i = 0; i < steps; i++) {
        it *e = &a[r() % N];
        if (!e->p) { size_t n = sz(); unsigned char *p = hew_ask(n); if (!p) { said_no++; continue; } e->p = p; e->n = n; e->b = r(); memset(p, e->b, n); }
        else if (r() % 3 == 0) { ok(e); size_t n = e->n + sz(); unsigned char *p = hew_ask_regrow(e->p, e->n, n); if (!p) { said_no++; ok(e); continue; }
            e->p = p; size_t was = e->n; e->n = was; ok(e); e->n = n; memset(p, e->b, n); }
        else { ok(e); hew_put(e->p, e->n); e->p = 0; }
        if (depth < 3 && r() % 20000 == 0) { HEW_PASS churn(steps / 10, depth + 1); HEW_PASSED() }
    }
    for (int i = 0; i < N; i++) if (a[i].p) { ok(&a[i]); hew_put(a[i].p, a[i].n); a[i].p = 0; }
    if (depth == 0) { hew_join(); size_t whole = (size_t)(hew_end - hew_at); printf("no %lu, whole again %s\n", said_no, whole == (size_t)atol(getenv("HEW_MEMORY_MB")) << 20 ? "yes" : "NO"); }
}
int main(int c, char **v) { for (uint32_t c = 0; c < 200; c++) { size_t f; if (hew_class(hew_full(c), &f) != c || f != hew_full(c)) { printf("CLASS %u\n", c); return 1; } }
    x = 88172645463325252ull ^ strtoull(v[1], 0, 10) * 2654435769ull; churn(atoi(v[2]), 0); return 0; }
