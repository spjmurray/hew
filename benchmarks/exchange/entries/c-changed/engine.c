// Matching engine for one stock. See SPEC.md and CHANGE.md.
//
// - orders: a pool of 24-byte records, linked into a FIFO per price level.
// - icebergs: what an iceberg shows, hides and may show is in a record of its own,
//   so that other orders do not pay for it.
// - ids:    linear-probing hash table of (hash32, order index), seeded at random.
// - prices: one B+tree per side; keys are arranged so the best price is the largest key.
// - input is decoded in small batches so that memory can be prefetched.
#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;

#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)
#define prefetch(p) __builtin_prefetch((const void *)(p), 1)

static _Noreturn __attribute__((cold, noinline)) void die(const char *why) {
    fprintf(stderr, "engine: %s\n", why);
    _exit(1);
}

// ---------------------------------------------------------------- memory

#define HUGE_FROM ((size_t)16 << 20)

static void *map_new(size_t bytes) {
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) die("out of memory");
    if (bytes >= HUGE_FROM) madvise(p, bytes, MADV_HUGEPAGE);
    return p;
}

// A growing array of fixed-size records with a free list. Index 0 is never used.
typedef struct {
    u8 *base;
    size_t bytes; // mapped
    u64 cap;      // records mapped
    u64 used;     // records ever handed out, including record 0
    u32 free;     // head of the free list, linked through each record's first u32
} Pool;

static __attribute__((noinline)) void pool_grow(Pool *p, size_t rec) {
    size_t want = p->bytes ? p->bytes + p->bytes / 2 : 65536;
    want = (want + 4095) & ~(size_t)4095;
    if (!p->base) {
        p->base = map_new(want);
        p->used = 1;
    } else {
        void *q = mremap(p->base, p->bytes, want, MREMAP_MAYMOVE);
        if (q == MAP_FAILED) die("out of memory");
        p->base = q;
        if (want >= HUGE_FROM) madvise(q, want, MADV_HUGEPAGE);
    }
    p->bytes = want;
    p->cap = want / rec;
}

static inline u32 pool_get(Pool *p, size_t rec, u64 max) {
    u32 i = p->free;
    if (i) {
        memcpy(&p->free, p->base + i * rec, 4);
        return i;
    }
    if (unlikely(p->used >= p->cap)) pool_grow(p, rec);
    if (unlikely(p->used > max)) die("too many records");
    return (u32)p->used++;
}

static inline void pool_put(Pool *p, size_t rec, u32 i) {
    memcpy(p->base + i * rec, &p->free, 4);
    p->free = i;
}

// ---------------------------------------------------------------- output

#define OUT_SIZE 65536
static char out_buf[OUT_SIZE + 256];
static char *out_p = out_buf;

static __attribute__((noinline)) void out_flush(void) {
    char *p = out_buf;
    while (p < out_p) {
        ssize_t n = write(1, p, (size_t)(out_p - p));
        if (n < 0) {
            if (errno == EINTR) continue;
            die("cannot write output");
        }
        p += n;
    }
    out_p = out_buf;
}

static inline void out_line_end(void) {
    *out_p++ = '\n';
    if (unlikely(out_p >= out_buf + OUT_SIZE)) out_flush();
}

// The eight decimal digits of v < 10^8, one per byte, first digit in the low byte.
static inline u64 digits8(u32 v) {
    u64 x = (u64)(v / 10000) | (u64)(v % 10000) << 32;
    u64 h = ((x * 10486) >> 20) & 0x0000007F0000007Full; // x / 100 in each half
    x = h | (x - h * 100) << 16;
    h = ((x * 103) >> 10) & 0x000F000F000F000Full; // x / 10 in each quarter
    return h | (x - h * 10) << 8;
}

#define ASCII0 0x3030303030303030ull

// Both of these may write up to eight bytes past what they return.
static inline char *put_8(char *p, u32 v) { // exactly eight digits
    u64 x = digits8(v) | ASCII0;
    memcpy(p, &x, 8);
    return p + 8;
}

static inline char *put_head(char *p, u32 v) { // v < 10^8, no leading zeros
    u64 x = digits8(v);
    int skip = __builtin_ctzll(x | (u64)1 << 56) >> 3;
    x = (x | ASCII0) >> (8 * skip);
    memcpy(p, &x, 8);
    return p + 8 - skip;
}

static inline char *put_u64(char *p, u64 v) {
    if (v < 100000000) return put_head(p, (u32)v);
    u64 hi = v / 100000000;
    u32 lo = (u32)(v % 100000000);
    if (hi < 100000000) {
        p = put_head(p, (u32)hi);
    } else {
        p = put_head(p, (u32)(hi / 100000000));
        p = put_8(p, (u32)(hi % 100000000));
    }
    return put_8(p, lo);
}

static inline char *put_u32(char *p, u32 v) { return put_u64(p, v); }

static void reject(u64 id, const char *why) {
    char *p = out_p;
    *p++ = 'R';
    *p++ = ' ';
    p = put_u64(p, id);
    *p++ = ' ';
    while (*why) *p++ = *why++;
    out_p = p;
    out_line_end();
}

// ---------------------------------------------------------------- orders and levels

typedef struct {
    u32 next; // must be first: also the free-list link
    u32 prev;
    u64 id;
    u32 qty; // what is left; for an iceberg, the index of its Ice record instead
    u32 lvl; // level index * 4 + (iceberg ? ICEBERG : 0) + side
} Order;

#define ICEBERG 2u
#define MAX_LEVELS (((u64)1 << 30) - 1)

typedef struct {
    u32 qty; // shown now, never 0. Must be first: also the free-list link
    u32 hidden;
    u32 show; // the most it shows at once
} Ice;

typedef struct {
    u32 price; // must be first: also the free-list link
    u32 head, tail;
    u32 count;
    u64 qty;    // shown
    u64 hidden;
} Level;

_Static_assert(sizeof(Order) == 24 && sizeof(Level) == 32 && sizeof(Ice) == 12, "layout");

static Pool order_pool, level_pool, node_pool, ice_pool;
#define ICE(i) ((Ice *)(void *)ice_pool.base + (i))
#define ORD(i) ((Order *)(void *)order_pool.base + (i))
#define LVL(i) ((Level *)(void *)level_pool.base + (i))

// ---------------------------------------------------------------- id table

static u64 seed[3];
static u64 *tab;    // hash32 << 32 | order index; 0 is empty
static u64 tab_mask;
static int tab_shift; // slot = hash32 >> tab_shift
static u64 tab_count, tab_max;

static inline u32 hash_id(u64 id) {
    u128 m = (u128)(id ^ seed[0]) * seed[1];
    u64 x = (u64)m ^ (u64)(m >> 64);
    m = (u128)(x ^ seed[2]) * 0x9E3779B97F4A7C15ull;
    return (u32)((u64)(m >> 64) ^ (u64)m);
}

static void tab_init(void) {
    if (getrandom(seed, sizeof seed, GRND_NONBLOCK) != (ssize_t)sizeof seed) {
        struct timespec ts;
        clock_gettime(CLOCK_REALTIME, &ts);
        seed[0] = (u64)ts.tv_nsec * 0xD6E8FEB86659FD93ull ^ (u64)(uintptr_t)&ts;
        seed[1] = seed[0] * 0xA0761D6478BD642Full ^ (u64)ts.tv_sec;
        seed[2] = seed[1] * 0xE7037ED1A0B428DBull;
    }
    seed[1] |= 1;
    int bits = 12;
    tab = map_new((size_t)8 << bits);
    tab_mask = ((u64)1 << bits) - 1;
    tab_shift = 32 - bits;
    tab_max = ((u64)3 << bits) / 4;
}

static __attribute__((noinline)) void tab_grow(void) {
    u64 n = tab_mask + 1;
    if (tab_shift == 0) die("too many open orders");
    u64 *old = tab, *nt = map_new(n * 16);
    u64 mask = n * 2 - 1;
    int shift = tab_shift - 1;
    const u64 chunk = (4u << 20) / 8; // give the old table back as it is used up
    for (u64 a = 0; a < n; a += chunk) {
        u64 e = a + chunk < n ? a + chunk : n;
        for (u64 i = a; i < e; i++) {
            u64 s = old[i];
            if (!s) continue;
            u64 j = (s >> 32) >> shift;
            while (nt[j]) j = (j + 1) & mask;
            nt[j] = s;
        }
        munmap(old + a, (e - a) * 8);
    }
    tab = nt;
    tab_mask = mask;
    tab_shift = shift;
    tab_max = n * 2 / 4 * 3;
}

static inline u32 tab_find(u32 h, u64 id) {
    u64 j = h >> tab_shift;
    for (;;) {
        u64 s = tab[j];
        if (!s) return 0;
        if ((u32)(s >> 32) == h && likely(ORD((u32)s)->id == id)) return (u32)s;
        j = (j + 1) & tab_mask;
    }
}

static inline void tab_insert(u32 h, u32 o) {
    if (unlikely(tab_count >= tab_max)) tab_grow();
    tab_count++;
    u64 j = h >> tab_shift;
    while (tab[j]) j = (j + 1) & tab_mask;
    tab[j] = (u64)h << 32 | o;
}

static inline void tab_erase(u32 h, u32 o) {
    u64 want = (u64)h << 32 | o, mask = tab_mask;
    u64 j = h >> tab_shift;
    while (tab[j] != want) j = (j + 1) & mask;
    tab_count--;
    u64 i = j;
    for (;;) {
        i = (i + 1) & mask;
        u64 s = tab[i];
        if (!s) break;
        u64 home = (s >> 32) >> tab_shift;
        if (((i - home) & mask) >= ((i - j) & mask)) {
            tab[j] = s;
            j = i;
        }
    }
    tab[j] = 0;
}

// ---------------------------------------------------------------- price tree
//
// Leaves map key -> level. Inner nodes map a lower bound -> child; the bound of
// child 0 is not relied on. Unused keys are kept at 0xFFFFFFFF so that a search
// can look at the whole array. Inner nodes always have at least two children.

#define N 63
#define NMIN 16
#define NMERGE 48
#define MAXH 16

typedef struct {
    u32 k[N + 1]; // k[N] is always 0xFFFFFFFF
    u32 v[N];
    u32 n;
} Node;
_Static_assert(sizeof(Node) == 512, "node layout");

#define NODE(i) ((Node *)(void *)node_pool.base + (i))

typedef struct {
    u32 root;
    int height; // inner levels above the leaves
    u32 best;   // level at the best price, 0 if none
    u64 total;  // quantity of all its orders, shown and hidden
} Tree;

static Tree tree[2]; // buys, sells

static inline u32 key_of(u32 side, u32 price) { return side ? ~price : price; }

static u32 node_new(void) {
    u32 i = pool_get(&node_pool, sizeof(Node), UINT32_MAX);
    Node *x = NODE(i);
    memset(x->k, 0xFF, sizeof x->k);
    x->n = 0;
    return i;
}

static inline u32 rank_lt(const Node *x, u32 key) {
    u32 c = 0;
    for (int i = 0; i < N + 1; i++) c += x->k[i] < key;
    return c;
}

static inline u32 child_pos(const Node *x, u32 key) {
    u32 c = 0;
    for (int i = 0; i < N + 1; i++) c += x->k[i] <= key;
    if (c > x->n) c = x->n;
    return c ? c - 1 : 0;
}

static inline void node_insert(Node *x, u32 pos, u32 key, u32 val) {
    memmove(x->k + pos + 1, x->k + pos, (x->n - pos) * 4);
    memmove(x->v + pos + 1, x->v + pos, (x->n - pos) * 4);
    x->k[pos] = key;
    x->v[pos] = val;
    x->n++;
}

static inline void node_remove(Node *x, u32 pos) {
    u32 n = --x->n;
    memmove(x->k + pos, x->k + pos + 1, (n - pos) * 4);
    memmove(x->v + pos, x->v + pos + 1, (n - pos) * 4);
    x->k[n] = UINT32_MAX;
}

// Move the entries of a from `at` on into the empty node b.
static void node_cut(Node *a, Node *b, u32 at) {
    u32 m = a->n - at;
    memcpy(b->k, a->k + at, m * 4);
    memcpy(b->v, a->v + at, m * 4);
    b->n = m;
    memset(a->k + at, 0xFF, m * 4);
    a->n = at;
}

// Find the level for a key, or make it.
static u32 tree_level(Tree *t, u32 key, u32 price) {
    u32 path[MAXH], pos[MAXH];
    if (unlikely(!t->root)) t->root = node_new();
    u32 cur = t->root;
    int h = t->height;
    for (int d = 0; d < h; d++) {
        Node *x = NODE(cur);
        u32 p = child_pos(x, key);
        path[d] = cur;
        pos[d] = p;
        cur = x->v[p];
    }
    Node *x = NODE(cur);
    u32 p = rank_lt(x, key);
    if (p < x->n && x->k[p] == key) return x->v[p];

    u32 l = pool_get(&level_pool, sizeof(Level), MAX_LEVELS);
    *LVL(l) = (Level){.price = price};
    if (likely(x->n < N)) {
        node_insert(x, p, key, l);
        return l;
    }
    // Split the leaf. Runs of rising or falling prices leave full nodes behind.
    u32 right = node_new();
    x = NODE(cur);
    Node *r = NODE(right);
    u32 at = p == N ? N : p == 0 ? 0 : N / 2;
    node_cut(x, r, at);
    if (p > at || at == N) node_insert(r, p - at, key, l);
    else node_insert(x, p, key, l);
    u32 sep = r->k[0];
    for (int d = h - 1; d >= 0; d--) {
        cur = path[d];
        p = pos[d] + 1;
        x = NODE(cur);
        if (x->n < N) {
            node_insert(x, p, sep, right);
            return l;
        }
        u32 nr = node_new();
        x = NODE(cur);
        r = NODE(nr);
        at = p == N ? N - 1 : N / 2;
        node_cut(x, r, at);
        if (p > at) node_insert(r, p - at, sep, right);
        else node_insert(x, p, sep, right);
        sep = r->k[0];
        right = nr;
    }
    if (h + 1 >= MAXH) die("price tree too deep");
    u32 nr = node_new();
    x = NODE(nr);
    node_insert(x, 0, 0, t->root);
    node_insert(x, 1, sep, right);
    t->root = nr;
    t->height = h + 1;
    return l;
}

// Children i and i+1 of parent: join them, or share their entries out evenly.
static void node_balance(Node *par, u32 i, int inner) {
    u32 li = par->v[i], ri = par->v[i + 1];
    Node *a = NODE(li), *b = NODE(ri);
    if (inner) b->k[0] = par->k[i + 1];
    u32 sum = a->n + b->n;
    if (sum <= NMERGE) {
        memcpy(a->k + a->n, b->k, b->n * 4);
        memcpy(a->v + a->n, b->v, b->n * 4);
        a->n = sum;
        node_remove(par, i + 1);
        pool_put(&node_pool, sizeof(Node), ri);
        return;
    }
    u32 k[2 * N], v[2 * N], an = sum / 2, bn = sum - an;
    memcpy(k, a->k, a->n * 4);
    memcpy(v, a->v, a->n * 4);
    memcpy(k + a->n, b->k, b->n * 4);
    memcpy(v + a->n, b->v, b->n * 4);
    memset(a->k, 0xFF, sizeof a->k);
    memset(b->k, 0xFF, sizeof b->k);
    memcpy(a->k, k, an * 4);
    memcpy(a->v, v, an * 4);
    memcpy(b->k, k + an, bn * 4);
    memcpy(b->v, v + an, bn * 4);
    a->n = an;
    b->n = bn;
    par->k[i + 1] = b->k[0];
}

static u32 tree_best(const Tree *t) {
    if (!t->root) return 0;
    u32 cur = t->root;
    for (int d = t->height; d > 0; d--) cur = NODE(cur)->v[NODE(cur)->n - 1];
    const Node *x = NODE(cur);
    return x->n ? x->v[x->n - 1] : 0;
}

// Remove an empty level.
static __attribute__((noinline)) void tree_remove(u32 side, u32 l) {
    Tree *t = &tree[side];
    u32 key = key_of(side, LVL(l)->price);
    u32 path[MAXH], pos[MAXH];
    u32 cur = t->root;
    int h = t->height;
    for (int d = 0; d < h; d++) {
        Node *x = NODE(cur);
        path[d] = cur;
        pos[d] = child_pos(x, key);
        cur = x->v[pos[d]];
    }
    Node *x = NODE(cur);
    node_remove(x, rank_lt(x, key));
    for (int d = h - 1; d >= 0 && x->n < NMIN; d--) {
        Node *par = NODE(path[d]);
        u32 i = pos[d];
        node_balance(par, i ? i - 1 : 0, d != h - 1);
        x = par;
    }
    if (t->height && NODE(t->root)->n == 1) {
        u32 old = t->root;
        t->root = NODE(old)->v[0];
        t->height--;
        pool_put(&node_pool, sizeof(Node), old);
    }
    pool_put(&level_pool, sizeof(Level), l);
    if (t->best == l) t->best = tree_best(t);
}

// ---------------------------------------------------------------- matching

static u64 limit, trades, volume, value;

static inline void add_sat(u64 *t, u64 x) {
    if (unlikely(__builtin_add_overflow(*t, x, t))) *t = UINT64_MAX;
}

static inline void list_append(Level *L, u32 o, Order *O) {
    O->prev = L->tail;
    O->next = 0;
    if (L->tail) ORD(L->tail)->next = o;
    else L->head = o;
    L->tail = o;
}

static inline void list_unlink(Level *L, const Order *O) {
    if (O->prev) ORD(O->prev)->next = O->next;
    else L->head = O->next;
    if (O->next) ORD(O->next)->prev = O->prev;
    else L->tail = O->prev;
}

static inline u32 min32(u32 a, u32 b) { return a < b ? a : b; }

// Give back an order's records.
static inline void order_free(u32 o) {
    const Order *O = ORD(o);
    if (O->lvl & ICEBERG) pool_put(&ice_pool, sizeof(Ice), O->qty);
    pool_put(&order_pool, sizeof(Order), o);
}

// Do the orders under a node whose keys are at least `key` have *need between them?
// Goes from the best price down, taking what it finds from *need. Returns 1 if they
// do, 0 if there may be more to find, and -1 if it has come to a worse price.
static int gather(u32 node, int height, u32 key, u64 *need) {
    const Node *x = NODE(node);
    for (u32 i = x->n; i-- > 0;) {
        if (height) {
            int r = gather(x->v[i], height - 1, key, need);
            if (r) return r;
            continue;
        }
        if (x->k[i] < key) return -1;
        if (i >= 12) prefetch(LVL(x->v[i - 12]));
        const Level *L = LVL(x->v[i]);
        u64 has = L->qty + L->hidden;
        if (has >= *need) return 1;
        *need -= has;
    }
    return 0;
}

// Could an incoming order trade in full?
static int can_fill(u32 side, u32 price, u32 qty) {
    const Tree *t = &tree[side ^ 1];
    if (t->total < qty) return 0;
    const Level *L = LVL(t->best); // there is one, as the total is not 0
    if (side ? L->price < price : L->price > price) return 0;
    if (L->qty + L->hidden >= qty) return 1;
    u64 need = qty;
    return gather(t->root, t->height, key_of(side ^ 1, price), &need) > 0;
}

// Trade an incoming order; returns what is left of it.
static u32 trade(u32 side, u64 id, u32 price, u32 qty) {
    Tree *t = &tree[side ^ 1];
    char idtext[32];
    size_t idlen = 0;
    while (t->best) {
        u32 l = t->best;
        Level *L = LVL(l);
        u32 at = L->price;
        if (side ? at < price : at > price) break;
        if (!idlen) {
            idtext[0] = 'T';
            idtext[1] = ' ';
            char *e = put_u64(idtext + 2, id);
            *e++ = ' ';
            idlen = (size_t)(e - idtext);
        }
        char ptext[24];
        ptext[0] = ' ';
        char *pe = put_u32(ptext + 1, at);
        *pe++ = ' ';
        size_t plen = (size_t)(pe - ptext);

        u32 o = L->head;
        u64 level_done = 0, uncovered = 0;
        while (o && qty) {
            Order *O = ORD(o);
            Ice *I = O->lvl & ICEBERG ? ICE(O->qty) : NULL;
            u32 *has = I ? &I->qty : &O->qty;
            u32 q = min32(*has, qty);
            char *p = out_p;
            memcpy(p, idtext, sizeof idtext);
            p = put_u64(p + idlen, O->id);
            memcpy(p, ptext, 16);
            p = put_u32(p + plen, q);
            out_p = p;
            out_line_end();
            trades++;
            add_sat(&volume, q);
            add_sat(&value, (u64)q * at);
            level_done += q;
            qty -= q;
            if (q < *has) {
                *has -= q;
                break;
            }
            u32 nx = O->next;
            if (I && I->hidden) { // show more, and go to the back
                I->qty = min32(I->show, I->hidden);
                I->hidden -= I->qty;
                uncovered += I->qty;
                if (nx) {
                    // The prev of the order now in front is put right at the end.
                    list_append(L, o, O);
                    o = nx;
                }
                continue;
            }
            if (nx) {
                Order *X = ORD(nx);
                prefetch(ORD(X->next));
                prefetch(&tab[hash_id(X->id) >> tab_shift]);
            }
            tab_erase(hash_id(O->id), o);
            order_free(o);
            L->count--;
            o = nx;
        }
        L->head = o;
        L->qty = L->qty + uncovered - level_done;
        L->hidden -= uncovered;
        t->total -= level_done;
        if (o) {
            ORD(o)->prev = 0;
            break; // the incoming order is filled
        }
        tree_remove(side ^ 1, l);
        if (!qty) break;
    }
    return qty;
}

// Put an order, whose id is set, at the back of its price with `left` to trade.
// If it is an iceberg, ice is its record, with show set; if not, 0.
static inline void rest(u32 side, u32 price, u32 o, u32 left, u32 ice) {
    Tree *t = &tree[side];
    u32 l = t->best;
    if (!l || LVL(l)->price != price) {
        l = tree_level(t, key_of(side, price), price);
        if (!t->best || key_of(side, price) > key_of(side, LVL(t->best)->price)) t->best = l;
    }
    Level *L = LVL(l);
    Order *O = ORD(o);
    O->lvl = l << 2 | side;
    list_append(L, o, O);
    L->count++;
    t->total += left;
    if (ice) {
        Ice *I = ICE(ice);
        I->qty = min32(I->show, left);
        I->hidden = left - I->qty;
        L->qty += I->qty;
        L->hidden += I->hidden;
        O->lvl |= ICEBERG;
        O->qty = ice;
    } else {
        L->qty += left;
        O->qty = left;
    }
}

// Take an order out of the book, but not out of the id table.
static inline void leave(const Order *O) {
    u32 l = O->lvl >> 2, side = O->lvl & 1, shown = O->qty, hidden = 0;
    if (O->lvl & ICEBERG) {
        const Ice *I = ICE(O->qty);
        shown = I->qty;
        hidden = I->hidden;
    }
    Level *L = LVL(l);
    list_unlink(L, O);
    L->qty -= shown;
    L->hidden -= hidden;
    tree[side].total -= (u64)shown + hidden;
    if (--L->count == 0) tree_remove(side, l);
}

typedef struct {
    u64 id;
    u32 price, qty;
    u32 hash;
    u32 tmp;
    u32 show;
    u8 kind, side;
} Msg;

enum { NEW = 1, CANCEL, AMEND, KILL, ICE_NEW };

static inline int too_thin(u32 show, u32 qty) { return (u64)show * 1000 < qty; }

// A new order, a fill or kill, or an iceberg.
static inline void do_new(const Msg *m) {
    if (unlikely(m->side > 1)) return reject(m->id, "side");
    if (unlikely(!m->price || !m->qty)) return reject(m->id, "zero");
    if (m->kind == ICE_NEW) {
        if (unlikely(!m->show)) return reject(m->id, "zero");
        if (unlikely(too_thin(m->show, m->qty))) return reject(m->id, "thin");
    }
    if (unlikely(tab_find(m->hash, m->id))) return reject(m->id, "duplicate");
    if (m->kind == KILL) {
        if (!can_fill(m->side, m->price, m->qty)) return reject(m->id, "unfilled");
    } else if (unlikely(tab_count >= limit)) {
        return reject(m->id, "busy");
    }
    u32 left = trade(m->side, m->id, m->price, m->qty);
    if (!left) return;
    u32 o = pool_get(&order_pool, sizeof(Order), UINT32_MAX);
    ORD(o)->id = m->id;
    u32 ice = 0;
    if (m->kind == ICE_NEW) {
        ice = pool_get(&ice_pool, sizeof(Ice), UINT32_MAX);
        ICE(ice)->show = m->show;
    }
    tab_insert(m->hash, o);
    rest(m->side, m->price, o, left, ice);
}

static inline void do_cancel(const Msg *m) {
    u32 o = tab_find(m->hash, m->id);
    if (unlikely(!o)) return reject(m->id, "unknown");
    leave(ORD(o));
    tab_erase(m->hash, o);
    order_free(o);
}

static inline void do_amend(const Msg *m) {
    if (unlikely(!m->price || !m->qty)) return reject(m->id, "zero");
    u32 o = tab_find(m->hash, m->id);
    if (unlikely(!o)) return reject(m->id, "unknown");
    Order *O = ORD(o);
    u32 side = O->lvl & 1, ice = 0, shown = O->qty, hidden = 0;
    if (O->lvl & ICEBERG) {
        ice = O->qty;
        const Ice *I = ICE(ice);
        if (unlikely(too_thin(I->show, m->qty))) return reject(m->id, "thin");
        shown = I->qty;
        hidden = I->hidden;
    }
    Level *L = LVL(O->lvl >> 2);
    if (L->price == m->price) {
        // The book is never crossed, so at the same price nothing can trade.
        u64 had = (u64)shown + hidden;
        u32 now = m->qty; // to show
        if (ice) {
            Ice *I = ICE(ice);
            now = min32(m->qty > had ? I->show : shown, m->qty);
            I->qty = now;
            I->hidden = m->qty - now;
            L->hidden = L->hidden - hidden + I->hidden;
        } else {
            O->qty = now;
        }
        L->qty = L->qty - shown + now;
        tree[side].total = tree[side].total - had + m->qty;
        if (m->qty > had && L->tail != o) {
            list_unlink(L, O);
            list_append(L, o, O);
        }
        return;
    }
    leave(O);
    u32 left = trade(side, m->id, m->price, m->qty);
    if (left) {
        rest(side, m->price, o, left, ice);
    } else {
        tab_erase(m->hash, o);
        order_free(o);
    }
}

// ---------------------------------------------------------------- prefetching

#define BATCH 32

// Hints only: nothing here changes the book.
static void warm(Msg *b, int n) {
    for (int i = 0; i < n; i++) prefetch(&tab[b[i].hash >> tab_shift]);
    for (int i = 0; i < n; i++) {
        b[i].tmp = 0;
        if (b[i].kind != CANCEL && b[i].kind != AMEND) continue;
        u64 j = b[i].hash >> tab_shift;
        u64 s;
        while ((s = tab[j]) && (u32)(s >> 32) != b[i].hash) j = (j + 1) & tab_mask;
        b[i].tmp = (u32)s;
        if (s) {
            prefetch(ORD((u32)s));
            prefetch((u8 *)ORD((u32)s) + 23);
        }
    }
    for (int i = 0; i < n; i++) {
        if (!b[i].tmp) continue;
        const Order *O = ORD(b[i].tmp);
        prefetch(LVL(O->lvl >> 2));
        if (O->lvl & ICEBERG) prefetch(ICE(O->qty));
        prefetch(ORD(O->prev));
        prefetch(ORD(O->next));
    }
}

// The same for the way down a big price tree, for orders that will rest.
static void warm_tree(const Msg *b, int n, u32 side) {
    const Tree *t = &tree[side];
    u32 at[BATCH], key[BATCH];
    int c = 0;
    for (int i = 0; i < n; i++) {
        u32 s = b[i].side;
        if (b[i].kind == CANCEL || b[i].kind == KILL) continue;
        if (b[i].kind == AMEND) {
            if (!b[i].tmp) continue;
            s = ORD(b[i].tmp)->lvl & 1;
        }
        if (s != side) continue;
        key[c] = key_of(side, b[i].price);
        at[c++] = t->root;
    }
    for (int d = 0; d < t->height; d++) {
        for (int i = 0; i < c; i++) {
            const Node *x = NODE(at[i]);
            at[i] = x->v[child_pos(x, key[i])];
            const u8 *y = (const u8 *)NODE(at[i]);
            for (int z = 0; z < 512; z += 64) prefetch(y + z);
        }
    }
    for (int i = 0; i < c; i++) {
        const Node *x = NODE(at[i]);
        u32 p = rank_lt(x, key[i]);
        at[i] = p < x->n && x->k[p] == key[i] ? x->v[p] : 0;
        prefetch(LVL(at[i]));
    }
    for (int i = 0; i < c; i++)
        if (at[i]) prefetch(ORD(LVL(at[i])->tail));
}

// ---------------------------------------------------------------- input

static inline u32 get32(const u8 *p) {
    u32 v;
    memcpy(&v, p, 4);
    return v;
}
static inline u64 get64(const u8 *p) {
    u64 v;
    memcpy(&v, p, 8);
    return v;
}

#define IN_SIZE 65536
static u8 in_buf[IN_SIZE + 32];

static const char *run(void) {
    static const u8 size[6] = {0, 18, 9, 17, 18, 22};
    size_t have = 0;
    int header = 0;
    Msg b[BATCH];
    for (;;) {
        ssize_t r = read(0, in_buf + have, IN_SIZE - have);
        if (r < 0) {
            if (errno == EINTR) continue;
            die("cannot read input");
        }
        if (r == 0) return have || !header ? "cut" : "ok";
        have += (size_t)r;
        const u8 *p = in_buf, *end = in_buf + have;
        if (!header) {
            if (have < 4) continue;
            limit = get32(p);
            p += 4;
            header = 1;
        }
        int more = 1, bad = 0;
        while (more) {
            int n = 0;
            while (n < BATCH) {
                if (p == end) {
                    more = 0;
                    break;
                }
                u8 kind = *p;
                if (unlikely(kind - 1u > 4)) {
                    more = 0;
                    bad = 1;
                    break;
                }
                if (unlikely((size_t)(end - p) < size[kind])) {
                    more = 0;
                    break;
                }
                Msg *m = &b[n++];
                const u8 *q = p + 1 + (kind != CANCEL && kind != AMEND);
                m->kind = kind;
                m->side = p[1]; // junk for a cancel or an amend
                m->id = get64(q);
                m->hash = hash_id(m->id);
                m->price = get32(q + 8); // for a cancel, junk within the buffer
                m->qty = get32(q + 12);
                m->show = get32(q + 16); // only for an iceberg; else junk again
                p += size[kind];
            }
            if (tab_count > 2048) {
                warm(b, n);
                if (tree[0].height >= 2) warm_tree(b, n, 0);
                if (tree[1].height >= 2) warm_tree(b, n, 1);
            }
            for (int i = 0; i < n; i++) {
                if (b[i].kind == CANCEL) do_cancel(&b[i]);
                else if (b[i].kind == AMEND) do_amend(&b[i]);
                else do_new(&b[i]);
            }
        }
        if (bad) return "bad";
        have = (size_t)(end - p);
        memmove(in_buf, p, have);
    }
}

static void dump(u32 node, int height, char side) {
    for (u32 i = NODE(node)->n; i-- > 0;) {
        u32 v = NODE(node)->v[i];
        if (height) {
            dump(v, height - 1, side);
            continue;
        }
        if (i >= 8) prefetch(LVL(NODE(node)->v[i - 8]));
        const Level *L = LVL(v);
        char *p = out_p;
        *p++ = side;
        *p++ = ' ';
        p = put_u32(p, L->price);
        *p++ = ' ';
        p = put_u32(p, L->count);
        *p++ = ' ';
        p = put_u64(p, L->qty);
        *p++ = ' ';
        out_p = put_u64(p, L->hidden);
        out_line_end();
    }
}

int main(void) {
    tab_init();
    pool_grow(&order_pool, sizeof(Order));
    pool_grow(&level_pool, sizeof(Level));
    pool_grow(&node_pool, sizeof(Node));
    pool_grow(&ice_pool, sizeof(Ice));
    const char *end = run();
    if (tree[0].root) dump(tree[0].root, tree[0].height, 'B');
    if (tree[1].root) dump(tree[1].root, tree[1].height, 'S');
    char *p = out_p;
    *p++ = 'E';
    *p++ = ' ';
    p = put_u64(p, trades);
    *p++ = ' ';
    p = put_u64(p, volume);
    *p++ = ' ';
    p = put_u64(p, value);
    *p++ = ' ';
    while (*end) *p++ = *end++;
    out_p = p;
    out_line_end();
    out_flush();
    return 0;
}
