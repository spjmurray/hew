// Matching engine for one stock: binary messages on stdin, text events on stdout.
//
// Orders live in a pool, linked in time order per price level. A keyed hash
// table finds them by id; one B+tree per side finds levels by price. Index 0
// means "none" throughout.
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

#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)
#define PREFETCH(p) __builtin_prefetch(p)
#define HUGE_SIZE ((size_t)2 << 20)

// ---------------------------------------------------------------- output

#define OUT_CAP 65536
#define LINE_MAX_LEN 128
static char out[OUT_CAP + LINE_MAX_LEN];
static size_t out_len;

static void flush_out(void) {
    size_t done = 0;
    while (done < out_len) {
        ssize_t w = write(1, out + done, out_len - done);
        if (w < 0) {
            if (errno == EINTR) continue;
            _exit(1); // nobody is listening
        }
        done += (size_t)w;
    }
    out_len = 0;
}

static _Noreturn void out_of_memory(void) {
    flush_out();
    static const char msg[] = "engine: out of memory\n";
    ssize_t w = write(2, msg, sizeof msg - 1);
    (void)w;
    _exit(1);
}

static char digits2[200];

static inline char *put_num(char *p, u64 v) {
    char tmp[20];
    int i = 20;
    while (v >= 100) {
        u64 q = v / 100;
        i -= 2;
        memcpy(tmp + i, digits2 + 2 * (v - q * 100), 2);
        v = q;
    }
    if (v >= 10) {
        i -= 2;
        memcpy(tmp + i, digits2 + 2 * v, 2);
    } else {
        tmp[--i] = (char)('0' + v);
    }
    size_t n = (size_t)(20 - i);
    memcpy(p, tmp + i, n);
    return p + n;
}

static inline void end_line(char *p) {
    *p++ = '\n';
    out_len = (size_t)(p - out);
    if (UNLIKELY(out_len >= OUT_CAP)) flush_out();
}

static void reject(u64 id, const char *why) {
    char *p = out + out_len;
    *p++ = 'R';
    *p++ = ' ';
    p = put_num(p, id);
    *p++ = ' ';
    size_t n = strlen(why);
    memcpy(p, why, n);
    end_line(p + n);
}

// ---------------------------------------------------------------- pools

// Pools grow with mremap, which moves pages and does not copy them; pages
// never touched cost nothing.
static void *grow_map(void *old, size_t old_bytes, size_t new_bytes) {
    void *p = old ? mremap(old, old_bytes, new_bytes, MREMAP_MAYMOVE)
                  : mmap(NULL, new_bytes, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) out_of_memory();
    if (new_bytes >= 4 * HUGE_SIZE) madvise(p, new_bytes, MADV_HUGEPAGE);
    return p;
}

// Doubles the capacity.
static void grow_pool(void **base, u32 *cap, size_t item) {
    u64 want = *cap ? (u64)*cap * 2 : 65536 / item;
    if (want > UINT32_MAX) want = UINT32_MAX;
    if (want == *cap) out_of_memory();
    size_t old_bytes = ((size_t)*cap * item + 4095) & ~(size_t)4095;
    size_t new_bytes = ((size_t)want * item + 4095) & ~(size_t)4095;
    *base = grow_map(*base, old_bytes, new_bytes);
    *cap = (u32)want;
}

typedef struct {
    u64 id;
    u32 qty; // 0 when the slot is free
    u32 next, prev;
    u32 level;
} Order;

typedef struct {
    union {
        struct {
            u32 head, tail;
        };
        u64 total; // only while the final book is printed
    };
    u32 key; // price for sells, ~price for buys: the best is the lowest
    union {
        u32 side;
        u32 count; // only while the final book is printed
    };
} Level;

static Order *orders;
static u32 orders_cap, orders_used = 1, orders_free, orders_open;
static Level *levels;
static u32 levels_cap, levels_used = 1, levels_free;

static inline u32 order_alloc(void) {
    u32 o = orders_free;
    if (o) {
        orders_free = orders[o].next;
        return o;
    }
    if (UNLIKELY(orders_used >= orders_cap))
        grow_pool((void **)&orders, &orders_cap, sizeof(Order));
    return orders_used++;
}

static inline void order_free(u32 o) {
    orders[o].qty = 0;
    orders[o].next = orders_free;
    orders_free = o;
}

static inline u32 level_alloc(void) {
    u32 l = levels_free;
    if (l) {
        levels_free = levels[l].head;
        return l;
    }
    if (UNLIKELY(levels_used >= levels_cap))
        grow_pool((void **)&levels, &levels_cap, sizeof(Level));
    return levels_used++;
}

static inline void level_free(u32 l) {
    levels[l].head = levels_free;
    levels_free = l;
}

// ---------------------------------------------------------------- id table

// Linear probing. An entry is hash << 32 | order, 0 when empty; its home is
// the top bits of the hash. The hash is keyed at random at start, so that ids
// cannot be chosen to collide.
static u64 *table;
static u32 table_shift; // 32 - log2(slots)
static u64 table_mask;
static u32 table_max; // grow when this many are held
static u64 key0, key1, key2, key3;

static inline u32 hash_id(u64 id) {
    u128 m = (u128)(id ^ key0) * key1;
    u64 h = (u64)m ^ (u64)(m >> 64);
    m = (u128)(h ^ key2) * key3;
    return (u32)(((u64)m ^ (u64)(m >> 64)) >> 32);
}

static u64 *table_map(size_t bytes) {
    if (bytes < 2 * HUGE_SIZE) return grow_map(NULL, 0, bytes);
    u8 *raw = mmap(NULL, bytes + HUGE_SIZE, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) out_of_memory();
    size_t lead = -(uintptr_t)raw & (HUGE_SIZE - 1);
    if (lead) munmap(raw, lead);
    munmap(raw + lead + bytes, HUGE_SIZE - lead);
    madvise(raw + lead, bytes, MADV_HUGEPAGE);
    return (u64 *)(void *)(raw + lead);
}

static inline void table_put(u64 entry) {
    u64 i = (entry >> 32) >> table_shift;
    while (table[i]) i = (i + 1) & table_mask;
    table[i] = entry;
}

static void table_size(u32 log2_slots) {
    u64 slots = (u64)1 << log2_slots;
    table = table_map(slots * 8);
    table_shift = 32 - log2_slots;
    table_mask = slots - 1;
    table_max = (u32)(slots - slots / 4);
}

static void table_grow(void) {
    u64 *old = table;
    u64 slots = table_mask + 1;
    if (table_shift == 0) out_of_memory();
    table_size(32 - table_shift + 1);
    const u64 chunk = HUGE_SIZE / 8;
    for (u64 i = 0; i < slots; i += chunk) {
        u64 end = i + chunk < slots ? i + chunk : slots;
        for (u64 j = i; j < end; j++)
            if (old[j]) table_put(old[j]);
        munmap(old + i, (end - i) * 8); // hand it back as we go
    }
}

// The slot of an open order, or -1.
static inline int64_t table_find(u64 id, u32 hash) {
    for (u64 i = hash >> table_shift;; i = (i + 1) & table_mask) {
        u64 e = table[i];
        if (!e) return -1;
        if ((u32)(e >> 32) == hash && LIKELY(orders[(u32)e].id == id)) return (int64_t)i;
    }
}

static inline void table_remove_at(u64 hole) {
    for (u64 i = hole;;) {
        i = (i + 1) & table_mask;
        u64 e = table[i];
        if (!e) break;
        u64 home = (e >> 32) >> table_shift;
        if (((i - home) & table_mask) >= ((i - hole) & table_mask)) {
            table[hole] = e;
            hole = i;
        }
    }
    table[hole] = 0;
}

static inline void table_remove(u64 id, u32 o) {
    u32 hash = hash_id(id);
    u64 want = (u64)hash << 32 | o;
    u64 i = hash >> table_shift;
    while (table[i] != want) i = (i + 1) & table_mask;
    table_remove_at(i);
}

// ---------------------------------------------------------------- price tree

// B+tree from key to level. In a leaf, val[i] is the level of key[i]. In an
// inner node, key[i] is an upper bound for what is under val[i], and the last
// one is always PAD. Unused keys are PAD too, so a search looks at all 32.
#define FAN 31
#define FEW 8 // a node this small is refilled before a removal goes into it
#define PAD UINT32_MAX

typedef struct {
    u32 key[FAN + 1];
    u32 val[FAN];
    u32 n;
} Node;

typedef struct {
    u32 root;
    u32 height;     // inner nodes above a leaf
    u32 best_level; // 0 if this side is empty
    u32 best_key;
} Book;

static Node *nodes;
static u32 nodes_cap, nodes_used = 1, nodes_free;
static Book books[2]; // buys, sells

static u32 node_alloc(void) { // room is reserved by the caller
    u32 x = nodes_free;
    if (x)
        nodes_free = nodes[x].val[0];
    else
        x = nodes_used++;
    memset(nodes[x].key, 0xff, sizeof nodes[x].key);
    nodes[x].n = 0;
    return x;
}

static void node_free(u32 x) {
    nodes[x].val[0] = nodes_free;
    nodes_free = x;
}

static inline void nodes_reserve(u32 count) {
    while (UNLIKELY((u64)nodes_used + count > nodes_cap))
        grow_pool((void **)&nodes, &nodes_cap, sizeof(Node));
}

static inline u32 node_search(const Node *x, u32 key) {
    u32 c = 0;
    for (int i = 0; i < FAN + 1; i++) c += x->key[i] < key;
    return c;
}

static inline void node_insert(Node *x, u32 at, u32 key, u32 val) {
    u32 move = x->n - at;
    memmove(x->key + at + 1, x->key + at, move * 4);
    memmove(x->val + at + 1, x->val + at, move * 4);
    x->key[at] = key;
    x->val[at] = val;
    x->n++;
}

static inline void node_remove(Node *x, u32 at) {
    u32 move = x->n - at - 1;
    memmove(x->key + at, x->key + at + 1, move * 4);
    memmove(x->val + at, x->val + at + 1, move * 4);
    x->n--;
    x->key[x->n] = PAD;
}

// Split the full child at `at` of parent p.
static void node_split(Node *p, u32 at, int child_is_leaf) {
    u32 r = node_alloc();
    Node *left = nodes + p->val[at], *right = nodes + r;
    u32 m = FAN / 2 + 1;
    right->n = FAN - m;
    memcpy(right->key, left->key + m, right->n * 4);
    memcpy(right->val, left->val + m, right->n * 4);
    memset(left->key + m, 0xff, right->n * 4);
    left->n = m;
    u32 sep = left->key[m - 1];
    if (!child_is_leaf) left->key[m - 1] = PAD;
    node_insert(p, at, sep, p->val[at]);
    p->val[at + 1] = r;
}

// Even out children at and at+1 of p, or make them one.
static void node_join(Node *p, u32 at, int children_are_leaves) {
    u32 key[2 * FAN], val[2 * FAN];
    Node *left = nodes + p->val[at], *right = nodes + p->val[at + 1];
    u32 n = left->n + right->n;
    memcpy(key, left->key, left->n * 4);
    memcpy(val, left->val, left->n * 4);
    if (!children_are_leaves) key[left->n - 1] = p->key[at];
    memcpy(key + left->n, right->key, right->n * 4);
    memcpy(val + left->n, right->val, right->n * 4);

    u32 m = n <= FAN - 6 ? n : n / 2;
    memset(left->key, 0xff, sizeof left->key);
    memcpy(left->key, key, m * 4);
    memcpy(left->val, val, m * 4);
    left->n = m;
    if (m == n) {
        node_free(p->val[at + 1]);
        p->val[at + 1] = p->val[at];
        node_remove(p, at);
        return;
    }
    memset(right->key, 0xff, sizeof right->key);
    memcpy(right->key, key + m, (n - m) * 4);
    memcpy(right->val, val + m, (n - m) * 4);
    right->n = n - m;
    p->key[at] = key[m - 1];
    if (!children_are_leaves) left->key[m - 1] = PAD;
}

static u32 new_level(u32 side, u32 key) {
    u32 l = level_alloc();
    levels[l] = (Level){.head = 0, .tail = 0, .key = key, .side = side};
    Book *b = books + side;
    if (!b->best_level || key < b->best_key) {
        b->best_level = l;
        b->best_key = key;
    }
    return l;
}

// The level at this key, made if there is none.
static u32 level_at(u32 side, u32 key) {
    Book *b = books + side;
    if (b->best_level && b->best_key == key) return b->best_level;
    nodes_reserve(b->height + 3);
    if (UNLIKELY(nodes[b->root].n == FAN)) {
        u32 r = node_alloc();
        nodes[r].val[0] = b->root;
        nodes[r].n = 1;
        node_split(nodes + r, 0, b->height == 0);
        b->root = r;
        b->height++;
    }
    Node *x = nodes + b->root;
    for (u32 h = b->height; h; h--) {
        u32 at = node_search(x, key);
        if (UNLIKELY(nodes[x->val[at]].n == FAN)) {
            node_split(x, at, h == 1);
            at += x->key[at] < key;
        }
        x = nodes + x->val[at];
    }
    u32 at = node_search(x, key);
    if (at < x->n && x->key[at] == key) return x->val[at];
    u32 l = new_level(side, key);
    node_insert(x, at, key, l);
    return l;
}

static void level_remove(u32 l) {
    u32 key = levels[l].key;
    Book *b = books + levels[l].side;
    level_free(l);
    Node *x = nodes + b->root;
    for (u32 h = b->height; h; h--) {
        u32 at = node_search(x, key);
        if (UNLIKELY(nodes[x->val[at]].n <= FEW)) {
            node_join(x, at ? at - 1 : 0, h == 1);
            if (x->n == 1) { // only ever the root
                u32 only = x->val[0];
                node_free(b->root);
                b->root = only;
                b->height--;
                x = nodes + only;
                continue;
            }
            at = node_search(x, key);
        }
        x = nodes + x->val[at];
    }
    node_remove(x, node_search(x, key));
    if (key != b->best_key) return;
    x = nodes + b->root;
    for (u32 h = b->height; h; h--) x = nodes + x->val[0];
    b->best_level = x->n ? x->val[0] : 0;
    b->best_key = x->key[0];
}

// ---------------------------------------------------------------- matching

static u32 limit;
static u64 trades;
static u128 volume, value;

static inline void append(u32 l, u32 o) {
    Level *lv = levels + l;
    u32 t = lv->tail;
    orders[o].level = l;
    orders[o].prev = t;
    orders[o].next = 0;
    if (t)
        orders[t].next = o;
    else
        lv->head = o;
    lv->tail = o;
}

// Take an order out of its level, but leave an empty level standing.
static inline void unlink_order(u32 o) {
    u32 n = orders[o].next, p = orders[o].prev;
    if (p)
        orders[p].next = n;
    else
        levels[orders[o].level].head = n;
    if (n)
        orders[n].prev = p;
    else
        levels[orders[o].level].tail = p;
}

static inline void leave_book(u32 o) {
    unlink_order(o);
    if (!orders[o].next && !orders[o].prev) level_remove(orders[o].level);
}

// An order that is eating through prices will want the next few: fetch their
// levels, then first orders, then table slots, each a step nearer.
static void prefetch_sweep(const Book *b) {
    const Node *x = nodes + b->root;
    for (u32 h = b->height; h; h--) x = nodes + x->val[0];
    if (x->n < 8) return;
    PREFETCH(levels + x->val[7]);
    PREFETCH(orders + levels[x->val[5]].head);
    PREFETCH(table + (hash_id(orders[levels[x->val[3]].head].id) >> table_shift));
}

// Trade an incoming order; returns what is left of it. `key` is its own key
// on its own side.
static u32 trade(u32 side, u64 id, u32 key, u32 qty) {
    Book *b = books + !side;
    u32 reach = ~key;
    if (!b->best_level || b->best_key > reach) return qty;

    char intro[24];
    intro[0] = 'T';
    intro[1] = ' ';
    char *e = put_num(intro + 2, id);
    *e++ = ' ';
    size_t intro_len = (size_t)(e - intro);

    do {
        u32 l = b->best_level;
        u32 price = side ? ~b->best_key : b->best_key;
        char price_text[16];
        size_t price_len = (size_t)(put_num(price_text, price) - price_text);
        u32 o = levels[l].head;
        u64 traded = 0;
        do {
            Order *r = orders + o;
            u32 q = qty < r->qty ? qty : r->qty;
            u32 next = r->next;
            PREFETCH(orders + next);
            char *p = out + out_len;
            memcpy(p, intro, sizeof intro);
            p = put_num(p + intro_len, r->id);
            *p++ = ' ';
            memcpy(p, price_text, sizeof price_text);
            p += price_len;
            *p++ = ' ';
            end_line(put_num(p, q));
            trades++;
            traded += q;
            qty -= q;
            r->qty -= q;
            if (r->qty) break;
            table_remove(r->id, o);
            order_free(o);
            orders_open--;
            o = next;
        } while (qty && o);
        volume += traded;
        value += (u128)traded * price;
        if (!o) {
            level_remove(l);
            if (qty) prefetch_sweep(b);
        } else {
            levels[l].head = o;
            orders[o].prev = 0;
        }
    } while (qty && b->best_level && b->best_key <= reach);
    return qty;
}

typedef struct {
    u64 id;
    u32 price, qty;
    u32 hash;
    u32 hint; // the order this is likely about; only for prefetching
    u8 kind, side;
} Msg;

static inline u32 key_of(u32 side, u32 price) { return side ? price : ~price; }

static void do_new(const Msg *m) {
    if (UNLIKELY(m->side > 1)) return reject(m->id, "side");
    if (UNLIKELY(!m->price || !m->qty)) return reject(m->id, "zero");
    if (UNLIKELY(table_find(m->id, m->hash) >= 0)) return reject(m->id, "duplicate");
    if (UNLIKELY(orders_open >= limit)) return reject(m->id, "busy");
    u32 key = key_of(m->side, m->price);
    u32 left = trade(m->side, m->id, key, m->qty);
    if (!left) return;
    if (UNLIKELY(orders_open >= table_max)) table_grow();
    u32 o = order_alloc();
    orders[o].id = m->id;
    orders[o].qty = left;
    table_put((u64)m->hash << 32 | o);
    orders_open++;
    append(level_at(m->side, key), o);
}

static void do_cancel(const Msg *m) {
    int64_t at = table_find(m->id, m->hash);
    if (at < 0) return reject(m->id, "unknown");
    u32 o = (u32)table[at];
    table_remove_at((u64)at);
    leave_book(o);
    order_free(o);
    orders_open--;
}

static void do_amend(const Msg *m) {
    if (UNLIKELY(!m->price || !m->qty)) return reject(m->id, "zero");
    int64_t at = table_find(m->id, m->hash);
    if (at < 0) return reject(m->id, "unknown");
    u32 o = (u32)table[at];
    u32 l = orders[o].level;
    u32 side = levels[l].side;
    u32 key = key_of(side, m->price);
    if (levels[l].key == key) {
        // The two sides never cross at rest, so this cannot trade.
        if (m->qty > orders[o].qty && orders[o].next) {
            unlink_order(o);
            append(l, o);
        }
        orders[o].qty = m->qty;
        return;
    }
    leave_book(o);
    u32 left = trade(side, m->id, key, m->qty);
    if (!left) {
        table_remove(m->id, o);
        order_free(o);
        orders_open--;
        return;
    }
    orders[o].qty = left;
    append(level_at(side, key), o);
}

// ---------------------------------------------------------------- input

#define IN_CAP 131072
#define BATCH 32
static u8 in[IN_CAP];
static const u8 msg_len[4] = {0, 18, 9, 17};

static inline u32 get32(const u8 *p) {
    return (u32)p[0] | (u32)p[1] << 8 | (u32)p[2] << 16 | (u32)p[3] << 24;
}
static inline u64 get64(const u8 *p) { return get32(p) | (u64)get32(p + 4) << 32; }

// Fill the buffer after `have` bytes; 0 at the end of the input.
static size_t read_more(size_t have) {
    if (out_len) flush_out(); // do not sit on events while waiting
    for (;;) {
        ssize_t r = read(0, in + have, IN_CAP - have);
        if (r >= 0) return (size_t)r;
        if (errno != EINTR) return 0;
    }
}

// Walk the price trees for a whole batch, one level at a time: where each
// order would rest and, for a cancel or amend that empties a level, where that
// level is. Nothing is changed.
static void prefetch_prices(const Msg *m, u32 n) {
    struct { u32 node, key, height; } walk[2 * BATCH];
    u32 count = 0;
    for (u32 i = 0; i < n; i++) {
        u32 side = m[i].side;
        if (m[i].hint) {
            const Order *o = orders + m[i].hint;
            const Level *l = levels + o->level;
            side = l->side;
            if (m[i].kind != 1 && !o->next && !o->prev) {
                walk[count].key = l->key;
                walk[count].height = books[side].height;
                walk[count++].node = books[side].root;
            }
        } else if (m[i].kind != 1) {
            continue;
        }
        if (m[i].kind == 2 || side > 1) continue;
        walk[count].key = key_of(side, m[i].price);
        walk[count].height = books[side].height;
        walk[count++].node = books[side].root;
    }
    while (count) {
        u32 kept = 0;
        for (u32 i = 0; i < count; i++) {
            if (!walk[i].height) continue;
            const Node *x = nodes + walk[i].node;
            u32 child = x->val[node_search(x, walk[i].key)];
            for (int line = 0; line < 4; line++) PREFETCH((const char *)(nodes + child) + 64 * line);
            walk[kept].node = child;
            walk[kept].key = walk[i].key;
            walk[kept++].height = walk[i].height - 1;
        }
        count = kept;
    }
}

// Once the book is too big for the cache, look up a batch together so that
// the misses overlap.
static void prefetch_batch(Msg *m, u32 n) {
    for (u32 i = 0; i < n; i++) {
        m[i].hint = 0;
        for (u64 j = m[i].hash >> table_shift;; j = (j + 1) & table_mask) {
            u64 e = table[j];
            if (!e) break;
            if ((u32)(e >> 32) == m[i].hash) {
                m[i].hint = (u32)e;
                PREFETCH(orders + (u32)e);
                break;
            }
        }
    }
    for (u32 i = 0; i < n; i++) {
        if (!m[i].hint) continue;
        const Order *o = orders + m[i].hint;
        PREFETCH(orders + o->next);
        PREFETCH(orders + o->prev);
        PREFETCH(levels + o->level);
    }
    if (books[0].height >= 3 || books[1].height >= 3) prefetch_prices(m, n);
}

static const char *run(void) {
    size_t have = 0, pos = 0;
    while (have < 4) {
        size_t r = read_more(have);
        if (!r) return "cut";
        have += r;
    }
    limit = get32(in);
    pos = 4;
    Msg batch[BATCH];
    for (;;) {
        u32 n = 0;
        int bad = 0;
        while (n < BATCH && pos < have) {
            const u8 *p = in + pos;
            u32 kind = p[0];
            if (UNLIKELY(kind - 1 > 2)) {
                bad = 1;
                break;
            }
            if (have - pos < msg_len[kind]) break;
            pos += msg_len[kind];
            Msg *m = batch + n++;
            m->kind = (u8)kind;
            if (kind == 1) m->side = *++p;
            m->id = get64(p + 1);
            if (kind != 2) {
                m->price = get32(p + 9);
                m->qty = get32(p + 13);
            }
            m->hash = hash_id(m->id);
            PREFETCH(table + (m->hash >> table_shift));
        }
        if (table_mask >= 1 << 14) prefetch_batch(batch, n);
        for (u32 i = 0; i < n; i++) {
            if (batch[i].kind == 1)
                do_new(batch + i);
            else if (batch[i].kind == 2)
                do_cancel(batch + i);
            else
                do_amend(batch + i);
        }
        if (bad) return "bad";
        if (n == BATCH) continue;
        have -= pos;
        memmove(in, in + pos, have);
        pos = 0;
        size_t r = read_more(have);
        if (!r) return have ? "cut" : "ok";
        have += r;
    }
}

// ---------------------------------------------------------------- the end

static void print_side(u32 x, u32 height, u32 side) {
    const Node *nd = nodes + x;
    for (u32 i = 0; i < nd->n; i++) {
        if (height) {
            print_side(nd->val[i], height - 1, side);
            continue;
        }
        if (i + 8 < nd->n) PREFETCH(levels + nd->val[i + 8]);
        const Level *l = levels + nd->val[i];
        char *p = out + out_len;
        *p++ = side ? 'S' : 'B';
        *p++ = ' ';
        p = put_num(p, side ? nd->key[i] : ~nd->key[i]);
        *p++ = ' ';
        p = put_num(p, l->count);
        *p++ = ' ';
        end_line(put_num(p, l->total));
    }
}

static u64 clamp(u128 v) { return v > UINT64_MAX ? UINT64_MAX : (u64)v; }

static void finish(const char *end) {
    // Totals are not kept as we go: add them up over the pool, reusing the
    // fields of the levels that are no longer needed.
    for (u32 l = 1; l < levels_used; l++) {
        levels[l].total = 0;
        levels[l].count = 0;
    }
    for (u32 o = 1; o < orders_used; o++) {
        if (o + 16 < orders_used) PREFETCH(levels + orders[o + 16].level);
        if (!orders[o].qty) continue;
        Level *l = levels + orders[o].level;
        l->total += orders[o].qty;
        l->count++;
    }
    for (u32 s = 0; s < 2; s++) print_side(books[s].root, books[s].height, s);
    char *p = out + out_len;
    *p++ = 'E';
    *p++ = ' ';
    p = put_num(p, trades);
    *p++ = ' ';
    p = put_num(p, clamp(volume));
    *p++ = ' ';
    p = put_num(p, clamp(value));
    *p++ = ' ';
    size_t n = strlen(end);
    memcpy(p, end, n);
    end_line(p + n);
    flush_out();
}

int main(void) {
    for (int i = 0; i < 100; i++) {
        digits2[2 * i] = (char)('0' + i / 10);
        digits2[2 * i + 1] = (char)('0' + i % 10);
    }
    u64 seed[4];
    if (getrandom(seed, sizeof seed, 0) != (ssize_t)sizeof seed) {
        u64 x = (u64)time(NULL) ^ (u64)(uintptr_t)&seed ^ (u64)getpid() << 32;
        for (int i = 0; i < 4; i++) seed[i] = x = (x + 0x9e3779b97f4a7c15u) * 0xbf58476d1ce4e5b9u;
    }
    key0 = seed[0];
    key1 = seed[1] | 1;
    key2 = seed[2];
    key3 = seed[3] | 1;
    table_size(9);
    // Index 0 is never handed out but may be touched by a prefetch or a read.
    grow_pool((void **)&orders, &orders_cap, sizeof(Order));
    grow_pool((void **)&levels, &levels_cap, sizeof(Level));
    nodes_reserve(2);
    books[0].root = node_alloc();
    books[1].root = node_alloc();
    finish(run());
    return 0;
}
