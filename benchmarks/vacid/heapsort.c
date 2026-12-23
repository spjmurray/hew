/* heapsort.hew in C, to time against it. The first argument is the sort:
 *
 *   qsort   the library's
 *   heap    heap.hew's algorithm on bare ints: insert each, extract each
 *   named   the same, carrying what heap.hew carries to be able to state
 *           that the items are the same ones: a name with each value, where
 *           each name is, and the pairing of output with input
 *
 * n is read from standard input. gcc -O3 -march=native -o DIR/hs_c heapsort.c
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *room(size_t n, size_t each)
{
    void *p = malloc((n + 1) * each);
    if (!p) exit(2);
    return p;
}

static int by_value(const void *a, const void *b)
{
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static void heap(int32_t *arr, uint32_t len)
{
    int32_t *cells = room(len, sizeof *cells);
    uint32_t n = 0;
    for (uint32_t i = 0; i < len; i++) {
        int32_t e = arr[i];
        uint32_t hole = ++n;
        while (hole > 1 && e < cells[hole / 2]) {
            cells[hole] = cells[hole / 2];
            hole /= 2;
        }
        cells[hole] = e;
    }
    for (uint32_t i = 0; i < len; i++) {
        arr[i] = cells[1];
        int32_t x = cells[n--];
        uint32_t hole = 1;
        while (hole <= n / 2) {
            uint32_t kid = 2 * hole;
            if (kid < n && cells[kid + 1] < cells[kid]) kid++;
            if (cells[kid] >= x) break;
            cells[hole] = cells[kid];
            hole = kid;
        }
        cells[hole] = x;
    }
    free(cells);
}

struct item { int32_t v; uint32_t id; };

static void named(int32_t *arr, uint32_t len)
{
    struct item *cells = room(len, sizeof *cells);
    uint32_t *at = room(len, sizeof *at);
    uint32_t *from = room(len, sizeof *from), *to = room(len, sizeof *to);
    uint32_t n = 0;
    for (uint32_t i = 0; i < len; i++) {
        struct item e = { arr[i], i };
        uint32_t hole = ++n;
        while (hole > 1 && e.v < cells[hole / 2].v) {
            cells[hole] = cells[hole / 2];
            at[cells[hole].id] = hole;
            hole /= 2;
        }
        cells[hole] = e;
        at[e.id] = hole;
    }
    for (uint32_t i = 0; i < len; i++) {
        arr[i] = cells[1].v;
        from[i] = cells[1].id;
        to[from[i]] = i;
        struct item x = cells[n--];
        uint32_t hole = 1;
        while (hole <= n / 2) {
            uint32_t kid = 2 * hole;
            if (kid < n && cells[kid + 1].v < cells[kid].v) kid++;
            if (cells[kid].v >= x.v) break;
            cells[hole] = cells[kid];
            at[cells[hole].id] = hole;
            hole = kid;
        }
        cells[hole] = x;
        at[x.id] = hole;
    }
    /* Used, so that the compiler cannot leave the pairing out. */
    for (uint32_t i = 0; i < len; i++)
        if (to[from[i]] != i) exit(3);
    free(cells);
    free(at);
    free(from);
    free(to);
}

int main(int argc, char **argv)
{
    uint32_t n;
    if (argc != 2 || scanf("%" SCNu32, &n) != 1 || n > 100000000) return 2;
    int32_t *xs = room(n, sizeof *xs);
    uint64_t x = 1, h = 0;
    for (uint32_t i = 0; i < n; i++) {
        x = x * 48271 % 2147483647;
        xs[i] = (int32_t)(x % 1000000) - 500000;
    }
    if (!strcmp(argv[1], "qsort")) qsort(xs, n, sizeof *xs, by_value);
    else if (!strcmp(argv[1], "heap")) heap(xs, n);
    else if (!strcmp(argv[1], "named")) named(xs, n);
    else return 2;
    for (uint32_t i = 0; i < n; i++)
        h = (h * 31 + (uint64_t)((int64_t)xs[i] + 2147483648)) % 4294967291;
    printf("%010" PRIu64 "\n", h);
    return 0;
}
