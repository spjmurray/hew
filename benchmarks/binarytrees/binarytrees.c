// binarytrees.hew in C: the same algorithm, one malloc a node. For telling
// what hew costs over C, not a published entry.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct node { struct node *l, *r; } node;

static node *make(uint32_t depth) {
    node *t = malloc(sizeof *t);
    if (!t) exit(1);
    t->l = depth ? make(depth - 1) : NULL;
    t->r = depth ? make(depth - 1) : NULL;
    return t;
}
static uint32_t nodes(const node *t) {
    return t ? 1 + nodes(t->l) + nodes(t->r) : 0;
}
static void drop(node *t) {
    if (!t) return;
    drop(t->l);
    drop(t->r);
    free(t);
}
static uint64_t churn(uint32_t depth, uint32_t times) {
    uint64_t total = 0;
    for (uint32_t i = 0; i < times; i++) {
        node *t = make(depth);
        total += nodes(t);
        drop(t);
    }
    return total;
}
int main(int argc, char **argv) {
    uint32_t n = argc > 1 ? (uint32_t)atoi(argv[1]) : 10;
    if (n > 25) return 1;
    uint32_t most = n > 6 ? n : 6;
    printf("stretch tree of depth %u\t check: %llu\n", most + 1,
           (unsigned long long)churn(most + 1, 1));
    node *lived = make(most);
    for (uint32_t d = 4; d <= most; d += 2) {
        uint32_t times = 1u << (most - d + 4);
        printf("%u\t trees of depth %u\t check: %llu\n", times, d,
               (unsigned long long)churn(d, times));
    }
    printf("long lived tree of depth %u\t check: %u\n", most, nodes(lived));
    drop(lived);
    return 0;
}
