// The shape DESIGN 11 has: a task is a state machine, a channel holds `CAP`, and
// one scheduler runs whoever is ready. By hand, one thread. Not hew's output.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifndef CAP
#define CAP 1
#endif
typedef struct task task;
typedef struct { uint32_t at[CAP], head, n; task *reader, *writer; } chan;
struct task { task *next; chan *in, *out; uint32_t prime, held; int state; };
static task *first, *last; static unsigned long switches;
static void ready(task *t) { t->next = 0; if (last) last->next = t; else first = t; last = t; }
static int put(chan *c, uint32_t v, task *me) { if (c->n == CAP) { c->writer = me; return 0; }
    c->at[(c->head + c->n++) % CAP] = v; if (c->reader) { ready(c->reader); c->reader = 0; } return 1; }
static int get(chan *c, uint32_t *v, task *me) { if (!c->n) { c->reader = me; return 0; }
    *v = c->at[c->head]; c->head = (c->head + 1) % CAP; c->n--; if (c->writer) { ready(c->writer); c->writer = 0; } return 1; }
static void step(task *t) {
    if (!t->in) { while (put(t->out, t->held, t)) t->held++; return; }
    for (;;) {
        if (t->state == 0) { if (!get(t->in, &t->held, t)) return; if (t->held % t->prime == 0) continue; t->state = 1; }
        if (!put(t->out, t->held, t)) return;
        t->state = 0;
    }
}
int main(int c, char **v) {
    int n = atoi(v[1]); (void)c; chan *ch = calloc(1, sizeof *ch); task *g = calloc(1, sizeof *g), me = {0};
    g->out = ch; g->held = 2; ready(g);
    for (int i = 0; i < n; i++) {
        uint32_t p; while (!get(ch, &p, &me)) while (ch->reader) { task *t = first; first = t->next; if (!first) last = 0; if (t == &me) break; switches++; step(t); }
        printf("%u\n", p); if (i == n - 1) break;
        chan *o = calloc(1, sizeof *o); task *f = calloc(1, sizeof *f); f->in = ch; f->out = o; f->prime = p; ready(f); ch = o;
    }
    fprintf(stderr, "%lu switches\n", switches); return 0;
}
