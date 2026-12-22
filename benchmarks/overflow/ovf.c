// What does checked arithmetic actually cost?
//
// hew is deciding how integers behave. The first version of this
// benchmark was wrong: its "bound known" cases added masking operations
// and measured those instead of the check they removed. Corrected.
//
// Three things, honestly separated:
//   1. unchecked        — what a discharged proof obligation lets you emit
//   2. trapping         — add/jc, what you emit when the proof fails
//   3. widened          — do u32 work in u64 and compare; exact, branchless
// plus the same inside a loop that touches memory, because a tight
// register-only add loop is the one place the multiplier looks worst.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_s(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec / 1e9;
}

#define N  400000000ULL
#define M  100000000ULL
#define AN (1u << 22)          /* 16 MiB of u32: out of L2, into memory */

volatile uint32_t sink;
volatile uint64_t trapped;

int main(void) {
    double t0;
    uint32_t acc;
    uint64_t tr = 0;

    printf("%-40s %10s %8s\n", "register-only add loop", "ns/op", "vs 1");
    t0 = now_s(); acc = 0;
    for (uint64_t i = 0; i < N; i++) acc += (uint32_t)i;
    sink = acc; double a_plain = (now_s() - t0) / N * 1e9;

    t0 = now_s(); acc = 0; tr = 0;
    for (uint64_t i = 0; i < N; i++) {
        uint32_t r;
        if (__builtin_add_overflow(acc, (uint32_t)i, &r)) { tr++; r = 0; }
        acc = r;
    }
    sink = acc; trapped = tr; double a_trap = (now_s() - t0) / N * 1e9;

    t0 = now_s(); acc = 0; tr = 0;
    for (uint64_t i = 0; i < N; i++) {
        uint64_t w = (uint64_t)acc + (uint64_t)(uint32_t)i;
        tr += w >> 32;                       /* branchless: carry as data */
        acc = (uint32_t)w;
    }
    sink = acc; trapped = tr; double a_wide = (now_s() - t0) / N * 1e9;

    printf("%-40s %10.3f %7.2fx\n", "  unchecked", a_plain, 1.0);
    printf("%-40s %10.3f %7.2fx\n", "  trapping (add + branch)", a_trap, a_trap / a_plain);
    printf("%-40s %10.3f %7.2fx\n", "  widened to u64, branchless", a_wide, a_wide / a_plain);

    printf("\n%-40s %10s %8s\n", "register-only multiply loop", "ns/op", "vs 1");
    t0 = now_s(); acc = 1;
    for (uint64_t i = 1; i < M; i++) acc *= (uint32_t)i | 1u;
    sink = acc; double m_plain = (now_s() - t0) / M * 1e9;

    t0 = now_s(); acc = 1; tr = 0;
    for (uint64_t i = 1; i < M; i++) {
        uint32_t r;
        if (__builtin_mul_overflow(acc, (uint32_t)i | 1u, &r)) { tr++; r = 1; }
        acc = r;
    }
    sink = acc; trapped = tr; double m_trap = (now_s() - t0) / M * 1e9;

    t0 = now_s(); acc = 1; tr = 0;
    for (uint64_t i = 1; i < M; i++) {
        uint64_t w = (uint64_t)acc * (uint64_t)((uint32_t)i | 1u);
        tr += w >> 32 ? 1 : 0;
        acc = (uint32_t)w;
    }
    sink = acc; trapped = tr; double m_wide = (now_s() - t0) / M * 1e9;

    printf("%-40s %10.3f %7.2fx\n", "  unchecked", m_plain, 1.0);
    printf("%-40s %10.3f %7.2fx\n", "  trapping (mul + branch)", m_trap, m_trap / m_plain);
    printf("%-40s %10.3f %7.2fx\n", "  widened to u64, branchless", m_wide, m_wide / m_plain);

    /* the same work in a loop that actually touches memory */
    uint32_t *buf = malloc((size_t)AN * 4);
    for (uint32_t i = 0; i < AN; i++) buf[i] = i * 2654435761u;
    printf("\n%-40s %10s %8s\n", "16 MiB array checksum (memory-bound)", "ns/elem", "vs 1");

    t0 = now_s(); acc = 0;
    for (int rep = 0; rep < 8; rep++)
        for (uint32_t i = 0; i < AN; i++) acc += buf[i];
    sink = acc; double b_plain = (now_s() - t0) / (8.0 * AN) * 1e9;

    t0 = now_s(); acc = 0; tr = 0;
    for (int rep = 0; rep < 8; rep++)
        for (uint32_t i = 0; i < AN; i++) {
            uint32_t r;
            if (__builtin_add_overflow(acc, buf[i], &r)) { tr++; r = 0; }
            acc = r;
        }
    sink = acc; trapped = tr; double b_trap = (now_s() - t0) / (8.0 * AN) * 1e9;

    printf("%-40s %10.3f %7.2fx\n", "  unchecked", b_plain, 1.0);
    printf("%-40s %10.3f %7.2fx\n", "  trapping", b_trap, b_trap / b_plain);
    free(buf);
    return 0;
}
