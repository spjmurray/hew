// Put in front of SDL by `fps.py`: shows no window, walks forward once the level is up,
// and after SECS says how long the frames took. RATE is frames a second, or 0 for as
// many as there can be.
#define _GNU_SOURCE
#include <SDL2/SDL.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#define WARM 2000.0                     // ms before any frame is counted
typedef void *fence(unsigned, unsigned);
typedef unsigned await(void *, unsigned, unsigned long long);
typedef void drop(void *);
static double took[1000000], mine[1000000];
static double clock_ms(clockid_t c) {
    struct timespec t;
    clock_gettime(c, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}
static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
int SDL_GetDisplayBounds(int i, SDL_Rect *r) {
    (void)i;
    *r = (SDL_Rect){0, 0, 3840, 2400};
    return 0;
}
int SDL_GetDisplayUsableBounds(int i, SDL_Rect *r) { return SDL_GetDisplayBounds(i, r); }
int SDL_GL_SetSwapInterval(int i) { (void)i; return 0; }
void SDL_GL_SwapWindow(SDL_Window *w) {
    static void (*real)(SDL_Window *);
    static fence *mark; static await *until; static drop *forget;
    static void *ahead[2];
    static double from, last, cpu;
    static int n, k, walking;
    if (!real) {
        real = dlsym(RTLD_NEXT, "SDL_GL_SwapWindow");
        mark = (fence *)SDL_GL_GetProcAddress("glFenceSync");
        until = (await *)SDL_GL_GetProcAddress("glClientWaitSync");
        forget = (drop *)SDL_GL_GetProcAddress("glDeleteSync");
        from = clock_ms(CLOCK_MONOTONIC);
    }
    double worked = clock_ms(CLOCK_THREAD_CPUTIME_ID) - cpu;
    // No more than two frames ahead of the card, as a screen would have it.
    if (ahead[k]) { until(ahead[k], 1, 1000000000); forget(ahead[k]); }
    ahead[k] = mark(0x9117, 0);
    k ^= 1;
    real(w);
    double rate = atof(getenv("RATE"));
    static struct timespec next;
    if (rate) {
        if (!next.tv_sec) clock_gettime(CLOCK_MONOTONIC, &next);
        next.tv_nsec += (long)(1e9 / rate);
        if (next.tv_nsec >= 1000000000) { next.tv_nsec -= 1000000000; next.tv_sec++; }
        clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &next, 0);
    }
    double now = clock_ms(CLOCK_MONOTONIC), t = now - from;
    if (t > WARM - 500 && !walking) {
        SDL_Event e;
        memset(&e, 0, sizeof e);
        e.type = SDL_KEYDOWN;
        e.key.state = SDL_PRESSED;
        e.key.keysym.scancode = SDL_SCANCODE_W;
        e.key.keysym.sym = SDLK_w;
        SDL_PushEvent(&e);
        walking = 1;
    }
    if (t > WARM && n < 1000000) { took[n] = now - last; mine[n++] = worked; }
    last = now;
    cpu = clock_ms(CLOCK_THREAD_CPUTIME_ID);
    if (t < WARM + atof(getenv("SECS")) * 1e3) return;
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    double all = 0;
    for (int i = 0; i < n; i++) all += mine[i];
    qsort(took, n, sizeof *took, cmp);
    qsort(mine, n, sizeof *mine, cmp);
    fprintf(stderr, "FRAMES %d %.3f %.3f %.4f %.4f %ld\n", n, took[n / 2],
            took[n * 99 / 100], all / n, mine[n * 99 / 100], u.ru_maxrss / 1024);
    _exit(0);
}
