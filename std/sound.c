// What `std/sound.hew` promises, over SDL2. Trusted: keep it small.
#include <SDL2/SDL.h>

static SDL_AudioDeviceID hew_speaker;

static void hew_sound_open(uint32_t rate) {
    SDL_AudioSpec want = { .freq = (int)rate, .format = AUDIO_S16LSB,
        .channels = 2, .samples = 512 };
    if (hew_speaker) hew_die("a second speaker");
    // with no card there is a dummy that keeps the time
    for (int i = 0; i < 2 && !hew_speaker; i++) {
        if (i) SDL_setenv("SDL_AUDIODRIVER", "dummy", 1);
        if (!SDL_InitSubSystem(SDL_INIT_AUDIO))
            hew_speaker = SDL_OpenAudioDevice(0, 0, &want, 0, 0);
        if (!hew_speaker && !i) SDL_QuitSubSystem(SDL_INIT_AUDIO);
    }
    if (!hew_speaker) {
        fprintf(stderr, "%s\n", SDL_GetError());
        hew_die("no speaker");
    }
    SDL_PauseAudioDevice(hew_speaker, 0);
}

static void hew_sound_close(void) {
    SDL_CloseAudioDevice(hew_speaker);
    SDL_QuitSubSystem(SDL_INIT_AUDIO);
    hew_speaker = 0;
}

static uint32_t hew_sound_ahead(void) {
    return SDL_GetQueuedAudioSize(hew_speaker) / 4;
}

static void hew_sound_queue(const void *xs, uint32_t n) {
    if (SDL_QueueAudio(hew_speaker, xs, n)) hew_die("the speaker refused");
}
