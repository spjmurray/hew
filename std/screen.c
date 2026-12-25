// What `std/screen.hew` promises, over SDL2 and GL 4.5. Trusted: keep it
// small. Any failure ends the process.
#define GL_GLEXT_PROTOTYPES
#include <SDL2/SDL.h>
#include <SDL2/SDL_opengl.h>

static struct {
    SDL_Window *window;
    SDL_GLContext context;
    GLuint programs[2], made, frame, picture, depth, memory, buffer, array;
    int width, height;
    uint32_t start;
} hew_gl;

static void hew_sdl(bool ok) {
    if (ok) return;
    fprintf(stderr, "%s\n", SDL_GetError());
    hew_die("the window system refused");
}

static void GLAPIENTRY hew_gl_error(GLenum source, GLenum type, GLuint id,
        GLenum severity, GLsizei n, const GLchar *what, const void *user) {
    (void)source; (void)id; (void)severity; (void)n; (void)user;
    if (type != GL_DEBUG_TYPE_ERROR) return;
    fprintf(stderr, "%s\n", what);
    hew_die("GL refused");
}

static void hew_screen_open(uint32_t w, uint32_t h, bool shown) {
    if (hew_gl.window) hew_die("a second screen");
    hew_sdl(!SDL_Init(SDL_INIT_VIDEO));
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MAJOR_VERSION, 4);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MINOR_VERSION, 5);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_PROFILE_MASK, SDL_GL_CONTEXT_PROFILE_CORE);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_FLAGS, SDL_GL_CONTEXT_DEBUG_FLAG);
    hew_gl.window = SDL_CreateWindow("hew", SDL_WINDOWPOS_CENTERED,
        SDL_WINDOWPOS_CENTERED, (int)w, (int)h, SDL_WINDOW_OPENGL
        | SDL_WINDOW_RESIZABLE | (shown ? 0 : SDL_WINDOW_HIDDEN));
    hew_sdl(hew_gl.window);
    hew_gl.context = SDL_GL_CreateContext(hew_gl.window);
    hew_sdl(hew_gl.context);
    if (shown) {
        SDL_SetRelativeMouseMode(SDL_TRUE);
        SDL_GL_SetSwapInterval(1);
    }
    hew_gl.width = (int)w;
    hew_gl.height = (int)h;
    glEnable(GL_DEBUG_OUTPUT);
    glEnable(GL_DEBUG_OUTPUT_SYNCHRONOUS);
    glDebugMessageCallback(hew_gl_error, 0);
    glCreateTextures(GL_TEXTURE_2D, 1, &hew_gl.picture);
    glTextureStorage2D(hew_gl.picture, 1, GL_R8UI, (int)w, (int)h);
    glTextureParameteri(hew_gl.picture, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
    glTextureParameteri(hew_gl.picture, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
    glCreateRenderbuffers(1, &hew_gl.depth);
    glNamedRenderbufferStorage(hew_gl.depth, GL_DEPTH32F_STENCIL8, (int)w, (int)h);
    glCreateFramebuffers(1, &hew_gl.frame);
    glNamedFramebufferTexture(hew_gl.frame, GL_COLOR_ATTACHMENT0, hew_gl.picture, 0);
    glNamedFramebufferRenderbuffer(hew_gl.frame, GL_DEPTH_STENCIL_ATTACHMENT,
        GL_RENDERBUFFER, hew_gl.depth);
    if (glCheckNamedFramebufferStatus(hew_gl.frame, GL_FRAMEBUFFER)
            != GL_FRAMEBUFFER_COMPLETE) hew_die("GL refused the picture");
    glCreateBuffers(1, &hew_gl.buffer);
    glCreateVertexArrays(1, &hew_gl.array);
    glVertexArrayVertexBuffer(hew_gl.array, 0, hew_gl.buffer, 0, 64);
    for (GLuint i = 0; i < 4; i++) {
        glEnableVertexArrayAttrib(hew_gl.array, i);
        glVertexArrayAttribIFormat(hew_gl.array, i, 4, GL_INT, 16 * i);
        glVertexArrayAttribBinding(hew_gl.array, i, 0);
    }
    glBindVertexArray(hew_gl.array);
    // nearer is greater, which spends a float's precision where it is needed
    glClipControl(GL_LOWER_LEFT, GL_ZERO_TO_ONE);
    glBindTextureUnit(1, hew_gl.picture);
    glPixelStorei(GL_UNPACK_ALIGNMENT, 1);
    glPixelStorei(GL_PACK_ALIGNMENT, 1);
    hew_gl.start = SDL_GetTicks();
}

static void hew_screen_close(void) {
    SDL_GL_DeleteContext(hew_gl.context);
    SDL_DestroyWindow(hew_gl.window);
    SDL_Quit();
    memset(&hew_gl, 0, sizeof hew_gl);
}

static void hew_screen_program(const char *xs, uint32_t vertex,
        uint32_t fragment, uint32_t end) {
    const char *at[2] = { xs + vertex, xs + fragment };
    const GLint size[2] = { (int)(fragment - vertex), (int)(end - fragment) };
    GLuint p = glCreateProgram();
    char log[2048] = "";
    GLint ok;
    for (int i = 0; i < 2; i++) {
        GLuint s = glCreateShader(i ? GL_FRAGMENT_SHADER : GL_VERTEX_SHADER);
        glShaderSource(s, 1, &at[i], &size[i]);
        glCompileShader(s);
        glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
        glGetShaderInfoLog(s, sizeof log, 0, log);
        if (!ok) fprintf(stderr, "%s", log), hew_die("GL refused a shader");
        glAttachShader(p, s);
        glDeleteShader(s);
    }
    glLinkProgram(p);
    glGetProgramiv(p, GL_LINK_STATUS, &ok);
    glGetProgramInfoLog(p, sizeof log, 0, log);
    if (!ok) fprintf(stderr, "%s", log), hew_die("GL refused a program");
    hew_gl.programs[hew_gl.made++] = p;
}

static void hew_screen_memory(const void *xs, uint32_t n) {
    int rows = (int)(n / 4096), rest = (int)(n % 4096);
    // 16384 rows is the least GL 4.5 allows, and the most `n` comes to
    glDeleteTextures(1, &hew_gl.memory);
    glCreateTextures(GL_TEXTURE_2D, 1, &hew_gl.memory);
    glTextureStorage2D(hew_gl.memory, 1, GL_R8UI, 4096, rows + (rest > 0));
    glTextureParameteri(hew_gl.memory, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
    glTextureParameteri(hew_gl.memory, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
    glBindTextureUnit(0, hew_gl.memory);
    if (rows) glTextureSubImage2D(hew_gl.memory, 0, 0, 0, 4096, rows,
        GL_RED_INTEGER, GL_UNSIGNED_BYTE, xs);
    if (rest) glTextureSubImage2D(hew_gl.memory, 0, 0, rows, rest, 1,
        GL_RED_INTEGER, GL_UNSIGNED_BYTE, (const char *)xs + 4096 * (size_t)rows);
}

static void hew_screen_patch(uint32_t at, const uint8_t *xs, uint32_t n) {
    while (n) {
        uint32_t x = at % 4096, k = n < 4096 - x ? n : 4096 - x;
        glTextureSubImage2D(hew_gl.memory, 0, (GLint)x, (GLint)(at / 4096), (GLsizei)k, 1,
            GL_RED_INTEGER, GL_UNSIGNED_BYTE, xs);
        at += k, xs += k, n -= k;
    }
}

static void hew_screen_view(const GLint *ws) {
    for (int i = 0; i < 2; i++)
        glProgramUniform1iv(hew_gl.programs[i],
            glGetUniformLocation(hew_gl.programs[i], "view"), 16, ws);
}

static void hew_screen_corners(const void *xs, uint32_t n) {
    glNamedBufferData(hew_gl.buffer, (GLsizeiptr)n * 64, xs, GL_STREAM_DRAW);
}

static void hew_screen_clear(void) {
    glColorMask(1, 1, 1, 1);
    glDepthMask(1);
    glClearNamedFramebufferuiv(hew_gl.frame, GL_COLOR, 0, (GLuint[4]){0});
    glClearNamedFramebufferfi(hew_gl.frame, GL_DEPTH_STENCIL, 0, 0.0f, 0);
}

static void hew_screen_draw(uint32_t from, uint32_t to, uint32_t how) {
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER, hew_gl.frame);
    glViewport(0, 0, hew_gl.width, hew_gl.height);
    glUseProgram(hew_gl.programs[0]);
    glColorMask(how != 1, 1, 1, 1);
    glDepthMask(how == 0 || how == 2);
    (how == 1 || how >= 4 ? glDisable : glEnable)(GL_DEPTH_TEST);
    glDepthFunc(GL_GEQUAL);
    (how == 1 || how == 2 ? glEnable : glDisable)(GL_STENCIL_TEST);
    glStencilFunc(how == 1 ? GL_ALWAYS : GL_NOTEQUAL, 0, 1);
    glStencilOp(GL_ZERO, how == 1 ? GL_INVERT : GL_ZERO,
        how == 1 ? GL_INVERT : GL_ZERO);
    if (how == 3 || how == 4) glTextureBarrier();
    glDrawArrays(GL_TRIANGLES, (int)from, (int)(to - from));
}

static void hew_screen_pixels(uint32_t w, uint32_t h, void *into) {
    glBindFramebuffer(GL_READ_FRAMEBUFFER, hew_gl.frame);
    glReadPixels(0, 0, (GLsizei)w, (GLsizei)h, GL_RED_INTEGER,
        GL_UNSIGNED_BYTE, into);
}

static void hew_screen_show(void) {
    int w, h;
    SDL_GL_GetDrawableSize(hew_gl.window, &w, &h);
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER, 0);
    glViewport(0, 0, w, h);
    glUseProgram(hew_gl.programs[1]);
    glColorMask(1, 1, 1, 1);
    glDisable(GL_DEPTH_TEST);
    glDisable(GL_STENCIL_TEST);
    glTextureBarrier();
    glDrawArrays(GL_TRIANGLES, 0, 3);
    SDL_GL_SwapWindow(hew_gl.window);
}

static uint32_t hew_screen_event(int32_t *code, int32_t *by) {
    SDL_Event e;
    while (SDL_PollEvent(&e)) switch (e.type) {
    case SDL_QUIT:
        return 6;
    case SDL_KEYDOWN: case SDL_KEYUP:
        if (e.key.repeat) break;
        *code = e.key.keysym.scancode;
        return e.type == SDL_KEYDOWN ? 1 : 2;
    case SDL_MOUSEMOTION:
        *code = e.motion.xrel;
        *by = e.motion.yrel;
        return 3;
    case SDL_MOUSEBUTTONDOWN: case SDL_MOUSEBUTTONUP:
        *code = e.button.button;
        return e.type == SDL_MOUSEBUTTONDOWN ? 4 : 5;
    }
    return 0;
}

static uint32_t hew_screen_now(void) { return SDL_GetTicks() - hew_gl.start; }
