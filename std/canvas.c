// What `std/canvas.hew` promises, over SDL2 and GL 4.5. Trusted: keep it
// small. Any failure ends the process. A function's comment says which
// `requires` it leans on; what it leans on is not checked again here.
#define GL_GLEXT_PROTOTYPES
#include <SDL2/SDL.h>
#include <SDL2/SDL_opengl.h>

// A `Look`, with every field four bytes so that two may be compared as bytes.
struct hew_canvas_look {
    uint32_t source, under, depth, sides, stencil, paints, paints_alpha, hides;
    float nudge, nudge_slope;
    int32_t left, top;
    uint32_t across, down;
};

// The most of each that the `requires` of `texture`, `mesh` and `program` let in.
enum { HEW_TEXTURES = 65536, HEW_MESHES = 1048576, HEW_PROGRAMS = 64 };

static struct {
    SDL_Window *window;
    SDL_GLContext context;
    int width, height;
    uint32_t start, textures, meshes, programs;
    GLuint frame, colour, depth, array;
    struct { GLuint id; GLenum format; uint32_t levels; bool cube; } texture[HEW_TEXTURES];
    struct { GLuint corners, indices; } mesh[HEW_MESHES];
    struct { GLuint id; GLint values; } program[HEW_PROGRAMS];
    // what GL was last told, so that it is not told again
    struct hew_canvas_look look;
    bool looked;
    GLuint used, bound, unit[8];
} hew_cv;

static void hew_canvas_sdl(bool ok) {
    if (ok) return;
    fprintf(stderr, "%s\n", SDL_GetError());
    hew_die("the window system refused");
}

static void GLAPIENTRY hew_canvas_error(GLenum source, GLenum type, GLuint id,
        GLenum severity, GLsizei n, const GLchar *what, const void *user) {
    (void)source; (void)id; (void)severity; (void)n; (void)user;
    if (type != GL_DEBUG_TYPE_ERROR) return;
    fprintf(stderr, "%s\n", what);
    hew_die("GL refused");
}

static void hew_canvas_clear(bool picture, bool depth, bool stencil) {
    // a clear keeps to the masks and the box, so they are opened first
    glColorMask(1, 1, 1, 1);
    glDepthMask(1);
    glScissor(0, 0, hew_cv.width, hew_cv.height);
    hew_cv.looked = false;
    if (picture) glClearNamedFramebufferfv(hew_cv.frame, GL_COLOR, 0, (GLfloat[4]){0});
    if (depth) glClearNamedFramebufferfv(hew_cv.frame, GL_DEPTH, 0, (GLfloat[1]){1});
    if (stencil) glClearNamedFramebufferiv(hew_cv.frame, GL_STENCIL, 0, (GLint[1]){0});
}

// Leans on: `width` and `height` in 1 .. 8192, which GL 4.5 always has room for.
static void hew_canvas_open(uint32_t w, uint32_t h, bool shown) {
    if (hew_cv.window) hew_die("a second canvas");
    hew_canvas_sdl(!SDL_InitSubSystem(SDL_INIT_VIDEO));
    SDL_GL_ResetAttributes();
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MAJOR_VERSION, 4);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MINOR_VERSION, 5);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_PROFILE_MASK, SDL_GL_CONTEXT_PROFILE_CORE);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_FLAGS, SDL_GL_CONTEXT_DEBUG_FLAG);
    hew_cv.window = SDL_CreateWindow("hew", SDL_WINDOWPOS_CENTERED,
        SDL_WINDOWPOS_CENTERED, (int)w, (int)h, SDL_WINDOW_OPENGL
        | SDL_WINDOW_RESIZABLE | (shown ? 0 : SDL_WINDOW_HIDDEN));
    hew_canvas_sdl(hew_cv.window);
    hew_cv.context = SDL_GL_CreateContext(hew_cv.window);
    hew_canvas_sdl(hew_cv.context);
    SDL_GL_SetSwapInterval(shown);
    hew_cv.width = (int)w;
    hew_cv.height = (int)h;
    glEnable(GL_DEBUG_OUTPUT);
    glEnable(GL_DEBUG_OUTPUT_SYNCHRONOUS);
    glDebugMessageCallback(hew_canvas_error, 0);

    glCreateRenderbuffers(1, &hew_cv.colour);
    glNamedRenderbufferStorage(hew_cv.colour, GL_RGBA8, (int)w, (int)h);
    glCreateRenderbuffers(1, &hew_cv.depth);
    glNamedRenderbufferStorage(hew_cv.depth, GL_DEPTH24_STENCIL8, (int)w, (int)h);
    glCreateFramebuffers(1, &hew_cv.frame);
    glNamedFramebufferRenderbuffer(hew_cv.frame, GL_COLOR_ATTACHMENT0,
        GL_RENDERBUFFER, hew_cv.colour);
    glNamedFramebufferRenderbuffer(hew_cv.frame, GL_DEPTH_STENCIL_ATTACHMENT,
        GL_RENDERBUFFER, hew_cv.depth);
    if (glCheckNamedFramebufferStatus(hew_cv.frame, GL_FRAMEBUFFER)
            != GL_FRAMEBUFFER_COMPLETE) hew_die("GL refused the picture");
    glBindFramebuffer(GL_FRAMEBUFFER, hew_cv.frame);

    // a `Corner`, as hewc lays it out
    static const struct { GLint n; GLenum type; GLboolean unit; GLuint at; } part[6] = {
        {4, GL_FLOAT, 0, 0}, {2, GL_FLOAT, 0, 16}, {3, GL_FLOAT, 0, 24},
        {3, GL_FLOAT, 0, 36}, {3, GL_FLOAT, 0, 48}, {4, GL_UNSIGNED_BYTE, 1, 60}};
    glCreateVertexArrays(1, &hew_cv.array);
    for (GLuint i = 0; i < 6; i++) {
        glEnableVertexArrayAttrib(hew_cv.array, i);
        glVertexArrayAttribFormat(hew_cv.array, i, part[i].n, part[i].type,
            part[i].unit, part[i].at);
        glVertexArrayAttribBinding(hew_cv.array, i, 0);
    }
    glBindVertexArray(hew_cv.array);

    // row 0 of the picture is its top, as of a texture sent or grabbed
    glClipControl(GL_UPPER_LEFT, GL_ZERO_TO_ONE);
    glViewport(0, 0, (int)w, (int)h);
    glDisable(GL_DITHER);
    glEnable(GL_BLEND);
    glEnable(GL_DEPTH_TEST);
    glEnable(GL_SCISSOR_TEST);
    glEnable(GL_POLYGON_OFFSET_FILL);
    glEnable(GL_TEXTURE_CUBE_MAP_SEAMLESS);
    glPixelStorei(GL_UNPACK_ALIGNMENT, 1);
    glPixelStorei(GL_PACK_ALIGNMENT, 1);
    hew_canvas_clear(true, true, true);
    hew_cv.start = SDL_GetTicks();
}

static void hew_canvas_close(void) {
    for (uint32_t i = 0; i < hew_cv.textures; i++)
        glDeleteTextures(1, &hew_cv.texture[i].id);
    for (uint32_t i = 0; i < hew_cv.meshes; i++) {
        glDeleteBuffers(1, &hew_cv.mesh[i].corners);
        glDeleteBuffers(1, &hew_cv.mesh[i].indices);
    }
    for (uint32_t i = 0; i < hew_cv.programs; i++)
        glDeleteProgram(hew_cv.program[i].id);
    glDeleteVertexArrays(1, &hew_cv.array);
    glDeleteFramebuffers(1, &hew_cv.frame);
    glDeleteRenderbuffers(1, &hew_cv.colour);
    glDeleteRenderbuffers(1, &hew_cv.depth);
    SDL_GL_DeleteContext(hew_cv.context);
    SDL_DestroyWindow(hew_cv.window);
    SDL_QuitSubSystem(SDL_INIT_VIDEO);
    if (!SDL_WasInit(0)) SDL_Quit();        // `sound` may still be playing
    memset(&hew_cv, 0, sizeof hew_cv);
}

// Leans on: `programs < 64`, and `from < middle < to <= len(xs)`.
static void hew_canvas_program(const char *xs, uint32_t from, uint32_t middle,
        uint32_t to) {
    // a length GL reads as negative would mean: up to the first 0
    if (middle - from > INT32_MAX || to - middle > INT32_MAX)
        hew_die("GL refused a shader of 2 GiB");
    const char *at[2] = { xs + from, xs + middle };
    const GLint size[2] = { (GLint)(middle - from), (GLint)(to - middle) };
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
    hew_cv.program[hew_cv.programs].id = p;
    hew_cv.program[hew_cv.programs++].values = glGetUniformLocation(p, "v");
}

// The bytes of a level: `level_bytes` of the contract.
static size_t hew_canvas_bytes(GLenum format, uint32_t across, uint32_t side) {
    if (format == GL_RGBA8) return (size_t)across * side * 4;
    return (size_t)((across + 3) / 4) * ((side + 3) / 4)
        * (format == GL_COMPRESSED_RGBA_S3TC_DXT1_EXT ? 8 : 16);
}

// Leans on: `t` a texture and no `Distance`, `level` under its levels, `face` under its faces,
// `across` and `side` that level's size, and `level_bytes` of them being there
// at `xs`: GL reads exactly those.
static void hew_canvas_send(uint32_t t, uint32_t face, uint32_t level,
        uint32_t across, uint32_t side, const void *xs) {
    GLuint id = hew_cv.texture[t].id;
    GLenum format = hew_cv.texture[t].format;
    GLint l = (GLint)level, z = (GLint)face;
    GLsizei w = (GLsizei)across, h = (GLsizei)side;
    GLsizei n = (GLsizei)hew_canvas_bytes(format, across, side);
    if (level >= hew_cv.texture[t].levels) return;     // smaller than 1 by 1
    if (format == GL_RGBA8) {
        if (hew_cv.texture[t].cube)
            glTextureSubImage3D(id, l, 0, 0, z, w, h, 1, GL_RGBA, GL_UNSIGNED_BYTE, xs);
        else
            glTextureSubImage2D(id, l, 0, 0, w, h, GL_RGBA, GL_UNSIGNED_BYTE, xs);
    } else if (hew_cv.texture[t].cube)
        glCompressedTextureSubImage3D(id, l, 0, 0, z, w, h, 1, format, n, xs);
    else
        glCompressedTextureSubImage2D(id, l, 0, 0, w, h, format, n, xs);
}

// Leans on: room for one more; sides in 1 .. 8192, a cube's equal; levels in
// 1 .. 14; `form` one of `Form`'s five.
static void hew_canvas_texture(uint32_t w, uint32_t h, uint32_t levels,
        uint32_t form, bool cube, bool repeats, bool smooth) {
    static const GLenum formats[5] = { GL_RGBA8, GL_COMPRESSED_RGBA_S3TC_DXT1_EXT,
        GL_COMPRESSED_RGBA_S3TC_DXT3_EXT, GL_COMPRESSED_RGBA_S3TC_DXT5_EXT,
        GL_DEPTH_COMPONENT24 };
    uint32_t t = hew_cv.textures++, most = 1;
    while ((w > h ? w : h) >> most) most++;            // GL has no more than these
    if (levels > most) levels = most;
    hew_cv.texture[t].format = formats[form];
    hew_cv.texture[t].levels = levels;
    hew_cv.texture[t].cube = cube;
    GLuint id;
    glCreateTextures(cube ? GL_TEXTURE_CUBE_MAP : GL_TEXTURE_2D, 1, &id);
    hew_cv.texture[t].id = id;
    glTextureStorage2D(id, (GLsizei)levels, formats[form], (GLsizei)w, (GLsizei)h);
    GLint wrap = repeats ? GL_REPEAT : GL_CLAMP_TO_EDGE;
    glTextureParameteri(id, GL_TEXTURE_WRAP_S, wrap);
    glTextureParameteri(id, GL_TEXTURE_WRAP_T, wrap);
    glTextureParameteri(id, GL_TEXTURE_MAG_FILTER, smooth ? GL_LINEAR : GL_NEAREST);
    glTextureParameteri(id, GL_TEXTURE_MIN_FILTER,
        levels > 1 ? smooth ? GL_LINEAR_MIPMAP_LINEAR : GL_NEAREST_MIPMAP_NEAREST
                   : smooth ? GL_LINEAR : GL_NEAREST);
    // Seen aslant it is sharp the long way, and not as blurred as the short way wants.
    if (smooth && levels > 1) glTextureParameterf(id, GL_TEXTURE_MAX_ANISOTROPY, 8);
    if (!form || form == 4) {
        for (uint32_t l = 0; l < levels; l++)
            glClearTexImage(id, (GLint)l, form ? GL_DEPTH_COMPONENT : GL_RGBA,
                form ? GL_FLOAT : GL_UNSIGNED_BYTE, 0);
        return;
    }
    // GL will not clear blocks, so zeros are sent: the first level's are most
    void *zeros = calloc(1, hew_canvas_bytes(formats[form], w, h));
    if (!zeros) hew_die("out of memory");
    for (uint32_t l = 0; l < levels; l++)
        for (uint32_t f = 0; f < (cube ? 6 : 1); f++)
            hew_canvas_send(t, f, l, w >> l ? w >> l : 1, h >> l ? h >> l : 1, zeros);
    free(zeros);
}

// Leans on: `t` a texture of RGBA or `Distance`, flat, no larger than the picture. GL
// takes the depth for the one and the colour for the other, by what `t` is.
static void hew_canvas_grab(uint32_t t, uint32_t w, uint32_t h) {
    glCopyTextureSubImage2D(hew_cv.texture[t].id, 0, 0, 0, 0, 0, (GLsizei)w, (GLsizei)h);
}

static void hew_canvas_fill(uint32_t m, const void *xs, uint32_t corners,
        const void *is, uint32_t indices, GLenum use) {
    glNamedBufferData(hew_cv.mesh[m].corners, (GLsizeiptr)corners * 64, xs, use);
    glNamedBufferData(hew_cv.mesh[m].indices, (GLsizeiptr)indices * 4, is, use);
}

// Leans on: room for one more, and every index under `corners`. `draw` reads
// corners at the indices with no other check.
static void hew_canvas_mesh(const void *xs, uint32_t corners, const void *is,
        uint32_t indices) {
    uint32_t m = hew_cv.meshes++;
    glCreateBuffers(1, &hew_cv.mesh[m].corners);
    glCreateBuffers(1, &hew_cv.mesh[m].indices);
    hew_canvas_fill(m, xs, corners, is, indices, GL_STATIC_DRAW);
}

// Leans on: `m` a mesh, and `corners` what it has, so its indices still hold.
// New storage each time, so the card is not waited for.
static void hew_canvas_move(uint32_t m, const void *xs, uint32_t corners) {
    glNamedBufferData(hew_cv.mesh[m].corners, (GLsizeiptr)corners * 64, xs,
        GL_STREAM_DRAW);
}

// Leans on: `m` a mesh, and every index under `corners`.
static void hew_canvas_remake(uint32_t m, const void *xs, uint32_t corners,
        const void *is, uint32_t indices) {
    hew_canvas_fill(m, xs, corners, is, indices, GL_STREAM_DRAW);
}

// Leans on: each field of a sum being one of its variants.
static void hew_canvas_look(const struct hew_canvas_look *k) {
    static const GLenum factor[] = { GL_ZERO, GL_ONE, GL_SRC_COLOR,
        GL_ONE_MINUS_SRC_COLOR, GL_DST_COLOR, GL_ONE_MINUS_DST_COLOR, GL_SRC_ALPHA,
        GL_ONE_MINUS_SRC_ALPHA, GL_DST_ALPHA, GL_ONE_MINUS_DST_ALPHA };
    static const GLenum depth[] = { GL_LESS, GL_EQUAL, GL_ALWAYS };
    if (hew_cv.looked && !memcmp(k, &hew_cv.look, sizeof *k)) return;
    hew_cv.look = *k;
    hew_cv.looked = true;
    bool counts = k->stencil == 1 || k->stencil == 2;
    glBlendFunc(factor[k->source], factor[k->under]);
    glColorMask(!counts && k->paints, !counts && k->paints,
        !counts && k->paints, !counts && k->paints_alpha);
    glDepthMask(!counts && k->hides);
    glDepthFunc(depth[k->depth]);
    (k->sides == 2 ? glDisable : glEnable)(GL_CULL_FACE);
    glCullFace(k->sides == 1 ? GL_FRONT : GL_BACK);
    (k->stencil ? glEnable : glDisable)(GL_STENCIL_TEST);
    glStencilFunc(counts ? GL_ALWAYS : GL_EQUAL, 0, 255);
    // on failing the count, on failing the depth, on passing both
    glStencilOpSeparate(GL_FRONT, GL_KEEP, k->stencil == 2 ? GL_DECR_WRAP : GL_KEEP,
        k->stencil == 1 ? GL_INCR_WRAP : GL_KEEP);
    glStencilOpSeparate(GL_BACK, GL_KEEP, k->stencil == 2 ? GL_INCR_WRAP : GL_KEEP,
        k->stencil == 1 ? GL_DECR_WRAP : GL_KEEP);
    glPolygonOffset(k->nudge_slope, k->nudge);
    // The box, cut to the picture: GL refuses a size below 0, and in 64 bits
    // no sum here wraps.
    int64_t x0 = k->left, x1 = x0 + k->across, y0 = k->top, y1 = y0 + k->down;
    x0 = x0 < 0 ? 0 : x0 > hew_cv.width ? hew_cv.width : x0;
    x1 = x1 < x0 ? x0 : x1 > hew_cv.width ? hew_cv.width : x1;
    y0 = y0 < 0 ? 0 : y0 > hew_cv.height ? hew_cv.height : y0;
    y1 = y1 < y0 ? y0 : y1 > hew_cv.height ? hew_cv.height : y1;
    glScissor((GLint)x0, (GLint)y0, (GLsizei)(x1 - x0), (GLsizei)(y1 - y0));
}

// Leans on: `m` a mesh, `from .. to` inside its indices, `with` a program,
// `n` at most 256 and in fours, `count` at most 8, each of `textures` a texture.
static void hew_canvas_draw(uint32_t m, uint32_t from, uint32_t to, uint32_t with,
        const struct hew_canvas_look *look, const float *values, uint32_t n,
        const uint32_t *textures, uint32_t count) {
    GLuint p = hew_cv.program[with].id;
    if (n) glProgramUniform4fv(p, hew_cv.program[with].values, (GLsizei)(n / 4), values);
    if (from == to) return;
    if (to - from > INT32_MAX) hew_die("GL refused a draw of 2^31 indices");
    hew_canvas_look(look);
    if (hew_cv.used != p) glUseProgram(hew_cv.used = p);
    for (uint32_t i = 0; i < 8; i++) {
        GLuint id = i < count ? hew_cv.texture[textures[i]].id : 0;
        if (hew_cv.unit[i] != id) glBindTextureUnit(i, hew_cv.unit[i] = id);
    }
    if (hew_cv.bound != hew_cv.mesh[m].corners) {
        hew_cv.bound = hew_cv.mesh[m].corners;
        glVertexArrayVertexBuffer(hew_cv.array, 0, hew_cv.bound, 0, 64);
        glVertexArrayElementBuffer(hew_cv.array, hew_cv.mesh[m].indices);
    }
    glDrawElements(GL_TRIANGLES, (GLsizei)(to - from), GL_UNSIGNED_INT,
        (const void *)((size_t)from * 4));
}

// Leans on: `w` and `h` within the picture, and room at `into` for 4 bytes each.
static void hew_canvas_pixels(uint32_t w, uint32_t h, void *into) {
    glReadPixels(0, 0, (GLsizei)w, (GLsizei)h, GL_RGBA, GL_UNSIGNED_BYTE, into);
}

static void hew_canvas_show(void) {
    int w, h;
    SDL_GL_GetDrawableSize(hew_cv.window, &w, &h);
    glDisable(GL_SCISSOR_TEST);             // a blit keeps to the box too
    glBlitNamedFramebuffer(hew_cv.frame, 0, 0, 0, hew_cv.width, hew_cv.height,
        0, h, w, 0, GL_COLOR_BUFFER_BIT,    // the window's row 0 is its bottom
        w == hew_cv.width && h == hew_cv.height ? GL_NEAREST : GL_LINEAR);
    glEnable(GL_SCISSOR_TEST);
    SDL_GL_SwapWindow(hew_cv.window);
}

static uint32_t hew_canvas_event(int32_t *code, int32_t *by) {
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

static void hew_canvas_capture(bool held) {
    // a window nobody sees must not take the mouse from the one they do
    if (!(SDL_GetWindowFlags(hew_cv.window) & SDL_WINDOW_HIDDEN))
        SDL_SetRelativeMouseMode(held ? SDL_TRUE : SDL_FALSE);
}

static uint32_t hew_canvas_now(void) { return SDL_GetTicks() - hew_cv.start; }
