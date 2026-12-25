#version 450 core
// Corners in, the 8-bit picture out. Four programs' worth of source in one
// file, each ended by a comment of dashes: vertex and fragment of what draws
// the picture, then of what shows it.
//
// view: 0 cosine, 1 sine, 2 width, 3 height, each with 65536 times that of
// what is drawn when the picture is rolled, which is about its middle, 4 horizon, 5 rise (how many
// 8192ths of a pixel a unit of z is, one unit away), 6 the shade tables,
// 7 the colours, 8 the blend table, 9 how many shades, and 256 times how far
// right what is drawn is and 1048576 times how far down, 10 angle, and 2048 times
// how much of the dark is gone, in 512ths,
// 11 the sky's horizon, 12 how far the colours shown go to 13, 14, 15,
// 256 times how far it is rolled, clockwise, in 2048ths of a turn, and 1048576
// times how much brighter it is; 14 and 13 have 256 times where the table for
// that is, 13 in 8192s and 14 what is left.
layout(location = 0) in ivec4 a;   // x, y, z from the eye; u
layout(location = 1) in ivec4 b;   // v, and the tile: where, wide, stride
layout(location = 2) in ivec4 c;   // v wraps at, shade, remap, fog
layout(location = 3) in ivec4 d;   // first column and last times 65536;
                                   // 256ths to the right; kind; nearer by
// In a mirror (kind 32) x and y are 16ths of a unit right and ahead as the
// eye behind it has them, and kind's 256ths are that eye's angle. Otherwise
// kind's 128ths are how far behind everything else it goes, 0 to 3. What is
// flat has for z its first row and last times 65536, or 0 for all there are.
layout(binding = 1) uniform usampler2D picture;   // for its size
uniform int view[16];
out vec2 uv;
out float far;
flat out ivec4 tile;               // where, wide, stride, v wraps at
flat out ivec4 look;               // shade, remap, fog, kind
flat out ivec4 span;               // first and last column, u, v
void main() {
    tile = ivec4(b.yzw, c.x);
    look = ivec4(c.yzw, d.z);
    span = ivec4(d.x & 65535, d.x >> 16, a.w, b.x);
    vec2 size = vec2(view[2] & 65535, view[3] & 65535);
    vec2 wide = vec2(view[2] >> 16, view[3] >> 16);
    vec2 whole = vec2(textureSize(picture, 0));       // more, for a monitor's
    uv = vec2(a.w, b.x) / 2048.0;
    if ((d.z & 8) != 0) {          // flat: x and y are 16ths of a pixel
        far = 0.0;
        span.zw = ivec2(a.z & 65535, a.z == 0 ? 65535 : a.z >> 16);
        gl_Position = vec4(vec2(a.xy) / 8.0 / whole - 1.0, 0.5, 1.0);
        return;
    }
    vec2 turn = vec2(view[0], view[1]) / 16384.0;
    float w = dot(vec2(a.xy), turn);
    float across = float(a.y) * turn.x - float(a.x) * turn.y + float(d.y) / 256.0;
    if ((d.z & 32) != 0) {
        w = float(a.y) / 16.0;
        across = -(float(a.x) / 16.0 + float(d.y) / 256.0);
    }
    far = w;
    // the original samples column x at x, and row y at y + 1
    float col = 0.5 * size.x * (across + w) + 0.5 * (wide.x - size.x) * w + 0.5 * w;
    float row = float(view[4]) * w + float(a.z) * float(view[5]) / 8192.0 - 0.5 * w;
    if ((view[12] >> 8 & 4095) != 0) {
        float lean = radians(float(view[12] >> 8 & 4095) * 360.0 / 2048.0);
        vec2 p = vec2(col, row) - 0.5 * wide * w;
        col = p.x * cos(lean) - p.y * sin(lean) + 0.5 * size.x * w;
        row = p.x * sin(lean) + p.y * cos(lean) + 0.5 * size.y * w;
    }
    col += float(view[9] >> 8 & 4095) * w;
    row += float(view[9] >> 20) * w;
    gl_Position = vec4(2.0 * col / whole.x - w, 2.0 * row / whole.y - w,
                       1.0 + float(d.w) / 4096.0, w);
    if ((d.z & 32) == 0) gl_Position.z *= exp2(-30.0 * float(d.z >> 7));
}
//----
#version 450 core
layout(binding = 0) uniform usampler2D bytes;
layout(binding = 1) uniform usampler2D picture;
uniform int view[16];
in vec2 uv;
in float far;
flat in ivec4 tile;
flat in ivec4 look;
flat in ivec4 span;
layout(location = 0) out uint pixel;
int peek(int at) { return int(texelFetch(bytes, ivec2(at & 4095, at >> 12), 0).r); }
// kind: 1 sky, 2 see-through where 255, 4 blended, 8 flat, 16 blended the
// other way round, 32 in a mirror, 64 what is there already
void main() {
    ivec2 here = ivec2(gl_FragCoord.xy);
    int across = view[2] & 65535, wide = view[2] >> 16, kind = look.w;
    ivec2 from = (kind & 8) != 0 ? ivec2(0) : ivec2(view[9] >> 8 & 4095, view[9] >> 20);
    int col = here.x - from.x, row = here.y - from.y;
    if ((kind & 8) != 0) {
        if (row < span.z || row > span.w) discard;
    } else if (col < 0 || row < 0 || col >= across || row >= (view[3] & 65535)) discard;
    if ((kind & 8) == 0 && (view[12] >> 8 & 4095) != 0) {
        float lean = radians(float(view[12] >> 8 & 4095) * 360.0 / 2048.0);
        vec2 p = gl_FragCoord.xy - vec2(from) - 0.5 * vec2(across, view[3] & 65535);
        col = int(floor(p.x * cos(lean) + p.y * sin(lean) + 0.5 * float(wide)));
        row = int(floor(p.y * cos(lean) - p.x * sin(lean) + 0.5 * float(view[3] >> 16)));
    }
    if ((kind & 32) != 0) col = min(wide - col, wide - 1);
    if (col < span.x || col > span.y) discard;
    if ((kind & 64) != 0) {
        // when it is flat, twice as big
        ivec2 low = ivec2(view[9] >> 8 & 4095, view[9] >> 20);
        pixel = texelFetch(picture, (kind & 8) != 0 ? low + (here - low) / 2 : here, 0).r;
        return;
    }
    int at, dark, fog = look.z * (512 - (view[10] >> 11)) / 512;
    if ((kind & 1) != 0) {
        // eight tiles go round once; span.z is which, three bits each, and
        // span.w is how far the picture is panned down
        int turn = (int(floor(float((col - wide / 2) * 512) / float(across)))
            + ((kind & 32) != 0 ? kind >> 8 : view[10])) & 2047;
        int along = turn * tile.y >> 8;
        int which = (span.z >> (3 * (along / tile.y))) & 7;
        float down = float(span.w) / 256.0
            + float(row - view[11] + 1) * 320.0 / float(across);
        at = tile.x + (which * tile.y + along % tile.y) * tile.z
            + (int(floor(down)) & (tile.w - 1));
        dark = look.x + (fog >> 9);
    } else {
        ivec2 t = ivec2(floor(uv));
        t.x %= tile.y;
        if (t.x < 0) t.x += tile.y;
        at = tile.x + t.x * tile.z + (t.y & (tile.w - 1));
        dark = look.x + int(far * float(fog) / 1048576.0);
    }
    int ink = peek(at);
    if ((kind & 2) != 0 && ink == 255) discard;
    if (look.y != 0) ink = peek(look.y + ink);
    ink = peek(view[6] + clamp(dark, 0, (view[9] & 255) - 1) * 256 + ink);
    if ((kind & 4) != 0) {
        int under = int(texelFetch(picture, here, 0).r);
        ink = peek(view[8] + ((kind & 16) != 0 ? ink * 256 + under : under * 256 + ink));
    }
    pixel = uint(ink);
}
//----
#version 450 core
out vec2 at;
void main() {
    vec2 p = vec2(gl_VertexID == 1 ? 3.0 : -1.0, gl_VertexID == 2 ? 3.0 : -1.0);
    at = vec2(p.x + 1.0, 1.0 - p.y) / 2.0;
    gl_Position = vec4(p, 0.0, 1.0);
}
//----
#version 450 core
layout(binding = 0) uniform usampler2D bytes;
layout(binding = 1) uniform usampler2D picture;
uniform int view[16];
in vec2 at;
out vec4 colour;
void main() {
    int i = view[7] + 3 * int(texture(picture, at).r);
    vec3 c;
    for (int k = 0; k < 3; k++)
        c[k] = float(texelFetch(bytes, ivec2((i + k) & 4095, (i + k) >> 12), 0).r);
    // pain, and picking things up: so many 64ths of the way to a colour
    vec3 to = vec3(view[13] & 255, view[14] & 255, view[15]);
    c = floor(mix(c, to, float(view[12] & 255) / 64.0));
    // brighter: a table of sixty-four for each step of it
    int up = view[12] >> 20, table = (view[13] >> 8) * 8192 + (view[14] >> 8) + up * 64;
    if (up != 0) for (int k = 0; k < 3; k++) {
        int j = table + int(c[k]);
        c[k] = float(texelFetch(bytes, ivec2(j & 4095, j >> 12), 0).r);
    }
    c /= 63.0;
    colour = vec4(c, 1.0);
}
//----
