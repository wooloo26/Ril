#include <stdint.h>
#include <stdlib.h>

typedef struct {
    uint32_t x;
    uint32_t y;
} Pt;

typedef struct {
    Pt *data;
    size_t cap;
    size_t pos;
} Arena;

static uint32_t run_batch(Arena *arena) {
    size_t saved = arena->pos;
    Pt *pts = arena->data + arena->pos;
    arena->pos += 1000;
    for (uint32_t k = 0; k < 1000; k++) {
        pts[k].x = k;
        pts[k].y = k * 3u + 1u;
    }
    uint32_t acc = 0;
    for (size_t i = 0; i < 1000; i++) {
        acc += (pts[i].x + pts[i].y) & 0xFFFFu;
    }
    arena->pos = saved;
    return acc;
}

int main(void) {
    Arena arena;
    arena.data = (Pt *)malloc(sizeof(Pt) * 8192);
    if (!arena.data) {
        return 12;
    }
    arena.cap = 8192;
    arena.pos = 0;
    uint32_t total = 0;
    for (int r = 0; r < 100; r++) {
        total += run_batch(&arena);
    }
    free(arena.data);
    return (total == 199900000u && arena.pos == 0) ? 0 : 1;
}
