#include <stdint.h>
#include <stdlib.h>

static uint32_t crc32_step(uint32_t crc, uint32_t word) {
    for (int b = 0; b < 4; b++) {
        uint32_t byte = (word >> ((3 - b) * 8)) & 0xFFu;
        uint32_t c = crc ^ byte;
        for (int bit = 0; bit < 8; bit++) {
            c = (c & 1u) ? ((c >> 1) ^ 0xEDB88320u) : (c >> 1);
        }
        crc = c;
    }
    return crc;
}

int main(void) {
    uint8_t *buf = (uint8_t *)calloc(1024, 1);
    if (!buf) {
        return 12;
    }
    uint32_t crc = 0xFFFFFFFFu;
    for (uint32_t round = 0; round < 1000; round++) {
        for (uint32_t i = 0; i < 256; i++) {
            size_t off = (size_t)i * 4;
            uint32_t val = (round * 256u + i + 1u) * 2654435761u;
            buf[off] = (uint8_t)(val >> 24);
            buf[off + 1] = (uint8_t)(val >> 16);
            buf[off + 2] = (uint8_t)(val >> 8);
            buf[off + 3] = (uint8_t)(val & 0xFFu);
        }
        for (uint32_t i = 0; i < 256; i++) {
            size_t off = (size_t)i * 4;
            uint32_t word = ((uint32_t)buf[off] << 24)
                | ((uint32_t)buf[off + 1] << 16)
                | ((uint32_t)buf[off + 2] << 8)
                | (uint32_t)buf[off + 3];
            crc = crc32_step(crc, word);
        }
    }
    free(buf);
    uint32_t final_crc = crc ^ 0xFFFFFFFFu;
    return (final_crc != 0) ? 0 : 1;
}
