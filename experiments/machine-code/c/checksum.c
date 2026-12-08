#include <stdint.h>

/* CRC-32C, one byte further: the C version of the function that the Rust
   core has as `checksum::with`. */
uint32_t checksum_with(uint32_t sum, uint8_t byte)
{
    uint32_t rest = sum ^ 0xFFFFFFFFu ^ byte;
    for (int bit = 0; bit < 8; bit++) {
        if (rest & 1u) {
            rest = (rest >> 1) ^ 0x82F63B78u;
        } else {
            rest = rest >> 1;
        }
    }
    return rest ^ 0xFFFFFFFFu;
}
