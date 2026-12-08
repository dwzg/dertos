#include <stdint.h>

namespace {

constexpr uint32_t polynomial = 0x82F63B78u;

// The division by the polynomial, one bit further.
constexpr uint32_t shift(uint32_t rest) noexcept
{
    return (rest & 1u) != 0 ? (rest >> 1) ^ polynomial : rest >> 1;
}

// A function applied a number of times that is known when compiling.
template <unsigned Times>
constexpr uint32_t repeat(uint32_t rest) noexcept
{
    for (unsigned i = 0; i < Times; ++i) {
        rest = shift(rest);
    }
    return rest;
}

} // namespace

// CRC-32C, one byte further: the C++ version of the function that the Rust
// core has as `checksum::with`.
extern "C" uint32_t checksum_with(uint32_t sum, uint8_t byte) noexcept
{
    return repeat<8>(sum ^ ~uint32_t{0} ^ byte) ^ ~uint32_t{0};
}
