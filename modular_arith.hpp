#ifndef SAT_PLUS_MODULAR_ARITH_HPP
#define SAT_PLUS_MODULAR_ARITH_HPP

// Module 2: portable modular arithmetic, deterministic 64-bit primality, RNS
// prime allocation, and arbitrary-precision Garner CRT reconstruction.
// Main results: modular residues, primality decisions, Bezout coefficients,
// prime lists, and exact nonnegative CRT reconstructions.
// Inputs: standard integer values, residue lists, and positive moduli where
// required; individual declarations below document their preconditions.
// Outputs: reduced residues, Boolean primality results, ascending prime lists,
// and arbitrary-precision canonical CRT values. Invalid inputs, unavailable
// prime capacity, and unrepresentable signed Bezout coefficients are reported
// with standard exceptions as documented by each API. All arithmetic is ISO
// C++20 and uses no compiler extensions.

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace sat_plus {

// Computes (a+b) modulo m without overflowing. Inputs are uint64 values; m==0
// follows Lean's convention and returns 0. Output is in [0,m) when m>0.
std::uint64_t addMod(std::uint64_t a, std::uint64_t b, std::uint64_t m);
// Computes (a-b) modulo m without underflow. Inputs/outputs follow addMod.
std::uint64_t subMod(std::uint64_t a, std::uint64_t b, std::uint64_t m);
// Computes (a*b) modulo m using portable 64-bit modular arithmetic; no
// intermediate product overflows. m==0 returns 0; output is in [0,m) for m>0.
std::uint64_t mulMod(std::uint64_t a, std::uint64_t b, std::uint64_t m);
// Computes a^exponent modulo m by binary exponentiation. Inputs are an
// unsigned base/exponent/modulus; m<=1 returns 0, as in Lean STEP 2.
std::uint64_t powMod(std::uint64_t base, std::uint64_t exponent,
                     std::uint64_t m);
// Reduces a signed int64 input to [0,m). Inputs require m>0; m==0 throws
// std::invalid_argument. Handles INT64_MIN without signed overflow.
std::uint64_t intMod(std::int64_t value, std::uint64_t m);

// Bezout result for signed 64-bit inputs. gcd is nonnegative and exact; x,y
// satisfy a*x+b*y=gcd when their exact coefficients fit in int64_t. If a
// coefficient cannot be represented, extGcd throws std::overflow_error.
struct ExtendedGcdResult {
    std::uint64_t gcd{};
    std::int64_t x{};
    std::int64_t y{};
};
// Computes the extended Euclidean algorithm. Inputs are signed 64-bit values,
// including INT64_MIN; output and overflow behavior are documented above.
ExtendedGcdResult extGcd(std::int64_t a, std::int64_t b);
// Computes the multiplicative inverse of a modulo m. Inputs require m>=2 and
// gcd(a,m)==1; returns a value in [0,m), else throws invalid_argument or
// domain_error respectively.
std::uint64_t invMod(std::uint64_t a, std::uint64_t m);
// Deterministic primality test for all uint64 inputs. Input is n; output states
// whether n is prime.
bool isPrimeComputable(std::uint64_t n);
// Returns the least odd prime strictly greater than bound. Throws
// overflow_error if no larger uint64 candidate is representable.
std::uint64_t nextPrimeAbove(std::uint64_t bound);

// Unsigned arbitrary-precision integer in little-endian base-2^32 limbs.
// Main result: exact nonnegative values for CRT products/reconstructions that
// exceed uint64_t. Inputs/outputs are value types; arithmetic is exact.
class BigUint {
public:
    // Constructs zero, or the exact value of a uint64 input.
    BigUint() = default;
    explicit BigUint(std::uint64_t value);

    // Returns true iff the represented value is zero; input is this value.
    bool isZero() const noexcept;
    // Returns the exact decimal representation; input is this value.
    std::string toString() const;
    // Returns the remainder modulo a positive uint64 modulus; m==0 throws.
    std::uint64_t mod(std::uint64_t m) const;
    // Returns an exact uint64 value, or throws overflow_error if too large.
    std::uint64_t toUint64() const;
    // Compares nonnegative values exactly. Input is rhs; output follows ordering.
    bool operator==(const BigUint& rhs) const noexcept;
    bool operator<(const BigUint& rhs) const noexcept;

    // Adds rhs exactly in place. Inputs are the current value and rhs.
    BigUint& operator+=(const BigUint& rhs);
    // Multiplies exactly by a uint64 value in place. Inputs are this and factor.
    BigUint& multiplyBy(std::uint64_t factor);
    // Divides by a positive uint64 divisor in place and returns the remainder.
    // Input is this value; m==0 throws std::invalid_argument.
    std::uint64_t divideBy(std::uint64_t divisor);

private:
    std::vector<std::uint32_t> limbs_;
    void normalize() noexcept;
};

// Allocates ascending distinct odd primes, each strictly above minPrimeBound,
// until their product strictly exceeds targetProduct. maxPrimes is a hard cap;
// insufficient capacity throws length_error. Inputs/output are exact values.
// Since the returned primes are distinct primes, they are pairwise coprime.
std::vector<std::uint64_t> allocateModularPrimes(
    std::uint64_t minPrimeBound, const BigUint& targetProduct,
    std::size_t maxPrimes);
// Precomputes Garner inverse rows. Input primes must be distinct primes;
// output row r contains (p_j^-1 mod p_r) for each j<r.
std::vector<std::vector<std::uint64_t>> precomputeGarnerTable(
    const std::vector<std::uint64_t>& primes);
// Computes mixed-radix digits from corresponding prime residues and a Garner
// table. Inputs must have equal lengths and a matching, valid inverse table.
std::vector<std::uint64_t> computeMixedRadixDigits(
    const std::vector<std::uint64_t>& primes,
    const std::vector<std::uint64_t>& residues,
    const std::vector<std::vector<std::uint64_t>>& garnerTable);
// Evaluates mixed-radix digits exactly as a BigUint. Input vectors must have
// equal lengths and every digit must be less than its corresponding prime.
BigUint evalMixedRadixValue(const std::vector<std::uint64_t>& primes,
                            const std::vector<std::uint64_t>& alphas);
// Reconstructs the unique canonical value in [0, product(primes)) matching all
// residues. Inputs follow computeMixedRadixDigits; output is arbitrary precision.
BigUint garnerReconstruct(
    const std::vector<std::uint64_t>& primes,
    const std::vector<std::uint64_t>& residues,
    const std::vector<std::vector<std::uint64_t>>& garnerTable);

} // namespace sat_plus

#endif // SAT_PLUS_MODULAR_ARITH_HPP
