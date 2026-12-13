// Main results: portable modular arithmetic, deterministic prime allocation,
// exact BigUint operations, and canonical mixed-radix Garner reconstruction.
// Inputs: integers, prime-channel targets and residue vectors; outputs are
// exact or modular values, with invalid capacities and domains rejected by
// standard exceptions. See partSAT.tex (RNS/Garner sections) and
// P_NP_AlgorithmeImplementation.lean (allocateModularPrimes,
// computeMixedRadixDigits, evalMixedRadixValue, garnerReconstruct).
#include "modular_arith.hpp"

#include <algorithm>
#include <array>
#include <limits>
#include <utility>

namespace sat_plus {
namespace {

std::uint64_t addReduced(std::uint64_t a, std::uint64_t b,
                         std::uint64_t modulus) {
    // Preconditions: a,b < modulus and modulus > 0.
    return a >= modulus - b ? a - (modulus - b) : a + b;
}

bool fitsInt64Magnitude(std::uint64_t magnitude, bool negative) {
    const std::uint64_t maxPositive =
        static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max());
    return negative ? magnitude <= maxPositive + 1U : magnitude <= maxPositive;
}

std::int64_t signedFromMagnitude(std::uint64_t magnitude, bool negative) {
    if (!fitsInt64Magnitude(magnitude, negative)) {
        throw std::overflow_error("extended GCD coefficient exceeds int64_t");
    }
    if (!negative) {
        return static_cast<std::int64_t>(magnitude);
    }
    const std::uint64_t minMagnitude =
        static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()) + 1U;
    if (magnitude == minMagnitude) {
        return std::numeric_limits<std::int64_t>::min();
    }
    return -static_cast<std::int64_t>(magnitude);
}

std::uint64_t magnitudeOf(std::int64_t value) {
    if (value >= 0) {
        return static_cast<std::uint64_t>(value);
    }
    return static_cast<std::uint64_t>(-(value + 1)) + 1U;
}

} // namespace

std::uint64_t addMod(std::uint64_t a, std::uint64_t b, std::uint64_t m) {
    if (m == 0U) return 0U;
    return addReduced(a % m, b % m, m);
}

std::uint64_t subMod(std::uint64_t a, std::uint64_t b, std::uint64_t m) {
    if (m == 0U) return 0U;
    const std::uint64_t lhs = a % m;
    const std::uint64_t rhs = b % m;
    return lhs >= rhs ? lhs - rhs : m - (rhs - lhs);
}

std::uint64_t mulMod(std::uint64_t a, std::uint64_t b, std::uint64_t m) {
    if (m == 0U) return 0U;
    a %= m;
    b %= m;
    std::uint64_t result = 0U;
    while (b != 0U) {
        if ((b & 1U) != 0U) result = addReduced(result, a, m);
        b >>= 1U;
        if (b != 0U) a = addReduced(a, a, m);
    }
    return result;
}

std::uint64_t powMod(std::uint64_t base, std::uint64_t exponent,
                     std::uint64_t m) {
    if (m <= 1U) return 0U;
    std::uint64_t result = 1U % m;
    base %= m;
    while (exponent != 0U) {
        if ((exponent & 1U) != 0U) result = mulMod(result, base, m);
        exponent >>= 1U;
        if (exponent != 0U) base = mulMod(base, base, m);
    }
    return result;
}

std::uint64_t intMod(std::int64_t value, std::uint64_t m) {
    if (m == 0U) throw std::invalid_argument("modulus must be positive");
    if (value >= 0) return static_cast<std::uint64_t>(value) % m;
    const std::uint64_t magnitude = magnitudeOf(value) % m;
    return magnitude == 0U ? 0U : m - magnitude;
}

ExtendedGcdResult extGcd(std::int64_t a, std::int64_t b) {
    std::uint64_t oldR = magnitudeOf(a);
    std::uint64_t r = magnitudeOf(b);
    std::int64_t oldS = 1;
    std::int64_t s = 0;
    std::int64_t oldT = 0;
    std::int64_t t = 1;
    while (r != 0U) {
        const std::uint64_t quotient = oldR / r;
        const auto multiplySubtract = [quotient](std::int64_t lhs,
                                                 std::int64_t rhs) {
            const std::uint64_t rhsMag = magnitudeOf(rhs);
            if (rhsMag != 0U && quotient >
                    std::numeric_limits<std::uint64_t>::max() / rhsMag) {
                throw std::overflow_error("extended GCD coefficient intermediate overflow");
            }
            const std::uint64_t product = quotient * rhsMag;
            const std::uint64_t lhsMag = magnitudeOf(lhs);
            std::uint64_t resultMag = 0U;
            bool resultNegative = false;
            if (rhs >= 0) {
                if (lhs >= 0) {
                    resultNegative = lhsMag < product;
                    resultMag = resultNegative ? product - lhsMag : lhsMag - product;
                } else {
                    resultNegative = true;
                    if (lhsMag > std::numeric_limits<std::uint64_t>::max() - product)
                        throw std::overflow_error("extended GCD coefficient intermediate overflow");
                    resultMag = lhsMag + product;
                }
            } else {
                if (lhs >= 0) {
                    if (lhsMag > std::numeric_limits<std::uint64_t>::max() - product)
                        throw std::overflow_error("extended GCD coefficient intermediate overflow");
                    resultMag = lhsMag + product;
                } else {
                    resultNegative = lhsMag > product;
                    resultMag = resultNegative ? lhsMag - product : product - lhsMag;
                }
            }
            return signedFromMagnitude(resultMag, resultNegative);
        };
        const std::uint64_t nextR = oldR % r;
        const std::int64_t nextS = multiplySubtract(oldS, s);
        const std::int64_t nextT = multiplySubtract(oldT, t);
        oldR = r;
        r = nextR;
        oldS = s;
        s = nextS;
        oldT = t;
        t = nextT;
    }
    if (a < 0) {
        if (oldS == std::numeric_limits<std::int64_t>::min())
            throw std::overflow_error("extended GCD coefficient exceeds int64_t");
        oldS = -oldS;
    }
    if (b < 0) {
        if (oldT == std::numeric_limits<std::int64_t>::min())
            throw std::overflow_error("extended GCD coefficient exceeds int64_t");
        oldT = -oldT;
    }
    return {oldR, oldS, oldT};
}

std::uint64_t invMod(std::uint64_t a, std::uint64_t m) {
    if (m <= 1U) throw std::invalid_argument("inverse modulus must exceed one");
    a %= m;
    std::uint64_t oldR = m;
    std::uint64_t r = a;
    // The Euclidean coefficient of a is maintained modulo m. This recurrence
    // avoids signed coefficients and supports the entire uint64 modulus range.
    std::uint64_t oldT = 0U;
    std::uint64_t t = 1U;
    while (r != 0U) {
        const std::uint64_t q = oldR / r;
        const std::uint64_t nextR = oldR % r;
        const std::uint64_t nextT = subMod(oldT, mulMod(q % m, t, m), m);
        oldR = r;
        r = nextR;
        oldT = t;
        t = nextT;
    }
    if (oldR != 1U) throw std::domain_error("modular inverse does not exist");
    return oldT;
}

bool isPrimeComputable(std::uint64_t n) {
    if (n < 2U) return false;
    constexpr std::array<std::uint64_t, 12> smallPrimes{
        2U, 3U, 5U, 7U, 11U, 13U, 17U, 19U, 23U, 29U, 31U, 37U};
    for (const std::uint64_t p : smallPrimes) {
        if (n % p == 0U) return n == p;
    }
    std::uint64_t d = n - 1U;
    unsigned int shifts = 0U;
    while ((d & 1U) == 0U) { d >>= 1U; ++shifts; }
    constexpr std::array<std::uint64_t, 7> bases{
        2U, 325U, 9375U, 28178U, 450775U, 9780504U, 1795265022U};
    for (const std::uint64_t witness : bases) {
        const std::uint64_t a = witness % n;
        if (a == 0U) continue;
        std::uint64_t x = powMod(a, d, n);
        if (x == 1U || x == n - 1U) continue;
        bool composite = true;
        for (unsigned int i = 1U; i < shifts; ++i) {
            x = mulMod(x, x, n);
            if (x == n - 1U) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

std::uint64_t nextPrimeAbove(std::uint64_t bound) {
    if (bound >= std::numeric_limits<std::uint64_t>::max() - 1U) {
        throw std::overflow_error("no representable prime above bound");
    }
    std::uint64_t candidate = bound + 1U;
    if (candidate < 3U) candidate = 3U;
    if ((candidate & 1U) == 0U) ++candidate;
    while (true) {
        if (isPrimeComputable(candidate)) return candidate;
        if (candidate == 2U) candidate = 3U;
        else {
            if (candidate > std::numeric_limits<std::uint64_t>::max() - 2U)
                throw std::overflow_error("prime search exceeds uint64_t");
            candidate += 2U;
        }
    }
}

BigUint::BigUint(std::uint64_t value) {
    if (value != 0U) {
        limbs_.push_back(static_cast<std::uint32_t>(value));
        const std::uint32_t high = static_cast<std::uint32_t>(value >> 32U);
        if (high != 0U) limbs_.push_back(high);
    }
}

bool BigUint::isZero() const noexcept { return limbs_.empty(); }

void BigUint::normalize() noexcept {
    while (!limbs_.empty() && limbs_.back() == 0U) limbs_.pop_back();
}

std::string BigUint::toString() const {
    if (isZero()) return "0";
    std::vector<std::uint32_t> work = limbs_;
    std::string digits;
    while (!work.empty()) {
        std::uint64_t remainder = 0U;
        for (std::size_t i = work.size(); i > 0U; --i) {
            const std::uint64_t current = (remainder << 32U) | work[i - 1U];
            work[i - 1U] = static_cast<std::uint32_t>(current / 10U);
            remainder = current % 10U;
        }
        digits.push_back(static_cast<char>('0' + remainder));
        while (!work.empty() && work.back() == 0U) work.pop_back();
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}

std::uint64_t BigUint::mod(std::uint64_t m) const {
    if (m == 0U) throw std::invalid_argument("modulus must be positive");
    std::uint64_t result = 0U;
    for (std::size_t i = limbs_.size(); i > 0U; --i) {
        // Evaluate result*2^32 + limb via modular doubling, avoiding overflow.
        for (unsigned int bit = 0U; bit < 32U; ++bit) result = addMod(result, result, m);
        result = addMod(result, limbs_[i - 1U], m);
    }
    return result;
}

std::uint64_t BigUint::toUint64() const {
    if (limbs_.size() > 2U) throw std::overflow_error("BigUint does not fit uint64_t");
    const std::uint64_t low = limbs_.empty() ? 0U : limbs_[0];
    const std::uint64_t high = limbs_.size() < 2U ? 0U : limbs_[1];
    return low | (high << 32U);
}

bool BigUint::operator==(const BigUint& rhs) const noexcept { return limbs_ == rhs.limbs_; }
bool BigUint::operator<(const BigUint& rhs) const noexcept {
    if (limbs_.size() != rhs.limbs_.size()) return limbs_.size() < rhs.limbs_.size();
    for (std::size_t i = limbs_.size(); i > 0U; --i) {
        if (limbs_[i - 1U] != rhs.limbs_[i - 1U])
            return limbs_[i - 1U] < rhs.limbs_[i - 1U];
    }
    return false;
}

BigUint& BigUint::operator+=(const BigUint& rhs) {
    if (this == &rhs) {
        const BigUint copy(rhs);
        return *this += copy;
    }
    const std::size_t count = std::max(limbs_.size(), rhs.limbs_.size());
    limbs_.resize(count, 0U);
    std::uint64_t carry = 0U;
    for (std::size_t i = 0U; i < count; ++i) {
        const std::uint64_t sum = static_cast<std::uint64_t>(limbs_[i]) +
            (i < rhs.limbs_.size() ? rhs.limbs_[i] : 0U) + carry;
        limbs_[i] = static_cast<std::uint32_t>(sum);
        carry = sum >> 32U;
    }
    if (carry != 0U) limbs_.push_back(static_cast<std::uint32_t>(carry));
    return *this;
}

BigUint& BigUint::multiplyBy(std::uint64_t factor) {
    if (factor == 0U || isZero()) { limbs_.clear(); return *this; }
    const auto multiplySmall = [](std::vector<std::uint32_t>& limbs,
                                  std::uint32_t multiplier) {
        std::uint64_t carry = 0U;
        for (std::uint32_t& limb : limbs) {
            const std::uint64_t product = static_cast<std::uint64_t>(limb) * multiplier + carry;
            limb = static_cast<std::uint32_t>(product);
            carry = product >> 32U;
        }
        while (carry != 0U) {
            limbs.push_back(static_cast<std::uint32_t>(carry));
            carry >>= 32U;
        }
    };
    const std::uint32_t low = static_cast<std::uint32_t>(factor);
    const std::uint32_t high = static_cast<std::uint32_t>(factor >> 32U);
    std::vector<std::uint32_t> lowProduct = limbs_;
    multiplySmall(lowProduct, low);
    if (high != 0U) {
        std::vector<std::uint32_t> highProduct = limbs_;
        multiplySmall(highProduct, high);
        highProduct.insert(highProduct.begin(), 0U);
        BigUint highValue;
        highValue.limbs_ = std::move(highProduct);
        BigUint lowValue;
        lowValue.limbs_ = std::move(lowProduct);
        lowValue += highValue;
        limbs_ = std::move(lowValue.limbs_);
    } else {
        limbs_ = std::move(lowProduct);
    }
    normalize();
    return *this;
}

std::uint64_t BigUint::divideBy(std::uint64_t divisor) {
    if (divisor == 0U) throw std::invalid_argument("divisor must be positive");
    std::uint64_t remainder = 0U;
    for (std::size_t i = limbs_.size(); i > 0U; --i) {
        // Avoid a nonstandard 128-bit intermediate: perform long division one
        // bit at a time over each 32-bit limb.
        std::uint64_t quotientLimb = 0U;
        for (unsigned int bit = 32U; bit > 0U; --bit) {
            const std::uint64_t nextBit =
                (static_cast<std::uint64_t>(limbs_[i - 1U]) >> (bit - 1U)) & 1U;
            const std::uint64_t gap = divisor - nextBit;
            const std::uint64_t threshold = gap / 2U + (gap % 2U);
            if (remainder >= threshold) {
                // Here 2*remainder+nextBit >= divisor. Compute the reduced
                // value without ever forming the potentially overflowing sum.
                if (remainder >= divisor - remainder)
                    remainder = (remainder - (divisor - remainder)) + nextBit;
                else
                    remainder = remainder - (divisor - remainder - nextBit);
                quotientLimb = (quotientLimb << 1U) | 1U;
            } else {
                remainder = remainder * 2U + nextBit;
                quotientLimb <<= 1U;
            }
        }
        limbs_[i - 1U] = static_cast<std::uint32_t>(quotientLimb);
    }
    normalize();
    return remainder;
}

std::vector<std::uint64_t> allocateModularPrimes(
    std::uint64_t minPrimeBound, const BigUint& targetProduct,
    std::size_t maxPrimes) {
    std::vector<std::uint64_t> primes;
    BigUint product(1U);
    std::uint64_t bound = minPrimeBound;
    while (!(targetProduct < product)) {
        if (primes.size() >= maxPrimes)
            throw std::length_error("prime allocation cap cannot exceed target product");
        const std::uint64_t prime = nextPrimeAbove(bound);
        primes.push_back(prime);
        product.multiplyBy(prime);
        bound = prime;
    }
    return primes;
}

std::vector<std::vector<std::uint64_t>> precomputeGarnerTable(
    const std::vector<std::uint64_t>& primes) {
    std::vector<std::vector<std::uint64_t>> table;
    table.reserve(primes.size());
    for (std::size_t r = 0U; r < primes.size(); ++r) {
        if (!isPrimeComputable(primes[r]))
            throw std::invalid_argument("Garner moduli must be primes");
        std::vector<std::uint64_t> row;
        row.reserve(r);
        for (std::size_t j = 0U; j < r; ++j) {
            if (primes[j] == primes[r])
                throw std::invalid_argument("Garner primes must be distinct");
            row.push_back(invMod(primes[j], primes[r]));
        }
        table.push_back(std::move(row));
    }
    return table;
}

std::vector<std::uint64_t> computeMixedRadixDigits(
    const std::vector<std::uint64_t>& primes,
    const std::vector<std::uint64_t>& residues,
    const std::vector<std::vector<std::uint64_t>>& garnerTable) {
    if (residues.size() != primes.size() || garnerTable.size() != primes.size())
        throw std::invalid_argument("Garner vector lengths must match");
    std::vector<std::uint64_t> alphas;
    alphas.reserve(primes.size());
    for (std::size_t r = 0U; r < primes.size(); ++r) {
        if (primes[r] < 2U || garnerTable[r].size() != r)
            throw std::invalid_argument("invalid Garner prime or table row");
        std::uint64_t alpha = residues[r] % primes[r];
        for (std::size_t j = 0U; j < r; ++j) {
            if (primes[j] == 0U || garnerTable[r][j] >= primes[r])
                throw std::invalid_argument("invalid Garner inverse entry");
            alpha = mulMod(subMod(alpha, alphas[j], primes[r]),
                           garnerTable[r][j], primes[r]);
        }
        alphas.push_back(alpha);
    }
    return alphas;
}

BigUint evalMixedRadixValue(const std::vector<std::uint64_t>& primes,
                            const std::vector<std::uint64_t>& alphas) {
    if (primes.size() != alphas.size())
        throw std::invalid_argument("Garner prime and digit lengths must match");
    BigUint total;
    BigUint product(1U);
    for (std::size_t i = 0U; i < primes.size(); ++i) {
        if (primes[i] == 0U || alphas[i] >= primes[i])
            throw std::invalid_argument("invalid mixed-radix digit or modulus");
        BigUint term = product;
        term.multiplyBy(alphas[i]);
        total += term;
        product.multiplyBy(primes[i]);
    }
    return total;
}

BigUint garnerReconstruct(
    const std::vector<std::uint64_t>& primes,
    const std::vector<std::uint64_t>& residues,
    const std::vector<std::vector<std::uint64_t>>& garnerTable) {
    return evalMixedRadixValue(primes,
        computeMixedRadixDigits(primes, residues, garnerTable));
}

} // namespace sat_plus
