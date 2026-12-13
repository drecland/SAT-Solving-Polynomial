#ifndef SAT_PLUS_POLY_MOD_HPP
#define SAT_PLUS_POLY_MOD_HPP

// Module 3: canonical univariate polynomials over Z/pZ.
// Main results: polynomial ring operations, field Euclidean algorithms,
// quotient-ring powers, linear-root deflation, and Newton-Girard synthesis.
// Inputs: coefficient vectors in ascending degree order and a modulus p>=2.
// Outputs: canonical value-type polynomials; incompatible moduli and invalid
// field operations are reported with standard exceptions. This corresponds to
// Lean STEP 4 (polyNormalize through newtonGirardSynthesize) and STEP 5
// (hornerEval, hornerDeflation, and polyPowMod use in root extraction).

#include "modular_arith.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace sat_plus {

class PolyMod {
public:
    // Constructs the zero polynomial modulo p. p must be at least two.
    explicit PolyMod(std::uint64_t p);
    // Constructs a normalized polynomial from ascending uint64 coefficients.
    PolyMod(std::uint64_t p, const std::vector<std::uint64_t>& coeffs);
    // Constructs a normalized polynomial from signed ascending coefficients.
    PolyMod(std::uint64_t p, const std::vector<std::int64_t>& coeffs);

    static PolyMod zero(std::uint64_t p);
    static PolyMod constant(std::uint64_t p, std::uint64_t value);
    static PolyMod monomial(std::uint64_t p, std::uint64_t coefficient,
                            std::size_t exponent);
    static PolyMod xPoly(std::uint64_t p);

    std::uint64_t modulus() const noexcept;
    const std::vector<std::uint64_t>& coefficients() const noexcept;
    bool isZero() const noexcept;
    // The zero polynomial has no degree; nonzero polynomials return degree >=0.
    std::optional<std::size_t> degree() const noexcept;
    std::uint64_t leadingCoeff() const noexcept;
    std::uint64_t coeff(std::size_t exponent) const noexcept;

    PolyMod add(const PolyMod& rhs) const;
    PolyMod sub(const PolyMod& rhs) const;
    PolyMod neg() const;
    PolyMod scalarMul(std::uint64_t scalar) const;
    PolyMod mul(const PolyMod& rhs) const;
    PolyMod shiftLeft(std::size_t amount) const;
    std::uint64_t eval(std::uint64_t x) const;
    PolyMod derivative() const;

    // Field operations rely on invertible leading coefficients and throw
    // std::domain_error when the required inverse does not exist.
    PolyMod makeMonic() const;
    std::pair<PolyMod, PolyMod> divMod(const PolyMod& divisor) const;
    PolyMod div(const PolyMod& divisor) const;
    PolyMod mod(const PolyMod& divisor) const;
    PolyMod gcd(const PolyMod& rhs) const;

    PolyMod mulModPoly(const PolyMod& rhs, const PolyMod& modulusPoly) const;
    PolyMod powModPoly(std::uint64_t exponent,
                       const PolyMod& modulusPoly) const;
    // Computes X^exponent modulo modulusPoly by binary quotient-ring powering;
    // it never constructs the unreduced degree-exponent monomial.
    static PolyMod xPowMod(std::uint64_t exponent,
                           const PolyMod& modulusPoly);

    bool operator==(const PolyMod& rhs) const noexcept;
    bool operator!=(const PolyMod& rhs) const noexcept;

private:
    std::uint64_t modulus_;
    std::vector<std::uint64_t> coeffs_;
    void normalize() noexcept;
    void requireCompatible(const PolyMod& rhs) const;
};

struct RootDeflationResult {
    PolyMod quotient;
    std::uint64_t remainder;
};

// Returns quotient and remainder on division by (X-root); exactness is
// remainder==0. deflateRoot requires exact divisibility and otherwise throws.
RootDeflationResult divideByLinearRoot(const PolyMod& polynomial,
                                       std::uint64_t root);
PolyMod deflateRoot(const PolyMod& polynomial, std::uint64_t root);

// Newton sums are s_1,...,s_degree (no s_0 entry). Requires prime p and
// degree<p so each k in Newton-Girard recurrence is invertible in F_p.
std::vector<std::uint64_t> elementarySymmetricFromPowerSums(
    std::uint64_t p, std::size_t degree,
    const std::vector<std::uint64_t>& powerSums);
PolyMod newtonGirardPoly(std::uint64_t p, std::size_t degree,
                         const std::vector<std::uint64_t>& powerSums);

} // namespace sat_plus

#endif // SAT_PLUS_POLY_MOD_HPP
