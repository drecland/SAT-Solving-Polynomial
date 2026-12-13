// Main results: canonical modular polynomial arithmetic, Newton-Girard synthesis, and root deflation. Inputs: normalized coefficients and modular moments; outputs: exact canonical PolyMod values and roots. See partSAT.tex and P_NP_AlgorithmeImplementation.lean STEP 4/5 (newtonGirardSynthesize, root extraction).
// Module 3 implementation: canonical polynomial arithmetic over F_p.
// Main results: normalized polynomial arithmetic, Euclidean division and gcd,
// quotient-ring exponentiation, linear-root deflation, and Newton-Girard recovery.
// Inputs: ascending-degree coefficient vectors, uint64 residues, and moduli p>=2;
// field algorithms additionally require invertible leading coefficients or prime p.
// Outputs: normalized polynomials and residues; invalid domains throw the
// documented standard exceptions. The public signatures and Lean correspondence
// are specified in poly_mod.hpp; modular primitives come from modular_arith.hpp.
#include "poly_mod.hpp"

#include <limits>
#include <stdexcept>

namespace sat_plus {
namespace {
void validateModulus(std::uint64_t p) {
    if (p < 2U) throw std::invalid_argument("polynomial modulus must be at least two");
}

void requireNonzeroModulusPolynomial(const PolyMod& polynomial) {
    if (polynomial.isZero()) {
        throw std::invalid_argument("polynomial modulus must be nonzero");
    }
}
}

PolyMod::PolyMod(std::uint64_t p) : modulus_(p), coeffs_{} {
    validateModulus(p);
}

PolyMod::PolyMod(std::uint64_t p, const std::vector<std::uint64_t>& coeffs)
    : modulus_(p), coeffs_(coeffs) {
    validateModulus(p);
    normalize();
}

PolyMod::PolyMod(std::uint64_t p, const std::vector<std::int64_t>& coeffs)
    : modulus_(p), coeffs_{} {
    validateModulus(p);
    coeffs_.reserve(coeffs.size());
    for (const std::int64_t value : coeffs) {
        coeffs_.push_back(intMod(value, p));
    }
    normalize();
}

PolyMod PolyMod::zero(std::uint64_t p) { return PolyMod(p); }

PolyMod PolyMod::constant(std::uint64_t p, std::uint64_t value) {
    return PolyMod(p, std::vector<std::uint64_t>{value});
}

PolyMod PolyMod::monomial(std::uint64_t p, std::uint64_t coefficient,
                          std::size_t exponent) {
    validateModulus(p);
    if (coefficient % p == 0U) return PolyMod(p);
    if (exponent == std::numeric_limits<std::size_t>::max()) {
        throw std::length_error("monomial coefficient vector too large");
    }
    std::vector<std::uint64_t> values(exponent + 1U, 0U);
    values[exponent] = coefficient % p;
    return PolyMod(p, values);
}

PolyMod PolyMod::xPoly(std::uint64_t p) {
    return PolyMod(p, std::vector<std::uint64_t>{0U, 1U});
}

std::uint64_t PolyMod::modulus() const noexcept { return modulus_; }
const std::vector<std::uint64_t>& PolyMod::coefficients() const noexcept { return coeffs_; }
bool PolyMod::isZero() const noexcept { return coeffs_.empty(); }

std::optional<std::size_t> PolyMod::degree() const noexcept {
    if (isZero()) return std::nullopt;
    return coeffs_.size() - 1U;
}

std::uint64_t PolyMod::leadingCoeff() const noexcept {
    return isZero() ? 0U : coeffs_.back();
}

std::uint64_t PolyMod::coeff(std::size_t exponent) const noexcept {
    return exponent < coeffs_.size() ? coeffs_[exponent] : 0U;
}

void PolyMod::normalize() noexcept {
    for (std::uint64_t& value : coeffs_) value %= modulus_;
    while (!coeffs_.empty() && coeffs_.back() == 0U) coeffs_.pop_back();
}

void PolyMod::requireCompatible(const PolyMod& rhs) const {
    if (modulus_ != rhs.modulus_) {
        throw std::invalid_argument("polynomial modulus mismatch");
    }
}

PolyMod PolyMod::add(const PolyMod& rhs) const {
    requireCompatible(rhs);
    const std::size_t count = coeffs_.size() > rhs.coeffs_.size()
                                  ? coeffs_.size() : rhs.coeffs_.size();
    std::vector<std::uint64_t> result(count, 0U);
    for (std::size_t i = 0U; i < count; ++i) {
        result[i] = addMod(coeff(i), rhs.coeff(i), modulus_);
    }
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::sub(const PolyMod& rhs) const {
    requireCompatible(rhs);
    const std::size_t count = coeffs_.size() > rhs.coeffs_.size()
                                  ? coeffs_.size() : rhs.coeffs_.size();
    std::vector<std::uint64_t> result(count, 0U);
    for (std::size_t i = 0U; i < count; ++i) {
        result[i] = subMod(coeff(i), rhs.coeff(i), modulus_);
    }
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::neg() const {
    std::vector<std::uint64_t> result;
    result.reserve(coeffs_.size());
    for (const std::uint64_t value : coeffs_) result.push_back(subMod(0U, value, modulus_));
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::scalarMul(std::uint64_t scalar) const {
    std::vector<std::uint64_t> result;
    result.reserve(coeffs_.size());
    for (const std::uint64_t value : coeffs_) {
        result.push_back(mulMod(scalar, value, modulus_));
    }
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::mul(const PolyMod& rhs) const {
    requireCompatible(rhs);
    if (isZero() || rhs.isZero()) return PolyMod(modulus_);
    if (coeffs_.size() > std::numeric_limits<std::size_t>::max() - rhs.coeffs_.size() + 1U) {
        throw std::length_error("polynomial product coefficient vector too large");
    }
    const std::size_t count = coeffs_.size() + rhs.coeffs_.size() - 1U;
    std::vector<std::uint64_t> result(count, 0U);
    for (std::size_t i = 0U; i < coeffs_.size(); ++i) {
        for (std::size_t j = 0U; j < rhs.coeffs_.size(); ++j) {
            result[i + j] = addMod(result[i + j],
                                   mulMod(coeffs_[i], rhs.coeffs_[j], modulus_), modulus_);
        }
    }
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::shiftLeft(std::size_t amount) const {
    if (isZero()) return PolyMod(modulus_);
    if (amount > std::numeric_limits<std::size_t>::max() - coeffs_.size()) {
        throw std::length_error("shifted polynomial coefficient vector too large");
    }
    std::vector<std::uint64_t> result(amount, 0U);
    result.insert(result.end(), coeffs_.begin(), coeffs_.end());
    return PolyMod(modulus_, result);
}

std::uint64_t PolyMod::eval(std::uint64_t x) const {
    std::uint64_t result = 0U;
    const std::uint64_t reducedX = x % modulus_;
    for (auto it = coeffs_.rbegin(); it != coeffs_.rend(); ++it) {
        result = addMod(*it, mulMod(reducedX, result, modulus_), modulus_);
    }
    return result;
}

PolyMod PolyMod::derivative() const {
    if (coeffs_.size() <= 1U) return PolyMod(modulus_);
    std::vector<std::uint64_t> result(coeffs_.size() - 1U, 0U);
    for (std::size_t i = 1U; i < coeffs_.size(); ++i) {
        result[i - 1U] = mulMod(coeffs_[i], static_cast<std::uint64_t>(i) % modulus_, modulus_);
    }
    return PolyMod(modulus_, result);
}

PolyMod PolyMod::makeMonic() const {
    if (isZero()) return PolyMod(modulus_);
    const std::uint64_t inverse = invMod(leadingCoeff(), modulus_);
    return scalarMul(inverse);
}

std::pair<PolyMod, PolyMod> PolyMod::divMod(const PolyMod& divisor) const {
    requireCompatible(divisor);
    if (divisor.isZero()) throw std::invalid_argument("division by zero polynomial");
    PolyMod remainder = *this;
    if (remainder.isZero() ||
        remainder.coeffs_.size() < divisor.coeffs_.size()) {
        return {PolyMod(modulus_), remainder};
    }
    std::vector<std::uint64_t> quotient(
        remainder.coeffs_.size() - divisor.coeffs_.size() + 1U, 0U);
    const std::uint64_t inverseLead = invMod(divisor.leadingCoeff(), modulus_);
    while (!remainder.isZero() && remainder.coeffs_.size() >= divisor.coeffs_.size()) {
        const std::size_t offset = remainder.coeffs_.size() - divisor.coeffs_.size();
        const std::uint64_t factor = mulMod(remainder.leadingCoeff(), inverseLead, modulus_);
        quotient[offset] = addMod(quotient[offset], factor, modulus_);
        for (std::size_t j = 0U; j < divisor.coeffs_.size(); ++j) {
            const std::size_t index = offset + j;
            remainder.coeffs_[index] = subMod(
                remainder.coeffs_[index], mulMod(factor, divisor.coeffs_[j], modulus_), modulus_);
        }
        remainder.normalize();
    }
    return {PolyMod(modulus_, quotient), remainder};
}

PolyMod PolyMod::div(const PolyMod& divisor) const { return divMod(divisor).first; }
PolyMod PolyMod::mod(const PolyMod& divisor) const { return divMod(divisor).second; }

PolyMod PolyMod::gcd(const PolyMod& rhs) const {
    requireCompatible(rhs);
    PolyMod a = *this;
    PolyMod b = rhs;
    while (!b.isZero()) {
        PolyMod remainder = a.mod(b);
        a = b;
        b = remainder;
    }
    return a.makeMonic();
}

PolyMod PolyMod::mulModPoly(const PolyMod& rhs, const PolyMod& modulusPoly) const {
    requireCompatible(rhs);
    requireCompatible(modulusPoly);
    requireNonzeroModulusPolynomial(modulusPoly);
    return mul(rhs).mod(modulusPoly);
}

PolyMod PolyMod::powModPoly(std::uint64_t exponent,
                            const PolyMod& modulusPoly) const {
    requireCompatible(modulusPoly);
    requireNonzeroModulusPolynomial(modulusPoly);
    PolyMod result = PolyMod::constant(modulus_, 1U).mod(modulusPoly);
    PolyMod base = mod(modulusPoly);
    std::uint64_t power = exponent;
    while (power != 0U) {
        if ((power & 1U) != 0U) result = result.mulModPoly(base, modulusPoly);
        power >>= 1U;
        if (power != 0U) base = base.mulModPoly(base, modulusPoly);
    }
    return result;
}

PolyMod PolyMod::xPowMod(std::uint64_t exponent,
                         const PolyMod& modulusPoly) {
    requireNonzeroModulusPolynomial(modulusPoly);
    return PolyMod::xPoly(modulusPoly.modulus_).powModPoly(exponent, modulusPoly);
}

bool PolyMod::operator==(const PolyMod& rhs) const noexcept {
    return modulus_ == rhs.modulus_ && coeffs_ == rhs.coeffs_;
}
bool PolyMod::operator!=(const PolyMod& rhs) const noexcept { return !(*this == rhs); }

RootDeflationResult divideByLinearRoot(const PolyMod& polynomial,
                                       std::uint64_t root) {
    const std::uint64_t p = polynomial.modulus();
    const std::uint64_t reducedRoot = root % p;
    const auto degree = polynomial.degree();
    if (!degree.has_value()) return {PolyMod::zero(p), 0U};
    if (*degree == 0U) return {PolyMod::zero(p), polynomial.coeff(0U)};
    std::vector<std::uint64_t> quotient(*degree, 0U);
    quotient[*degree - 1U] = polynomial.coeff(*degree);
    for (std::size_t i = *degree - 1U; i > 0U; --i) {
        quotient[i - 1U] = addMod(polynomial.coeff(i),
                                  mulMod(reducedRoot, quotient[i], p), p);
    }
    const std::uint64_t remainder = addMod(
        polynomial.coeff(0U), mulMod(reducedRoot, quotient[0U], p), p);
    return {PolyMod(p, quotient), remainder};
}

PolyMod deflateRoot(const PolyMod& polynomial, std::uint64_t root) {
    RootDeflationResult result = divideByLinearRoot(polynomial, root);
    if (result.remainder != 0U) {
        throw std::domain_error("polynomial is not divisible by X minus root");
    }
    return result.quotient;
}

std::vector<std::uint64_t> elementarySymmetricFromPowerSums(
    std::uint64_t p, std::size_t degree,
    const std::vector<std::uint64_t>& powerSums) {
    validateModulus(p);
    if (!isPrimeComputable(p)) throw std::invalid_argument("Newton-Girard requires prime modulus");
    if (static_cast<std::uint64_t>(degree) >= p) {
        throw std::invalid_argument("Newton-Girard degree must be less than modulus");
    }
    if (powerSums.size() < degree) {
        throw std::invalid_argument("insufficient Newton power sums");
    }
    std::vector<std::uint64_t> elementary(degree + 1U, 0U);
    elementary[0] = 1U;
    for (std::size_t k = 1U; k <= degree; ++k) {
        std::uint64_t sum = 0U;
        for (std::size_t i = 1U; i <= k; ++i) {
            const std::uint64_t product = mulMod(elementary[k - i], powerSums[i - 1U], p);
            sum = (i % 2U == 1U) ? addMod(sum, product, p) : subMod(sum, product, p);
        }
        const std::uint64_t kMod = static_cast<std::uint64_t>(k) % p;
        elementary[k] = mulMod(sum, invMod(kMod, p), p);
    }
    elementary.erase(elementary.begin());
    return elementary;
}

PolyMod newtonGirardPoly(std::uint64_t p, std::size_t degree,
                         const std::vector<std::uint64_t>& powerSums) {
    const std::vector<std::uint64_t> elementary =
        elementarySymmetricFromPowerSums(p, degree, powerSums);
    std::vector<std::uint64_t> ascending(degree + 1U, 0U);
    ascending[degree] = 1U;
    for (std::size_t k = 1U; k <= degree; ++k) {
        const std::uint64_t value = elementary[k - 1U];
        ascending[degree - k] = (k % 2U == 0U) ? value : subMod(0U, value, p);
    }
    return PolyMod(p, ascending);
}

} // namespace sat_plus
