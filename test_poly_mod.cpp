// Module 3 test bank (Lean STEP 4 polynomial algebra and STEP 5 deflation/
// quotient-ring powers). Main results: canonical arithmetic, field division,
// gcd, efficient modular powers, root deflation, and Newton-Girard recovery.
// Inputs are fixed polynomial and prime-modulus cases; outputs are PASS/FAIL
// lines with a nonzero process status if any assertion fails.
#include "poly_mod.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using sat_plus::PolyMod;
struct TestCase { std::string name; std::function<void()> run; };
void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}
template <typename Exception, typename Function>
void requireThrows(Function&& function, const std::string& message) {
    bool thrown = false;
    try { function(); } catch (const Exception&) { thrown = true; }
    require(thrown, message);
}

PolyMod productOfRoots(std::uint64_t p, const std::vector<std::uint64_t>& roots) {
    PolyMod product = PolyMod::constant(p, 1U);
    for (const std::uint64_t root : roots) {
        const PolyMod factor(p, std::vector<std::uint64_t>{root == 0U ? 0U : p - root % p, 1U});
        product = product.mul(factor);
    }
    return product;
}

void testCanonicalRingAndEvaluation() {
    using namespace sat_plus;
    const PolyMod trimmed(7U, std::vector<std::uint64_t>{1U, 2U, 0U, 7U, 14U});
    require(trimmed.coefficients() == std::vector<std::uint64_t>({1U, 2U}),
            "normalization reduces coefficients and trims trailing zeros");
    const PolyMod signedValues(7U, std::vector<std::int64_t>{-1, -8, 14});
    require(signedValues.coefficients() == std::vector<std::uint64_t>({6U, 6U}),
            "signed constructor normalizes negatives");
    const PolyMod zero(7U);
    require(zero.isZero() && !zero.degree().has_value() && zero.leadingCoeff() == 0U,
            "zero polynomial convention");
    require(trimmed.degree() == std::optional<std::size_t>(1U), "degree is size-safe");
    require(trimmed.coeff(9U) == 0U, "out-of-range coefficient is zero");
    const PolyMod polynomial(7U, std::vector<std::uint64_t>{3U, 2U, 4U});
    require(polynomial.eval(5U) == 1U, "Horner evaluation");
    require(PolyMod::xPoly(7U) == PolyMod(7U, std::vector<std::uint64_t>{0U, 1U}), "X helper");
    require(PolyMod::monomial(7U, 4U, 3U).coeff(3U) == 4U, "monomial helper");
    const PolyMod a(7U, std::vector<std::uint64_t>{1U, 2U, 1U});
    const PolyMod b(7U, std::vector<std::uint64_t>{3U, 1U});
    const PolyMod c(7U, std::vector<std::uint64_t>{2U, 4U, 3U});
    require(a.add(b) == b.add(a), "addition commutative");
    require(a.mul(b) == b.mul(a), "multiplication commutative");
    require(a.mul(b.add(c)) == a.mul(b).add(a.mul(c)), "distributive law");
    require(a.add(zero) == a && a.mul(PolyMod::constant(7U, 1U)) == a,
            "zero and one identities");
    require(a.add(a.neg()).isZero(), "additive inverse");
    require(a.derivative() == PolyMod(7U, std::vector<std::uint64_t>{2U, 2U}),
            "formal derivative");
    requireThrows<std::invalid_argument>([] { (void)PolyMod(1U); }, "modulus below two rejected");
    requireThrows<std::invalid_argument>([&] {
        (void)a.add(PolyMod(5U));
    }, "incompatible polynomial moduli rejected");
}

void requireEuclideanInvariant(const PolyMod& dividend, const PolyMod& divisor,
                               const PolyMod& quotient, const PolyMod& remainder,
                               const std::string& message) {
    require(!divisor.isZero(), message + ": divisor is nonzero");
    require(divisor.mul(quotient).add(remainder) == dividend,
            message + ": A = B * Q + R");
    const auto remainderDegree = remainder.degree();
    const auto divisorDegree = divisor.degree();
    require(!remainderDegree.has_value() ||
                (divisorDegree.has_value() && *remainderDegree < *divisorDegree),
            message + ": remainder is zero or has lower degree than divisor");
}

void testEuclideanDivision() {
    using namespace sat_plus;
    const PolyMod a(7U, std::vector<std::uint64_t>{1U, 2U, 3U, 4U});
    const PolyMod b(7U, std::vector<std::uint64_t>{2U, 1U, 2U});
    const auto [q, r] = a.divMod(b);
    requireEuclideanInvariant(a, b, q, r, "general division");

    const PolyMod constant(7U, std::vector<std::uint64_t>{3U});
    const auto [cq, cr] = a.divMod(constant);
    requireEuclideanInvariant(a, constant, cq, cr, "higher-degree dividend by constant");
    require(cr.isZero(), "division by a nonzero constant has zero remainder over F_p");

    const PolyMod lower(7U, std::vector<std::uint64_t>{1U, 2U});
    const auto [smallQ, smallR] = lower.divMod(b);
    requireEuclideanInvariant(lower, b, smallQ, smallR, "lower-degree dividend");
    require(smallQ.isZero() && smallR == lower, "lower-degree division returns 0 and dividend");

    const PolyMod zero(7U);
    const auto [zeroQ, zeroR] = zero.divMod(b);
    requireEuclideanInvariant(zero, b, zeroQ, zeroR, "zero dividend");
    require(zeroQ.isZero() && zeroR.isZero(), "zero dividend produces zero quotient and remainder");

    const PolyMod unitDividend = PolyMod::constant(7U, 1U);
    const auto [unitQ, unitR] = unitDividend.divMod(constant);
    requireEuclideanInvariant(unitDividend, constant, unitQ, unitR,
                              "constant dividend by constant divisor");
    require(unitQ == PolyMod::constant(7U, 5U) && unitR.isZero(),
            "1 divided by 3 modulo 7 has quotient 5 and remainder 0");

    const PolyMod linearDivisor(7U, std::vector<std::uint64_t>{2U, 1U});
    const auto [constantSmallQ, constantSmallR] = unitDividend.divMod(linearDivisor);
    requireEuclideanInvariant(unitDividend, linearDivisor, constantSmallQ, constantSmallR,
                              "constant dividend by positive-degree divisor");
    require(constantSmallQ.isZero() && constantSmallR == unitDividend,
            "degree-zero dividend below linear divisor degree");

    const PolyMod nonMonic(7U, std::vector<std::uint64_t>{2U, 2U});
    const PolyMod nonMonicDividend(7U, std::vector<std::uint64_t>{4U, 1U, 2U});
    const auto [nq, nr] = nonMonicDividend.divMod(nonMonic);
    requireEuclideanInvariant(nonMonicDividend, nonMonic, nq, nr, "non-monic divisor");

    const PolyMod nonInvertibleDivisor(8U, std::vector<std::uint64_t>{1U, 2U});
    const PolyMod sameDegreeDividend(8U, std::vector<std::uint64_t>{3U, 1U});
    requireThrows<std::domain_error>([&] { (void)sameDegreeDividend.divMod(nonInvertibleDivisor); },
                                     "non-invertible leading coefficient rejected");
    requireThrows<std::invalid_argument>([&] { (void)a.divMod(PolyMod(7U)); },
                                         "division by zero rejected");
}

void testPolynomialGcd() {
    using namespace sat_plus;
    const PolyMod xMinusOne(7U, std::vector<std::uint64_t>{6U, 1U});
    const PolyMod xPlusTwo(7U, std::vector<std::uint64_t>{2U, 1U});
    const PolyMod common = xMinusOne.mul(xMinusOne).mul(xPlusTwo);
    require(common.gcd(xMinusOne.mul(xPlusTwo)) == xMinusOne.mul(xPlusTwo),
            "gcd removes repeated factors and is monic");
    require(xMinusOne.gcd(xPlusTwo) == PolyMod::constant(7U, 1U), "coprime gcd");
    require(PolyMod(7U).gcd(common) == common.makeMonic(), "gcd zero and polynomial");
    require(common.gcd(PolyMod(7U)) == common.makeMonic(), "gcd polynomial and zero");
    require(PolyMod(7U).gcd(PolyMod(7U)).isZero(), "gcd two zero polynomials");
}

void testModularPolynomialPowers() {
    using namespace sat_plus;
    const PolyMod modulus(5U, std::vector<std::uint64_t>{1U, 0U, 1U});
    const PolyMod x = PolyMod::xPoly(5U);
    require(x.powModPoly(5U, modulus) == x,
            "binary polynomial power reduced modulo X^2+1");
    require(x.powModPoly(0U, modulus) == PolyMod::constant(5U, 1U), "zero polynomial exponent");
    require(x.powModPoly(0U, PolyMod::constant(5U, 1U)).isZero(),
            "zero exponent modulo the constant-one polynomial is zero");
    require(x.powModPoly(7U, PolyMod::constant(5U, 3U)).isZero(),
            "positive exponent modulo a nonzero constant polynomial is zero");
    require(PolyMod::xPowMod(5U, modulus) == x.powModPoly(5U, modulus), "xPowMod convenience");
    const std::uint64_t p = 1000000007U;
    const PolyMod split = productOfRoots(p, {0U, 1U, 2U, 17U, p - 1U});
    require(PolyMod::xPowMod(p, split) == PolyMod::xPoly(p),
            "X^p mod split polynomial for large prime without expanding X^p");
    require(PolyMod::xPoly(p).powModPoly((p - 1U) / 2U, split) ==
                PolyMod::xPowMod((p - 1U) / 2U, split),
            "large binary exponent path agrees");
    requireThrows<std::invalid_argument>([&] {
        (void)x.powModPoly(2U, PolyMod(5U));
    }, "zero quotient modulus rejected");
}

void testHornerDeflation() {
    using namespace sat_plus;
    PolyMod polynomial = productOfRoots(11U, {0U, 3U, 3U, 8U});
    for (const std::uint64_t root : {0U, 3U, 3U, 8U}) {
        const RootDeflationResult division = divideByLinearRoot(polynomial, root);
        require(division.remainder == 0U, "known root has zero synthetic remainder");
        polynomial = deflateRoot(polynomial, root);
    }
    require(polynomial == PolyMod::constant(11U, 1U), "sequential deflation recovers unit");
    const PolyMod notRoot(11U, std::vector<std::uint64_t>{1U, 1U});
    require(divideByLinearRoot(notRoot, 0U).remainder == 1U, "non-root remainder returned");
    requireThrows<std::domain_error>([&] { (void)deflateRoot(notRoot, 0U); },
                                     "non-exact root deflation rejected");
    const PolyMod constant(11U, std::vector<std::uint64_t>{4U});
    const RootDeflationResult constantDivision = divideByLinearRoot(constant, 7U);
    require(constantDivision.quotient.isZero() && constantDivision.remainder == 4U,
            "degree-zero polynomial synthetic division");
    requireThrows<std::domain_error>([&] { (void)deflateRoot(constant, 7U); },
                                     "nonzero degree-zero polynomial is not a root factor");
    const RootDeflationResult zeroDivision = divideByLinearRoot(PolyMod(11U), 7U);
    require(zeroDivision.quotient.isZero() && zeroDivision.remainder == 0U,
            "zero polynomial synthetic division");
}

void testNewtonGirardSynthesis() {
    using namespace sat_plus;
    const std::uint64_t p = 101U;
    const std::vector<std::vector<std::uint64_t>> rootCases{
        {}, {7U}, {0U, 3U, 9U}, {1U, 2U, 5U, 8U, 13U, 21U}};
    for (const std::vector<std::uint64_t>& roots : rootCases) {
        std::vector<std::uint64_t> sums(roots.size(), 0U);
        for (std::size_t k = 1U; k <= roots.size(); ++k) {
            for (const std::uint64_t root : roots) {
                sums[k - 1U] = addMod(sums[k - 1U], powMod(root, static_cast<std::uint64_t>(k), p), p);
            }
        }
        const PolyMod synthesized = newtonGirardPoly(p, roots.size(), sums);
        const PolyMod explicitProduct = productOfRoots(p, roots);
        require(synthesized == explicitProduct, "Newton-Girard coefficients match root product");
        for (const std::uint64_t root : roots) require(synthesized.eval(root) == 0U, "synthesized root vanishes");
    }
    require(newtonGirardPoly(101U, 0U, {}) == PolyMod::constant(101U, 1U),
            "degree-zero Newton-Girard polynomial");
    requireThrows<std::invalid_argument>([] {
        (void)newtonGirardPoly(5U, 5U, {0U, 0U, 0U, 0U, 0U});
    }, "degree equal to p rejected");
    requireThrows<std::invalid_argument>([] {
        (void)newtonGirardPoly(5U, 6U, {0U, 0U, 0U, 0U, 0U, 0U});
    }, "degree greater than p rejected");
    requireThrows<std::invalid_argument>([] {
        (void)newtonGirardPoly(9U, 2U, {0U, 0U});
    }, "composite Newton modulus rejected");
    requireThrows<std::invalid_argument>([] {
        (void)newtonGirardPoly(7U, 2U, {1U});
    }, "missing Newton sums rejected");
}
} // namespace

int main() {
    const std::vector<TestCase> tests{
        {"canonical ring arithmetic and evaluation", testCanonicalRingAndEvaluation},
        {"Euclidean polynomial division", testEuclideanDivision},
        {"monic polynomial gcd", testPolynomialGcd},
        {"quotient-ring polynomial powers", testModularPolynomialPowers},
        {"Horner linear-root deflation", testHornerDeflation},
        {"Newton-Girard synthesis", testNewtonGirardSynthesis},
    };
    std::size_t passed = 0U;
    for (const TestCase& test : tests) {
        try { test.run(); ++passed; std::cout << "[PASS] " << test.name << '\n'; }
        catch (const std::exception& error) {
            std::cerr << "[FAIL] " << test.name << ": " << error.what() << '\n';
        }
    }
    std::cout << "Summary: " << passed << '/' << tests.size() << " passed\n";
    return passed == tests.size() ? 0 : 1;
}
