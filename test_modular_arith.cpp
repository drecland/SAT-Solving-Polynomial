// Module 2 test bank (Lean STEP 2, RNS allocation, and STEP 6 Garner CRT).
// Main results: exercise portable modular arithmetic, Bezout/inverses,
// deterministic primality, prime allocation, BigUint, and exact CRT recovery.
// Inputs are fixed boundary cases and residue vectors; outputs are named
// PASS/FAIL lines and a nonzero exit status if any assertion fails.
#include "modular_arith.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
struct TestCase {
    std::string name;
    std::function<void()> run;
};
void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}
template <typename Exception, typename Function>
void requireThrows(Function&& function, const std::string& message) {
    bool thrown = false;
    try { function(); } catch (const Exception&) { thrown = true; }
    require(thrown, message);
}

void testModularOperations() {
    using namespace sat_plus;
    const std::uint64_t max = std::numeric_limits<std::uint64_t>::max();
    require(addMod(max - 1U, max - 1U, max) == max - 2U,
            "addition modulo UINT64_MAX");
    require(subMod(0U, 1U, 2U) == 1U, "subtraction mod two");
    require(mulMod(max - 1U, max - 1U, max) == 1U,
            "multiplication near UINT64_MAX");
    require(mulMod(max, max, 2U) == 1U, "multiplication mod two");
    require(powMod(7U, 0U, 13U) == 1U, "zero power");
    require(powMod(2U, 10U, 1000U) == 24U, "modular power");
    require(powMod(42U, 8U, 1U) == 0U, "modulus one convention");
    require(intMod(-1, 7U) == 6U, "negative reduction");
    require(intMod(std::numeric_limits<std::int64_t>::min(), max) ==
                (max - (std::uint64_t{1} << 63U)), "INT64_MIN reduction");
    requireThrows<std::invalid_argument>([] { (void)intMod(-1, 0U); },
                                         "zero modulus rejected for signed reduction");
    require(addMod(8U, 9U, 0U) == 0U && mulMod(9U, 9U, 0U) == 0U,
            "Lean zero-modulus convention");
}

void testBezoutAndInverse() {
    using namespace sat_plus;
    const ExtendedGcdResult result = extGcd(240, 46);
    require(result.gcd == 2U && result.x * 240 + result.y * 46 == 2,
            "Bezout identity");
    const ExtendedGcdResult signedResult = extGcd(-240, 46);
    require(signedResult.gcd == 2U && signedResult.x * -240 + signedResult.y * 46 == 2,
            "signed Bezout identity");
    const ExtendedGcdResult edge = extGcd(std::numeric_limits<std::int64_t>::min(), 0);
    require(edge.gcd == (std::uint64_t{1} << 63U) && edge.x == -1 && edge.y == 0,
            "INT64_MIN Bezout edge");
    const ExtendedGcdResult minSecond =
        extGcd(0, std::numeric_limits<std::int64_t>::min());
    require(minSecond.gcd == (std::uint64_t{1} << 63U) &&
                minSecond.x == 0 && minSecond.y == -1,
            "INT64_MIN second-argument Bezout edge");
    require(invMod(3U, 11U) == 4U, "modular inverse");
    require(mulMod(3U, invMod(3U, 11U), 11U) == 1U, "inverse identity");
    require(invMod(2U, std::numeric_limits<std::uint64_t>::max()) ==
                (std::numeric_limits<std::uint64_t>::max() / 2U) + 1U,
            "inverse at maximum modulus");
    requireThrows<std::domain_error>([] { (void)invMod(6U, 15U); },
                                    "non-coprime inverse rejected");
    requireThrows<std::invalid_argument>([] { (void)invMod(1U, 1U); },
                                         "invalid inverse modulus rejected");
}

void testPrimes() {
    using namespace sat_plus;
    require(!isPrimeComputable(0U) && !isPrimeComputable(1U), "small nonprimes");
    require(isPrimeComputable(2U) && isPrimeComputable(97U), "small primes");
    require(!isPrimeComputable(341550071728321ULL), "strong pseudoprime rejected");
    require(isPrimeComputable(18446744073709551557ULL), "large uint64 prime");
    require(nextPrimeAbove(10U) == 11U, "strict next prime");
    require(nextPrimeAbove(2U) == 3U, "next odd prime above two");
    requireThrows<std::overflow_error>([] {
        (void)nextPrimeAbove(std::numeric_limits<std::uint64_t>::max());
    }, "prime bound overflow");
}

void testBigUintAndPrimeAllocation() {
    using namespace sat_plus;
    BigUint value(18446744073709551615ULL);
    value.multiplyBy(18446744073709551615ULL);
    require(value.toString() == "340282366920938463426481119284349108225",
            "exact product decimal");
    require(value.mod(97U) == 11U, "big integer modular reduction");
    requireThrows<std::overflow_error>([&] { (void)value.toUint64(); },
                                       "BigUint checked conversion");
    BigUint sum(1U);
    sum += value;
    require(sum.toString() == "340282366920938463426481119284349108226",
            "exact BigUint addition");
    const std::vector<std::uint64_t> primes =
        allocateModularPrimes(5U, BigUint(1000U), 5U);
    require(primes == std::vector<std::uint64_t>({7U, 11U, 13U}),
            "RNS primes exceed bound and product target");
    requireThrows<std::length_error>([] {
        (void)allocateModularPrimes(5U, BigUint(1000000U), 1U);
    }, "prime allocation cap enforced");
}

void testGarnerCrt() {
    using namespace sat_plus;
    const std::vector<std::uint64_t> primes{5U, 7U, 11U};
    const auto table = precomputeGarnerTable(primes);
    require(table == std::vector<std::vector<std::uint64_t>>({{}, {3U}, {9U, 8U}}),
            "Garner inverse table");
    for (std::uint64_t x = 0U; x < 385U; ++x) {
        const std::vector<std::uint64_t> residues{
            x % 5U, x % 7U, x % 11U};
        const BigUint reconstructed = garnerReconstruct(primes, residues, table);
        require(reconstructed.toUint64() == x, "all canonical CRT values recovered");
    }
    const std::vector<std::uint64_t> manyPrimes{101U, 103U, 107U, 109U, 113U};
    const auto manyTable = precomputeGarnerTable(manyPrimes);
    const BigUint exact = garnerReconstruct(manyPrimes, {100U, 102U, 106U, 108U, 112U},
                                            manyTable);
    require(exact.toString() == "13710311356", "small exact CRT reconstruction");

    const std::vector<std::uint64_t> largePrimes{
        1000000007U, 1000000009U, 1000000033U, 1000000087U};
    const auto largeTable = precomputeGarnerTable(largePrimes);
    const BigUint beyond64 = garnerReconstruct(
        largePrimes, {1000000006U, 1000000008U, 1000000032U, 1000000086U},
        largeTable);
    require(beyond64.toString() == "1000000136000004854000053496000180872",
            "arbitrary-precision CRT above UINT64_MAX");
    requireThrows<std::invalid_argument>([] {
        (void)precomputeGarnerTable({5U, 5U});
    }, "duplicate Garner prime rejected");
    requireThrows<std::invalid_argument>([&] {
        (void)computeMixedRadixDigits(primes, {1U}, table);
    }, "Garner length mismatch rejected");
}
} // namespace

int main() {
    const std::vector<TestCase> tests{
        {"modular operations", testModularOperations},
        {"Bezout and modular inverse", testBezoutAndInverse},
        {"deterministic primality", testPrimes},
        {"BigUint and RNS prime allocation", testBigUintAndPrimeAllocation},
        {"Garner CRT reconstruction", testGarnerCrt},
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
