/*
 * Main results: verify correspondence of the C++ spectral solver with Lean
 * STEP 3 transfer moments and tensor-rank DP, STEP 4 Newton-Girard synthesis,
 * and STEP 5 split-socle isolation and root multiplicities.
 * Inputs: small fixed CNFs, rank-R local tensor weights, and finite-field
 * polynomials, including characteristic two and empty/linear edge cases.
 * Outputs: named PASS/FAIL lines and a nonzero process status on failure.
 * Tests check both the bounded-coordinate Lean operator and the separate
 * non-enumerative TensorRankRProjectorModP recurrence; neither test requires
 * constructing an assignment truth table to compute tensor moments.
 */
#include "spectral_solver.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <iostream>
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

PolyMod polynomialFromRoots(std::uint64_t p,
                            const std::vector<std::uint64_t>& roots) {
    PolyMod result = PolyMod::constant(p, 1U);
    for (const std::uint64_t root : roots) {
        const PolyMod factor(p, std::vector<std::uint64_t>{
            sat_plus::subMod(0U, root, p), 1U});
        result = result.mul(factor);
    }
    return result;
}

void testBoundedTransferOperatorAndNewton() {
    using namespace sat_plus;
    const CompSATInstance instance{2U, 2U, {{{0U, true}}}};
    const TransferOperatorModP op = buildTransferOperatorModP(instance, 7U, 4U);
    require(op.m0Vec == std::vector<std::uint64_t>({0U, 1U, 0U, 1U}),
            "bounded indicator vector matches Lean coordinate evaluation");
    require(op.tShift == std::vector<std::uint64_t>({0U, 1U, 2U, 3U}),
            "bounded transfer coordinates");
    require(computeMomentOrderK(op, 0U) == 2U, "mu0 of bounded operator");
    require(computeMomentOrderK(op, 1U) == 4U, "mu1 of bounded operator");
    const NewtonSumsModP sums = computeNewtonSumsModP(op);
    require(sums.degree == 2U && sums.powerSums ==
                std::vector<std::uint64_t>({4U, 3U}),
            "Lean degree and Newton power sums");
    const PolyMod synthesized = newtonGirardPoly(7U, sums.degree, sums.powerSums);
    require(synthesized == polynomialFromRoots(7U, {1U, 3U}),
            "Newton-Girard recovers bounded eigenvalue polynomial");
    const SpectralSolveResult result = solveCompSATSpectral(instance, 7U, 4U);
    require(result.spectralPolynomial == synthesized &&
                result.rootsWithMultiplicity == std::vector<std::uint64_t>({1U, 3U}),
            "full bounded spectral pipeline");
}

void testTensorMomentDynamicProgram() {
    using namespace sat_plus;
    TensorRankRProjectorModP allCodes;
    allCodes.numVars = 2U;
    allCodes.rankR = 1U;
    allCodes.baseQ = 2U;
    allCodes.modulusP = 101U;
    allCodes.localWeight = {{{1U, 1U}, {1U, 1U}}};
    const TensorMomentSequenceModP allMoments = computeTensorMomentsModP(allCodes, 3U);
    require(allMoments.mu == std::vector<std::uint64_t>({4U, 6U, 14U, 36U}),
            "rank-one DP computes moments over all four codes exactly");

    TensorRankRProjectorModP selected;
    selected.numVars = 2U;
    selected.rankR = 1U;
    selected.baseQ = 2U;
    selected.modulusP = 101U;
    selected.localWeight = {{{1U, 0U}, {1U, 1U}}};
    const TensorMomentSequenceModP selectedMoments = computeTensorMomentsModP(selected, 2U);
    require(selectedMoments.mu == std::vector<std::uint64_t>({2U, 2U, 4U}),
            "tensor local weights select codes 0 and 2 without assignment enumeration");

    TensorRankRProjectorModP empty;
    empty.modulusP = 2U;
    require(computeTensorMomentsModP(empty, 0U).mu ==
                std::vector<std::uint64_t>({0U}),
            "zero tensor rank yields zero moments");
    requireThrows<std::invalid_argument>([&] {
        TensorRankRProjectorModP malformed = selected;
        malformed.localWeight[0U][0U].pop_back();
        (void)computeTensorMomentsModP(malformed, 1U);
    }, "invalid tensor dimensions rejected");
    requireThrows<std::invalid_argument>([&] {
        TensorRankRProjectorModP malformed = selected;
        malformed.baseQ = 1U;
        (void)computeTensorMomentsModP(malformed, 1U);
    }, "invalid baseQ rejected");
    TensorRankRProjectorModP noVariables;
    noVariables.numVars = 0U;
    noVariables.rankR = 1U;
    noVariables.baseQ = 3U;
    noVariables.modulusP = 5U;
    noVariables.localWeight = {std::vector<std::vector<std::uint64_t>>{}};
    require(computeTensorMomentsModP(noVariables, 2U).mu ==
                std::vector<std::uint64_t>({1U, 0U, 0U}),
            "zero-variable rank-one tensor is the empty-product unit at exponent zero");

    TensorRankRProjectorModP ternary;
    ternary.numVars = 1U;
    ternary.rankR = 1U;
    ternary.baseQ = 3U;
    ternary.modulusP = 101U;
    ternary.localWeight = {{{1U, 1U, 1U}}};
    require(computeTensorMomentsModP(ternary, 3U).mu ==
                std::vector<std::uint64_t>({3U, 3U, 5U, 9U}),
            "baseQ=3 local tensor moments use q times baseQ^i");
}

void testSocleAndMultiplicity() {
    using namespace sat_plus;
    const PolyMod polynomial = polynomialFromRoots(7U, {2U, 2U, 5U});
    const PolyMod socle = isolateSplitSocle(polynomial);
    require(socle == polynomialFromRoots(7U, {2U, 5U}),
            "Frobenius gcd isolates the split square-free socle");
    require(splitDistinctRoots(socle) == std::vector<std::uint64_t>({2U, 5U}),
            "deterministic distinct roots are sorted");
    require(extractRootsWithMultiplicity(polynomial) ==
                std::vector<std::uint64_t>({2U, 2U, 5U}),
            "Horner deflation recovers multiplicity");
    require(extractRootsWithMultiplicity(PolyMod(7U, std::vector<std::uint64_t>{3U})).empty(),
            "nonzero constant polynomial has no roots");
    require(isolateSplitSocle(PolyMod(7U, std::vector<std::uint64_t>{3U})) ==
                PolyMod::constant(7U, 1U),
            "nonzero constant has unit split socle, matching the normalized gcd");
    requireThrows<std::invalid_argument>([] {
        (void)isolateSplitSocle(PolyMod::zero(7U));
    }, "zero polynomial split socle rejected");
    requireThrows<std::invalid_argument>([] {
        (void)splitDistinctRoots(PolyMod::zero(7U));
    }, "zero polynomial distinct-root extraction rejected");
    require(extractRootsWithMultiplicity(polynomialFromRoots(3U, {0U, 1U, 2U})) ==
                std::vector<std::uint64_t>({0U, 1U, 2U}),
            "root zero and all F_3 shifts are recovered");
    requireThrows<std::invalid_argument>([] {
        (void)extractRootsWithMultiplicity(PolyMod::zero(7U));
    }, "zero polynomial multiplicities are undefined");
}

void testSmallCharacteristicsAndLinearCases() {
    using namespace sat_plus;
    const PolyMod characteristicTwo = polynomialFromRoots(2U, {0U, 1U});
    require(isolateSplitSocle(characteristicTwo) == characteristicTwo,
            "p=2 Frobenius socle");
    require(splitDistinctRoots(characteristicTwo) ==
                std::vector<std::uint64_t>({0U, 1U}),
            "p=2 splitting handles all field roots");
    const PolyMod linear(3U, std::vector<std::uint64_t>{2U, 1U});
    require(splitDistinctRoots(isolateSplitSocle(linear)) ==
                std::vector<std::uint64_t>({1U}),
            "linear root is extracted directly");
    require(splitDistinctRoots(PolyMod(5U, std::vector<std::uint64_t>{0U, 1U})) ==
                std::vector<std::uint64_t>({0U}),
            "X has root zero in F_5");
    requireThrows<std::invalid_argument>([] {
        (void)sat_plus::isolateSplitSocle(PolyMod(9U,
            std::vector<std::uint64_t>{1U, 1U}));
    }, "composite modulus rejected");
}

} // namespace

int main() {
    const std::vector<TestCase> tests{
        {"bounded transfer moments and Newton-Girard", testBoundedTransferOperatorAndNewton},
        {"non-enumerative tensor moment dynamic program", testTensorMomentDynamicProgram},
        {"split socle and multiplicity recovery", testSocleAndMultiplicity},
        {"small characteristics and linear cases", testSmallCharacteristicsAndLinearCases}};
    std::size_t failures = 0U;
    for (const TestCase& test : tests) {
        try {
            test.run();
            std::cout << "[PASS] " << test.name << '\n';
        } catch (const std::exception& error) {
            ++failures;
            std::cerr << "[FAIL] " << test.name << ": " << error.what() << '\n';
        }
    }
    return failures == 0U ? 0 : 1;
}
