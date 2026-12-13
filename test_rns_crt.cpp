/*
 * Deterministic component test bank for modular arithmetic, BigUint, RNS/CRT,
 * tensor moment DP, polynomial root extraction, and SAT+ integration.
 * Main results: assertion-based checks with a nonzero process exit on failure.
 * Inputs: no external files; all test instances and residues are constructed
 * locally. Outputs: a concise per-suite pass report. Tiny exhaustive loops are
 * test oracles only. partSAT.tex specifies the tensor-rank/T moment recurrence
 * but not an AST-to-projector constructor; P_NP_AlgorithmeImplementation.lean
 * was absent from mounted inputs, so tests use explicit faithful projectors.
 */
#include "modular_arith.hpp"
#include "poly_mod.hpp"
#include "rns_crt_solver.hpp"
#include "sat_plus_instance.hpp"
#include "sat_plus_solver.hpp"
#include "spectral_solver.hpp"

#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace sat_plus;
int checks = 0;

void require(bool condition, const std::string& message) {
    ++checks;
    if (!condition) throw std::runtime_error(message);
}

template<class Exception, class F>
void requireThrows(F&& action, const std::string& message) {
    ++checks;
    try { action(); }
    catch (const Exception&) { return; }
    throw std::runtime_error(message);
}

void testModularArithmetic() {
    require(addMod(UINT64_MAX, UINT64_MAX, UINT64_MAX - 58U) == 116U,
            "overflow-safe addition");
    require(subMod(2U, 5U, 7U) == 4U, "modular subtraction");
    require(mulMod(UINT64_MAX - 1U, UINT64_MAX - 2U,
                   UINT64_MAX - 58U) == 3192U, "full-width modular multiply");
    require(powMod(7U, 0U, 13U) == 1U, "zero exponent");
    require(powMod(2U, 10U, 1000U) == 24U, "binary modular exponentiation");
    require(intMod(std::numeric_limits<std::int64_t>::min(), 97U) == 18U,
            "INT64_MIN modular reduction");
    require(isPrimeComputable(18446744073709551557ULL), "uint64 prime test");
    require(!isPrimeComputable(18446744073709551615ULL), "uint64 composite test");
    require(nextPrimeAbove(100U) == 101U, "deterministic next prime");
    require(invMod(5U, 17U) == 7U, "modular inverse");
    requireThrows<std::domain_error>([] { (void)invMod(6U, 15U); },
                                    "noninvertible inverse must reject");
}

void testBigUintAndGarner() {
    BigUint big(1U);
    big.multiplyBy(UINT64_MAX);
    big.multiplyBy(UINT64_MAX);
    require(big.toString() == "340282366920938463426481119284349108225",
            "BigUint full-width product");
    require(big.mod(97U) == mulMod(UINT64_MAX % 97U, UINT64_MAX % 97U, 97U),
            "BigUint modulo");
    BigUint divided = big;
    require(divided.divideBy(UINT64_MAX) == 0U &&
            divided.toUint64() == UINT64_MAX,
            "BigUint exact word division");
    BigUint edge(UINT64_MAX);
    require(edge.divideBy(UINT64_MAX - 1U) == 1U &&
            edge.toUint64() == 1U, "BigUint near-limit division remainder");
    requireThrows<std::overflow_error>([&] { (void)big.toUint64(); },
                                      "BigUint uint64 overflow");

    const std::vector<std::uint64_t> ps{5U, 7U, 11U};
    const auto table = precomputeGarnerTable(ps);
    const BigUint recovered = garnerReconstruct(ps, {4U, 4U, 4U}, table);
    require(recovered.toUint64() == 4U, "Garner reconstruction small exact");
    const BigUint larger = garnerReconstruct(ps, {4U, 6U, 9U}, table);
    require(larger.mod(5U) == 4U && larger.mod(7U) == 6U &&
            larger.mod(11U) == 9U, "Garner residue consistency");
    require(larger.toUint64() == 174U, "Garner canonical CRT value");
    requireThrows<std::invalid_argument>([&] {
        (void)garnerReconstruct(ps, {1U}, table);
    }, "Garner rejects mismatched residue lengths");
}

void testRnsPlan() {
    BigUint target(1U);
    target.multiplyBy(UINT64_MAX);
    target.multiplyBy(UINT64_MAX);
    const auto plan = makeRnsCrtPlan(100U, target, 64U);
    require(target < plan.modulusProduct, "RNS plan product strictly exceeds target");
    require(plan.primes.size() >= 2U, "large bound uses multiple channels");
    for (std::size_t i = 0; i < plan.primes.size(); ++i) {
        require(plan.primes[i] > 100U && isPrimeComputable(plan.primes[i]),
                "allocated prime exceeds bound and is prime");
        if (i != 0U) require(plan.primes[i] > plan.primes[i - 1U],
                             "allocated primes ascend");
    }
    const BigUint expected(1234567890123456789ULL);
    std::vector<std::uint64_t> residues;
    for (std::uint64_t p : plan.primes) residues.push_back(expected.mod(p));
    require(reconstructWithPlan(plan, residues) == expected,
            "plan reconstructs exact value below product");
    requireThrows<std::length_error>([] {
        (void)makeRnsCrtPlan(100U, BigUint(1000000U), 1U);
    }, "prime allocation cap enforced");
}

void testPolynomialAndNewton() {
    const std::uint64_t p = 101U;
    const PolyMod xMinus1(p, std::vector<std::uint64_t>{100U, 1U});
    const PolyMod xMinus2(p, std::vector<std::uint64_t>{99U, 1U});
    const PolyMod poly = xMinus1.mul(xMinus2).mul(xMinus2);
    const auto roots = extractRootsWithMultiplicity(poly);
    require(roots == std::vector<std::uint64_t>({1U, 2U, 2U}),
            "split root extraction and multiplicity");
    const PolyMod fromSums = newtonGirardPoly(p, 2U, {3U, 5U});
    require(fromSums == PolyMod(p, std::vector<std::uint64_t>{2U, 98U, 1U}),
            "Newton-Girard polynomial from roots 1 and 2");
}

void testClauseProjectorConstruction() {
    CompSATInstance cnf;
    cnf.numVars = 3U;
    cnf.baseQ = 2U;
    cnf.clauses = {{{0U, true}, {1U, false}}, {{1U, true}, {2U, true}}};
    const auto projector = buildClauseTensorProjectorModP(cnf, 101U, 4U);
    require(projector.rankR == 4U, "two clauses form rank-four tensor projector");
    for (std::uint64_t code = 0U; code < 8U; ++code) {
        std::uint64_t residue = code;
        std::vector<bool> bits(3U, false);
        for (std::size_t i = 0U; i < bits.size(); ++i) {
            bits[i] = (residue % 2U) != 0U;
            residue /= 2U;
        }
        std::uint64_t value = 0U;
        for (std::size_t r = 0U; r < projector.rankR; ++r) {
            std::uint64_t term = 1U;
            residue = code;
            for (std::size_t i = 0U; i < projector.numVars; ++i) {
                const std::uint64_t digit = residue % 2U;
                residue /= 2U;
                term = mulMod(term, projector.localWeight[r][i][digit], 101U);
            }
            value = addMod(value, term, 101U);
        }
        require(value == (evalCompCNF(cnf, bits) ? 1U : 0U),
                "clause projector diagonal equals exact CNF indicator");
    }
    requireThrows<std::length_error>([&] {
        (void)buildClauseTensorProjectorModP(cnf, 101U, 3U);
    }, "clause rank cap enforced");
}

void testTensorMomentDp() {
    TensorRankRProjectorModP projector;
    projector.numVars = 2U;
    projector.rankR = 2U;
    projector.baseQ = 2U;
    projector.modulusP = 101U;
    // Project onto Q-ary codes 1=(1,0) and 2=(0,1), little-endian.
    projector.localWeight = {
        {{0U, 1U}, {1U, 0U}},
        {{1U, 0U}, {0U, 1U}}
    };
    TensorMomentWorkspaceModP workspace;
    const auto moments = computeTensorMomentsModP(projector, 3U, workspace).mu;
    const auto prefixCapacity = workspace.prefix.capacity();
    const auto repeated = computeTensorMomentsModP(projector, 3U, workspace).mu;
    require(repeated == moments && workspace.prefix.capacity() >= prefixCapacity,
            "moment workspace reuses allocated prefix buffers");
    require(moments == std::vector<std::uint64_t>({2U, 3U, 5U, 9U}),
            "rank-R DP moments agree with two selected codes");
    // Independent tiny oracle, intentionally confined to the test bank.
    std::vector<std::uint64_t> brute(4U, 0U);
    for (std::uint64_t code = 0U; code < 4U; ++code) {
        std::uint64_t value = 0U;
        for (std::size_t r = 0; r < projector.rankR; ++r) {
            std::uint64_t term = 1U;
            std::uint64_t residual = code;
            for (std::size_t i = 0; i < projector.numVars; ++i) {
                const std::uint64_t digit = residual % 2U;
                residual /= 2U;
                term = mulMod(term, projector.localWeight[r][i][digit], 101U);
            }
            value = addMod(value, term, 101U);
        }
        std::uint64_t power = 1U;
        for (std::size_t k = 0; k < brute.size(); ++k) {
            brute[k] = addMod(brute[k], mulMod(value, power, 101U), 101U);
            power = mulMod(power, code, 101U);
        }
    }
    require(moments == brute, "tensor DP agrees with exhaustive micro-oracle");
    // width=5793 gives 5793*5794/2 = 16,782,321 binomial cells,
    // exceeding the implementation's 16,777,216-cell combined workspace cap.
    requireThrows<std::length_error>([&] {
        (void)computeTensorMomentsModP(projector, 5792U, workspace);
    }, "tensor workspace cell cap enforced before allocation");
}

void testSatPlusRnsIntegration() {
    SATPlusInstance inst;
    inst.numVars = 2U;
    inst.baseQ = 2U;
    const auto root = addVarEqual(inst, 0U, 1);
    const auto second = addVarEqual(inst, 1U, 0);
    inst.root = addGate(inst, GateOp::And, {root, second});
    require(isWellFormed(inst), "constructed SAT+ instance well-formed");
    TensorRankRProjectorModP projector;
    projector.numVars = 2U;
    projector.rankR = 1U;
    projector.baseQ = 2U;
    projector.modulusP = 0U; // solver replaces this by each RNS channel
    projector.localWeight = {{{0U, 1U}, {1U, 0U}}};
    SolverConfig config;
    config.tensorRnsPrimeCount = 2U;
    const auto solutions = solveTensorProjectorRNS(inst, projector, config);
    require(solutions == std::vector<DigitAssignment>({{1U, 0U}}),
            "tensor RNS integration returns satisfying assignment");
    require(evalSATPlus(inst, solutions.front()), "RNS output is SAT+ certified");
    // Add a second projector term selecting code 2. The SAT+ instance still
    // accepts only code 1, but the spectral polynomial now has two roots and
    // must enter the bounded cross-prime tuple-search path before certification.
    projector.rankR = 2U;
    projector.localWeight.push_back({{1U, 0U}, {0U, 1U}});
    config.maxRootCombinations = 0U;
    requireThrows<std::length_error>([&] {
        (void)solveTensorProjectorRNS(inst, projector, config);
    }, "multiroot tuple search cap is enforced");
}
void testHugeCodeSpaceRns() {
    SATPlusInstance inst;
    inst.numVars = 65U;
    inst.baseQ = 2U;
    const auto root = addVarEqual(inst, 64U, 1);
    inst.root = root;
    TensorRankRProjectorModP projector;
    projector.numVars = 65U;
    projector.rankR = 1U;
    projector.baseQ = 2U;
    projector.localWeight.resize(1U);
    projector.localWeight[0].resize(65U, {1U, 0U});
    projector.localWeight[0][64U] = {0U, 1U};
    SolverConfig config;
    config.tensorRnsPrimeCount = 2U;
    const auto solutions = solveTensorProjectorRNS(inst, projector, config);
    DigitAssignment expected(65U, 0U);
    expected[64U] = 1U;
    require(solutions == std::vector<DigitAssignment>({expected}),
            "multi-prime Garner pipeline supports Q^n greater than 2^64");
    require(solutions.front()[64U] == 1U && evalSATPlus(inst, solutions.front()),
            "BigUint CRT lift decodes and certifies high coordinate");
}

void testNoEnumerationFallback() {
    SATPlusInstance inst;
    inst.numVars = 1U;
    inst.baseQ = 2U;
    inst.root = addVarEqual(inst, 0U, 1);
    requireThrows<std::logic_error>([&] { (void)solveSATPlus(inst); },
        "SAT+ listing refuses an unavailable projector instead of enumerating");
}

}

int main() {
    try {
        testModularArithmetic();
        std::cout << "PASS modular arithmetic\n";
        testBigUintAndGarner();
        std::cout << "PASS BigUint and Garner CRT\n";
        testRnsPlan();
        std::cout << "PASS reusable RNS plans\n";
        testPolynomialAndNewton();
        std::cout << "PASS polynomial and Newton-Girard\n";
        testTensorMomentDp();
        std::cout << "PASS non-enumerative tensor moments\n";
        testClauseProjectorConstruction();
        std::cout << "PASS Lean rank-two-per-clause projector construction\n";
        testSatPlusRnsIntegration();
        std::cout << "PASS SAT+ RNS integration\n";
        testHugeCodeSpaceRns();
        std::cout << "PASS BigUint code-space RNS pipeline\n";
        testNoEnumerationFallback();
        std::cout << "PASS no-enumeration SAT+ route\n";
        std::cout << "ALL PASS: " << checks << " assertions\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL after " << checks << " assertions: " << e.what() << '\n';
        return 1;
    }
}
