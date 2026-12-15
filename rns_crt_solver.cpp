// Dedicated RNS/CRT plan construction and exact reconstruction. See the public
// header for results, inputs, outputs, and Lean/LaTeX correspondence.
#include "rns_crt_solver.hpp"

#include "poly_mod.hpp"

#include <algorithm>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>

namespace sat_plus {

RnsCrtPlan makeRnsCrtPlan(std::uint64_t minPrimeBound,
                          const BigUint& targetProduct,
                          std::size_t maxPrimes) {
    RnsCrtPlan plan;
    plan.primes = allocateModularPrimes(minPrimeBound, targetProduct, maxPrimes);
    plan.garnerTable = precomputeGarnerTable(plan.primes);
    plan.modulusProduct = BigUint(1U);
    for (const std::uint64_t prime : plan.primes) {
        plan.modulusProduct.multiplyBy(prime);
    }
    if (!(targetProduct < plan.modulusProduct)) {
        throw std::logic_error("RNS prime product does not exceed target");
    }
    return plan;
}

BigUint reconstructWithPlan(const RnsCrtPlan& plan,
                            const std::vector<std::uint64_t>& residues) {
    if (plan.primes.size() != residues.size() ||
        plan.garnerTable.size() != plan.primes.size()) {
        throw std::invalid_argument("RNS plan and residue dimensions differ");
    }
    return garnerReconstruct(plan.primes, residues, plan.garnerTable);
}

std::vector<DigitAssignment> solveTensorProjectorRNSWithCRT(const SATPlusInstance& inst,
    const TensorRankRProjectorModP& weights, std::size_t primeCount,
    std::size_t maxRootCombinations) {
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    if (weights.numVars != inst.numVars || weights.baseQ != inst.baseQ ||
        weights.rankR == 0U || weights.localWeight.size() != weights.rankR ||
        primeCount == 0U || weights.baseQ < 2U)
        throw std::invalid_argument("tensor projector dimensions/configuration mismatch");

    BigUint codeSpace(1U);
    for (std::size_t i = 0U; i < inst.numVars; ++i) codeSpace.multiplyBy(inst.baseQ);
    if (primeCount == std::numeric_limits<std::size_t>::max())
        throw std::length_error("tensor RNS prime count is too large");

    // Large word primes maximize CRT information per channel. Each channel's
    // Newton degree still must be below its characteristic; as in the Lean
    // pipeline, this implementation requires fewer than p satisfying codes.
    const RnsCrtPlan plan = makeRnsCrtPlan(
        std::numeric_limits<std::uint64_t>::max() / 2U, codeSpace,
        primeCount);
    const auto& primes = plan.primes;
    std::vector<std::uint64_t> countResidues;
    countResidues.reserve(primes.size());
    TensorMomentWorkspaceModP workspace;
    for (std::uint64_t p : primes) {
        TensorRankRProjectorModP projector = weights;
        projector.modulusP = p;
        const auto zeroMoment = computeTensorMomentsModP(projector, 0U, workspace);
        countResidues.push_back(zeroMoment.mu.at(0U) % p);
    }
    const BigUint exactCount = reconstructWithPlan(plan, countResidues);
    if (exactCount.isZero()) return {};
    // One satisfying code is recovered directly: mu_1 is its code times
    // mu_0=1, so a single Garner lift per selected prime avoids polynomial
    // root matching entirely (Lean extractUniqueSolutionRankRModP).
    if (BigUint(std::numeric_limits<std::uint64_t>::max()) < exactCount)
        throw std::length_error("satisfying-code count exceeds supported Newton degree");
    const std::uint64_t degree64 = exactCount.toUint64();
    if (degree64 > static_cast<std::uint64_t>(std::numeric_limits<std::size_t>::max()))
        throw std::length_error("satisfying-code count exceeds addressable spectral degree");
    const std::size_t degree = static_cast<std::size_t>(degree64);
    if (std::any_of(primes.begin(), primes.end(), [degree64](std::uint64_t p) {
            return degree64 >= p;
        }))
        throw std::length_error("satisfying-code count must be below every Newton prime");

    const auto decodeAndCertify = [&](const BigUint& code) -> std::optional<DigitAssignment> {
        if (!(code < codeSpace)) return std::nullopt;
        BigUint quotient = code;
        DigitAssignment digits(inst.numVars, 0U);
        for (std::size_t i = 0U; i < inst.numVars; ++i)
            digits[i] = quotient.divideBy(inst.baseQ);
        if (!evalSATPlus(inst, digits)) return std::nullopt;
        return digits;
    };
    if (degree == 1U) {
        std::vector<std::uint64_t> codeResidues;
        codeResidues.reserve(primes.size());
        for (std::uint64_t p : primes) {
            TensorRankRProjectorModP projector = weights;
            projector.modulusP = p;
            const auto moments = computeTensorMomentsModP(projector, 1U, workspace);
            codeResidues.push_back(moments.mu.at(1U) % p);
        }
        const BigUint code = reconstructWithPlan(plan, codeResidues);
        const auto decoded = decodeAndCertify(code);
        if (!decoded) throw std::logic_error("unique tensor code failed range/SAT+ certification");
        return {*decoded};
    }

    std::vector<std::vector<std::uint64_t>> roots;
    roots.reserve(primes.size());
    for (std::uint64_t p : primes) {
        TensorRankRProjectorModP projector = weights;
        projector.modulusP = p;
        const auto moments = computeTensorMomentsModP(projector, degree, workspace);
        std::vector<std::uint64_t> sums;
        sums.reserve(degree);
        for (std::size_t k = 1U; k <= degree; ++k)
            sums.push_back(moments.mu.at(k) % p);
        const PolyMod polynomial = newtonGirardPoly(p, degree, sums);
        roots.push_back(extractRootsWithMultiplicity(polynomial));
    }

    // Root order is not preserved across primes. Unlike Lean's positional
    // getD m pairing, form residue tuples and certify Garner lifts. This is
    // bounded explicitly: the general multi-root matching problem is not
    // solved polynomially by the cited Lean/LaTeX text.
    std::size_t tupleCount = 1U;
    for (const auto& channelRoots : roots) {
        if (!channelRoots.empty() && tupleCount > maxRootCombinations / channelRoots.size())
            throw std::length_error("cross-prime root tuple cap exceeded");
        tupleCount *= channelRoots.size();
    }
    if (tupleCount > maxRootCombinations)
        throw std::length_error("cross-prime root tuple cap exceeded");
    std::vector<DigitAssignment> result;
    result.reserve(std::min(tupleCount, degree));
    std::vector<std::uint64_t> residues(primes.size(), 0U);
    const auto combine = [&](const auto& self, std::size_t channel) -> void {
        if (channel == roots.size()) {
            const BigUint code = reconstructWithPlan(plan, residues);
            const auto digits = decodeAndCertify(code);
            if (digits) result.push_back(*digits);
            return;
        }
        for (std::uint64_t root : roots[channel]) {
            residues[channel] = root;
            self(self, channel + 1U);
        }
    };
    if (!roots.empty()) combine(combine, 0U);
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}


DigitSolutionFamily solveTensorProjectorFamiliesRNS(const SATPlusInstance& inst,
    const TensorRankRProjectorModP& weights, std::size_t maxPrimes,
    std::size_t maxFamilies) {
    // Main result: exact disjoint prefix cubes, using exact CRT of restricted
    // zeroth moments. Inputs/output documented in rns_crt_solver.hpp.
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    if (weights.numVars != inst.numVars || weights.baseQ != inst.baseQ ||
        weights.rankR == 0U || weights.localWeight.size() != weights.rankR ||
        inst.baseQ < 2U)
        throw std::invalid_argument("tensor projector dimensions/configuration mismatch");
    BigUint codeSpace(1U);
    for (std::size_t i = 0U; i < inst.numVars; ++i) codeSpace.multiplyBy(inst.baseQ);
    const RnsCrtPlan plan = makeRnsCrtPlan(
        std::numeric_limits<std::uint64_t>::max() / 2U, codeSpace, maxPrimes);
    DigitSolutionFamily result{inst.numVars, inst.baseQ, {}};
    std::vector<std::optional<Digit>> prefix(inst.numVars);
    TensorMomentWorkspaceModP workspace;
    const auto countPrefix = [&]() -> BigUint {
        std::vector<std::uint64_t> residues;
        residues.reserve(plan.primes.size());
        for (std::uint64_t p : plan.primes) {
            TensorRankRProjectorModP restricted = weights;
            restricted.modulusP = p;
            for (std::size_t r = 0U; r < restricted.rankR; ++r)
                for (std::size_t i = 0U; i < inst.numVars; ++i)
                    if (prefix[i])
                        for (std::size_t q = 0U; q < inst.baseQ; ++q)
                            if (q != *prefix[i]) restricted.localWeight[r][i][q] = 0U;
            const auto moments = computeTensorMomentsModP(restricted, 0U, workspace);
            residues.push_back(moments.mu.at(0U));
        }
        return reconstructWithPlan(plan, residues);
    };
    const auto search = [&](const auto& self, std::size_t depth) -> void {
        const BigUint count = countPrefix();
        if (count.isZero()) return;
        BigUint capacity(1U);
        for (std::size_t i = depth; i < inst.numVars; ++i) capacity.multiplyBy(inst.baseQ);
        if (count == capacity) {
            if (result.cubes.size() >= maxFamilies)
                throw std::length_error("spectral solution-family cap exceeded");
            result.cubes.push_back(prefix);
            return;
        }
        if (depth == inst.numVars) {
            // A faithful {0,1}-valued projector cannot yield a nontrivial leaf.
            throw std::logic_error("projector prefix count is outside its code-space bound");
        }
        for (Digit q = 0U; q < inst.baseQ; ++q) {
            prefix[depth] = q;
            self(self, depth + 1U);
        }
        prefix[depth].reset();
    };
    search(search, 0U);
    return result;
}

} // namespace sat_plus
