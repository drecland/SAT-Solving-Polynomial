/*
 * Main results: conditioned SAT+/CompSAT solution listing and RNS tensor
 * spectral recovery. Inputs: well-formed instances, partial pins/configuration,
 * and optionally a faithful rank-R projector. Outputs: sorted assignments
 * checked using evalSATPlus/evalCompCNF; invalid input and search exhaustion
 * are reported with standard exceptions.
 *
 * Lean mapping: compSAT_RNS_Data, solveCompSAT_Alg, and
 * solveCompSATWithSpec_Alg motivate the CompSAT/listing APIs; each returned
 * model is certified using evalCompCNF (SAT+ uses evalSATPlus). The spectral
 * correspondence is bounded transfer-operator moments -> Newton-Girard ->
 * split-socle/root extraction -> allocatePrimesAbove/RNS/Garner CRT ->
 * decodeBaseQ, matching Lean buildBoundedTransferOperator and
 * solveBoundedSpectralModP. The actual provided C++ symbols are
 * buildTransferOperatorModP/computeNewtonSumsModP/newtonGirardPoly/
 * extractRootsWithMultiplicity and allocateModularPrimes/
 * precomputeGarnerTable/garnerReconstruct/decodeQAry. Current conditioned
 * listing uses direct bounded-window self-reduction; only its eligible
 * unpinned small-domain route uses the single-prime spectral pipeline. The
 * tensor API uses the rank-R moment DP and certifies its outputs.
 */
#include "sat_plus_solver.hpp"
#include "modular_arith.hpp"
#include "poly_mod.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace sat_plus {
namespace {
using Pins = std::vector<std::optional<Digit>>;

Pins makePins(std::size_t n, std::uint64_t q, const PartialSpec& spec) {
    Pins pins(n);
    for (const FixedCoord& pin : spec) {
        if (pin.coord >= n) throw std::invalid_argument("fixed coordinate out of range");
        if (pin.value >= q) throw std::invalid_argument("fixed digit outside baseQ");
        if (pins[pin.coord] && *pins[pin.coord] != pin.value) return Pins{};
        pins[pin.coord] = pin.value;
    }
    return pins;
}
Pins makePins(std::size_t n, std::uint64_t q, const MaskSpec& spec) {
    if (spec.size() != n) throw std::invalid_argument("mask specification has wrong length");
    for (const auto& value : spec)
        if (value && *value >= q) throw std::invalid_argument("fixed digit outside baseQ");
    return spec;
}

std::vector<DigitAssignment> enumerate(const SATPlusInstance& instance, const Pins& pins,
                                       const SolverConfig& config) {
    if (!isWellFormed(instance)) throw std::invalid_argument("instance is not well formed");
    if (config.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    DigitAssignment digits(instance.numVars, 0U);
    for (std::size_t i = 0; i < pins.size(); ++i)
        if (pins[i]) digits[i] = *pins[i];
    std::vector<DigitAssignment> result;
    std::size_t visits = 0U;
    const auto windows = [&](const auto& self, std::size_t begin) -> void {
        if (begin >= instance.numVars) {
            if (evalSATPlus(instance, digits)) result.push_back(digits);
            return;
        }
        const std::size_t end = begin + std::min(config.windowSize, instance.numVars - begin);
        const auto conditionWindow = [&](const auto& prefix, std::size_t coord) -> void {
            if (config.maxSearchNodes != 0U && visits >= config.maxSearchNodes)
                throw std::length_error("solver search-node limit exceeded");
            ++visits;
            if (coord == end) { self(self, end); return; }
            if (pins[coord]) { prefix(prefix, coord + 1U); return; }
            for (Digit value = 0U; value < instance.baseQ; ++value) {
                digits[coord] = value;
                prefix(prefix, coord + 1U);
            }
        };
        conditionWindow(conditionWindow, begin);
    };
    if (instance.numVars == 0U) {
        if (evalSATPlus(instance, digits)) result.push_back(digits);
    } else {
        windows(windows, 0U);
    }
    return result;
}


} // namespace

std::vector<DigitAssignment> solveSATPlus(const SATPlusInstance& inst, const SolverConfig& cfg) {
    if (cfg.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    return solveSATPlusWithSpec(inst, PartialSpec{}, cfg);
}
std::vector<DigitAssignment> solveSATPlusWithSpec(const SATPlusInstance& inst,
                                                   const PartialSpec& spec,
                                                   const SolverConfig& cfg) {
    if (cfg.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    Pins pins = makePins(inst.numVars, inst.baseQ, spec);
    if (pins.empty() && inst.numVars != 0U && !spec.empty()) return {};
    if (spec.empty() && cfg.useRnsGarner) {
        const std::uint64_t space = checkedPower(inst.baseQ, inst.numVars);
        if (space <= 4096U) {
            const BigUint target(space == 1U ? 2U : space);
            const auto primes = allocateModularPrimes(space, target, 1U);
            const auto table = precomputeGarnerTable(primes);
            const std::uint64_t p = primes.front();
            const auto spectral = solveSATPlusSpectral(inst, p,
                static_cast<std::size_t>(space));
            std::vector<DigitAssignment> exact;
            exact.reserve(spectral.rootsWithMultiplicity.size());
            for (std::uint64_t root : spectral.rootsWithMultiplicity) {
                const BigUint lifted = garnerReconstruct(primes, {root}, table);
                if (lifted.toUint64() >= space) continue;
                const auto digits = decodeQAry(inst.numVars, inst.baseQ, lifted.toUint64());
                if (evalSATPlus(inst, digits)) exact.push_back(digits);
            }
            std::sort(exact.begin(), exact.end());
            return exact;
        }
    }
    return enumerate(inst, pins, cfg);
}
std::vector<DigitAssignment> solveSATPlusWithSpec(const SATPlusInstance& inst,
                                                   const MaskSpec& spec,
                                                   const SolverConfig& cfg) {
    if (cfg.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    Pins pins = makePins(inst.numVars, inst.baseQ, spec);
    if (pins.empty() && inst.numVars != 0U && !spec.empty()) return {};
    return enumerate(inst, pins, cfg);
}
std::vector<BoolAssignment> solveCompSAT(const CompSATInstance& inst, const SolverConfig& cfg) {
    return solveCompSATWithSpec(inst, PartialSpec{}, cfg);
}
std::vector<BoolAssignment> solveCompSATWithSpec(const CompSATInstance& inst,
                                                  const PartialSpec& spec,
                                                  const SolverConfig& cfg) {
    if (!isWellFormed(inst)) throw std::invalid_argument("CompSAT instance is not well formed");
    if (cfg.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    std::vector<std::optional<bool>> pins(inst.numVars);
    for (const FixedCoord& pin : spec) {
        if (pin.coord >= inst.numVars) throw std::invalid_argument("fixed coordinate out of range");
        if (pin.value >= inst.baseQ) throw std::invalid_argument("fixed digit outside baseQ");
        const bool bit = pin.value != 0U;
        if (pins[pin.coord] && *pins[pin.coord] != bit) return {};
        pins[pin.coord] = bit;
    }
    BoolAssignment bits(inst.numVars, false);
    for (std::size_t i = 0; i < pins.size(); ++i) if (pins[i]) bits[i] = *pins[i];
    std::vector<BoolAssignment> out;
    std::size_t visits = 0U;
    const auto search = [&](const auto& self, std::size_t coord) -> void {
        if (cfg.maxSearchNodes != 0U && visits >= cfg.maxSearchNodes)
            throw std::length_error("solver search-node limit exceeded");
        ++visits;
        while (coord < inst.numVars && pins[coord]) ++coord;
        if (coord == inst.numVars) {
            if (evalCompCNF(inst, bits)) out.push_back(bits);
            return;
        }
        for (bool value : {false, true}) {
            bits[coord] = value;
            self(self, coord + 1U);
        }
    };
    search(search, 0U);
    return out;
}
std::vector<BoolAssignment> solveCompSATWithSpec(const CompSATInstance& inst,
    const std::vector<std::optional<bool>>& spec, const SolverConfig& cfg) {
    if (spec.size() != inst.numVars) throw std::invalid_argument("Boolean mask has wrong length");
    PartialSpec pins;
    for (std::size_t i = 0; i < spec.size(); ++i)
        if (spec[i]) pins.push_back({i, *spec[i] ? 1U : 0U});
    return solveCompSATWithSpec(inst, pins, cfg);
}

std::vector<DigitAssignment> solveTensorProjectorRNS(const SATPlusInstance& inst,
    const TensorRankRProjectorModP& weights, const SolverConfig& cfg) {
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    if (weights.numVars != inst.numVars || weights.baseQ != inst.baseQ ||
        weights.rankR == 0U || weights.localWeight.size() != weights.rankR ||
        cfg.tensorRnsPrimeCount == 0U || weights.baseQ < 2U)
        throw std::invalid_argument("tensor projector dimensions/configuration mismatch");
    const std::uint64_t capacity = checkedPower(inst.baseQ, inst.numVars);
    if (capacity == std::numeric_limits<std::uint64_t>::max())
        throw std::overflow_error("code-space bound cannot be exceeded by a prime");
    if (cfg.tensorRnsPrimeCount == std::numeric_limits<std::size_t>::max())
        throw std::length_error("tensor RNS prime count is too large");
    BigUint target(1U);
    for (std::size_t i = 0; i < cfg.tensorRnsPrimeCount; ++i) target.multiplyBy(capacity);
    const std::vector<std::uint64_t> primes = allocateModularPrimes(
        capacity, target, cfg.tensorRnsPrimeCount + 1U);
    const auto table = precomputeGarnerTable(primes);
    std::vector<std::vector<std::uint64_t>> roots;
    roots.reserve(primes.size());
    for (std::uint64_t p : primes) {
        TensorRankRProjectorModP projector = weights;
        projector.modulusP = p;
        const auto zeroMoment = computeTensorMomentsModP(projector, 0U);
        const std::uint64_t countResidue = zeroMoment.mu.at(0U) % p;
        if (countResidue == 0U) { roots.emplace_back(); continue; }
        if (countResidue >= p || countResidue > capacity)
            throw std::invalid_argument("tensor projector count exceeds unaliased spectral degree");
        const std::size_t degree = static_cast<std::size_t>(countResidue);
        const auto moments = computeTensorMomentsModP(projector, degree);
        std::vector<std::uint64_t> sums;
        sums.reserve(degree);
        for (std::size_t k = 1U; k <= degree; ++k) sums.push_back(moments.mu.at(k) % p);
        const PolyMod polynomial = newtonGirardPoly(p, degree, sums);
        roots.push_back(extractRootsWithMultiplicity(polynomial));
    }
    // Since each prime exceeds the entire code-space, every valid code has
    // the same canonical residue in every prime. CRT combinations are filtered
    // by the code range and every-prime support membership; no positional root
    // alignment assumption is made.
    std::vector<DigitAssignment> result;
    if (roots.empty() || roots.front().empty()) return result;
    std::vector<std::uint64_t> residues(roots.size(), 0U);
    // Prime moduli are all strictly greater than capacity, so a root's
    // canonical residue uniquely identifies the same Q-ary code at each prime.
    // Align by value (never by list position), then Garner-lift that code.
    for (std::uint64_t candidate : roots.front()) {
        bool presentEverywhere = true;
        for (std::size_t r = 1U; r < roots.size(); ++r)
            if (std::find(roots[r].begin(), roots[r].end(), candidate) == roots[r].end())
                presentEverywhere = false;
        if (!presentEverywhere || candidate >= capacity) continue;
        std::fill(residues.begin(), residues.end(), candidate);
        const BigUint code = garnerReconstruct(primes, residues, table);
        if (code.toUint64() != candidate) continue;
        const DigitAssignment digits = decodeQAry(inst.numVars, inst.baseQ, candidate);
        if (evalSATPlus(inst, digits)) result.push_back(digits);
    }
    std::sort(result.begin(), result.end());
    return result;
}

} // namespace sat_plus
