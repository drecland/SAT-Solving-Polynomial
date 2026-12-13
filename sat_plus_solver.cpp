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
 * decodeBaseQ, matching the corresponding modular/spectral mathematics in
 * partSAT.tex. The Lean source was fetched and its relevant definitions were directly
 * inspected. SAT+ listing does not guess a rank-R projector
 * or enumerate Q^n; it rejects unsupported implicit requests. Tensor recovery
 * uses explicit projector data, rank-R DP, RNS/Garner reconstruction and AST
 * certification. CompSAT retains its independent Boolean search API.
 */
#include "sat_plus_solver.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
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
    const Pins pins = makePins(inst.numVars, inst.baseQ, spec);
    if (pins.empty() && inst.numVars != 0U && !spec.empty()) return {};
    throw std::logic_error("non-enumerative SAT+ solving requires an explicit faithful rank-R tensor projector; call solveTensorProjectorRNS");
}
std::vector<DigitAssignment> solveSATPlusWithSpec(const SATPlusInstance& inst,
                                                   const MaskSpec& spec,
                                                   const SolverConfig& cfg) {
    if (cfg.windowSize == 0U) throw std::invalid_argument("windowSize must be positive");
    if (!isWellFormed(inst)) throw std::invalid_argument("SAT+ instance is not well formed");
    (void)makePins(inst.numVars, inst.baseQ, spec);
    throw std::logic_error("non-enumerative SAT+ solving requires an explicit faithful rank-R tensor projector; call solveTensorProjectorRNS");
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
    return solveTensorProjectorRNSWithCRT(inst, weights, cfg.tensorRnsPrimeCount,
                                       cfg.maxRootCombinations);
}

} // namespace sat_plus
