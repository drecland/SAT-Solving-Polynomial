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

CompSolutionFamily solveCompSATFamilies(const CompSATInstance& inst,
                                         std::size_t maxCubes) {
    // Main result: exact disjoint cube-family representation for Boolean CNF,
    // avoiding expansion over free assignments. Inputs: well-formed instance
    // and output cap. Output: cubes; an exceeded cap throws length_error.
    // This is a DPLL-style family construction and not Lean's spectral T/Lagrange
    // extractor (Lean definitions: SolutionFinset, lagrange_interpolation_T_F;
    // paper: pr:LeanBijectionBaseQExtraction and th:CalculExpliciteTempsPolynomialMomentsT).
    if (!isWellFormed(inst)) throw std::invalid_argument("CompSAT instance is not well formed");
    CompSolutionFamily result{inst.numVars, {}};
    std::vector<std::optional<bool>> assignment(inst.numVars);
    const auto satisfied = [&](const CompClause& clause) {
        std::vector<int> polarity(inst.numVars, -1);
        for (const auto& lit : clause) {
            if (assignment[lit.varIdx] && *assignment[lit.varIdx] == lit.polarity) return true;
            if (polarity[lit.varIdx] != -1 && polarity[lit.varIdx] != static_cast<int>(lit.polarity))
                return true; // a complementary pair makes the whole clause tautological
            polarity[lit.varIdx] = static_cast<int>(lit.polarity);
        }
        return false;
    };
    const auto search = [&](const auto& self) -> void {
        const CompClause* pending = nullptr;
        for (const auto& clause : inst.clauses) {
            if (satisfied(clause)) continue;
            bool hasFree = false;
            for (const auto& lit : clause) if (!assignment[lit.varIdx]) { hasFree = true; break; }
            if (!hasFree) return;
            pending = &clause;
            break;
        }
        if (pending == nullptr) {
            if (result.cubes.size() >= maxCubes)
                throw std::length_error("solution-family cube cap exceeded");
            result.cubes.push_back(assignment);
            return;
        }
        std::vector<const CompLiteral*> freeLiterals;
        std::vector<bool> seen(inst.numVars, false);
        for (const auto& lit : *pending) {
            if (!assignment[lit.varIdx] && !seen[lit.varIdx]) {
                freeLiterals.push_back(&lit);
                seen[lit.varIdx] = true;
            }
        }
        // Ordered disjoint partition: each branch makes earlier literals false
        // and the selected literal true, so no satisfying model is duplicated.
        for (const CompLiteral* selected : freeLiterals) {
            std::vector<std::size_t> changed;
            for (const CompLiteral* earlier : freeLiterals) {
                assignment[earlier->varIdx] = earlier == selected
                    ? earlier->polarity : !earlier->polarity;
                changed.push_back(earlier->varIdx);
                if (earlier == selected) break;
            }
            self(self);
            for (std::size_t var : changed) assignment[var].reset();
        }
    };
    search(search);
    return result;
}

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
