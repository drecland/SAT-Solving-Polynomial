/*
 * Main results: certified SAT+/CompSAT solution listing and tensor-projector
 * spectral recovery. Inputs: well-formed Module 1 instances, partial digit or
 * Boolean specifications, solver limits, or a faithful rank-R projector.
 * Outputs: sorted assignments certified by evalSATPlus/evalCompCNF; malformed
 * specifications throw std::invalid_argument and exhausted search limits throw
 * std::length_error.
 *
 * Mathematical correspondence: partSAT.tex defines the Q-ary code, diagonal
 * position operator T, a rank-R projector hypothesis, binomial moment DP,
 * Newton-Girard extraction, and Garner CRT. P_NP_AlgorithmeImplementation.lean
 * definitions were directly inspected. A projector is
 * explicit input; SATPlusInstance alone cannot generally derive its rank-R
 * factors. SAT+ listing rejects absent projector data rather than enumerating
 * Q^n. Tensor recovery uses the sidecar RNS module and validates returned codes.
 */
#ifndef SAT_PLUS_SOLVER_HPP
#define SAT_PLUS_SOLVER_HPP

#include "sat_plus_instance.hpp"
#include "spectral_solver.hpp"
#include "rns_crt_solver.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace sat_plus {

struct SolverConfig {
    std::size_t windowSize{6U};
    bool useRnsGarner{true};
    std::size_t maxSearchNodes{};
    std::size_t tensorRnsPrimeCount{2U};
    std::size_t maxRootCombinations{1000000U};
};
struct FixedCoord { std::size_t coord{}; Digit value{}; };
using PartialSpec = std::vector<FixedCoord>;
using MaskSpec = std::vector<std::optional<Digit>>;
using BoolAssignment = std::vector<bool>;
using OptionalAssignment = MaskSpec;

// Listing requires a non-enumerative rank-R projector; since SATPlusInstance
// alone does not contain such a decomposition, these APIs validate inputs and
// throw std::logic_error rather than enumerating Q^n. Use solveTensorProjectorRNS
// with a faithful projector (see partSAT.tex, tensor-rank hypothesis). The
// exact pipeline additionally requires the number of satisfying codes to be
// smaller than every selected prime for Newton-Girard degree recovery.
std::vector<DigitAssignment> solveSATPlus(const SATPlusInstance& instance,
                                           const SolverConfig& config = {});
std::vector<DigitAssignment> solveSATPlusWithSpec(const SATPlusInstance& instance,
    const PartialSpec& spec, const SolverConfig& config = {});
std::vector<DigitAssignment> solveSATPlusWithSpec(const SATPlusInstance& instance,
    const MaskSpec& spec, const SolverConfig& config = {});
std::vector<BoolAssignment> solveCompSAT(const CompSATInstance& instance,
                                          const SolverConfig& config = {});
std::vector<BoolAssignment> solveCompSATWithSpec(const CompSATInstance& instance,
    const PartialSpec& spec, const SolverConfig& config = {});
std::vector<BoolAssignment> solveCompSATWithSpec(const CompSATInstance& instance,
    const std::vector<std::optional<bool>>& spec, const SolverConfig& config = {});

// Computes the exact spectral support from a caller-supplied Lean-format
// rank-R projector. For correctness, its diagonal weight must equal 1 exactly
// on satisfying assignments and 0 elsewhere (also as represented modulo each
// selected prime). No Q^n assignment scan is performed by this entry point.
std::vector<DigitAssignment> solveTensorProjectorRNS(
    const SATPlusInstance& instance, const TensorRankRProjectorModP& weights,
    const SolverConfig& config = {});

} // namespace sat_plus
#endif
