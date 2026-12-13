/*
 * Main results: certified SAT+/CompSAT solution listing and tensor-projector
 * spectral recovery. Inputs: well-formed Module 1 instances, partial digit or
 * Boolean specifications, solver limits, or a faithful rank-R projector.
 * Outputs: sorted assignments certified by evalSATPlus/evalCompCNF; malformed
 * specifications throw std::invalid_argument and exhausted search limits throw
 * std::length_error.
 *
 * Lean mapping: classical specified solving corresponds to
 * compSAT_RNS_Data/solveCompSAT_Alg/solveCompSATWithSpec_Alg; SAT+ results
 * correspond to the final evalSATPlus/evalCompCNF certification. The bounded-window spectral / Newton-Girard / split-socle / Garner-CRT route is
 * the intended correspondence to Lean buildBoundedTransferOperator and
 * solveBoundedSpectralModP. The Lean-oriented names allocatePrimesAbove and
 * decodeBaseQ correspond to the C++ allocation/decoding operations below.
 * In the supplied C++ APIs these components are named
 * buildTransferOperatorModP, computeNewtonSumsModP, newtonGirardPoly,
 * extractRootsWithMultiplicity, allocateModularPrimes,
 * precomputeGarnerTable, garnerReconstruct, and decodeQAry. The complete
 * listing implementation also has a bounded-window self-reduction path; it is
 * not equivalent to claiming that every window uses that spectral pipeline.
 * Tensor recovery implements the rank-R moment DP and requires a faithful
 * projector.
 */
#ifndef SAT_PLUS_SOLVER_HPP
#define SAT_PLUS_SOLVER_HPP

#include "sat_plus_instance.hpp"
#include "spectral_solver.hpp"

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
};
struct FixedCoord { std::size_t coord{}; Digit value{}; };
using PartialSpec = std::vector<FixedCoord>;
using MaskSpec = std::vector<std::optional<Digit>>;
using BoolAssignment = std::vector<bool>;
using OptionalAssignment = MaskSpec;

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
