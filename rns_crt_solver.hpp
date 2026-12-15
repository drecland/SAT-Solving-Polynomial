#ifndef SAT_PLUS_RNS_CRT_SOLVER_HPP
#define SAT_PLUS_RNS_CRT_SOLVER_HPP

// Dedicated deterministic RNS/CRT side module for the SAT+ spectral pipeline.
// Source correspondence: partSAT.tex, Garner/RNS reconstruction; the cited
// P_NP_AlgorithmeImplementation.lean source is fetched and inspected directly.
// Main results: a reusable set of distinct word-sized prime channels whose
// product strictly exceeds a requested exact bound, and exact canonical Garner
// reconstruction from one residue per channel. Inputs: a lower prime bound,
// an arbitrary-precision positive target product, a channel cap, and residues.
// Outputs: the prime list, Garner inverse table, exact product, and BigUint
// reconstruction in [0, product). This module only handles arithmetic
// transport: it does not infer a faithful SAT projector; tensor local weights
// remain explicit caller-supplied data, whose moments are evaluated by the
// non-enumerative DP in spectral_solver. The SAT+ solver invokes this module
// only at RNS/CRT call sites, keeping the existing arithmetic primitives intact.

#include "modular_arith.hpp"
#include "spectral_solver.hpp"
#include "sat_plus_instance.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace sat_plus {

struct RnsCrtPlan {
    std::vector<std::uint64_t> primes;
    std::vector<std::vector<std::uint64_t>> garnerTable;
    BigUint modulusProduct;
};

// Allocates increasing distinct primes strictly above minPrimeBound until the
// product exceeds targetProduct. maxPrimes is a strict capacity; throws
// length_error when insufficient. Prime-search overflow is reported by
// overflow_error. The returned table can be reused for many CRT lifts.
RnsCrtPlan makeRnsCrtPlan(std::uint64_t minPrimeBound,
                          const BigUint& targetProduct,
                          std::size_t maxPrimes);
// Exact disjoint Q-ary solution families using the projector's zeroth tensor
// moment restricted to each fixed prefix. A cube's nullopt coordinates are
// free. Requires a faithful rank-R projector for the SAT+ instance.
struct DigitSolutionFamily {
    std::size_t numVars{};
    std::uint64_t baseQ{};
    std::vector<std::vector<std::optional<Digit>>> cubes;
};
// Inputs: well-formed SAT+ instance, faithful matching projector, maximum RNS
// channels, and hard output-family cap. Output: exact prefix-tree cover; throws
// length_error if the family cap or CRT channel capacity is insufficient.
// Count reconstruction is exact BigUint RNS of m0=globalMomentDPModP at prefix
// zero; corresponds to Lean dpPrefixMomentModP/globalMomentDPModP (m=0).
// Worst-case nodes are O(Q^n); each node costs P rank-R zeroth-moment DPs
// O(R*n*Q) plus CRT, where P is the channels chosen to exceed Q^n.
DigitSolutionFamily solveTensorProjectorFamiliesRNS(
    const SATPlusInstance& instance, const TensorRankRProjectorModP& projector,
    std::size_t maxPrimes, std::size_t maxFamilies = 1000000U);


// Reconstructs the unique canonical nonnegative integer matching residues
// modulo plan.primes. Requires one residue per prime and a valid plan; returns
// [0, plan.modulusProduct). Uses existing arbitrary-precision Garner routines.
BigUint reconstructWithPlan(const RnsCrtPlan& plan,
                            const std::vector<std::uint64_t>& residues);

// Complete non-enumerative rank-R moment/Newton-Girard/RNS root pipeline.
// The projector is explicit input as required by partSAT.tex's bounded-rank
// tensor hypothesis; SATPlusInstance alone cannot generally derive one.
std::vector<DigitAssignment> solveTensorProjectorRNSWithCRT(
    const SATPlusInstance& instance, const TensorRankRProjectorModP& projector,
    std::size_t primeCount, std::size_t maxRootCombinations);

} // namespace sat_plus
#endif // SAT_PLUS_RNS_CRT_SOLVER_HPP
