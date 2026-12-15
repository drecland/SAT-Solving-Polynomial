/*
 * Main results: non-enumerative modular moments for the Lean transfer operator,
 * an explicit tensor-rank moment DP, Newton-Girard spectral polynomial synthesis,
 * split-socle isolation, and deterministic extraction of roots with multiplicity.
 * Inputs: well-formed CNF instances or caller-supplied rank-R local-weight tensors,
 * prime moduli, spectral/local bounds, and canonical PolyMod values.
 * Outputs: modular power sums, canonical polynomials, and sorted root lists.
 * Correspondence: P_NP_AlgorithmeImplementation.lean STEP 3
 * (buildTransferOperatorModP/computeMomentOrderK/computeNewtonSumsModP), the
 * later TensorRankRProjectorModP/localMomentTauModP/dpPrefixMomentModP/
 * globalMomentDPModP definitions, STEP 4 Newton-Girard, and STEP 5
 * isolateSplitSocle/splitDistinctRootsAux/extractRootsWithMultiplicity.
 * Neither moment routine enumerates Q^n assignments. A faithful polynomial-rank
 * tensor decomposition is supplied as data; Lean states that decomposition as a
 * hypothesis rather than deriving it for arbitrary SAT instances.
 */
#ifndef SAT_PLUS_SPECTRAL_SOLVER_HPP
#define SAT_PLUS_SPECTRAL_SOLVER_HPP

#include "poly_mod.hpp"
#include "sat_plus_instance.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace sat_plus {

struct TransferOperatorModP {
    std::uint64_t modulusP{};
    std::vector<std::uint64_t> m0Vec;
    std::vector<std::uint64_t> tShift;
};

struct NewtonSumsModP {
    std::size_t degree{};
    // Power sums s_1,...,s_degree; μ_0 is retained separately.
    std::uint64_t mu0{};
    std::vector<std::uint64_t> powerSums;
};

// Constructs Lean STEP 3's coordinate operator over z=0,...,min(p,localBound)-1.
// Inputs: well-formed Boolean CNF, prime p, and localBound. Output: m0(z)=the
// arithmeticized CNF indicator and T(z)=z modulo p at each bounded coordinate.
TransferOperatorModP buildTransferOperatorModP(const CompSATInstance& instance,
                                                std::uint64_t p,
                                                std::size_t localBound);
// SAT+ analogue using Module 1's exact root evaluator on the bounded code;
// digits are decoded in-place (little-endian, Q-ary), without enumerating codes.
TransferOperatorModP buildTransferOperatorModP(const SATPlusInstance& instance,
                                                std::uint64_t p,
                                                std::size_t localBound);
// Computes μ_k=Σ_z m0(z)T(z)^k (mod p), with k=0 yielding μ_0.
std::uint64_t computeMomentOrderK(const TransferOperatorModP& op,
                                  std::uint64_t k);
// Returns degree=min(μ_0,dim) and s_1,...,s_degree as in Lean STEP 3.
NewtonSumsModP computeNewtonSumsModP(const TransferOperatorModP& op);

// Lean TensorRankRProjectorModP data. localWeight[r][i][q] is the local
// coefficient for tensor term r, variable i and digit q; all dimensions must
// exactly agree with rankR, numVars and baseQ.
struct TensorRankRProjectorModP {
    std::size_t numVars{};
    std::size_t rankR{};
    std::uint64_t baseQ{2U};
    std::uint64_t modulusP{};
    std::vector<std::vector<std::vector<std::uint64_t>>> localWeight;
};

// Constructs the exact Lean Boolean-CNF clause decomposition modulo prime p:
// each clause is rank 2 (unit term minus unsatisfied-clause term), and
// conjunction uses tensorProjectorIntersection; total rank is 2^clauses.
// Inputs: well-formed Boolean CNF, p, and a hard rank cap. Output: a faithful
// TensorRankRProjectorModP, or length_error if the explicit decomposition is too
// large. This implements Lean singleClauseTensorProjector and
// tensorProjectorIntersection; it is not a polynomial-rank guarantee.
TensorRankRProjectorModP buildClauseTensorProjectorModP(
    const CompSATInstance& instance, std::uint64_t p, std::size_t maxRank);
// Optional exact coalescing variant of the clause projector construction.
// Inputs/outputs match buildClauseTensorProjectorModP; identical partial
// falsifying assignments are combined modulo p before the rank cap is checked.
// May reduce rank for repeated/overlapping clauses, but remains exponential in
// the worst case. The legacy entry point above deliberately preserves rank 2^m.
TensorRankRProjectorModP buildCoalescedClauseTensorProjectorModP(
    const CompSATInstance& instance, std::uint64_t p, std::size_t maxRank);


struct TensorMomentSequenceModP {
    // Entries mu[m] are globalMomentDPModP(proj,m), m=0,...,maxExponent.
    std::vector<std::uint64_t> mu;
};

// Reusable storage for rank-R moment calculations. Capacity is retained across
// calls (including different word-sized primes) to avoid repeated DP allocation.
struct TensorMomentWorkspaceModP {
    // Maximum uint64 payload cells permitted by one workspace call; the
    // estimate covers rolling prefix rows, localTau, total, and binomial data.
    std::size_t maxWorkspaceCells{16U * 1024U * 1024U};
    std::vector<std::vector<std::uint64_t>> prefix;
    std::vector<std::uint64_t> localTau;
    std::vector<std::vector<std::uint64_t>> binomial;
    std::vector<std::uint64_t> total;
};

// Estimates uint64 payload cells for workspace buffers at dimensions (n,Q,R,M).
// Workspace size is independent of n,Q,R after rolling-row reduction; those
// dimensions remain accepted for an explicit model and validation. Throws on
// arithmetic overflow. The caller-supplied tensor itself is excluded.
std::size_t estimateTensorMomentWorkspaceCells(std::size_t numVars,
    std::uint64_t baseQ, std::size_t rankR, std::size_t maxExponent);
// Computes moments via Lean's local τ and binomial-convolution prefix DP.
// Cost is O(R*n*(M+1)*(Q+M)); workspace payload O(M^2), no Q^n table.
// Two rolling prefix rows are reused across variables and retained across primes.
// Exceeding workspace.maxWorkspaceCells throws before buffer growth.
TensorMomentSequenceModP computeTensorMomentsModP(
    const TensorRankRProjectorModP& projector, std::size_t maxExponent,
    TensorMomentWorkspaceModP& workspace);
TensorMomentSequenceModP computeTensorMomentsModP(
    const TensorRankRProjectorModP& projector, std::size_t maxExponent);

// STEP 5: gcd(P, X^p-X mod P), the split (square-free) socle over F_p.
// Requires prime modulus and a nonzero polynomial; zero is rejected.
PolyMod isolateSplitSocle(const PolyMod& polynomial);
// Deterministically splits the fully F_p-split square-free part into roots.
// Requires a nonzero polynomial over a prime field; constants return no roots.
// The shift strategy uses (X+a)^((p-1)/2)-1 when p>2; p=2 and the final
// fallback use a finite-field scan. Results are distinct and ascending.
std::vector<std::uint64_t> splitDistinctRoots(const PolyMod& squareFreeSplitPart);
// Isolates split roots then Horner-deflates the original polynomial to recover
// multiplicities; roots are sorted and repeated according to multiplicity.
std::vector<std::uint64_t> extractRootsWithMultiplicity(const PolyMod& polynomial);

// Full bounded STEP 3 -> STEP 4 -> STEP 5 pipeline for CompSATInstance.
// This reproduces the Lean coordinate operator; it is not a claim that the
// bounded coordinate support equals all satisfying assignments.
struct SpectralSolveResult {
    NewtonSumsModP moments;
    PolyMod spectralPolynomial;
    std::vector<std::uint64_t> rootsWithMultiplicity;
};
SpectralSolveResult solveCompSATSpectral(const CompSATInstance& instance,
                                         std::uint64_t p,
                                         std::size_t localBound);
SpectralSolveResult solveSATPlusSpectral(const SATPlusInstance& instance,
                                        std::uint64_t p,
                                        std::size_t localBound);

} // namespace sat_plus

#endif // SAT_PLUS_SPECTRAL_SOLVER_HPP
