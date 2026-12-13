/*
 * Main results: bounded-coordinate Lean transfer-operator moments, an explicit
 * rank-R tensor dynamic program, Newton-Girard synthesis, split-socle isolation,
 * and multiplicity-aware finite-field roots. Inputs are well-formed CNF/SAT+
 * instances, validated tensor local weights, prime moduli and canonical PolyMod
 * polynomials. Outputs are modular moments, polynomials and sorted roots.
 * Correspondence: Lean STEP 3 buildTransferOperatorModP/computeMomentOrderK/
 * computeNewtonSumsModP, TensorRankRProjectorModP and its localTau/prefix/global
 * DP, STEP 4 Newton-Girard and STEP 5 split-socle/root deflation. Tensor moments
 * are computed by polynomial-size DP, not by enumerating Q^n assignments.
 * Lean assumes a faithful polynomial-rank decomposition for arbitrary SAT;
 * this module accepts that decomposition as projector data, not as a theorem.
 */
#include "spectral_solver.hpp"
#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace sat_plus {
namespace {
void validatePrime(std::uint64_t p) {
    if (!isPrimeComputable(p)) throw std::invalid_argument("modulus must be prime");
}
std::size_t dimFor(std::uint64_t p, std::size_t bound) {
    if constexpr (sizeof(std::size_t) < sizeof(std::uint64_t)) {
        if (p >= static_cast<std::uint64_t>(bound)) return bound;
        return static_cast<std::size_t>(p);
    } else {
        return static_cast<std::size_t>(p) < bound ? static_cast<std::size_t>(p) : bound;
    }
}
void validateProjector(const TensorRankRProjectorModP& x) {
    validatePrime(x.modulusP);
    if (x.baseQ < 2U || x.localWeight.size() != x.rankR)
        throw std::invalid_argument("invalid tensor projector dimensions");
    for (const auto& rank : x.localWeight) {
        if (rank.size() != x.numVars) throw std::invalid_argument("invalid tensor variable dimension");
        for (const auto& v : rank) {
            if constexpr (sizeof(std::size_t) < sizeof(std::uint64_t)) {
                if (x.baseQ > static_cast<std::uint64_t>(std::numeric_limits<std::size_t>::max()) ||
                    v.size() != static_cast<std::size_t>(x.baseQ))
                    throw std::invalid_argument("invalid tensor digit dimension");
            } else if (static_cast<std::size_t>(x.baseQ) != v.size()) {
                throw std::invalid_argument("invalid tensor digit dimension");
            }
        }
    }
}
void appendUnique(std::vector<std::uint64_t>& v, std::uint64_t x) {
    if (std::find(v.begin(),v.end(),x)==v.end()) v.push_back(x);
}
std::vector<std::uint64_t> scanRoots(const PolyMod& g) {
    const std::uint64_t p=g.modulus();
    std::vector<std::uint64_t> out;
    for (std::uint64_t r=0U;r<p;++r) {
        if (g.eval(r)==0U) out.push_back(r);
        if (r==p-1U) break;
    }
    return out;
}
std::vector<std::uint64_t> splitAux(const PolyMod& in, std::uint64_t a) {
    const std::uint64_t p=in.modulus();
    const PolyMod g=in.makeMonic();
    const auto d=g.degree();
    if (!d || *d==0U) return {};
    if (*d==1U) return {subMod(0U,g.coeff(0U),p)};
    // In characteristic two, (p-1)/2 is zero and the Euler-character
    // polynomial is identically zero after subtracting one. Enumerate F_2.
    if (p==2U) return scanRoots(g);
    // After trying every shift, a bounded field scan guarantees completion.
    if (a>=p) return scanRoots(g);

    std::vector<std::uint64_t> out;
    PolyMod rem=g;
    const std::uint64_t candidate=subMod(0U,a,p);
    if (g.eval(candidate)==0U) {
        rem=deflateRoot(g,candidate);
        out.push_back(candidate);
    }
    const auto rd=rem.degree();
    if (!rd || *rd==0U) return out;
    if (*rd==1U) {
        appendUnique(out,subMod(0U,rem.coeff(0U),p));
        return out;
    }
    const PolyMod shifted(p,std::vector<std::uint64_t>{a,1U});
    const PolyMod h=shifted.powModPoly((p-1U)/2U,rem).sub(PolyMod::constant(p,1U));
    const PolyMod f=rem.gcd(h);
    if (!f.degree() || *f.degree()==0U || f.coefficients().size()==rem.coefficients().size()) {
        for (const auto r:splitAux(rem,a+1U)) appendUnique(out,r);
    } else {
        const PolyMod q=rem.div(f);
        for (const auto r:splitAux(f,a+1U)) appendUnique(out,r);
        for (const auto r:splitAux(q,a+1U)) appendUnique(out,r);
    }
    return out;
}
}

TransferOperatorModP buildTransferOperatorModP(const CompSATInstance& f,
 std::uint64_t p,std::size_t bound) {
    if (!isWellFormed(f)) throw std::invalid_argument("CNF is not well formed");
    validatePrime(p); const std::size_t d=dimFor(p,bound); TransferOperatorModP op; op.modulusP=p;
    op.m0Vec.reserve(d); op.tShift.reserve(d);
    for (std::size_t z=0U;z<d;++z) {
        std::uint64_t code=static_cast<std::uint64_t>(z); std::vector<bool> bits(f.numVars,false);
        for (std::size_t i=0U;i<f.numVars;++i) { bits[i]=(code%f.baseQ)!=0U; code/=f.baseQ; }
        op.m0Vec.push_back(evalCompCNF(f,bits)?1U:0U); op.tShift.push_back(static_cast<std::uint64_t>(z)%p);
    }
    return op;
}
TransferOperatorModP buildTransferOperatorModP(const SATPlusInstance& f,
 std::uint64_t p,std::size_t bound) {
    if (!isWellFormed(f)) throw std::invalid_argument("SAT+ instance is not well formed");
    validatePrime(p); const std::size_t d=dimFor(p,bound); TransferOperatorModP op; op.modulusP=p;
    op.m0Vec.reserve(d); op.tShift.reserve(d);
    for(std::size_t z=0U;z<d;++z) { const auto c=static_cast<std::uint64_t>(z);
        std::uint64_t code=c; DigitAssignment digits(f.numVars,0U);
        for(std::size_t i=0U;i<f.numVars;++i) { digits[i]=code%f.baseQ; code/=f.baseQ; }
        op.m0Vec.push_back(evalSATPlus(f,digits)?1U:0U); op.tShift.push_back(c%p); }
    return op;
}
std::uint64_t computeMomentOrderK(const TransferOperatorModP& op,std::uint64_t k) {
    validatePrime(op.modulusP); if(op.m0Vec.size()!=op.tShift.size()) throw std::invalid_argument("transfer dimensions differ");
    std::uint64_t s=0U; for(std::size_t i=0U;i<op.m0Vec.size();++i)
        s=addMod(s,mulMod(op.m0Vec[i],powMod(op.tShift[i],k,op.modulusP),op.modulusP),op.modulusP);
    return s;
}
NewtonSumsModP computeNewtonSumsModP(const TransferOperatorModP& op) {
    const auto mu=computeMomentOrderK(op,0U); const auto n=static_cast<std::uint64_t>(op.m0Vec.size());
    const std::size_t d=static_cast<std::size_t>(std::min(mu,n)); std::vector<std::uint64_t> sums; sums.reserve(d);
    for(std::size_t j=0U;j<d;++j) sums.push_back(computeMomentOrderK(op,static_cast<std::uint64_t>(j)+1U));
    return {d,mu,std::move(sums)};
}
TensorRankRProjectorModP buildClauseTensorProjectorModP(
    const CompSATInstance& f, std::uint64_t p, std::size_t maxRank) {
    if (!isWellFormed(f) || f.baseQ != 2U)
        throw std::invalid_argument("clause projector requires well-formed Boolean CNF");
    if (f.numVars == 0U && !f.clauses.empty())
        throw std::invalid_argument("clause projector requires a variable for its signed tensor factor");
    validatePrime(p);
    if (f.clauses.size() >= std::numeric_limits<std::size_t>::digits ||
        f.clauses.size() >= 64U)
        throw std::length_error("clause projector rank overflows addressable size");
    const std::size_t rank = std::size_t{1U} << f.clauses.size();
    if (rank > maxRank)
        throw std::length_error("explicit clause projector exceeds rank cap");
    TensorRankRProjectorModP out;
    out.numVars = f.numVars;
    out.baseQ = 2U;
    out.rankR = rank;
    out.modulusP = p;
    out.localWeight.resize(rank);
    for (std::size_t term = 0U; term < rank; ++term) {
        auto& weights = out.localWeight[term];
        weights.resize(f.numVars, std::vector<std::uint64_t>{1U % p, 1U % p});
        const bool negativeSign = (std::popcount(static_cast<unsigned long long>(term)) & 1) != 0;
        for (std::size_t clauseIndex = 0U; clauseIndex < f.clauses.size(); ++clauseIndex) {
            if (((term >> clauseIndex) & 1U) == 0U) continue;
            const CompClause& clause = f.clauses[clauseIndex];
            for (std::size_t variable = 0U; variable < f.numVars; ++variable) {
                const bool clauseSatisfiedAtZero = std::any_of(clause.begin(), clause.end(),
                    [variable](const CompLiteral& lit) {
                        return lit.varIdx == variable && !lit.polarity;
                    });
                const bool clauseSatisfiedAtOne = std::any_of(clause.begin(), clause.end(),
                    [variable](const CompLiteral& lit) {
                        return lit.varIdx == variable && lit.polarity;
                    });
                const auto unsatAt = [&](bool satisfied) -> std::uint64_t {
                    return satisfied ? 0U : 1U % p;
                };
                const std::uint64_t sign = variable == 0U && negativeSign
                    ? subMod(0U, 1U, p) : 1U % p;
                weights[variable][0U] = mulMod(weights[variable][0U],
                    mulMod(sign, unsatAt(clauseSatisfiedAtZero), p), p);
                weights[variable][1U] = mulMod(weights[variable][1U],
                    mulMod(sign, unsatAt(clauseSatisfiedAtOne), p), p);
            }
        }
    }
    return out;
}

TensorMomentSequenceModP computeTensorMomentsModP(
    const TensorRankRProjectorModP& x, std::size_t M,
    TensorMomentWorkspaceModP& workspace) {
    validateProjector(x);
    if (M == std::numeric_limits<std::size_t>::max() ||
        x.numVars == std::numeric_limits<std::size_t>::max())
        throw std::length_error("tensor dimensions too large");
    const auto p = x.modulusP;
    const std::size_t width = M + 1U;
    // Bound retained workspace before any potentially quadratic allocation.
    // Includes prefix table and triangular binomial coefficients; 16M cells
    // caps this routine at roughly 128 MiB of uint64 payload plus vector overhead.
    constexpr std::size_t maxWorkspaceCells = 16U * 1024U * 1024U;
    if (width >= maxWorkspaceCells || x.numVars + 1U > maxWorkspaceCells / width)
        throw std::length_error("tensor prefix workspace exceeds configured memory bound");
    const std::size_t prefixCells = (x.numVars + 1U) * width;
    if (width > maxWorkspaceCells / (width + 1U))
        throw std::length_error("tensor binomial workspace exceeds configured memory bound");
    const std::size_t binomialCells = (width * (width + 1U)) / 2U;
    if (prefixCells > maxWorkspaceCells - binomialCells)
        throw std::length_error("tensor moment workspace exceeds configured memory bound");
    workspace.total.reserve(width);
    workspace.localTau.reserve(width);
    workspace.prefix.reserve(x.numVars + 1U);
    workspace.binomial.reserve(width);
    workspace.total.assign(width, 0U);
    workspace.localTau.resize(width);
    workspace.prefix.resize(x.numVars + 1U);
    for (auto& row : workspace.prefix) row.resize(width);
    workspace.binomial.resize(width);
    for (std::size_t m = 0U; m < width; ++m) {
        workspace.binomial[m].reserve(m + 1U);
        workspace.binomial[m].resize(m + 1U);
        workspace.binomial[m][0U] = 1U % p;
        workspace.binomial[m][m] = 1U % p;
        for (std::size_t ell = 1U; ell < m; ++ell)
            workspace.binomial[m][ell] = addMod(
                workspace.binomial[m - 1U][ell - 1U],
                workspace.binomial[m - 1U][ell], p);
    }
    for (std::size_t r = 0U; r < x.rankR; ++r) {
        for (std::size_t i = 0U; i <= x.numVars; ++i)
            std::fill(workspace.prefix[i].begin(), workspace.prefix[i].end(), 0U);
        workspace.prefix[0U][0U] = 1U % p;
        for (std::size_t i = 0U; i < x.numVars; ++i) {
            std::fill(workspace.localTau.begin(), workspace.localTau.end(), 0U);
            const auto scale = powMod(x.baseQ % p, static_cast<std::uint64_t>(i), p);
            for (std::size_t q = 0U; q < x.localWeight[r][i].size(); ++q) {
                const auto value = mulMod(static_cast<std::uint64_t>(q) % p, scale, p);
                std::uint64_t power = 1U % p;
                for (std::size_t m = 0U; m < width; ++m) {
                    workspace.localTau[m] = addMod(workspace.localTau[m],
                        mulMod(power, x.localWeight[r][i][q], p), p);
                    power = mulMod(power, value, p);
                }
            }
            for (std::size_t m = 0U; m < width; ++m) {
                std::uint64_t sum = 0U;
                for (std::size_t ell = 0U; ell <= m; ++ell)
                    sum = addMod(sum, mulMod(mulMod(
                        workspace.binomial[m][ell], workspace.prefix[i][ell], p),
                        workspace.localTau[m - ell], p), p);
                workspace.prefix[i + 1U][m] = sum;
            }
        }
        for (std::size_t m = 0U; m < width; ++m)
            workspace.total[m] = addMod(workspace.total[m],
                workspace.prefix[x.numVars][m], p);
    }
    return {workspace.total};
}

TensorMomentSequenceModP computeTensorMomentsModP(
    const TensorRankRProjectorModP& x, std::size_t M) {
    TensorMomentWorkspaceModP workspace;
    return computeTensorMomentsModP(x, M, workspace);
}

PolyMod isolateSplitSocle(const PolyMod& f) {
    const auto p=f.modulus();
    validatePrime(p);
    if (f.isZero()) throw std::invalid_argument("zero polynomial has no finite split socle");
    if (f.degree().value_or(0U)==0U) return PolyMod::constant(p,1U);
    return f.gcd(PolyMod::xPowMod(p,f).sub(PolyMod::xPoly(p)));
}
std::vector<std::uint64_t> splitDistinctRoots(const PolyMod& f) {
    validatePrime(f.modulus());
    if (f.isZero()) throw std::invalid_argument("zero polynomial has no finite distinct-root list");
    if (f.degree().value_or(0U)==0U) return {};
    auto roots=splitAux(f.makeMonic(),0U);
    std::sort(roots.begin(),roots.end());
    roots.erase(std::unique(roots.begin(),roots.end()),roots.end());
    return roots;
}
std::vector<std::uint64_t> extractRootsWithMultiplicity(const PolyMod& f) {
    validatePrime(f.modulus());
    if (f.isZero()) throw std::invalid_argument("zero polynomial has no finite root multiplicity list");
    PolyMod rem=f;
    std::vector<std::uint64_t> roots;
    for (const auto r : splitDistinctRoots(isolateSplitSocle(f))) {
        while (rem.degree().has_value() && *rem.degree()>0U && rem.eval(r)==0U) {
            rem=deflateRoot(rem,r);
            roots.push_back(r);
        }
    }
    std::sort(roots.begin(),roots.end());
    return roots;
}
SpectralSolveResult solveCompSATSpectral(const CompSATInstance& f,std::uint64_t p,std::size_t b) {
    auto m=computeNewtonSumsModP(buildTransferOperatorModP(f,p,b)); auto poly=newtonGirardPoly(p,m.degree,m.powerSums);
    auto roots=extractRootsWithMultiplicity(poly); return {std::move(m),std::move(poly),std::move(roots)};
}
SpectralSolveResult solveSATPlusSpectral(const SATPlusInstance& f,std::uint64_t p,std::size_t b) {
    auto m=computeNewtonSumsModP(buildTransferOperatorModP(f,p,b)); auto poly=newtonGirardPoly(p,m.degree,m.powerSums);
    auto roots=extractRootsWithMultiplicity(poly); return {std::move(m),std::move(poly),std::move(roots)};
}
} // namespace sat_plus
