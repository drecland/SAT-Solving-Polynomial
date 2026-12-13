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
std::uint64_t chooseMod(std::size_t n, std::size_t k, std::uint64_t p) {
    if (k > n) return 0U;
    k = std::min(k, n-k);
    std::vector<std::uint64_t> row(k+1U, 0U); row[0]=1U%p;
    for (std::size_t i=1U;i<=n;++i)
        for (std::size_t j=std::min(i,k);j>0U;--j) row[j]=addMod(row[j],row[j-1U],p);
    return row[k];
}
std::vector<std::uint64_t> tau(const TensorRankRProjectorModP& x, std::size_t r,
                               std::size_t i, std::size_t M) {
    const auto p=x.modulusP;
    const auto scale=powMod(x.baseQ%p,static_cast<std::uint64_t>(i),p);
    std::vector<std::uint64_t> out(M+1U,0U);
    for (std::size_t q=0U;q<x.localWeight[r][i].size();++q) {
        const auto val=mulMod(static_cast<std::uint64_t>(q)%p,scale,p);
        std::uint64_t power=1U%p;
        for (std::size_t m=0U;m<=M;++m) {
            out[m]=addMod(out[m],mulMod(power,x.localWeight[r][i][q],p),p);
            power=mulMod(power,val,p);
        }
    }
    return out;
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
TensorMomentSequenceModP computeTensorMomentsModP(const TensorRankRProjectorModP& x,std::size_t M) {
    validateProjector(x);
    if (M==std::numeric_limits<std::size_t>::max() ||
        x.numVars==std::numeric_limits<std::size_t>::max())
        throw std::length_error("tensor dimensions too large");
    const auto p=x.modulusP; std::vector<std::uint64_t> total(M+1U,0U);
    for(std::size_t r=0U;r<x.rankR;++r) {
        std::vector<std::vector<std::uint64_t>> dp(x.numVars+1U,std::vector<std::uint64_t>(M+1U,0U)); dp[0U][0U]=1U%p;
        for(std::size_t i=0U;i<x.numVars;++i) { const auto t=tau(x,r,i,M);
            for(std::size_t m=0U;m<=M;++m) { std::uint64_t s=0U;
                for(std::size_t ell=0U;ell<=m;++ell) s=addMod(s,mulMod(mulMod(chooseMod(m,ell,p),dp[i][ell],p),t[m-ell],p),p);
                dp[i+1U][m]=s;
            }
        }
        for(std::size_t m=0U;m<=M;++m) total[m]=addMod(total[m],dp[x.numVars][m],p);
    }
    return {std::move(total)};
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
