/* Module 5 test bank: Lean-mapped certification, RNS/Garner, bounded spectral
 * recovery, self-reduction, and public specification overloads. */
#include "sat_plus_solver.hpp"
#include "modular_arith.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace sat_plus;
struct State { std::size_t passed{}; std::size_t total{}; };
template<class F> void run(State& s, const std::string& name, F test) {
    ++s.total;
    try { if (test()) { ++s.passed; std::cout << "[PASS] " << name << '\n'; }
          else std::cout << "[FAIL] " << name << ": assertion false\n"; }
    catch (const std::exception& e) { std::cout << "[FAIL] " << name << ": " << e.what() << '\n'; }
}
template<class F> bool invalid(F f) { try { f(); } catch (const std::invalid_argument&) { return true; } return false; }
bool sorted(const std::vector<DigitAssignment>& v) { return std::is_sorted(v.begin(), v.end()); }
SATPlusInstance triangle(std::uint64_t q) {
    SATPlusInstance s; s.numVars=3U; s.baseQ=q;
    const auto a=addArithVariable(s,0U), b=addArithVariable(s,1U), c=addArithVariable(s,2U);
    const auto ab=addComparison(s,CompareOp::NotEqual,a,b);
    const auto ac=addComparison(s,CompareOp::NotEqual,a,c);
    const auto bc=addComparison(s,CompareOp::NotEqual,b,c);
    s.root=addGate(s,GateOp::And,{ab,ac,bc}); return s;
}
TensorRankRProjectorModP triangle3Projector() {
    // Six rank-one indicator tensors, one for each proper 3-coloring.
    const std::vector<DigitAssignment> models{
        {0U,1U,2U},{0U,2U,1U},{1U,0U,2U},
        {1U,2U,0U},{2U,0U,1U},{2U,1U,0U}};
    TensorRankRProjectorModP projector;
    projector.numVars=3U; projector.baseQ=3U; projector.rankR=models.size();
    projector.localWeight.resize(projector.rankR);
    for (std::size_t r=0U;r<models.size();++r) {
        projector.localWeight[r].resize(3U);
        for (std::size_t i=0U;i<3U;++i) {
            projector.localWeight[r][i].assign(3U,0U);
            projector.localWeight[r][i][models[r][i]]=1U;
        }
    }
    return projector;
}
}
int main() {
    using namespace sat_plus;
    State st;
    run(st,"implicit SAT+ listing requires explicit projector",[]{
        SATPlusInstance s; s.root=addBoolConstant(s,true);
        try { (void)solveSATPlus(s); } catch (const std::logic_error&) { return true; }
        return false;
    });
    run(st,"implicit SAT+ listing is not a Q^n enumeration fallback",[]{
        SATPlusInstance s; s.numVars=2U; s.root=addBoolConstant(s,true);
        try { (void)solveSATPlus(s); } catch (const std::logic_error&) { return true; }
        return false;
    });
    run(st,"faithful rank-six triangle projector recovers six colorings",[]{
        const auto s=triangle(3U); const auto p=triangle3Projector();
        const auto got=solveTensorProjectorRNS(s,p);
        return got.size()==6U && sorted(got) &&
            std::all_of(got.begin(),got.end(),[&](const auto& d){return evalSATPlus(s,d);});
    });
    run(st,"empty and impossible CompSAT",[]{ CompSATInstance a{0U,2U,{}}; CompSATInstance b{2U,2U,{CompClause{}}}; return solveCompSAT(a)==std::vector<BoolAssignment>{BoolAssignment{}} && solveCompSAT(b).empty(); });
    run(st,"classical Boolean CNF all models",[]{ CompSATInstance c{3U,2U,{{{0U,true},{1U,false}},{{1U,true},{2U,true}}}}; auto v=solveCompSAT(c); return v.size()==4U && std::is_sorted(v.begin(),v.end()); });
    run(st,"unsatisfiable classical CNF",[]{ CompSATInstance c{1U,2U,{{{0U,true}},{{0U,false}}}}; return solveCompSAT(c).empty(); });
    run(st,"SAT+ specification validates before requiring projector",[]{ auto s=triangle(3U); return invalid([&]{(void)solveSATPlusWithSpec(s,PartialSpec{{3U,0U}});}) && invalid([&]{(void)solveSATPlusWithSpec(s,PartialSpec{{0U,3U}});}) && invalid([&]{(void)solveSATPlusWithSpec(s,MaskSpec{std::nullopt});}); });
    run(st,"contradictory SAT+ pins short-circuit to empty",[]{ auto s=triangle(3U); return solveSATPlusWithSpec(s,PartialSpec{{0U,0U},{0U,1U}}).empty(); });
    run(st,"valid SAT+ pins do not trigger enumeration",[]{ auto s=triangle(3U); try { (void)solveSATPlusWithSpec(s,PartialSpec{{0U,1U}}); } catch (const std::logic_error&) { return true; } return false; });
    run(st,"CompSAT mask and conflicting pin specs",[]{ CompSATInstance c{2U,2U,{{{0U,true}}}}; auto a=solveCompSATWithSpec(c,std::vector<std::optional<bool>>{true,std::nullopt}); return a.size()==2U && solveCompSATWithSpec(c,PartialSpec{{0U,0U},{0U,1U}}).empty() && invalid([&]{(void)solveCompSATWithSpec(c,std::vector<std::optional<bool>>{true});}); });
    run(st,"window setting validated before unsupported implicit SAT+ route",[]{ auto s=triangle(3U); SolverConfig c;c.windowSize=0U;return invalid([&]{(void)solveSATPlus(s,c);}); });
    run(st,"explicit-projector multi-prime RNS/Garner exact lifting",[]{ SATPlusInstance s;s.numVars=2U;s.baseQ=3U; auto x=addArithVariable(s,0U), y=addArithVariable(s,1U);auto two=addArithConstant(s,2);auto f=addComparison(s,CompareOp::Equal,x,two); (void)y;s.root=f; TensorRankRProjectorModP w;w.numVars=2U;w.baseQ=3U;w.rankR=1U;w.localWeight={{{0U,0U,1U},{1U,1U,1U}}}; SolverConfig c;c.tensorRnsPrimeCount=2U;auto got=solveTensorProjectorRNS(s,w,c);return got==std::vector<DigitAssignment>{{2U,0U},{2U,1U},{2U,2U}}; });
    std::cout << "Summary: " << st.passed << '/' << st.total << " passed\n";
    return st.passed==st.total?0:1;
}
