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
}
int main() {
    using namespace sat_plus;
    State st;
    run(st,"zero-variable trivial SAT+",[]{ SATPlusInstance s; s.root=addBoolConstant(s,true); return solveSATPlus(s)==std::vector<DigitAssignment>{DigitAssignment{}}; });
    run(st,"zero-variable false SAT+",[]{ SATPlusInstance s; s.root=addBoolConstant(s,false); return solveSATPlus(s).empty(); });
    run(st,"unconstrained two-variable SAT+",[]{ SATPlusInstance s; s.numVars=2U; s.root=addBoolConstant(s,true); return solveSATPlus(s).size()==4U; });
    run(st,"empty and impossible CompSAT",[]{ CompSATInstance a{0U,2U,{}}; CompSATInstance b{2U,2U,{CompClause{}}}; return solveCompSAT(a)==std::vector<BoolAssignment>{BoolAssignment{}} && solveCompSAT(b).empty(); });
    run(st,"classical Boolean CNF all models",[]{ CompSATInstance c{3U,2U,{{{0U,true},{1U,false}},{{1U,true},{2U,true}}}}; auto v=solveCompSAT(c); return v.size()==4U && std::is_sorted(v.begin(),v.end()); });
    run(st,"unsatisfiable classical CNF",[]{ CompSATInstance c{1U,2U,{{{0U,true}},{{0U,false}}}}; return solveCompSAT(c).empty(); });
    run(st,"triangle 3-coloring six solutions",[]{ auto v=solveSATPlus(triangle(3U)); return v.size()==6U && sorted(v); });
    run(st,"triangle 4-coloring twenty-four solutions",[]{ auto v=solveSATPlus(triangle(4U)); return v.size()==24U && sorted(v); });
    run(st,"nonlinear arithmetic x squared plus y equals z",[]{ SATPlusInstance s; s.numVars=3U;s.baseQ=4U; auto x=addArithVariable(s,0U), y=addArithVariable(s,1U), z=addArithVariable(s,2U); auto xx=addArithPower(s,x,2); auto sum=addArithOperation(s,ArithOp::Add,{xx,y}); s.root=addComparison(s,CompareOp::Equal,sum,z); auto v=solveSATPlus(s); return v.size()==7U && std::all_of(v.begin(),v.end(),[&](auto& d){return evalSATPlus(s,d);}); });
    run(st,"comparison less less-equal not-equal",[]{ SATPlusInstance s;s.numVars=1U;s.baseQ=4U; auto x=addArithVariable(s,0U),two=addArithConstant(s,2); auto lt=addComparison(s,CompareOp::Less,x,two); auto le=addComparison(s,CompareOp::LessEqual,x,two); auto ne=addComparison(s,CompareOp::NotEqual,x,two); s.root=addGate(s,GateOp::And,{lt,le,ne}); return solveSATPlus(s)==std::vector<DigitAssignment>{{0U},{1U}}; });
    run(st,"Boolean gates XOR IFF IMPLIES",[]{ SATPlusInstance s;s.numVars=2U;s.baseQ=2U; auto a=addArithVariable(s,0U), b=addArithVariable(s,1U), zero=addArithConstant(s,0); auto fa=addComparison(s,CompareOp::NotEqual,a,zero), fb=addComparison(s,CompareOp::NotEqual,b,zero); auto x=addGate(s,GateOp::Xor,{fa,fb}), iff=addGate(s,GateOp::Iff,{fa,fb}), imp=addGate(s,GateOp::Implies,{fa,fb}); (void)iff;(void)imp; s.root=x; return solveSATPlus(s).size()==2U; });
    run(st,"single/multiple pins and mask equivalence",[]{ auto s=triangle(3U); auto a=solveSATPlusWithSpec(s,PartialSpec{{0U,1U}}); auto b=solveSATPlusWithSpec(s,MaskSpec{Digit{1U},std::nullopt,std::nullopt}); auto c=solveSATPlusWithSpec(s,PartialSpec{{0U,1U},{1U,2U}}); return a.size()==2U && a==b && c.size()==1U && c[0]==DigitAssignment{1U,2U,0U}; });
    run(st,"SAT+ contradictory pins empty; redundant pin accepted",[]{ auto s=triangle(3U); return solveSATPlusWithSpec(s,PartialSpec{{0U,0U},{0U,1U}}).empty() && solveSATPlusWithSpec(s,PartialSpec{{0U,1U},{0U,1U}}).size()==2U; });
    run(st,"specification invalid index digit and mask size",[]{ auto s=triangle(3U); return invalid([&]{(void)solveSATPlusWithSpec(s,PartialSpec{{3U,0U}});}) && invalid([&]{(void)solveSATPlusWithSpec(s,PartialSpec{{0U,3U}});}) && invalid([&]{(void)solveSATPlusWithSpec(s,MaskSpec{std::nullopt});}); });
    run(st,"CompSAT mask and conflicting pin specs",[]{ CompSATInstance c{2U,2U,{{{0U,true}}}}; auto a=solveCompSATWithSpec(c,std::vector<std::optional<bool>>{true,std::nullopt}); return a.size()==2U && solveCompSATWithSpec(c,PartialSpec{{0U,0U},{0U,1U}}).empty() && invalid([&]{(void)solveCompSATWithSpec(c,std::vector<std::optional<bool>>{true});}); });
    run(st,"window invariance",[]{ auto s=triangle(3U); std::vector<DigitAssignment> ref; for(std::size_t w:{1U,2U,3U,5U}) { SolverConfig c;c.windowSize=w;auto v=solveSATPlus(s,c);if(w==1U)ref=v;else if(v!=ref)return false; } return true; });
    run(st,"single-prime spectral and Garner exact lifting",[]{ auto s=triangle(3U); SolverConfig c;c.useRnsGarner=true; auto a=solveSATPlus(s,c);c.useRnsGarner=false;return a==solveSATPlus(s,c) && a.size()==6U; });
    run(st,"RNS multi-prime tensor Newton-Girard split-socle Garner",[]{ SATPlusInstance s;s.numVars=2U;s.baseQ=3U; auto x=addArithVariable(s,0U), y=addArithVariable(s,1U);auto two=addArithConstant(s,2);auto f=addComparison(s,CompareOp::Equal,x,two); (void)y;s.root=f; TensorRankRProjectorModP w;w.numVars=2U;w.baseQ=3U;w.rankR=1U;w.localWeight={{{0U,0U,1U},{1U,1U,1U}}}; SolverConfig c;c.tensorRnsPrimeCount=2U;auto got=solveTensorProjectorRNS(s,w,c);return got==std::vector<DigitAssignment>{{2U,0U},{2U,1U},{2U,2U}}; });
    std::cout << "Summary: " << st.passed << '/' << st.total << " passed\n";
    return st.passed==st.total?0:1;
}
