/* Main results: test clause-projector coalescing and rolling workspace cap,
 * estimate, and cross-call reuse. Inputs: repeated-clause CNF and tensor ranks.
 * Outputs: PASS/FAIL; maps to Lean tensorProjectorIntersection/globalMomentDPModP
 * and partSAT.tex th:CalculExpliciteTempsPolynomialMomentsT. */
#include "spectral_solver.hpp"
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
void require(bool ok,const std::string& m){if(!ok)throw std::runtime_error(m);}
template<class E,class F> void throws(F f,const std::string&m){try{f();}catch(const E&){return;}throw std::runtime_error(m);}
void testCoalescedClauseRank(){
 using namespace sat_plus;
 CompSATInstance f; f.numVars=3U;f.baseQ=2U;
 for(unsigned i=0;i<80U;++i) f.clauses.push_back({{0U,true},{1U,false}});
 const auto projector=buildCoalescedClauseTensorProjectorModP(f,101U,2U);
 require(projector.rankR<=2U,"80 repeated clauses coalesce into at most two partial assignments");
 const auto moments=computeTensorMomentsModP(projector,0U);
 unsigned brute=0;for(unsigned a=0;a<8U;++a) if((a&1U)!=0U || (a&2U)==0U) ++brute;
 require(moments.mu[0]==brute,"coalesced projector remains faithful");
}
void testWorkspaceEstimateCapReuse(){
 using namespace sat_plus;
 TensorRankRProjectorModP x; x.numVars=3U;x.rankR=1U;x.baseQ=2U;x.modulusP=101U;
 x.localWeight={{{1U,1U},{1U,1U},{1U,1U}}};
 const auto estimate=estimateTensorMomentWorkspaceCells(3U,2U,1U,4U);
 require(estimate==5U*4U+15U,"estimate is two rolling rows plus tau,total,triangle");
 TensorMomentWorkspaceModP w;w.maxWorkspaceCells=estimate;
 const auto expected=computeTensorMomentsModP(x,4U,w);
 const auto cap=w.prefix[0].capacity();
 x.modulusP=103U; const auto again=computeTensorMomentsModP(x,4U,w);
 TensorMomentWorkspaceModP fresh;
 const auto reference=computeTensorMomentsModP(x,4U,fresh);
 require(reference.mu==again.mu,"workspace reuse agrees with fresh workspace across prime fields");
 require(w.prefix.size()==2U && w.prefix[0].capacity()>=cap,"only two rolling layers retained");
 w.maxWorkspaceCells=estimate-1U;
 throws<std::length_error>([&]{(void)computeTensorMomentsModP(x,4U,w);},"workspace cap rejects before growth");
}
}
int main(){try{testCoalescedClauseRank();testWorkspaceEstimateCapReuse();std::cout<<"PASS projector/workspace bank (2 tests)\n";}
catch(const std::exception&e){std::cerr<<"FAIL projector/workspace bank: "<<e.what()<<"\n";return 1;}return 0;}
