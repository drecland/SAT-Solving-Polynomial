/*
 * Main results: verify compact DPLL Boolean cubes and exact spectral Q-ary
 * prefix families. Inputs: small CNFs/Q=3 cases and a 70-variable instance.
 * Outputs: named PASS/FAIL checks. Lean mapping: SolutionFinset and
 * dpPrefixMomentModP/globalMomentDPModP; paper: partSAT.tex moment DP. The
 * spectral family walker uses RNS-reconstructed restricted zeroth moments.
 */
#include "sat_plus_solver.hpp"
#include "rns_crt_solver.hpp"
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace sat_plus;
void require(bool ok,const std::string& m){if(!ok)throw std::runtime_error(m);}
std::vector<bool> decode(std::size_t code,std::size_t n){std::vector<bool>b(n);for(std::size_t i=0;i<n;++i){b[i]=(code&1U)!=0;code>>=1U;}return b;}
bool inBool(const CompSolutionFamily& f,const std::vector<bool>& b){for(const auto& c:f.cubes){bool ok=true;for(std::size_t i=0;i<b.size();++i)if(c[i]&&*c[i]!=b[i])ok=false;if(ok)return true;}return false;}
bool overlap(const std::vector<std::optional<Digit>>& a,const std::vector<std::optional<Digit>>& b){for(std::size_t i=0;i<a.size();++i)if(a[i]&&b[i]&&a[i]!=b[i])return false;return true;}
std::size_t cubeSize(const std::vector<std::optional<Digit>>& c,std::uint64_t q){std::size_t z=1;for(const auto& x:c)if(!x)z*=static_cast<std::size_t>(q);return z;}
void testBooleanDpll(){
 CompSATInstance f{4U,2U,{{{0U,true},{1U,false}},{{1U,true},{2U,true}},{{2U,false},{3U,true}}}};
 auto fam=solveCompSATFamilies(f);for(std::size_t code=0;code<16;++code)require(inBool(fam,decode(code,4))==evalCompCNF(f,decode(code,4)),"DPLL family agrees with brute force");
 for(std::size_t i=0;i<fam.cubes.size();++i)for(std::size_t j=i+1;j<fam.cubes.size();++j){bool disjoint=false;for(std::size_t k=0;k<4;++k)if(fam.cubes[i][k]&&fam.cubes[j][k]&&fam.cubes[i][k]!=fam.cubes[j][k])disjoint=true;require(disjoint,"DPLL cubes pairwise disjoint");}
}
void testBooleanSpectralAgrees(){
 CompSATInstance f{3U,2U,{{{0U,true},{1U,false}},{{1U,true},{2U,true}}}}; auto s=fromCompSAT(f);
 TensorRankRProjectorModP p; p.numVars=3;p.baseQ=2;p.rankR=4;
 // exact satisfying model indicators (0,0,1),(1,0,1),(1,1,0),(1,1,1)
 const std::vector<DigitAssignment> models{{0,0,1},{1,0,1},{1,1,0},{1,1,1}};
 for(const auto& m:models){std::vector<std::vector<std::uint64_t>> term(3,std::vector<std::uint64_t>(2));for(std::size_t i=0;i<3;++i)term[i][m[i]]=1;p.localWeight.push_back(term);}
 const auto fam=solveTensorProjectorFamiliesRNS(s,p,4,64);std::size_t total=0;for(std::size_t i=0;i<fam.cubes.size();++i){total+=cubeSize(fam.cubes[i],2);for(std::size_t j=i+1;j<fam.cubes.size();++j)require(!overlap(fam.cubes[i],fam.cubes[j]),"spectral families pairwise disjoint");}
 require(total==models.size(),"spectral family sizes sum to exact m0");
 for(std::size_t code=0;code<8;++code){auto bits=decode(code,3);bool member=false;for(const auto& c:fam.cubes){bool ok=true;for(std::size_t i=0;i<3;++i)if(c[i]&&*c[i]!=static_cast<Digit>(bits[i]))ok=false;member|=ok;}require(member==evalCompCNF(f,bits),"spectral cover equals brute force");}
 const auto dpll=solveCompSATFamilies(f);for(std::size_t code=0;code<8;++code)require(inBool(dpll,decode(code,3))==evalCompCNF(f,decode(code,3)),"comparison DPLL cover valid");
}
void testQ3AndLarge(){
 SATPlusInstance s;s.numVars=2;s.baseQ=3;auto x=addArithVariable(s,0);auto two=addArithConstant(s,2);s.root=addComparison(s,CompareOp::Equal,x,two);
 TensorRankRProjectorModP p;p.numVars=2;p.baseQ=3;p.rankR=1;p.localWeight={{{0,0,1},{1,1,1}}};
 auto f=solveTensorProjectorFamiliesRNS(s,p,4,10);require(f.cubes.size()==1&&f.cubes[0][0]==2&&!f.cubes[0][1],"Q=3 restricted count coalesces free suffix");require(cubeSize(f.cubes[0],3)==3,"Q=3 family size");
 for(Digit a=0;a<3;++a)for(Digit b=0;b<3;++b){DigitAssignment digits{a,b};require((a==2)==evalSATPlus(s,digits),"Q=3 family agrees with brute force");}
 SATPlusInstance large;large.numVars=70;large.baseQ=2;large.root=addBoolConstant(large,true);
 TensorRankRProjectorModP lp;lp.numVars=70;lp.baseQ=2;lp.rankR=1;lp.localWeight={std::vector<std::vector<std::uint64_t>>(70,std::vector<std::uint64_t>{1,1})};
 auto huge=solveTensorProjectorFamiliesRNS(large,lp,8,2);require(huge.cubes.size()==1,"n>=70 multi-solution single cube");for(auto bit:huge.cubes[0])require(!bit,"large unconstrained family keeps all coordinates free");
}
}
int main(){try{testBooleanDpll();testBooleanSpectralAgrees();testQ3AndLarge();std::cout<<"PASS spectral families bank (3 tests)\n";}catch(const std::exception&e){std::cerr<<"FAIL spectral families bank: "<<e.what()<<"\n";return 1;}return 0;}
