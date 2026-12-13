/*
 * Module 6 SATP/DIMACS regression bank.
 * Main results: assertion-based verification of parser/evaluator behavior,
 * serialization round trips, SAT+ equivalence, exact one-hot/Tseitin CNF model
 * projection, radix/multi-digit states, custom macros, and optional solver use.
 * Inputs: hand-built formulas, assignments, and temporary rule-library files.
 * Outputs: passing regression assertions; malformed syntax must throw
 * std::invalid_argument. No raw owning pointers are used.
 */
#include "sat_plus_io.hpp"
#ifdef SAT_PLUS_IO_WITH_SOLVER
#include "sat_plus_solver.hpp"
#endif

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace sat_plus;
namespace {

void checkTestAssertion(bool condition, const char* expression, int line) {
    if (!condition) {
        throw std::runtime_error(std::string("assertion failed at line ") +
                                 std::to_string(line) + ": " + expression);
    }
}

#undef assert
#define assert(condition) checkTestAssertion(static_cast<bool>(condition), #condition, __LINE__)

std::vector<DigitAssignment> allAssignments(std::size_t variables, std::uint64_t radix) {
    std::vector<DigitAssignment> result;
    const auto visit = [&](auto&& self, DigitAssignment& current, std::size_t index) -> void {
        if (index == variables) { result.push_back(current); return; }
        for (std::uint64_t state = 0; state < radix; ++state) {
            current[index] = state; self(self, current, index + 1U);
        }
    };
    DigitAssignment current(variables); visit(visit, current, 0U); return result;
}

std::vector<std::vector<bool>> enumerateModels(const CompSATInstance& cnf) {
    std::vector<std::vector<bool>> models;
    const auto search = [&](auto&& self, std::vector<int> values) -> void {
        bool changed = true;
        while (changed) {
            changed = false;
            for (const CompClause& clause : cnf.clauses) {
                bool satisfied = false;
                std::size_t unknown = 0U;
                CompLiteral last{};
                for (const CompLiteral& lit : clause) {
                    if (values[lit.varIdx] < 0) { ++unknown; last = lit; }
                    else if ((values[lit.varIdx] == 1) == lit.polarity) { satisfied = true; break; }
                }
                if (satisfied) continue;
                if (unknown == 0U) return;
                if (unknown == 1U) {
                    values[last.varIdx] = last.polarity ? 1 : 0;
                    changed = true;
                }
            }
        }
        std::size_t branch = values.size();
        for (std::size_t i=0;i<values.size();++i) if(values[i]<0) { branch=i; break; }
        if (branch == values.size()) {
            std::vector<bool> model; model.reserve(values.size());
            for (const int value : values) model.push_back(value == 1);
            models.push_back(std::move(model)); return;
        }
        auto low=values; low[branch]=0; self(self,std::move(low));
        values[branch]=1; self(self,std::move(values));
    };
    search(search,std::vector<int>(cnf.numVars,-1));
    return models;
}

void verifyLowering(const SatpFormula& formula) {
    const SATPlusInstance direct = satpToSATPlusInstance(formula);
    const CnfLoweringResult lowering = satpToCnf(formula);
    assert(direct.numVars == formula.numVars && direct.baseQ == formula.radix);
    assert(isWellFormed(direct) && isWellFormed(lowering.cnf));
    std::vector<DigitAssignment> expected;
    for (const auto& assignment : allAssignments(formula.numVars, formula.radix)) {
        const bool truth = evaluateSatp(formula, assignment);
        assert(evalSATPlus(direct, assignment) == truth);
        if (truth) expected.push_back(assignment);
    }
    const auto models = enumerateModels(lowering.cnf);
    auto projected = lowering.projectToQarySolutions(models);
    std::sort(projected.begin(), projected.end());
    std::sort(expected.begin(), expected.end());
    assert(projected == expected);
    assert(models.size() == expected.size()); // strict functional extension and one-hot bijection
}

void atomAndQuantifierSemantics() {
    for (std::uint64_t radix : {2U, 3U, 4U}) {
        for (std::uint64_t state = 0U; state < radix; ++state) {
            const SatpFormula atom = parseSatp(
                "p satp 1 " + std::to_string(radix) + " ops\n1." +
                std::to_string(state) + "\nend\n");
            for (std::uint64_t assigned = 0U; assigned < radix; ++assigned)
                assert(evaluateSatp(atom, DigitAssignment{assigned}) == (assigned == state));
            const SATPlusInstance lowered = satpToSATPlusInstance(atom);
            assert(lowered.baseQ == radix && lowered.numVars == 1U);
            const FormulaNode& root = lowered.formulaArena[lowered.root.index];
            assert(root.gate == GateOp::And && root.children.size() == 1U);
            const FormulaNode& comparison =
                lowered.formulaArena[root.children[0].index];
            assert(comparison.isAtomic && comparison.literalKind == LiteralKind::Compare);
            assert(comparison.compare == CompareOp::Equal);
            assert(lowered.arithArena[comparison.lhs.index].op == ArithOp::Variable);
            assert(lowered.arithArena[comparison.lhs.index].varIdx == 0U);
            assert(lowered.arithArena[comparison.rhs.index].op == ArithOp::Constant);
            assert(lowered.arithArena[comparison.rhs.index].constant ==
                   static_cast<std::int64_t>(state));
        }
    }

    const SatpFormula existsLast = parseSatp(
        "p satp 1 3 ops :7\n{:7 (1) {1.2}} end");
    const SatpFormula forallLast = parseSatp(
        "p satp 1 3 ops :8\n{:8 (1) {1.2}} end");
    assert(evaluateSatp(existsLast, DigitAssignment{0U}));
    assert(!evaluateSatp(forallLast, DigitAssignment{0U}));
    for (const SatpFormula* formula : {&existsLast, &forallLast}) {
        const SatpFormula expanded = eliminateQuantifiers(*formula);
        for (const SatpNode& node : expanded.nodes)
            assert(node.kind != SatpNode::Kind::Quantifier);
    }
    verifyLowering(existsLast);
    verifyLowering(forallLast);
}

void booleanRoundTrips() {
    const CompSATInstance cnf = parseDimacsCnf("c input\np cnf 3 3\n1 -2 0\n2 3 0\n-1 -3 0\n");
    const std::string serialized = serializeDimacsCnf(cnf);
    const CompSATInstance parsed = parseDimacsCnf(serialized);
    const SatpFormula satp = cnfToSatp(parsed);
    assert(satp.radix == 2U && satp.numVars == 3U);
    assert(satp.nodes[0].kind == SatpNode::Kind::Literal && satp.nodes[0].var == 0U &&
           satp.nodes[0].state == 1U); // +1 -> 1.1
    assert(satp.nodes[1].kind == SatpNode::Kind::Literal && satp.nodes[1].var == 1U &&
           satp.nodes[1].state == 0U); // -2 -> 2.0
    assert(serializeSatp(satp).find("p satp 3 2 ops") == 0U);
    const SatpFormula reread = parseSatp(serializeSatp(satp));
    const CnfLoweringResult lowered = satpToCnf(reread);
    assert(lowered.cnf.numVars == 3U && lowered.numTransitionVars == 0U);
    for (const auto& digits : allAssignments(3U, 2U)) {
        std::vector<bool> assignment;
        for (const auto digit : digits) assignment.push_back(digit == 1U);
        assert(evaluateSatp(reread, digits) == evalCompCNF(cnf, assignment));
        std::vector<bool> cnfModel = assignment;
        cnfModel.resize(lowered.cnf.numVars);
        assert(evalCompCNF(lowered.cnf, cnfModel) == evalCompCNF(cnf, assignment));
    }
    for (const auto& [state, expectedPolarity] :
         std::vector<std::pair<std::uint64_t, bool>>{{0U, false}, {1U, true}}) {
        const SatpFormula atom = parseSatp(
            "p satp 1 2 ops\n1." + std::to_string(state) + " end");
        const CnfLoweringResult direct = satpToCnf(atom);
        assert(direct.cnf.numVars == 1U && direct.numTransitionVars == 0U);
        assert(direct.cnf.clauses.size() == 1U &&
               direct.cnf.clauses[0].size() == 1U &&
               direct.cnf.clauses[0][0].varIdx == 0U &&
               direct.cnf.clauses[0][0].polarity == expectedPolarity);
    }
    const SatpFormula atomPair = parseSatp("p satp 2 2 ops\n{1.1 :or 2.0}\nend\n");
    assert(evaluateSatp(atomPair, DigitAssignment{1U, 0U}));
    assert(!evaluateSatp(atomPair, DigitAssignment{0U, 1U}));
}

bool sameAst(const SatpFormula& lhs, const SatpFormula& rhs) {
    if (lhs.numVars != rhs.numVars || lhs.radix != rhs.radix ||
        lhs.expressions != rhs.expressions || lhs.nodes.size() != rhs.nodes.size()) return false;
    for (std::size_t i = 0U; i < lhs.nodes.size(); ++i) {
        const SatpNode& a = lhs.nodes[i];
        const SatpNode& b = rhs.nodes[i];
        if (a.kind != b.kind || a.var != b.var || a.state != b.state ||
            a.value != b.value || a.op != b.op || a.children != b.children ||
            a.boundVars != b.boundVars) return false;
    }
    return true;
}

void compactFormattingEquivalence() {
    const std::string compact =
        "p satp 3 2 ops :0 :1 :2 :4\n"
        "{{1.1 :or 2.1 :xor 3.1} :xor {1.1 :and 2.1}} :or\n"
        "{ 1.1 :nor 2.1 :nor 3.0 }\nend\n";
    const std::string indented =
        "p satp 3 2 ops :0 :1 :2 :4\n"
        "{\n  {\n    { 1.1 :or 2.1 :xor 3.1 }\n"
        "    :xor { 1.1 :and 2.1 }\n  } :or\n"
        "  { 1.1 :nor 2.1 :nor 3.0 }\n}\nend\n";
    const std::string ultraCompact =
        "p satp 3 2 ops :0 :1 :2 :4\n"
        "{{1.1:or 2.1:xor 3.1}:xor{1.1:and 2.1}}:or"
        "{1.1:nor 2.1:nor 3.0} end";
    const SatpFormula a = parseSatp(compact);
    const SatpFormula b = parseSatp(indented);
    const SatpFormula c = parseSatp(ultraCompact);
    assert(sameAst(a, b) && sameAst(a, c));
    const SATPlusInstance directA = satpToSATPlusInstance(a);
    const SATPlusInstance directB = satpToSATPlusInstance(b);
    const SATPlusInstance directC = satpToSATPlusInstance(c);
    const CnfLoweringResult cnfA = satpToCnf(a);
    const CnfLoweringResult cnfB = satpToCnf(b);
    const CnfLoweringResult cnfC = satpToCnf(c);
    const auto modelsA = cnfA.projectToQarySolutions(enumerateModels(cnfA.cnf));
    const auto modelsB = cnfB.projectToQarySolutions(enumerateModels(cnfB.cnf));
    const auto modelsC = cnfC.projectToQarySolutions(enumerateModels(cnfC.cnf));
    assert(modelsA == modelsB && modelsA == modelsC);
    for (const DigitAssignment& assignment : allAssignments(3U, 2U)) {
        const bool expected = evaluateSatp(a, assignment);
        assert(evaluateSatp(b, assignment) == expected);
        assert(evaluateSatp(c, assignment) == expected);
        assert(evalSATPlus(directA, assignment) == expected);
        assert(evalSATPlus(directB, assignment) == expected);
        assert(evalSATPlus(directC, assignment) == expected);
    }
}

void nestedBooleanExample() {
    const auto f = parseSatp(
        "p satp 3 2 ops :0 :1 :2 :4\n"
        "{{1.1 :or 2.1 :xor 3.1} :xor {1.1 :and 2.1}} :or "
        "{1.1 :nor 2.1 :nor 3.0}\nend\n");
    verifyLowering(f);
    const auto roundTrip = parseSatp(serializeSatp(f));
    for (const auto& digits : allAssignments(3U, 2U))
        assert(evaluateSatp(f, digits) == evaluateSatp(roundTrip, digits));
}

void radixThreeAndFour() {
    const auto triangle = parseSatp(
        "p satp 3 3 ops :0 :4\n"
        "{{{1.0 :and 2.0} :nor {1.1 :and 2.1} :nor {1.2 :and 2.2}} :and "
        "{{1.1 :and 3.1} :nor {1.0 :and 3.0} :nor {1.2 :and 3.2}} :and "
        "{{2.0 :and 3.0} :nor {2.1 :and 3.1} :nor {2.2 :and 3.2}}}\nend\n");
    assert(triangle.radix == 3U);
    verifyLowering(triangle);
    const auto four = parseSatp("p satp 2 4 ops :0 :1\n{{1.3 :or 2.0} :and {1.1 :or 2.2}}\nend\n");
    verifyLowering(four);
    const auto headerless = parseSatp("{1.0 :or 2.3} end");
    assert(headerless.numVars == 2U && headerless.radix == 4U);
    verifyLowering(headerless);
}

void quantifiers() {
    const auto e2 = parseSatp("p satp 2 2 ops :0 :7\n{:7 (2) {1.1 :and 2.0}}\nend\n");
    const auto a2 = parseSatp("p satp 2 2 ops :8\n{:8 2 {2.1}}\nend\n");
    const auto e3 = parseSatp("p satp 2 3 ops :1 :7\n{:7 (2) {1.2 :or 2.2}}\nend\n");
    const auto a3 = parseSatp("p satp 2 3 ops :0 :1 :8\n{:8 (2) {{2.0 :or 2.1} :or 2.2}}\nend\n");
    for (const auto& f : {e2, a2, e3, a3}) verifyLowering(f);
    assert(evaluateSatp(e2, DigitAssignment{1U,0U}));
    assert(!evaluateSatp(e2, DigitAssignment{0U,0U}));
    assert(evaluateSatp(e3, DigitAssignment{0U,1U}));
    assert(evaluateSatp(a3, DigitAssignment{0U,0U}));
    assert(evaluateSatp(a3, DigitAssignment{0U,2U}));
}

void parserFormattingAndLibraryApis() {
    const SatpFormula formula = parseSatp(
        "p satp 2 2 ops :0 :1\n# header comment\n"
        "{{1.1:or // inline comment\n2.0}:and{1.0}} end");
    const SatpFormatOptions compactOptions{true, true, 2U, true, true};
    const std::string compact = serializeSatp(formula, compactOptions);
    const std::string pretty = serializeSatp(formula, SatpFormatOptions{});
    const SatpFormula rereadCompact = parseSatp(compact);
    const SatpFormula rereadPretty = parseSatp(pretty);
    for (const DigitAssignment& assignment : allAssignments(2U, 2U)) {
        assert(evaluateSatp(formula, assignment) == evaluateSatp(rereadCompact, assignment));
        assert(evaluateSatp(formula, assignment) == evaluateSatp(rereadPretty, assignment));
    }
    const SatpLibrary library = parseSatpLibrary(
        "[ :10 :example(A,B) := {A :and B}; ]");
    assert(library.definitions.size() == 1U);
    assert(library.definitions[0].id == "10");
    assert(library.definitions[0].name == "example");
    assert(library.definitions[0].body.find(":and") != std::string::npos);
}

void macroAndImportTests() {
    const std::string definitions = "[ :10 :imp ($A,$B) := { {:not $A} :or $B }; "
        ":11 :maj3 ($A,$B,$C) := {{ $A :and $B} :or {$A :and $C} :or {$B :and $C}}; ]\n";
    const auto byId = parseSatp(definitions + "p satp 2 2 ops :1 :9 :10\n{1.1 :10 2.1} end");
    // The header declares the invoked macro, and the explicit :or, but does
    // not need to repeat :not, which is only an implementation detail of :10.
    const auto byIdWithoutExpansionOps = parseSatp(
        definitions + "p satp 2 2 ops :1 :10\n{1.1 :10 2.1} end");
    const auto byName = parseSatp(definitions + "p satp 2 2 ops :1 :9 :imp\n{1.1 :imp 2.1} end");
    const auto majId = parseSatp(definitions + "p satp 3 2 ops :0 :1 :11\n:11(1.1,2.1,3.1) end");
    const auto majName = parseSatp(definitions + "p satp 3 2 ops :0 :1 :maj3\n:maj3(1.1,2.1,3.1) end");
    for (const auto& a : allAssignments(2U, 2U)) {
        assert(evaluateSatp(byId, a) == evaluateSatp(byName, a));
        assert(evaluateSatp(byId, a) == evaluateSatp(byIdWithoutExpansionOps, a));
    }
    for (const auto& a : allAssignments(3U, 2U)) assert(evaluateSatp(majId, a) == evaluateSatp(majName, a));
    verifyLowering(byId); verifyLowering(majId);

    const std::string quantified = "[ :20 :all_imp ($v,$P,$Q) := :forall $v { $P :imp $Q }; ]\n";
    for (const std::uint64_t q : {2U, 3U}) {
        const auto f = parseSatp(quantified + "p satp 1 " + std::to_string(q) + " ops :8 :6 :20\n:20(1, 1.0, 1." + std::to_string(q - 1U) + ") end");
        verifyLowering(f);
    }

    const auto root = std::filesystem::temp_directory_path() / "satp_macro_test";
    std::filesystem::create_directories(root);
    const auto lib = root / "rules.satplib";
    { std::ofstream out(lib); out << ":10 :imp ($A,$B) := { {:not $A} :or $B };\n"; }
    const auto imported = parseSatp("[ @import \"rules.satplib\"; ] p satp 2 2 ops :1 :9 :10 {1.1 :10 2.1} end", root);
    assert(evaluateSatp(imported, DigitAssignment{0U, 0U}));
    std::filesystem::remove(lib);
    std::filesystem::remove(root);
    const auto throwsInvalid = [](const std::string& text) {
        try { (void)parseSatp(text); } catch (const std::invalid_argument&) { return true; }
        return false;
    };
    assert(throwsInvalid("[ :10 :bad ($A) := :10($A); ] p satp 1 2 ops :10 1.1 end"));
    assert(throwsInvalid("[ :10 :one ($A) := $A; ] p satp 1 2 ops :10 :one(1.1,1.1) end"));
    assert(throwsInvalid(definitions + "p satp 2 2 ops :1 :9 {1.1 :10 2.1} end"));
    // A built-in used in the source formula (outside the macro body) must
    // still be listed even when expansion itself introduces the same kind.
    assert(throwsInvalid(definitions +
        "p satp 2 2 ops :9 :10 {1.1 :or {1.1 :10 2.1}} end"));
    assert(throwsInvalid("p satp 1 2 ops :10 1.1 end"));
}


void multiDigitStatesAndPrecedence() {
    // State indices are decimal strings, not floating-point values. The 4.13
    // atom is variable four in state thirteen for radix fourteen.
    const std::string source =
        "p satp 4 14 ops :0 :1\n"
        "{{1.1 :or 2.0 :and 3.2 } :and 4.13}\nend\n";
    const SatpFormula formula = parseSatp(source);
    assert(formula.numVars == 4U && formula.radix == 14U);
    bool sawState13 = false;
    for (const SatpNode& node : formula.nodes) {
        if (node.kind == SatpNode::Kind::Literal && node.var == 3U) {
            assert(node.state == 13U);
            sawState13 = true;
        }
    }
    assert(sawState13);
    assert(evaluateSatp(formula, DigitAssignment{0U, 0U, 0U, 13U}) == false);
    assert(evaluateSatp(formula, DigitAssignment{1U, 0U, 0U, 13U}));
    assert(evaluateSatp(parseSatp(serializeSatp(formula)),
                        DigitAssignment{1U, 0U, 0U, 13U}));
    const SATPlusInstance lowered = satpToSATPlusInstance(formula);
    assert(evalSATPlus(lowered, DigitAssignment{1U, 0U, 0U, 13U}));

    // Infix precedence is :and before :or, and whitespace before a closing
    // brace has no semantic effect.
    const SatpFormula precedence = parseSatp(
        "p satp 3 2 ops :0 :1 {1.1 :or 2.1 :and 3.1 } end");
    assert(evaluateSatp(precedence, DigitAssignment{1U, 0U, 0U}));
    assert(!evaluateSatp(precedence, DigitAssignment{0U, 1U, 0U}));
    assert(evaluateSatp(precedence, DigitAssignment{0U, 1U, 1U}));
}

void namedBooleanConstantsRoundTrip() {
    // Numeric IDs :10 and :11 belong to user macros; constants use names.
    for (const std::string& token : {std::string(":true"), std::string(":false")}) {
        const SatpFormula formula = parseSatp("p satp 0 2 ops " + token + " end");
        const std::string serialized = serializeSatp(formula);
        assert(serialized.find("ops " + token) != std::string::npos);
        const SatpFormula reread = parseSatp(serialized);
        assert(evaluateSatp(formula, DigitAssignment{}) ==
               evaluateSatp(reread, DigitAssignment{}));
    }
}

void customOperatorDiagnostics() {
    const std::string definition =
        "[ :10 :imp ($A,$B) := { {:not $A} :or $B }; ]\n";
    const SatpFormula custom = parseSatp(
        definition + "p satp 2 2 ops :10\n{1.1 :10 2.1} end");
    assert(evaluateSatp(custom, DigitAssignment{0U, 0U}));
    assert(!evaluateSatp(custom, DigitAssignment{1U, 0U}));
    const std::string serialized = serializeSatp(custom);
    const SatpFormula reread = parseSatp(serialized);
    for (const auto& assignment : allAssignments(2U, 2U))
        assert(evaluateSatp(custom, assignment) == evaluateSatp(reread, assignment));

    bool informativeError = false;
    try {
        (void)parseSatp("p satp 1 2 ops :10 1.1 end");
    } catch (const std::invalid_argument& error) {
        informativeError = std::string(error.what()).find(":10") != std::string::npos;
    }
    assert(informativeError);
}

#ifdef SAT_PLUS_IO_WITH_SOLVER
void solverIntegration() {
    const SatpFormula formula = parseSatp(
        "p satp 2 2 ops :0 :1\n{1.1 :or 2.1} end");
    const SATPlusInstance instance = satpToSATPlusInstance(formula);
    SolverConfig config;
    config.useRnsGarner = false;
    const std::vector<DigitAssignment> solutions = solveSATPlus(instance, config);
    assert(solutions.size() == 3U);
    for (const DigitAssignment& solution : solutions)
        assert(evalSATPlus(instance, solution));
}
#endif

void failuresAndSerialization() {
    const std::vector<std::string> invalid{
        "p satp 1 3 ops\n1.3 end", "p satp 1 4 ops\n0.1 end",
        "p satp 1 3 ops\n2.0 end", "p satp 1 3 ops\n1.0",
        "p satp 1 1 ops :1\n{1.0 :1 1.3} end",
        "p satp 1 3 ops\n{:8 (1) {1.0}} end", "p satp 1 1 ops\n1.0 end"};
    for (const std::string& text : invalid) {
        bool rejected = false;
        try { (void)parseSatp(text); } catch (const std::invalid_argument&) { rejected = true; }
        assert(rejected);
    }
    const auto formula = parseSatp("p satp 1 3 ops\n1.2 end");
    assert(parseSatp(serializeSatp(formula)).radix == 3U);
    const auto noRadix = parseSatp("p satp 1 ops\n1.0 end");
    assert(noRadix.radix == 2U);
}

template <class Test>
bool runTest(const char* name, Test&& test) {
    std::cerr << "[ RUN      ] " << name << std::endl;
    try {
        test();
    } catch (const std::exception& error) {
        std::cerr << "[  FAILED  ] " << name << ": " << error.what() << std::endl;
        return false;
    } catch (...) {
        std::cerr << "[  FAILED  ] " << name << ": unknown exception" << std::endl;
        return false;
    }
    std::cerr << "[       OK ] " << name << std::endl;
    return true;
}

} // namespace

int main() {
    bool allPassed = true;
    const auto run = [&allPassed](const char* name, auto&& test) {
        if (!runTest(name, std::forward<decltype(test)>(test))) allPassed = false;
    };
    run("atomAndQuantifierSemantics", atomAndQuantifierSemantics);
    run("booleanRoundTrips", booleanRoundTrips);
    run("nestedBooleanExample", nestedBooleanExample);
    run("compactFormattingEquivalence", compactFormattingEquivalence);
    run("radixThreeAndFour", radixThreeAndFour);
    run("quantifiers", quantifiers);
    run("failuresAndSerialization", failuresAndSerialization);
    run("macroAndImportTests", macroAndImportTests);
    run("parserFormattingAndLibraryApis", parserFormattingAndLibraryApis);
    run("multiDigitStatesAndPrecedence", multiDigitStatesAndPrecedence);
    run("customOperatorDiagnostics", customOperatorDiagnostics);
    run("namedBooleanConstantsRoundTrip", namedBooleanConstantsRoundTrip);
#ifdef SAT_PLUS_IO_WITH_SOLVER
    run("solverIntegration", solverIntegration);
#endif
    return allPassed ? 0 : 1;
}
