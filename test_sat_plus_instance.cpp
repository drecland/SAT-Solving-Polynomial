// Module 1 test bank (partSAT.tex and Lean STEP 1).
// Main results: exercise Q-ary coding, checked arithmetic, classical CNF, SAT+
// AST evaluation, Boolean gates, CNF+ construction, and the CNF conversion.
// Inputs: fixed test instances and assignments. Outputs: named PASS/FAIL lines
// and a nonzero exit status if any assertion fails.
#include "sat_plus_instance.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using sat_plus::ArithExprId;
using sat_plus::ArithOp;
using sat_plus::CNFPlusClause;
using sat_plus::CompareOp;
using sat_plus::DigitAssignment;
using sat_plus::FormulaId;
using sat_plus::GateOp;
using sat_plus::SATPlusInstance;

struct TestCase {
    std::string name;
    std::function<void()> run;
};

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

template <typename Exception, typename Function>
void requireThrows(Function&& function, const std::string& message) {
    bool thrown = false;
    try {
        function();
    } catch (const Exception&) {
        thrown = true;
    }
    require(thrown, message);
}

FormulaId makeVariableComparison(SATPlusInstance& inst, CompareOp op,
                                 std::uint64_t rhs) {
    const ArithExprId variable = sat_plus::addArithVariable(inst, 0U);
    const ArithExprId constant = sat_plus::addArithConstant(
        inst, static_cast<std::int64_t>(rhs));
    return sat_plus::addComparison(inst, op, variable, constant);
}

SATPlusInstance makeTriangleColoring(std::uint64_t baseQ) {
    SATPlusInstance inst;
    inst.numVars = 3U;
    inst.baseQ = baseQ;
    const FormulaId edge01 = [&inst]() {
        const ArithExprId x0 = sat_plus::addArithVariable(inst, 0U);
        const ArithExprId x1 = sat_plus::addArithVariable(inst, 1U);
        return sat_plus::addComparison(inst, CompareOp::NotEqual, x0, x1);
    }();
    const FormulaId edge12 = [&inst]() {
        const ArithExprId x1 = sat_plus::addArithVariable(inst, 1U);
        const ArithExprId x2 = sat_plus::addArithVariable(inst, 2U);
        return sat_plus::addComparison(inst, CompareOp::NotEqual, x1, x2);
    }();
    const FormulaId edge02 = [&inst]() {
        const ArithExprId x0 = sat_plus::addArithVariable(inst, 0U);
        const ArithExprId x2 = sat_plus::addArithVariable(inst, 2U);
        return sat_plus::addComparison(inst, CompareOp::NotEqual, x0, x2);
    }();
    inst.root = sat_plus::makeCNFPlus(
        inst, std::vector<CNFPlusClause>{{edge01}, {edge12}, {edge02}});
    return inst;
}

void testArithmeticAndOverflow() {
    using namespace sat_plus;
    require(checkedPower(3U, 4U) == 81U, "checkedPower value");
    require(stateSpaceUpperBound(3U, 0U) == 0U, "zero-var upper bound");
    require(stateSpaceUpperBound(2U, 4U) == 15U, "upper bound value");
    requireThrows<std::invalid_argument>([] { checkedPower(1U, 3U); },
                                        "invalid base must throw");
    requireThrows<std::overflow_error>([] {
        checkedPower(std::numeric_limits<std::uint64_t>::max(), 2U);
    }, "power overflow must throw");
    require(checkedAddInt64(-5, 9) == 4, "checked addition");
    require(checkedSubInt64(2, 8) == -6, "checked subtraction");
    require(checkedMulInt64(-7, 6) == -42, "checked multiplication");
    require(checkedPowInt64(-3, 3) == -27, "checked exponentiation");
    require(checkedPowInt64(99, 0) == 1, "zero exponent");
    requireThrows<std::overflow_error>([] {
        checkedAddInt64(std::numeric_limits<std::int64_t>::max(), 1);
    }, "addition overflow must throw");
    requireThrows<std::overflow_error>([] {
        checkedSubInt64(std::numeric_limits<std::int64_t>::min(), 1);
    }, "subtraction overflow must throw");
    requireThrows<std::overflow_error>([] {
        checkedMulInt64(std::numeric_limits<std::int64_t>::min(), -1);
    }, "multiplication overflow must throw");
    requireThrows<std::overflow_error>([] {
        checkedPowInt64(2, 63);
    }, "power overflow must throw");
    requireThrows<std::invalid_argument>([] {
        checkedPowInt64(2, -1);
    }, "negative checked exponent must throw");
}

void testCodec() {
    using namespace sat_plus;
    for (const std::uint64_t base : {2U, 3U, 5U, 10U}) {
        const DigitAssignment digits{0U, 1U, base - 1U, 0U};
        const std::uint64_t code = encodeQAry(digits, base);
        require(decodeQAry(digits.size(), base, code) == digits,
                "codec round trip");
    }
    require(encodeQAry({1U, 0U, 1U}, 2U) == 5U, "little endian code");
    require(decodeQAry(3U, 2U, 5U) == DigitAssignment({1U, 0U, 1U}),
            "little endian decode");
    require(encodeQAry({}, 3U) == 0U, "empty assignment encoding");
    require(decodeQAry(0U, 3U, 0U).empty(), "empty assignment decoding");
    requireThrows<std::invalid_argument>([] { encodeQAry({3U}, 3U); },
                                        "invalid digit must throw");
    requireThrows<std::invalid_argument>([] { decodeQAry(2U, 2U, 4U); },
                                        "out-of-range code must throw");
    requireThrows<std::overflow_error>([] {
        encodeQAry({1U, 0U, 1U}, std::numeric_limits<std::uint64_t>::max());
    }, "encoding overflow must throw");
}

void testClassicalCNF() {
    using namespace sat_plus;
    require(!evalCompClause({}, {}), "empty clause is false");
    CompSATInstance empty;
    require(evalCompCNF(empty, {}), "empty CNF is true");
    require(evalCompLiteral({0U, true}, {true}), "positive literal");
    require(!evalCompLiteral({0U, false}, {true}), "negative literal");
    requireThrows<std::out_of_range>([] {
        evalCompLiteral({1U, true}, {false});
    }, "out-of-bounds literal evaluation");
    CompSATInstance malformed{1U, 2U, {{{1U, true}}}};
    require(!isWellFormed(malformed), "out-of-bounds CNF is malformed");
    require(digitsToBoolAssignment({0U, 2U, 4U}) ==
                std::vector<bool>({false, true, true}),
            "Q>2 booleanization");
    CompSATInstance cnf{3U, 2U, {{{0U, true}, {1U, false}},
                                {{1U, true}, {2U, true}},
                                {{0U, false}}}};
    require(evalCompCNFDigits(cnf, {0U, 0U, 1U}), "CNF digit evaluator");
}

void testArithmeticExpressionsAndAtoms() {
    using namespace sat_plus;
    SATPlusInstance inst;
    inst.numVars = 2U;
    inst.baseQ = 5U;
    const ArithExprId x0 = addArithVariable(inst, 0U);
    const ArithExprId x1 = addArithVariable(inst, 1U);
    const ArithExprId three = addArithConstant(inst, 3);
    const ArithExprId add = addArithOperation(inst, ArithOp::Add, {x0, three});
    const ArithExprId sub = addArithOperation(inst, ArithOp::Sub, {x1, x0});
    const ArithExprId mul = addArithOperation(inst, ArithOp::Mul, {x0, x1});
    const ArithExprId pow = addArithPower(inst, x0, 3);
    const FormulaId root = addComparison(inst, CompareOp::Equal, add, three);
    inst.root = root;
    require(isWellFormed(inst), "arithmetic instance well formed");
    require(evalArithExpr(inst, add, {0U, 4U}) == 3, "addition node");
    require(evalArithExpr(inst, sub, {2U, 4U}) == 2, "subtraction node");
    require(evalArithExpr(inst, mul, {2U, 4U}) == 8, "multiplication node");
    require(evalArithExpr(inst, pow, {2U, 4U}) == 8, "power node");
    require(evalSATPlus(inst, {0U, 4U}), "arithmetic equality atom");

    SATPlusInstance overflow;
    overflow.numVars = 1U;
    overflow.baseQ = 2U;
    const ArithExprId huge = addArithConstant(
        overflow, std::numeric_limits<std::int64_t>::max());
    const ArithExprId one = addArithConstant(overflow, 1);
    const ArithExprId sum = addArithOperation(overflow, ArithOp::Add,
                                              {huge, one});
    overflow.root = addArithNonZero(overflow, sum);
    require(isWellFormed(overflow), "overflow AST structurally valid");
    requireThrows<std::overflow_error>([&] { evalSATPlus(overflow, {0U}); },
                                       "AST overflow propagates");

    SATPlusInstance invalidPower;
    invalidPower.numVars = 1U;
    invalidPower.baseQ = 2U;
    const ArithExprId base = addArithVariable(invalidPower, 0U);
    const ArithExprId negative = addArithPower(invalidPower, base, -1);
    invalidPower.root = addArithNonZero(invalidPower, negative);
    require(!isWellFormed(invalidPower), "negative exponent rejected");
}

void testAtomicPredicates() {
    using namespace sat_plus;
    const std::vector<std::pair<CompareOp, bool>> comparisons{
        {CompareOp::Equal, true}, {CompareOp::NotEqual, false},
        {CompareOp::Less, false}, {CompareOp::LessEqual, true},
        {CompareOp::Greater, false}, {CompareOp::GreaterEqual, true}};
    for (const auto& [op, expected] : comparisons) {
        SATPlusInstance inst;
        inst.numVars = 1U;
        inst.baseQ = 3U;
        inst.root = makeVariableComparison(inst, op, 2U);
        require(evalSATPlus(inst, {2U}) == expected, "comparison predicate");
    }
    SATPlusInstance setInst;
    setInst.numVars = 1U;
    setInst.baseQ = 5U;
    const ArithExprId x = addArithVariable(setInst, 0U);
    setInst.root = addInSet(setInst, x, {1, 3});
    require(evalSATPlus(setInst, {3U}), "InSet included value");
    require(!evalSATPlus(setInst, {2U}), "InSet excluded value");
    SATPlusInstance nonzero;
    nonzero.numVars = 1U;
    nonzero.baseQ = 3U;
    const ArithExprId y = addArithVariable(nonzero, 0U);
    nonzero.root = addArithNonZero(nonzero, y);
    require(evalSATPlus(nonzero, {2U}), "ArithNonZero true");
    require(!evalSATPlus(nonzero, {0U}), "ArithNonZero false");
}

void testGatesAndCNFPlus() {
    using namespace sat_plus;
    const std::vector<bool> values{false, true};
    for (const bool lhs : values) {
        for (const bool rhs : values) {
            SATPlusInstance inst;
            inst.numVars = 0U;
            inst.baseQ = 2U;
            const FormulaId a = addBoolConstant(inst, lhs);
            const FormulaId b = addBoolConstant(inst, rhs);
            const FormulaId xorNode = addGate(inst, GateOp::Xor, {a, b});
            inst.root = xorNode;
            require(evalSATPlus(inst, {}) == (lhs != rhs), "binary XOR");
            const FormulaId andNode = addGate(inst, GateOp::And, {a, b});
            const FormulaId orNode = addGate(inst, GateOp::Or, {a, b});
            const FormulaId impliesNode = addGate(inst, GateOp::Implies, {a, b});
            const FormulaId iffNode = addGate(inst, GateOp::Iff, {a, b});
            const FormulaId nandNode = addGate(inst, GateOp::Nand, {a, b});
            const FormulaId norNode = addGate(inst, GateOp::Nor, {a, b});
            require(evalFormulaNode(inst, andNode, {}) == (lhs && rhs), "binary AND table");
            require(evalFormulaNode(inst, orNode, {}) == (lhs || rhs), "binary OR table");
            require(evalFormulaNode(inst, impliesNode, {}) == (!lhs || rhs), "binary IMPLIES table");
            require(evalFormulaNode(inst, iffNode, {}) == (lhs == rhs), "binary IFF table");
            require(evalFormulaNode(inst, nandNode, {}) == !(lhs && rhs), "binary NAND table");
            require(evalFormulaNode(inst, norNode, {}) == !(lhs || rhs), "binary NOR table");
        }
    }
    SATPlusInstance gates;
    gates.baseQ = 2U;
    const FormulaId yes = addBoolConstant(gates, true);
    const FormulaId no = addBoolConstant(gates, false);
    const FormulaId notNode = addGate(gates, GateOp::Not, {yes});
    const FormulaId andNode = addGate(gates, GateOp::And, {yes, no});
    const FormulaId orNode = addGate(gates, GateOp::Or, {yes, no});
    const FormulaId xorNode = addGate(gates, GateOp::Xor, {yes, yes, no});
    const FormulaId nandNode = addGate(gates, GateOp::Nand, {yes, yes});
    const FormulaId norNode = addGate(gates, GateOp::Nor, {no, no});
    const FormulaId impliesNode = addGate(gates, GateOp::Implies, {yes, no});
    const FormulaId iffNode = addGate(gates, GateOp::Iff, {yes, yes});
    require(evalFormulaNode(gates, notNode, {}) == false, "NOT gate");
    require(evalFormulaNode(gates, andNode, {}) == false, "AND gate");
    require(evalFormulaNode(gates, orNode, {}) == true, "OR gate");
    require(evalFormulaNode(gates, xorNode, {}) == false, "multi-ary XOR parity");
    require(evalFormulaNode(gates, nandNode, {}) == false, "NAND gate");
    require(evalFormulaNode(gates, norNode, {}) == true, "NOR gate");
    require(evalFormulaNode(gates, impliesNode, {}) == false, "IMPLIES gate");
    require(evalFormulaNode(gates, iffNode, {}) == true, "IFF gate");
    const FormulaId emptyAnd = addGate(gates, GateOp::And, {});
    const FormulaId emptyOr = addGate(gates, GateOp::Or, {});
    require(evalFormulaNode(gates, emptyAnd, {}), "empty AND identity");
    require(!evalFormulaNode(gates, emptyOr, {}), "empty OR identity");

    for (const std::uint64_t base : {3U, 4U}) {
        const SATPlusInstance triangle = makeTriangleColoring(base);
        std::uint64_t solutions = 0U;
        for (std::uint64_t code = 0U; code < checkedPower(base, 3U); ++code) {
            solutions += resolventIndicator(triangle, code);
        }
        const std::uint64_t expectedSolutions =
            base * (base - 1U) * (base - 2U);
        require(solutions == expectedSolutions,
                "triangle coloring count matches q(q-1)(q-2)");
    }
}

void testBridgeEquivalence() {
    using namespace sat_plus;
    for (const std::uint64_t base : {2U, 3U}) {
        CompSATInstance cnf{3U, base,
                            {{{0U, true}, {1U, false}},
                             {{1U, true}, {2U, true}},
                             {{0U, false}}}};
        const SATPlusInstance plus = fromCompSAT(cnf);
        require(isWellFormed(plus), "converted CNF+ well formed");
        const std::uint64_t stateCount = checkedPower(base, cnf.numVars);
        for (std::uint64_t code = 0U; code < stateCount; ++code) {
            const DigitAssignment digits = decodeQAry(cnf.numVars, base, code);
            require(evalCompCNFDigits(cnf, digits) == evalSATPlus(plus, digits),
                    "classical CNF conversion equivalence");
        }
    }
}

} // namespace

int main() {
    const std::vector<TestCase> tests{
        {"checked arithmetic and overflow", testArithmeticAndOverflow},
        {"Q-ary codec", testCodec},
        {"classical Boolean CNF", testClassicalCNF},
        {"arithmetic expressions", testArithmeticExpressionsAndAtoms},
        {"atomic predicates", testAtomicPredicates},
        {"gates and CNF+ builders", testGatesAndCNFPlus},
        {"CompSAT bridge equivalence", testBridgeEquivalence},
    };
    std::size_t passed = 0U;
    for (const TestCase& test : tests) {
        try {
            test.run();
            ++passed;
            std::cout << "[PASS] " << test.name << '\n';
        } catch (const std::exception& error) {
            std::cerr << "[FAIL] " << test.name << ": " << error.what() << '\n';
        }
    }
    std::cout << "Summary: " << passed << '/' << tests.size() << " passed\n";
    return passed == tests.size() ? 0 : 1;
}
