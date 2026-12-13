// Main results: checked SAT+/CompSAT encoding, validation, and assignment evaluation. Inputs: finite formula arenas and Q-ary assignments; outputs: Boolean results or checked codes. See partSAT.tex (Q-ary resolvent/AST) and P_NP_AlgorithmeImplementation.lean STEP 1 (encode/decode/eval).
// Module 1 implementation (partSAT.tex and Lean STEP 1).
// Main results: checked Q-ary coding, exact checked arithmetic, classical CNF
// and SAT+ AST evaluation, and the 0/1 resolvent indicator.
// Inputs: finite digit assignments, state codes, and indexed SAT+/CNF instances.
// Outputs: encodings, validation results, arithmetic values, truth values, or
// documented standard exceptions for malformed inputs and overflow. No compiler
// extensions are used; signed arithmetic overflow is detected before operations.
#include "sat_plus_instance.hpp"

#include <algorithm>
#include <initializer_list>
#include <limits>
#include <stdexcept>
#include <utility>

namespace sat_plus {
namespace {

void validateBase(std::uint64_t baseQ) {
    if (baseQ < 2U) {
        throw std::invalid_argument("baseQ must be at least 2");
    }
}

void validateDigits(const DigitAssignment& digits, std::size_t numVars,
                    std::uint64_t baseQ) {
    if (!isValidAssignment(digits, numVars, baseQ)) {
        throw std::invalid_argument("invalid Q-ary assignment");
    }
}

void validateSATPlus(const SATPlusInstance& inst,
                     const DigitAssignment& digits) {
    if (!isWellFormed(inst)) {
        throw std::invalid_argument("SAT+ instance is not well formed");
    }
    validateDigits(digits, inst.numVars, inst.baseQ);
}

bool validArithId(const SATPlusInstance& inst, ArithExprId id) {
    return id.index < inst.arithArena.size();
}

bool validFormulaId(const SATPlusInstance& inst, FormulaId id) {
    return id.index < inst.formulaArena.size();
}

bool validCompareOp(CompareOp op) {
    switch (op) {
    case CompareOp::Equal:
    case CompareOp::NotEqual:
    case CompareOp::Less:
    case CompareOp::LessEqual:
    case CompareOp::Greater:
    case CompareOp::GreaterEqual:
        return true;
    }
    return false;
}

bool validGateOp(GateOp op) {
    switch (op) {
    case GateOp::ConstBool:
    case GateOp::Not:
    case GateOp::And:
    case GateOp::Or:
    case GateOp::Xor:
    case GateOp::Nand:
    case GateOp::Nor:
    case GateOp::Implies:
    case GateOp::Iff:
        return true;
    }
    return false;
}

bool validArithOp(ArithOp op) {
    switch (op) {
    case ArithOp::Constant:
    case ArithOp::Variable:
    case ArithOp::Add:
    case ArithOp::Sub:
    case ArithOp::Mul:
    case ArithOp::Pow:
        return true;
    }
    return false;
}

bool validLiteralKind(LiteralKind kind) {
    switch (kind) {
    case LiteralKind::Compare:
    case LiteralKind::InSet:
    case LiteralKind::ArithNonZero:
        return true;
    }
    return false;
}

std::int64_t evalArithUnchecked(const SATPlusInstance& inst, ArithExprId id,
                               const DigitAssignment& digits) {
    const ArithNode& node = inst.arithArena[id.index];
    switch (node.op) {
    case ArithOp::Constant:
        return node.constant;
    case ArithOp::Variable:
        if (digits[node.varIdx] > static_cast<std::uint64_t>(
                                      std::numeric_limits<std::int64_t>::max())) {
            throw std::overflow_error("Q-ary variable exceeds int64_t range");
        }
        return static_cast<std::int64_t>(digits[node.varIdx]);
    case ArithOp::Add: {
        std::int64_t result = 0;
        for (const ArithExprId child : node.children) {
            result = checkedAddInt64(
                result, evalArithUnchecked(inst, child, digits));
        }
        return result;
    }
    case ArithOp::Sub:
        return checkedSubInt64(
            evalArithUnchecked(inst, node.children[0], digits),
            evalArithUnchecked(inst, node.children[1], digits));
    case ArithOp::Mul: {
        std::int64_t result = 1;
        for (const ArithExprId child : node.children) {
            result = checkedMulInt64(
                result, evalArithUnchecked(inst, child, digits));
        }
        return result;
    }
    case ArithOp::Pow:
        return checkedPowInt64(
            evalArithUnchecked(inst, node.children[0], digits),
            static_cast<std::uint64_t>(node.exponent));
    }
    throw std::invalid_argument("unknown arithmetic operation");
}

bool evalFormulaUnchecked(const SATPlusInstance& inst, FormulaId id,
                          const DigitAssignment& digits) {
    const FormulaNode& node = inst.formulaArena[id.index];
    if (node.isAtomic) {
        const std::int64_t lhs = evalArithUnchecked(inst, node.lhs, digits);
        if (node.literalKind == LiteralKind::ArithNonZero) {
            return lhs != 0;
        }
        if (node.literalKind == LiteralKind::InSet) {
            return std::find(node.allowedValues.begin(), node.allowedValues.end(),
                             lhs) != node.allowedValues.end();
        }
        const std::int64_t rhs = evalArithUnchecked(inst, node.rhs, digits);
        switch (node.compare) {
        case CompareOp::Equal: return lhs == rhs;
        case CompareOp::NotEqual: return lhs != rhs;
        case CompareOp::Less: return lhs < rhs;
        case CompareOp::LessEqual: return lhs <= rhs;
        case CompareOp::Greater: return lhs > rhs;
        case CompareOp::GreaterEqual: return lhs >= rhs;
        }
    }

    switch (node.gate) {
    case GateOp::ConstBool:
        return node.boolValue;
    case GateOp::Not:
        return !evalFormulaUnchecked(inst, node.children[0], digits);
    case GateOp::And:
    case GateOp::Nand: {
        bool result = true;
        for (const FormulaId child : node.children) {
            result = result && evalFormulaUnchecked(inst, child, digits);
        }
        return node.gate == GateOp::Nand ? !result : result;
    }
    case GateOp::Or:
    case GateOp::Nor: {
        bool result = false;
        for (const FormulaId child : node.children) {
            result = result || evalFormulaUnchecked(inst, child, digits);
        }
        return node.gate == GateOp::Nor ? !result : result;
    }
    case GateOp::Xor: {
        bool result = false;
        for (const FormulaId child : node.children) {
            result = result != evalFormulaUnchecked(inst, child, digits);
        }
        return result;
    }
    case GateOp::Implies: {
        const bool lhs = evalFormulaUnchecked(inst, node.children[0], digits);
        const bool rhs = evalFormulaUnchecked(inst, node.children[1], digits);
        return !lhs || rhs;
    }
    case GateOp::Iff: {
        const bool lhs = evalFormulaUnchecked(inst, node.children[0], digits);
        const bool rhs = evalFormulaUnchecked(inst, node.children[1], digits);
        return lhs == rhs;
    }
    }
    throw std::invalid_argument("unknown formula operation");
}

} // namespace

// QAryCodec: input base Q and exponent; output checked Q^n.
std::uint64_t checkedPower(std::uint64_t baseQ, std::size_t numVars) {
    validateBase(baseQ);
    std::uint64_t result = 1U;
    for (std::size_t index = 0; index < numVars; ++index) {
        if (result > std::numeric_limits<std::uint64_t>::max() / baseQ) {
            throw std::overflow_error("Q-ary state space exceeds uint64_t");
        }
        result *= baseQ;
    }
    return result;
}

// QAryCodec: input Q,n; output N = Q^n - 1 (or zero for n=0).
std::uint64_t stateSpaceUpperBound(std::uint64_t baseQ,
                                   std::size_t numVars) {
    if (numVars == 0U) {
        validateBase(baseQ);
        return 0U;
    }
    return checkedPower(baseQ, numVars) - 1U;
}

// QAryCodec: input digits, expected length, Q; output validity.
bool isValidAssignment(const DigitAssignment& digits, std::size_t numVars,
                       std::uint64_t baseQ) {
    if (baseQ < 2U || digits.size() != numVars) {
        return false;
    }
    return std::all_of(digits.begin(), digits.end(),
                       [baseQ](Digit digit) { return digit < baseQ; });
}

// QAryCodec: input little-endian digits and Q; output checked encoded code.
std::uint64_t encodeQAry(const DigitAssignment& digits,
                         std::uint64_t baseQ) {
    validateBase(baseQ);
    std::uint64_t code = 0U;
    std::uint64_t place = 1U;
    bool placeFits = true;
    for (const Digit digit : digits) {
        if (digit >= baseQ) {
            throw std::invalid_argument("digit is outside the selected base");
        }
        if (digit != 0U) {
            if (!placeFits ||
                digit > (std::numeric_limits<std::uint64_t>::max() - code) /
                            place) {
                throw std::overflow_error("Q-ary encoding exceeds uint64_t");
            }
            code += digit * place;
        }
        if (placeFits) {
            if (place > std::numeric_limits<std::uint64_t>::max() / baseQ) {
                placeFits = false;
            } else {
                place *= baseQ;
            }
        }
    }
    return code;
}

// QAryCodec: input n,Q,code; output little-endian digits.
DigitAssignment decodeQAry(std::size_t numVars, std::uint64_t baseQ,
                           std::uint64_t code) {
    validateBase(baseQ);
    bool stateCountFits = true;
    std::uint64_t stateCount = 1U;
    for (std::size_t index = 0; index < numVars; ++index) {
        if (stateCount > std::numeric_limits<std::uint64_t>::max() / baseQ) {
            stateCountFits = false;
            break;
        }
        stateCount *= baseQ;
    }
    if (stateCountFits && code >= stateCount) {
        throw std::invalid_argument("code is outside the Q-ary state space");
    }
    DigitAssignment digits(numVars, 0U);
    for (std::size_t index = 0; index < numVars; ++index) {
        digits[index] = code % baseQ;
        code /= baseQ;
    }
    return digits;
}

// QAryCodec/Lean STEP 1: input digits; output nonzero-is-true Booleans.
std::vector<bool> digitsToBoolAssignment(const DigitAssignment& digits) {
    std::vector<bool> assignment;
    assignment.reserve(digits.size());
    for (const Digit digit : digits) {
        assignment.push_back(digit != 0U);
    }
    return assignment;
}

// Checked arithmetic: input signed operands; output exact sum or overflow exception.
std::int64_t checkedAddInt64(std::int64_t lhs, std::int64_t rhs) {
    const auto maxValue = std::numeric_limits<std::int64_t>::max();
    const auto minValue = std::numeric_limits<std::int64_t>::min();
    if ((rhs > 0 && lhs > maxValue - rhs) ||
        (rhs < 0 && lhs < minValue - rhs)) {
        throw std::overflow_error("int64 addition overflow");
    }
    return lhs + rhs;
}

// Checked arithmetic: input signed operands; output exact difference or overflow exception.
std::int64_t checkedSubInt64(std::int64_t lhs, std::int64_t rhs) {
    const auto maxValue = std::numeric_limits<std::int64_t>::max();
    const auto minValue = std::numeric_limits<std::int64_t>::min();
    if ((rhs < 0 && lhs > maxValue + rhs) ||
        (rhs > 0 && lhs < minValue + rhs)) {
        throw std::overflow_error("int64 subtraction overflow");
    }
    return lhs - rhs;
}

// Checked arithmetic: input signed operands; output exact product or overflow exception.
std::int64_t checkedMulInt64(std::int64_t lhs, std::int64_t rhs) {
    const auto maxValue = std::numeric_limits<std::int64_t>::max();
    const auto minValue = std::numeric_limits<std::int64_t>::min();
    if (lhs == 0 || rhs == 0) {
        return 0;
    }
    if ((lhs == -1 && rhs == minValue) ||
        (rhs == -1 && lhs == minValue)) {
        throw std::overflow_error("int64 multiplication overflow");
    }
    if (lhs > 0) {
        if ((rhs > 0 && lhs > maxValue / rhs) ||
            (rhs < 0 && rhs < minValue / lhs)) {
            throw std::overflow_error("int64 multiplication overflow");
        }
    } else if ((rhs > 0 && lhs < minValue / rhs) ||
               (rhs < 0 && lhs < maxValue / rhs)) {
        throw std::overflow_error("int64 multiplication overflow");
    }
    return lhs * rhs;
}

// Checked arithmetic: input base and nonnegative exponent; output exact power.
std::int64_t checkedPowInt64(std::int64_t base, std::int64_t exponent) {
    if (exponent < 0) {
        throw std::invalid_argument("exponent must be nonnegative");
    }
    std::int64_t result = 1;
    std::int64_t factor = base;
    std::uint64_t remaining = static_cast<std::uint64_t>(exponent);
    while (remaining > 0U) {
        if ((remaining & 1U) != 0U) {
            result = checkedMulInt64(result, factor);
        }
        remaining >>= 1U;
        if (remaining > 0U) {
            factor = checkedMulInt64(factor, factor);
        }
    }
    return result;
}

// Lean STEP 1: input classical CNF; output true iff base and literal indices are valid.
bool isWellFormed(const CompSATInstance& inst) {
    if (inst.baseQ < 2U) {
        return false;
    }
    for (const CompClause& clause : inst.clauses) {
        for (const CompLiteral& literal : clause) {
            if (literal.varIdx >= inst.numVars) {
                return false;
            }
        }
    }
    return true;
}

// Lean STEP 1: input literal and Boolean assignment; output literal truth.
bool evalCompLiteral(const CompLiteral& lit,
                     const std::vector<bool>& assign) {
    if (lit.varIdx >= assign.size()) {
        throw std::out_of_range("classical literal index exceeds assignment");
    }
    return lit.polarity ? assign[lit.varIdx] : !assign[lit.varIdx];
}

// Lean STEP 1: input clause and assignment; output disjunction truth.
bool evalCompClause(const CompClause& clause,
                    const std::vector<bool>& assign) {
    for (const CompLiteral& literal : clause) {
        if (evalCompLiteral(literal, assign)) {
            return true;
        }
    }
    return false;
}

// Lean STEP 1: input CNF and assignment; output conjunction truth.
bool evalCompCNF(const CompSATInstance& inst,
                 const std::vector<bool>& assign) {
    if (assign.size() != inst.numVars) {
        throw std::invalid_argument("Boolean assignment has incorrect length");
    }
    if (!isWellFormed(inst)) {
        throw std::invalid_argument("classical CNF instance is not well formed");
    }
    for (const CompClause& clause : inst.clauses) {
        if (!evalCompClause(clause, assign)) {
            return false;
        }
    }
    return true;
}

// Lean STEP 1 bridge: input CNF and Q-ary digits; output Booleanized CNF truth.
bool evalCompCNFDigits(const CompSATInstance& inst,
                       const DigitAssignment& digits) {
    if (!isWellFormed(inst)) {
        throw std::invalid_argument("classical CNF instance is not well formed");
    }
    validateDigits(digits, inst.numVars, inst.baseQ);
    return evalCompCNF(inst, digitsToBoolAssignment(digits));
}

// Arena builder: input instance and value; output appended arithmetic ID.
ArithExprId addArithConstant(SATPlusInstance& inst, std::int64_t value) {
    ArithNode node;
    node.op = ArithOp::Constant;
    node.constant = value;
    inst.arithArena.push_back(node);
    return {inst.arithArena.size() - 1U};
}

// Arena builder: input instance and variable index; output appended arithmetic ID.
ArithExprId addArithVariable(SATPlusInstance& inst, std::size_t varIdx) {
    ArithNode node;
    node.op = ArithOp::Variable;
    node.varIdx = varIdx;
    inst.arithArena.push_back(node);
    return {inst.arithArena.size() - 1U};
}

// Arena builder: input operation and earlier operand IDs; output appended arithmetic ID.
ArithExprId addArithOperation(SATPlusInstance& inst, ArithOp op,
                              const std::vector<ArithExprId>& operands) {
    ArithNode node;
    node.op = op;
    node.children = operands;
    inst.arithArena.push_back(node);
    return {inst.arithArena.size() - 1U};
}

// Arena builder: input base ID and exponent; output appended power ID.
ArithExprId addArithPower(SATPlusInstance& inst, ArithExprId base,
                          std::int64_t exponent) {
    ArithNode node;
    node.op = ArithOp::Pow;
    node.exponent = exponent;
    node.children.push_back(base);
    inst.arithArena.push_back(node);
    return {inst.arithArena.size() - 1U};
}

// Formula builder: input instance and truth value; output appended formula ID.
FormulaId addBoolConstant(SATPlusInstance& inst, bool value) {
    FormulaNode node;
    node.gate = GateOp::ConstBool;
    node.boolValue = value;
    inst.formulaArena.push_back(node);
    return {inst.formulaArena.size() - 1U};
}

// Formula builder: input gate and child IDs; output appended gate ID.
FormulaId addGate(SATPlusInstance& inst, GateOp op,
                  const std::vector<FormulaId>& children) {
    FormulaNode node;
    node.gate = op;
    node.children = children;
    inst.formulaArena.push_back(node);
    return {inst.formulaArena.size() - 1U};
}

// CNF+/SAT+ builder: input comparison and arithmetic IDs; output atomic formula ID.
FormulaId addComparison(SATPlusInstance& inst, CompareOp op, ArithExprId lhs,
                        ArithExprId rhs) {
    FormulaNode node;
    node.isAtomic = true;
    node.literalKind = LiteralKind::Compare;
    node.compare = op;
    node.lhs = lhs;
    node.rhs = rhs;
    inst.formulaArena.push_back(node);
    return {inst.formulaArena.size() - 1U};
}

// CNF+/SAT+ builder: input expression and allowed values; output membership atom ID.
FormulaId addInSet(SATPlusInstance& inst, ArithExprId expr,
                   const std::vector<std::int64_t>& allowedValues) {
    FormulaNode node;
    node.isAtomic = true;
    node.literalKind = LiteralKind::InSet;
    node.lhs = expr;
    node.allowedValues = allowedValues;
    inst.formulaArena.push_back(node);
    return {inst.formulaArena.size() - 1U};
}

// CNF+/SAT+ builder: input expression; output its nonzero atom ID.
FormulaId addArithNonZero(SATPlusInstance& inst, ArithExprId expr) {
    FormulaNode node;
    node.isAtomic = true;
    node.literalKind = LiteralKind::ArithNonZero;
    node.lhs = expr;
    inst.formulaArena.push_back(node);
    return {inst.formulaArena.size() - 1U};
}

namespace {
FormulaId addVarComparison(SATPlusInstance& inst, CompareOp op,
                           std::size_t varIdx, std::int64_t value) {
    const ArithExprId variable = addArithVariable(inst, varIdx);
    const ArithExprId constant = addArithConstant(inst, value);
    return addComparison(inst, op, variable, constant);
}
} // namespace

// CNF+/SAT+ convenience builder: input variable and value; output equality atom ID.
FormulaId addVarEqual(SATPlusInstance& inst, std::size_t varIdx,
                      std::int64_t value) {
    return addVarComparison(inst, CompareOp::Equal, varIdx, value);
}

// CNF+/SAT+ convenience builder: input variable and value; output inequality atom ID.
FormulaId addVarNotEqual(SATPlusInstance& inst, std::size_t varIdx,
                         std::int64_t value) {
    return addVarComparison(inst, CompareOp::NotEqual, varIdx, value);
}

// CNF+/SAT+ convenience builder: input variable and value; output <= atom ID.
FormulaId addVarLessEqual(SATPlusInstance& inst, std::size_t varIdx,
                          std::int64_t value) {
    return addVarComparison(inst, CompareOp::LessEqual, varIdx, value);
}

// CNF+/SAT+ convenience builder: input variable and value; output >= atom ID.
FormulaId addVarGreaterEqual(SATPlusInstance& inst, std::size_t varIdx,
                             std::int64_t value) {
    return addVarComparison(inst, CompareOp::GreaterEqual, varIdx, value);
}

// CNF+ builder: input literal/formula IDs; output their disjunction.
FormulaId makeClause(SATPlusInstance& inst, const CNFPlusClause& lits) {
    return addGate(inst, GateOp::Or, lits);
}

// CNF+ builder: input clauses; output their conjunction.
FormulaId makeCNFPlus(SATPlusInstance& inst,
                      const std::vector<CNFPlusClause>& clauses) {
    std::vector<FormulaId> clauseIds;
    clauseIds.reserve(clauses.size());
    for (const CNFPlusClause& clause : clauses) {
        clauseIds.push_back(makeClause(inst, clause));
    }
    return addGate(inst, GateOp::And, clauseIds);
}

// partSAT.tex: input indexed SAT+ AST; output validation of base, IDs, arities, variables, powers, and DAG order.
bool isWellFormed(const SATPlusInstance& inst) {
    if (inst.baseQ < 2U || !validFormulaId(inst, inst.root)) {
        return false;
    }
    for (std::size_t index = 0; index < inst.arithArena.size(); ++index) {
        const ArithNode& node = inst.arithArena[index];
        if (!validArithOp(node.op)) {
            return false;
        }
        for (const ArithExprId child : node.children) {
            if (child.index >= index) {
                return false;
            }
        }
        switch (node.op) {
        case ArithOp::Constant:
            if (!node.children.empty()) return false;
            break;
        case ArithOp::Variable:
            if (!node.children.empty() || node.varIdx >= inst.numVars) return false;
            break;
        case ArithOp::Add:
        case ArithOp::Mul:
            if (node.children.empty()) return false;
            break;
        case ArithOp::Sub:
            if (node.children.size() != 2U) return false;
            break;
        case ArithOp::Pow:
            if (node.children.size() != 1U || node.exponent < 0) return false;
            break;
        }
    }
    for (std::size_t index = 0; index < inst.formulaArena.size(); ++index) {
        const FormulaNode& node = inst.formulaArena[index];
        if (!validGateOp(node.gate) || !validLiteralKind(node.literalKind)) {
            return false;
        }
        for (const FormulaId child : node.children) {
            if (child.index >= index) return false;
        }
        if (node.isAtomic) {
            if (!node.children.empty() || node.gate != GateOp::ConstBool ||
                !validArithId(inst, node.lhs)) return false;
            if (node.literalKind == LiteralKind::Compare) {
                if (!validArithId(inst, node.rhs) ||
                    !validCompareOp(node.compare)) return false;
            }
            continue;
        }
        if (node.literalKind != LiteralKind::Compare) return false;
        if (node.gate == GateOp::ConstBool) {
            if (!node.children.empty()) return false;
        } else {
            if (node.gate == GateOp::Not && node.children.size() != 1U) {
                return false;
            }
            if ((node.gate == GateOp::Implies || node.gate == GateOp::Iff) &&
                node.children.size() != 2U) return false;
        }
    }
    return true;
}

// SAT+ evaluation: input valid instance, arithmetic ID, digits; output checked int64 value.
std::int64_t evalArithExpr(const SATPlusInstance& inst, ArithExprId exprId,
                           const DigitAssignment& digits) {
    validateSATPlus(inst, digits);
    if (!validArithId(inst, exprId)) {
        throw std::out_of_range("arithmetic expression ID is invalid");
    }
    return evalArithUnchecked(inst, exprId, digits);
}

// SAT+ evaluation: input valid instance, formula ID, digits; output Boolean truth.
bool evalFormulaNode(const SATPlusInstance& inst, FormulaId nodeId,
                     const DigitAssignment& digits) {
    validateSATPlus(inst, digits);
    if (!validFormulaId(inst, nodeId)) {
        throw std::out_of_range("formula node ID is invalid");
    }
    return evalFormulaUnchecked(inst, nodeId, digits);
}

// SAT+ evaluation: input valid instance and digits; output root satisfaction.
bool evalSATPlus(const SATPlusInstance& inst, const DigitAssignment& digits) {
    validateSATPlus(inst, digits);
    return evalFormulaUnchecked(inst, inst.root, digits);
}

// partSAT.tex: input SAT+ instance and state code; output v_F(code) in {0,1}.
std::uint64_t resolventIndicator(const SATPlusInstance& inst,
                                 std::uint64_t code) {
    if (!isWellFormed(inst)) {
        throw std::invalid_argument("SAT+ instance is not well formed");
    }
    const DigitAssignment digits = decodeQAry(inst.numVars, inst.baseQ, code);
    return evalSATPlus(inst, digits) ? 1U : 0U;
}

// Lean STEP 1 bridge: input well-formed classical CNF; output equivalent CNF+ instance.
SATPlusInstance fromCompSAT(const CompSATInstance& cnf) {
    if (!isWellFormed(cnf)) {
        throw std::invalid_argument("classical CNF instance is not well formed");
    }
    SATPlusInstance result;
    result.numVars = cnf.numVars;
    result.baseQ = cnf.baseQ;
    std::vector<CNFPlusClause> clauses;
    clauses.reserve(cnf.clauses.size());
    for (const CompClause& clause : cnf.clauses) {
        CNFPlusClause formulaLiterals;
        formulaLiterals.reserve(clause.size());
        for (const CompLiteral& literal : clause) {
            const ArithExprId variable = addArithVariable(result, literal.varIdx);
            const FormulaId positive = addArithNonZero(result, variable);
            if (literal.polarity) {
                formulaLiterals.push_back(positive);
            } else {
                formulaLiterals.push_back(addGate(result, GateOp::Not, {positive}));
            }
        }
        clauses.push_back(std::move(formulaLiterals));
    }
    result.root = makeCNFPlus(result, clauses);
    return result;
}

} // namespace sat_plus
