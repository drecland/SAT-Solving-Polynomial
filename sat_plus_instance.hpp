#ifndef SAT_PLUS_INSTANCE_HPP
#define SAT_PLUS_INSTANCE_HPP

// Module 1: checked Q-ary coding and SAT+/CNF+ instance representation.
// Mathematical conventions follow partSAT.tex (Q-ary encoding, N = Q^n - 1,
// AST evaluation, and the resolvent indicator) and
// P_NP_AlgorithmeImplementation.lean, STEP 1 (Boolean CNF and little-endian
// encodeQAry/decodeQAry). Inputs are finite instances/assignments; outputs are
// checked encodings, exact integer/Boolean evaluations, or explicit exceptions
// for malformed data and arithmetic overflow. This module implements these
// representations and evaluators; it makes no complexity or solver claim.

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace sat_plus {

// QAryCodec component
// Main results: checked little-endian Q-ary encodings and Booleanized digits.
// Inputs: base Q, variable count, codes, and/or finite digit assignments.
// Outputs: encoded/decoded values, range checks, and nonzero-is-true Booleans;
// invalid arguments and unrepresentable arithmetic are reported by exceptions.
using Digit = std::uint64_t;
using DigitAssignment = std::vector<Digit>;

// QAryCodec: little-endian digits as in Lean STEP 1. Inputs are base Q and
// digits/codes; outputs are checked codes, decoded digits, or Boolean digits.
// Overflow and invalid base/code inputs are reported with standard exceptions.

// Computes Q^numVars. Inputs: Q >= 2 and a variable count. Output: the exact
// uint64 power, or std::invalid_argument/std::overflow_error.
std::uint64_t checkedPower(std::uint64_t baseQ, std::size_t numVars);
// Computes Q^n - 1 for n > 0 and 0 for n == 0. Inputs/outputs as above.
std::uint64_t stateSpaceUpperBound(std::uint64_t baseQ, std::size_t numVars);
// Tests length and digit range. Inputs: digits, expected length, and Q. Output:
// true iff Q >= 2, lengths match, and every digit is less than Q.
bool isValidAssignment(const DigitAssignment& digits, std::size_t numVars,
                       std::uint64_t baseQ);
// Encodes k = sum(digits[i] * Q^i). Inputs: digits and Q. Output: exact code;
// invalid digits/base and uint64 overflow throw standard exceptions.
std::uint64_t encodeQAry(const DigitAssignment& digits, std::uint64_t baseQ);
// Decodes code into numVars little-endian digits. Inputs: n, Q, code. Output:
// digits, or std::invalid_argument/std::overflow_error for invalid range/power.
DigitAssignment decodeQAry(std::size_t numVars, std::uint64_t baseQ,
                           std::uint64_t code);
// Converts each nonzero digit to true. Input: digits. Output: Boolean assignment.
std::vector<bool> digitsToBoolAssignment(const DigitAssignment& digits);

// CheckedInt64 component
// Main results: exact signed addition, subtraction, multiplication, and powers.
// Inputs: signed operands and a nonnegative exponent.
// Outputs: int64_t results; overflow throws std::overflow_error and a negative
// exponent throws std::invalid_argument.
// Checked signed integer arithmetic used by SAT+ expression evaluation.
// Inputs are signed operands (and a nonnegative exponent); output is exact or
// std::overflow_error. Negative exponents throw std::invalid_argument.
std::int64_t checkedAddInt64(std::int64_t lhs, std::int64_t rhs);
std::int64_t checkedSubInt64(std::int64_t lhs, std::int64_t rhs);
std::int64_t checkedMulInt64(std::int64_t lhs, std::int64_t rhs);
std::int64_t checkedPowInt64(std::int64_t base, std::int64_t exponent);

// CompSAT component
// Main results: structural validation and evaluation of classical Boolean CNF,
// plus evaluation after Booleanizing Q-ary digits.
// Inputs: a CNF instance, Boolean assignment, or Q-ary assignment, as relevant.
// Outputs: validity/truth values; malformed instances or assignments are rejected
// by validation/evaluation functions.
// Classical Boolean CNF, corresponding to Lean STEP 1. Literal polarity true
// means the positive variable and false means its negation, as in Lean.
struct CompLiteral {
    std::size_t varIdx{};
    bool polarity{};
};
using CompClause = std::vector<CompLiteral>;
struct CompSATInstance {
    std::size_t numVars{};
    std::uint64_t baseQ{2};
    std::vector<CompClause> clauses;
};

// Checks base and literal indices. Input: instance. Output: structural validity.
bool isWellFormed(const CompSATInstance& inst);
// Evaluates a literal. Inputs: literal and Boolean assignment. Output: truth;
// an out-of-range variable throws std::out_of_range.
bool evalCompLiteral(const CompLiteral& lit, const std::vector<bool>& assign);
// Evaluates a disjunction (empty clause is false). Inputs: clause/assignment.
bool evalCompClause(const CompClause& clause, const std::vector<bool>& assign);
// Evaluates a conjunction (empty CNF is true). Inputs: instance/assignment.
bool evalCompCNF(const CompSATInstance& inst, const std::vector<bool>& assign);
// Converts digits by nonzero-is-true and evaluates the classical CNF. Inputs:
// instance and Q-ary digits. Output: formula truth; malformed inputs throw.
bool evalCompCNFDigits(const CompSATInstance& inst,
                       const DigitAssignment& digits);

// SATPlus component
// Main results: indexed arithmetic/Boolean AST construction, structural
// validation, exact arithmetic evaluation, Boolean satisfaction, and the
// resolvent indicator.
// Inputs: an instance, typed node IDs, operators/operands, and a full Q-ary
// assignment or state code. Nodes must reference earlier arena entries.
// Outputs: typed IDs, validation results, int64_t arithmetic results, Boolean
// truth, or the 0/1 indicator; invalid structure and overflow throw/reject as
// documented on the individual APIs.
// Indexed SAT+ arenas. Each identifier is a typed index, not a pointer. Nodes
// refer only to earlier nodes; the validation rule makes arenas acyclic. This
// models the arithmetic AST and Boolean CNF+/SAT+ AST of partSAT.tex.
struct ArithExprId {
    std::size_t index{};
};
struct FormulaId {
    std::size_t index{};
};
enum class ArithOp { Constant, Variable, Add, Sub, Mul, Pow };
enum class CompareOp { Equal, NotEqual, Less, LessEqual, Greater, GreaterEqual };
enum class LiteralKind { Compare, InSet, ArithNonZero };
enum class GateOp { ConstBool, Not, And, Or, Xor, Nand, Nor, Implies, Iff };

struct ArithNode {
    ArithOp op{ArithOp::Constant};
    std::int64_t constant{};
    std::size_t varIdx{};
    std::int64_t exponent{};
    std::vector<ArithExprId> children;
};
struct FormulaNode {
    GateOp gate{GateOp::ConstBool};
    bool boolValue{};
    std::vector<FormulaId> children;
    bool isAtomic{};
    LiteralKind literalKind{LiteralKind::Compare};
    CompareOp compare{CompareOp::Equal};
    ArithExprId lhs{};
    ArithExprId rhs{};
    std::vector<std::int64_t> allowedValues;
};
using CNFPlusClause = std::vector<FormulaId>;
struct SATPlusInstance {
    std::size_t numVars{};
    std::uint64_t baseQ{2};
    std::vector<ArithNode> arithArena;
    std::vector<FormulaNode> formulaArena;
    FormulaId root{};
};

// Arithmetic node builders append to the arithmetic arena and return a typed
// index. Inputs are instance and operands (which must already exist); output is
// the newly appended expression ID. Structural mistakes are rejected later by
// isWellFormed/evaluation; use valid earlier IDs for normal construction.
ArithExprId addArithConstant(SATPlusInstance& inst, std::int64_t value);
ArithExprId addArithVariable(SATPlusInstance& inst, std::size_t varIdx);
ArithExprId addArithOperation(SATPlusInstance& inst, ArithOp op,
                              const std::vector<ArithExprId>& operands);
ArithExprId addArithPower(SATPlusInstance& inst, ArithExprId base,
                          std::int64_t exponent);
// Formula builders append nodes and return typed IDs. Inputs are instance and
// existing child/expression IDs; outputs are the new formula IDs.
FormulaId addBoolConstant(SATPlusInstance& inst, bool value);
FormulaId addGate(SATPlusInstance& inst, GateOp op,
                  const std::vector<FormulaId>& children);
FormulaId addComparison(SATPlusInstance& inst, CompareOp op, ArithExprId lhs,
                        ArithExprId rhs);
FormulaId addInSet(SATPlusInstance& inst, ArithExprId expr,
                   const std::vector<std::int64_t>& allowedValues);
FormulaId addArithNonZero(SATPlusInstance& inst, ArithExprId expr);
// Convenience atoms create the variable and constant arithmetic nodes, then
// append the comparison. Inputs: variable index and value. Output: atom ID.
FormulaId addVarEqual(SATPlusInstance& inst, std::size_t varIdx,
                      std::int64_t value);
FormulaId addVarNotEqual(SATPlusInstance& inst, std::size_t varIdx,
                         std::int64_t value);
FormulaId addVarLessEqual(SATPlusInstance& inst, std::size_t varIdx,
                          std::int64_t value);
FormulaId addVarGreaterEqual(SATPlusInstance& inst, std::size_t varIdx,
                             std::int64_t value);
// Builds a disjunction from clause literals and a conjunction from clauses.
// Empty disjunction evaluates false; empty conjunction evaluates true.
FormulaId makeClause(SATPlusInstance& inst, const CNFPlusClause& lits);
FormulaId makeCNFPlus(SATPlusInstance& inst,
                      const std::vector<CNFPlusClause>& clauses);

// Checks base, root, arities, operand kinds, variable bounds, negative powers,
// and backward-only arena references. Input: instance. Output: valid/invalid.
bool isWellFormed(const SATPlusInstance& inst);
// Evaluates one arithmetic expression exactly. Inputs: valid instance, expression
// ID, and full Q-ary assignment. Output: int64, or standard validation/overflow
// exceptions.
std::int64_t evalArithExpr(const SATPlusInstance& inst, ArithExprId exprId,
                           const DigitAssignment& digits);
// Evaluates one Boolean AST node. Inputs: valid instance, node ID, assignment.
// Output: truth value; arithmetic/validation exceptions are propagated.
bool evalFormulaNode(const SATPlusInstance& inst, FormulaId nodeId,
                     const DigitAssignment& digits);
// Evaluates the instance root. Inputs: well-formed instance and assignment.
// Output: satisfaction Boolean.
bool evalSATPlus(const SATPlusInstance& inst, const DigitAssignment& digits);
// Computes v_F(k) by decoding k in base Q and evaluating the root. Inputs:
// instance and code in [0,Q^n). Output: 0 or 1.
std::uint64_t resolventIndicator(const SATPlusInstance& inst,
                                 std::uint64_t code);
// CompSAT-to-CNF+ bridge component
// Main results: a CNF+ SATPlusInstance that agrees with the input CNF on the
// Booleanized digits.
// Inputs: a structurally well-formed CompSATInstance.
// Outputs: an equivalent SATPlusInstance; malformed input throws
// std::invalid_argument.
// Converts any well-formed classical CNF to equivalent CNF+ over the same
// Booleanized digits. Input: CompSATInstance. Output: SATPlusInstance in CNF+;
// malformed classical input throws std::invalid_argument.
SATPlusInstance fromCompSAT(const CompSATInstance& cnf);

} // namespace sat_plus

#endif // SAT_PLUS_INSTANCE_HPP
