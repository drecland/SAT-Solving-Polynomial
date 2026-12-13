/*
 * Module 6 — SATP / DIMACS I/O and exact lowering (English reference).
 * Main results: parse/validate classical DIMACS CNF and SATP, evaluate SATP,
 * serialize formulas, convert CNF to SATP, lower SATP to SAT+ and functionally
 * exact Boolean CNF, and project/decode satisfying models. Inputs are finite
 * text/streams, formulas, assignments, and paths. Outputs are ASTs, instances,
 * text, truth values, or projected solutions; malformed inputs throw standard
 * exceptions. Parsing is O(n) in source bytes plus AST construction; evaluation
 * is O(AST size) per assignment (quantifiers add Q^k work for k bound vars);
 * serialization is O(AST size); Tseitin gate lowering is linear in the expanded
 * AST. Q>2 uses exact-one one-hot variables; pairwise at-most-one clauses cost
 * O(numVars * Q^2), and quantifier elimination may expand by Q^k for k bound
 * variables. Each valid Q-ary assignment has exactly one Boolean extension.
 * No solver complexity claim is made. The API uses value types, references,
 * streams and filesystem paths; no raw owning pointers are used. Public API
 * declarations below are the normative C++ surface.
 *
 * SATP FORMAT & EXTENSION REFERENCE MANUAL
 * ---------------------------------------
 * Layout: optional [ ... ] rule block and p satp <V> <Q> ops ... may appear
 * in either order before the formula body; Q defaults to 2 in legacy headers.
 * Formula expressions (one or more, implicitly conjoined) end with `end`.
 * Rule blocks may import libraries using `@import "rules.satplib";` or
 * `import "rules.satplib";`; paths resolve from the supplied base directory
 * (and relative to an importing library). Circular imports are rejected.
 *
 * Whitespace, line breaks, and indentation are free-form. Braces group formula
 * expressions, parentheses delimit calls and quantifier bindings, commas
 * separate call arguments, and semicolons terminate rules. For example:
 * `{{1.1 :or 2.1 :xor 3.1} :xor {1.1 :and 2.1}} :or { 1.1 :nor 2.1 :nor 3.0 }`.
 * Comments beginning at line start with c or # and inline // or # comments
 * are ignored. State atoms are `v.s`: one-based variable v in 1..V and
 * zero-based state s in 0..Q-1.
 *
 * Built-ins: :0/:and n-ary conjunction; :1/:or n-ary disjunction;
 * :2/:xor n-ary parity; :3/:nand n-ary NAND; :4/:nor n-ary NOR;
 * :5/:iff/:eq binary equivalence; :6/:imp/:implies binary implication;
 * :7/:exists and :8/:forall quantifiers (`:forall (1,2) { ... }`);
 * :9/:not unary negation (prefix, e.g. `!` is written `:not`); :true and
 * :false are named constants. Numeric codes :0..:9 are built-ins; numeric codes
 * :10+ are custom IDs requiring a matching rule definition. Infix precedence is and/nand,
 * xor, or/nor, implication, equivalence; implication/equivalence are
 * non-associative. Unary negation may be written `:not {formula}`.
 *
 * Custom definitions use `:Num :Name ($A, $B, ...) := {template};` inside
 * [ ... ]. IDs :0..:9 are reserved built-ins (custom IDs begin at :10).
 * Example: `:10 :imp ($A, $B) := { {:not $A} :or $B };` supports either
 * `{1.1 :10 2.1}`, `{1.1 :imp 2.1}`, `:10(1.1,2.1)`, or `:imp(1.1,2.1)`.
 * Any arity >=1 may use functional calls, e.g. `:11 :maj3 ($A,$B,$C) :=
 * {{ $A :and $B} :or {$A :and $C} :or {$B :and $C}};`, invoked by either
 * name or ID. Macro bodies expand to ordinary AST nodes; arity mismatches and
 * recursive expansions are errors. When an `ops` list is specified, include
 * the used custom operator by either its ID or name.
 *
 * Mathematical/Lean bridge schemas may bind variable parameters by passing a
 * numeric variable ID. For example `:20 :lim_pattern ($v,$P,$Q) :=
 * :forall $v { :exists $v { $P :imp $Q } };` can be called as
 * `:lim_pattern(1, 1.0, 1.1)`; `$v.0` and `$v.1` substitute state atoms, and
 * `$v` in :forall/:exists binds variable 1. Formula arguments can be braced
 * expressions or atoms. Imports and inline rules share one macro namespace.
 *
 * Architectural summary: parsing constructs a validated topological AST;
 * evaluation is O(AST size) per assignment (quantifiers add Q^k for k bound
 * variables). Serialization is O(AST size); SAT+/CNF lowering is linear in
 * the expanded AST and state encoding. Q>2 lowering uses exact-one one-hot
 * variables, giving each Q-ary assignment exactly one Boolean extension.
 * No solver complexity claim is made. Public API below is normative.
 */
#ifndef SAT_PLUS_IO_HPP
#define SAT_PLUS_IO_HPP

#include "sat_plus_instance.hpp"

#include <cstddef>
#include <cstdint>
#include <iosfwd>
#include <filesystem>
#include <string>
#include <vector>

namespace sat_plus {

enum class SatpOp : int {
    And = 0, Or = 1, Xor = 2, Nand = 3, Nor = 4, Iff = 5,
    Implies = 6, Exists = 7, Forall = 8, Not = 9, True = 10, False = 11
};

struct SatpNode {
    enum class Kind { Literal, Constant, Gate, Quantifier };
    Kind kind{Kind::Constant};
    std::size_t var{};       // zero-based variable index
    std::uint64_t state{};   // zero-based state for Literal
    bool value{};
    SatpOp op{SatpOp::Or};
    std::vector<std::size_t> children;
    std::vector<std::size_t> boundVars;
};

struct SatpMacroDef {
    std::string id;
    std::string name;
    std::vector<std::string> parameters;
    std::string body;
};

struct SatpLibrary {
    std::vector<SatpMacroDef> definitions;
};

struct SatpFormatOptions {
    bool compact{false};
    bool symbolicOps{false};
    std::size_t indentSpaces{3U};
    bool emitHeader{true};
    bool emitRuleBlock{true};
};

struct SatpFormula {
    std::size_t numVars{};
    std::uint64_t radix{2U};
    std::vector<SatpNode> nodes;
    std::vector<std::size_t> expressions; // top-level formulas are conjoined
    std::vector<SatpMacroDef> macros;
};

struct CnfLoweringResult {
    CompSATInstance cnf;
    std::size_t originalVariables{};
    std::size_t originalNumVars{}; // compatibility alias for prior Module 6 API
    std::uint64_t originalRadix{2U};
    std::size_t numTransitionVars{};

    // Legacy Boolean projection (Q=2), deduplicated.
    std::vector<std::vector<bool>> projectSolutionsToOriginalVars(
        const std::vector<std::vector<bool>>& solutions) const;
    std::vector<std::vector<bool>> projectSolutions(
        const std::vector<std::vector<bool>>& solutions) const;
    // Decodes one full Boolean model to its Q-ary assignment; exact-one
    // violations and width mismatches are rejected.
    DigitAssignment decodeAssignment(const std::vector<bool>& boolCnfModel) const;
    // Projects full Boolean models to Q-ary assignments; exact-one violations
    // are rejected. Duplicate projected assignments are removed.
    std::vector<DigitAssignment> projectToQarySolutions(
        const std::vector<std::vector<bool>>& boolCnfSolutions) const;
};

CompSATInstance parseDimacsCnf(std::istream& input);
CompSATInstance parseDimacsCnf(const std::string& text);
SatpFormula parseSatp(std::istream& input);
SatpFormula parseSatp(const std::string& text);
SatpFormula parseSatp(const std::string& text, const std::filesystem::path& baseDir);
SatpFormula parseSatpFile(const std::filesystem::path& path);
SatpLibrary parseSatpLibrary(std::istream& input);
SatpLibrary parseSatpLibrary(const std::string& text);
SatpFormula parseSatp(std::istream& input, const SatpLibrary& library);
SatpFormula parseSatp(const std::string& text, const SatpLibrary& library);
void writeDimacsCnf(std::ostream& output, const CompSATInstance& cnf);
void writeSatp(std::ostream& output, const SatpFormula& formula,
               bool includeHeader = true);
void writeSatp(std::ostream& output, const SatpFormula& formula,
               const SatpFormatOptions& options);
std::string serializeDimacsCnf(const CompSATInstance& cnf);
std::string serializeSatp(const SatpFormula& formula,
                          bool includeHeader = true);
std::string serializeSatp(const SatpFormula& formula,
                          const SatpFormatOptions& options);
CompSATInstance readDimacsCnfFile(const std::string& path);
SatpFormula readSatpFile(const std::string& path);
void writeDimacsCnfFile(const std::string& path, const CompSATInstance& cnf);
void writeSatpFile(const std::string& path, const SatpFormula& formula);
SatpFormula cnfToSatp(const CompSATInstance& cnf);
SatpFormula eliminateQuantifiers(const SatpFormula& formula);
bool evaluateSatp(const SatpFormula& formula,
                  const DigitAssignment& assignment);
bool evaluateSatp(const SatpFormula& formula,
                  const std::vector<bool>& assignment);
std::vector<std::size_t> freeVariables(const SatpFormula& formula);
SATPlusInstance satpToSATPlusInstance(const SatpFormula& formula);
CnfLoweringResult satpToCnf(const SatpFormula& formula);

} // namespace sat_plus

#endif // SAT_PLUS_IO_HPP
