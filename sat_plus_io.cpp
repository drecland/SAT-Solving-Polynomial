// Main results: SATP/DIMACS parsing, serialization, evaluation and exact lowering. Inputs: text/formulas/assignments; outputs: validated ASTs, CNF and solutions. See partSAT.tex and P_NP_AlgorithmeImplementation.lean SAT+/CNF evaluation definitions.
/*
 * SATP / DIMACS I/O implementation.
 * Main results: validated topological formula ASTs, exact evaluation,
 * serialization, and SAT+/Tseitin-CNF lowerings. Inputs are finite text,
 * streams, formulas and library paths; outputs are checked ASTs, assignments,
 * serialized text and value-type solver instances. Malformed syntax and
 * invalid conversions throw standard exceptions. Parsing and direct lowering
 * scale with input/expanded AST size; pairwise one-hot clauses cost O(V*Q^2),
 * and explicit quantifier elimination may grow as Q^k for k bound variables.
 * Uses value types and RAII; no raw owning pointers. The format and contracts
 * are documented in sat_plus_io.hpp.
 */
#include "sat_plus_io.hpp"

#include <algorithm>
#include <cctype>
#include <fstream>
#include <filesystem>
#include <map>
#include <unordered_map>
#include <limits>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace sat_plus {
namespace {
using Kind = SatpNode::Kind;

std::vector<std::string> tokenize(std::istream& input, bool dimacs = false) {
    std::vector<std::string> result;
    std::string line;
    while (std::getline(input, line)) {
        const auto first = std::find_if_not(line.begin(), line.end(),
            [](unsigned char ch) { return std::isspace(ch) != 0; });
        if (first == line.end() || *first == 'c' || *first == '#' ||
            (first + 1 != line.end() && *first == '/' && *(first + 1) == '/')) continue;
        if (dimacs && *first == '%') break;
        std::string token;
        bool quoted = false;
        bool escaped = false;
        for (std::size_t i = 0U; i < line.size(); ++i) {
            const unsigned char ch = static_cast<unsigned char>(line[i]);
            if (!dimacs && quoted) {
                token.push_back(static_cast<char>(ch));
                if (escaped) escaped = false;
                else if (ch == '\\') escaped = true;
                else if (ch == '"') quoted = false;
                continue;
            }
            if (!dimacs && ch == '"') {
                quoted = true;
                token.push_back('"');
                continue;
            }
            if (!dimacs && ch == '/' && i + 1U < line.size() && line[i + 1U] == '/') break;
            if (!dimacs && ch == '#') break;
            if (std::isspace(ch) != 0) {
                if (!token.empty()) { result.push_back(std::move(token)); token.clear(); }
                continue;
            }
            const bool punctuation = !dimacs && (ch == '{' || ch == '}' || ch == '[' ||
                ch == ']' || ch == '(' || ch == ')' || ch == ',' || ch == ';');
            if (punctuation) {
                if (!token.empty()) { result.push_back(std::move(token)); token.clear(); }
                result.emplace_back(1U, static_cast<char>(ch));
                continue;
            }
            if (!dimacs && ch == ':') {
                if (!token.empty()) { result.push_back(std::move(token)); token.clear(); }
                if (i + 1U < line.size() && line[i + 1U] == '=') {
                    result.emplace_back(":=");
                    ++i;
                    continue;
                }
                token.push_back(':');
                continue;
            }
            token.push_back(static_cast<char>(ch));
        }
        if (quoted) throw std::invalid_argument("unterminated quoted SATP string");
        if (!token.empty()) result.push_back(std::move(token));
    }
    if (input.bad()) throw std::runtime_error("read failure");
    return result;
}

std::size_t parseSize(std::string_view text) {
    if (text.empty() || !std::all_of(text.begin(), text.end(),
        [](unsigned char c) { return c >= '0' && c <= '9'; }))
        throw std::invalid_argument("invalid unsigned integer");
    std::size_t value = 0U;
    for (const char ch : text) {
        const std::size_t digit = static_cast<std::size_t>(ch - '0');
        if (value > (std::numeric_limits<std::size_t>::max() - digit) / 10U)
            throw std::invalid_argument("integer out of range");
        value = value * 10U + digit;
    }
    return value;
}

std::uint64_t parseRadix(std::string_view text) {
    const std::size_t value = parseSize(text);
    if (value < 2U) throw std::invalid_argument("radix must be at least 2");
    return static_cast<std::uint64_t>(value);
}

bool isBooleanConstantToken(std::string_view token) {
    return token == ":true" || token == ":false";
}

// Constants may appear in a serialized ops list, but only when the list is
// explicitly followed by the serializer's `body` marker.
bool isBooleanHeaderDeclaration(const std::vector<std::string>& tokens,
                                std::size_t position) {
    if (position >= tokens.size() || !isBooleanConstantToken(tokens[position]))
        return false;
    std::size_t next = position + 1U;
    while (next < tokens.size() && !tokens[next].empty() &&
           tokens[next].front() == ':' &&
           !(next + 1U < tokens.size() && tokens[next + 1U] == "("))
        ++next;
    return next < tokens.size() && tokens[next] == "body";
}

SatpOp parseOp(std::string token) {
    if (token.empty() || token.front() != ':')
        throw std::invalid_argument("expected operator");
    token.erase(token.begin());
    if (token == "and") return SatpOp::And;
    if (token == "or") return SatpOp::Or;
    if (token == "xor") return SatpOp::Xor;
    if (token == "nand") return SatpOp::Nand;
    if (token == "nor") return SatpOp::Nor;
    if (token == "iff" || token == "eq") return SatpOp::Iff;
    if (token == "implies" || token == "imp") return SatpOp::Implies;
    if (token == "exists") return SatpOp::Exists;
    if (token == "forall") return SatpOp::Forall;
    if (token == "not") return SatpOp::Not;
    if (token == "true") return SatpOp::True;
    if (token == "false") return SatpOp::False;
    const std::size_t code = parseSize(token);
    switch (code) {
    case 0U: return SatpOp::And; case 1U: return SatpOp::Or;
    case 2U: return SatpOp::Xor; case 3U: return SatpOp::Nand;
    case 4U: return SatpOp::Nor; case 5U: return SatpOp::Iff;
    case 6U: return SatpOp::Implies; case 7U: return SatpOp::Exists;
    case 8U: return SatpOp::Forall; case 9U: return SatpOp::Not;
    default: throw std::invalid_argument("unknown operator code");
    }
}

bool isPrefix(SatpOp op) {
    return op == SatpOp::Not || op == SatpOp::Exists || op == SatpOp::Forall ||
           op == SatpOp::True || op == SatpOp::False;
}

SatpNode boolNode(bool value) {
    SatpNode node;
    node.kind = Kind::Constant;
    node.value = value;
    return node;
}

bool isGate(SatpOp op) {
    return op == SatpOp::And || op == SatpOp::Or || op == SatpOp::Xor ||
           op == SatpOp::Nand || op == SatpOp::Nor || op == SatpOp::Iff ||
           op == SatpOp::Implies || op == SatpOp::Not;
}

void validateFormula(const SatpFormula& formula) {
    if (formula.radix < 2U) throw std::invalid_argument("radix must be at least 2");
    for (const std::size_t root : formula.expressions)
        if (root >= formula.nodes.size()) throw std::invalid_argument("bad root index");
    for (std::size_t i = 0; i < formula.nodes.size(); ++i) {
        const SatpNode& node = formula.nodes[i];
        for (const std::size_t child : node.children)
            if (child >= i) throw std::invalid_argument("AST is not topological");
        if (node.kind == Kind::Literal) {
            if (node.var >= formula.numVars || node.state >= formula.radix)
                throw std::invalid_argument("literal variable/state out of range");
        } else if (node.kind == Kind::Gate) {
            if (!isGate(node.op)) throw std::invalid_argument("invalid gate operator");
            const std::size_t count = node.children.size();
            if ((node.op == SatpOp::Not && count != 1U) ||
                ((node.op == SatpOp::Iff || node.op == SatpOp::Implies) && count != 2U) ||
                ((node.op == SatpOp::And || node.op == SatpOp::Or || node.op == SatpOp::Xor ||
                  node.op == SatpOp::Nand || node.op == SatpOp::Nor) && count < 2U))
                throw std::invalid_argument("invalid gate arity");
        } else if (node.kind == Kind::Quantifier) {
            if ((node.op != SatpOp::Exists && node.op != SatpOp::Forall) ||
                node.children.size() != 1U || node.boundVars.empty())
                throw std::invalid_argument("invalid quantifier node");
            std::set<std::size_t> vars;
            for (const std::size_t var : node.boundVars)
                if (var >= formula.numVars || !vars.insert(var).second)
                    throw std::invalid_argument("invalid quantified variable");
        } else if (node.kind != Kind::Constant) {
            throw std::invalid_argument("invalid AST node kind");
        }
    }
}


using MacroMap = std::map<std::string, SatpMacroDef>;

std::vector<std::string> expandTokens(const std::vector<std::string>& input,
                                      const MacroMap& macros,
                                      std::vector<std::string>& stack);

std::vector<std::string> expandInvocation(const SatpMacroDef& def,
    const std::vector<std::vector<std::string>>& args, const MacroMap& macros,
    std::vector<std::string>& stack) {
    if (args.size() != def.parameters.size())
        throw std::invalid_argument("SATP macro arity mismatch");
    const std::string key = !def.id.empty() ? def.id : def.name;
    if (std::find(stack.begin(), stack.end(), key) != stack.end())
        throw std::invalid_argument("recursive SATP macro expansion");
    std::map<std::string, std::vector<std::string>> replacements;
    for (std::size_t i = 0; i < args.size(); ++i) replacements[def.parameters[i]] = args[i];
    std::istringstream bodyInput(def.body);
    std::vector<std::string> body = tokenize(bodyInput);
    std::vector<std::string> substituted;
    for (const std::string& token : body) {
        const auto found = replacements.find(token);
        if (found != replacements.end()) { substituted.insert(substituted.end(), found->second.begin(), found->second.end()); continue; }
        bool replacedState = false;
        for (const auto& item : replacements) {
            if (token.size() > item.first.size() && token.compare(0U, item.first.size(), item.first) == 0 && token[item.first.size()] == '.' && item.second.size() == 1U) {
                substituted.push_back(item.second.front() + token.substr(item.first.size())); replacedState = true; break;
            }
        }
        if (!replacedState) substituted.push_back(token);
    }
    stack.push_back(key);
    auto result = expandTokens(substituted, macros, stack);
    stack.pop_back();
    return result;
}

std::vector<std::string> expandTokens(const std::vector<std::string>& input,
                                      const MacroMap& macros,
                                      std::vector<std::string>& stack) {
    if (input.size() >= 2U && input[0] == "p" && input[1] == "satp") {
        std::size_t body = 3U;
        if (body < input.size() && input[body] == "q") body += 2U;
        else if (body < input.size() && input[body] != "ops") ++body;
        if (body < input.size() && input[body] == "ops") ++body;
        while (body < input.size() && !input[body].empty() && input[body].front() == ':' &&
               !(body + 1U < input.size() && input[body + 1U] == "(" &&
                 macros.count(input[body].substr(1U)) != 0U) &&
               (!isBooleanConstantToken(input[body]) ||
                isBooleanHeaderDeclaration(input, body))) ++body;
        if (body < input.size() && (input[body] == "body" || input[body] == "clauses")) ++body;
        std::vector<std::string> result(input.begin(), input.begin() + static_cast<std::ptrdiff_t>(body));
        std::vector<std::string> expandedBody = expandTokens(
            std::vector<std::string>(input.begin() + static_cast<std::ptrdiff_t>(body), input.end()), macros, stack);
        result.insert(result.end(), expandedBody.begin(), expandedBody.end());
        return result;
    }
    std::vector<std::string> normalized;
    for (std::size_t i = 0U; i < input.size(); ++i) {
        if (i > 0U && i + 1U < input.size() && input[i].size() > 1U && input[i][0] == ':' && macros.count(input[i].substr(1U)) != 0U && input[i + 1U] != "(") {
            const SatpMacroDef& def = macros.at(input[i].substr(1U));
            if (def.parameters.size() != 2U || normalized.empty()) { normalized.push_back(input[i]); continue; }
            std::vector<std::string> left;
            if (normalized.back() == "}") {
                std::size_t depth = 0U, begin = normalized.size();
                do { --begin; if (normalized[begin] == "}") ++depth; else if (normalized[begin] == "{") --depth; } while (begin > 0U && depth != 0U);
                left.assign(normalized.begin() + static_cast<std::ptrdiff_t>(begin), normalized.end());
                normalized.erase(normalized.begin() + static_cast<std::ptrdiff_t>(begin), normalized.end());
            } else { left.push_back(normalized.back()); normalized.pop_back(); }
            std::vector<std::string> right;
            if (input[i + 1U] == "{") {
                std::size_t depth = 0U;
                do { right.push_back(input[i + 1U]); ++i; if (input[i] == "{") ++depth; else if (input[i] == "}") --depth; } while (i + 1U < input.size() && depth != 0U);
                --i;
            } else right.push_back(input[++i]);
            std::vector<std::string> call{":" + (def.id.empty() ? def.name : def.id), "("};
            call.insert(call.end(), left.begin(), left.end()); call.push_back(",");
            call.insert(call.end(), right.begin(), right.end()); call.push_back(")");
            normalized.insert(normalized.end(), call.begin(), call.end());
        } else normalized.push_back(input[i]);
    }
    std::vector<std::string> out;
    for (std::size_t i = 0U; i < normalized.size();) {
        if (normalized[i].size() > 1U && normalized[i][0] == ':') {
            const auto found = macros.find(normalized[i].substr(1U));
            if (found != macros.end() && i + 1U < normalized.size() && normalized[i + 1U] == "(") {
                std::vector<std::vector<std::string>> args(1U);
                std::size_t j = i + 2U; int depth = 0;
                for (; j < normalized.size(); ++j) {
                    if (normalized[j] == "(" || normalized[j] == "{") { ++depth; args.back().push_back(normalized[j]); }
                    else if (normalized[j] == ")" && depth == 0) break;
                    else if ((normalized[j] == ")" || normalized[j] == "}") && depth > 0) { --depth; args.back().push_back(normalized[j]); }
                    else if (normalized[j] == "," && depth == 0) args.emplace_back();
                    else args.back().push_back(normalized[j]);
                }
                if (j == normalized.size()) throw std::invalid_argument("unterminated macro call");
                if (args.size() == 1U && args.front().empty()) args.clear();
                auto expanded = expandInvocation(found->second, args, macros, stack);
                out.push_back("{"); out.insert(out.end(), expanded.begin(), expanded.end()); out.push_back("}");
                i = j + 1U; continue;
            }
        }
        out.push_back(normalized[i++]);
    }
    return out;
}

SatpLibrary parseDefinitions(const std::vector<std::string>& tokens) {
    SatpLibrary library;
    for (std::size_t i = 0; i < tokens.size();) {
        if (tokens[i] == "@import" || tokens[i] == "import") { i += 2U; if (i < tokens.size() && tokens[i] == ";") ++i; continue; }
        if (tokens[i].empty() || tokens[i][0] != ':') { ++i; continue; }
        SatpMacroDef def;
        std::size_t j = i;
        while (j < tokens.size() && tokens[j] != "(" && tokens[j] != ":=") {
            if (tokens[j].size() > 1U && tokens[j][0] == ':') {
                const std::string v = tokens[j].substr(1U);
                if (std::all_of(v.begin(), v.end(), [](unsigned char c){return std::isdigit(c)!=0;})) def.id = v;
                else def.name = v;
            }
            ++j;
        }
        if (j >= tokens.size() || tokens[j] != "(") throw std::invalid_argument("macro requires parameter list");
        ++j;
        while (j < tokens.size() && tokens[j] != ")") { if (tokens[j] != ",") def.parameters.push_back(tokens[j]); ++j; }
        if (j >= tokens.size() || ++j >= tokens.size() || tokens[j] != ":=") throw std::invalid_argument("malformed macro definition");
        ++j;
        std::size_t bodyStart = j;
        int braces = 0;
        for (; j < tokens.size(); ++j) {
            if (tokens[j] == "{") ++braces;
            else if (tokens[j] == "}") --braces;
            else if (tokens[j] == ";" && braces <= 0) break;
        }
        if (j == tokens.size()) throw std::invalid_argument("macro definition missing semicolon");
        for (std::size_t k = bodyStart; k < j; ++k) { if (!def.body.empty()) def.body += ' '; def.body += tokens[k]; }
        if (def.id.empty() && def.name.empty()) throw std::invalid_argument("macro requires ID or name");
        if (!def.id.empty() && parseSize(def.id) < 10U) throw std::invalid_argument("custom macro IDs :0..:9 are reserved");
        if (!def.name.empty() && std::all_of(def.name.begin(), def.name.end(), [](unsigned char c) { return std::isdigit(c) != 0; }))
            throw std::invalid_argument("macro name cannot be numeric");
        std::set<std::string> parameterSet;
        for (const std::string& parameter : def.parameters)
            if (parameter.empty() || !parameterSet.insert(parameter).second)
                throw std::invalid_argument("empty or duplicate macro parameter");
        for (const SatpMacroDef& existing : library.definitions) {
            if ((!def.id.empty() && (existing.id == def.id || existing.name == def.id)) ||
                (!def.name.empty() && (existing.name == def.name || existing.id == def.name)))
                throw std::invalid_argument("duplicate SATP macro identifier");
        }

        // Retain the parsed rule: macro lookup, expansion, and serialization all
        // depend on this definition being present in the returned library.
        library.definitions.push_back(std::move(def));
        i = j + 1U;
    }
    return library;
}


struct Parser {
    std::vector<std::string> tokens;
    std::size_t pos{};
    std::size_t declaredVars{};
    bool hasDeclaredVars{};
    std::uint64_t radix{2U};
    SatpFormula formula;
    std::set<int> declaredOps;
    std::set<int> usedOps;
    std::set<std::string> declaredMacros;

    const std::string& peek() const {
        static const std::string empty;
        return pos < tokens.size() ? tokens[pos] : empty;
    }
    std::string take() {
        if (pos >= tokens.size()) throw std::invalid_argument("unexpected end of SATP");
        return tokens[pos++];
    }
    std::size_t append(SatpNode node) {
        formula.nodes.push_back(std::move(node));
        return formula.nodes.size() - 1U;
    }
    void mark(SatpOp op) {
        usedOps.insert(static_cast<int>(op));
    }
    std::size_t parseAtom() {
        const std::string token = take();
        if (token == "{") {
            const std::size_t inside = parseExpr("}");
            if (take() != "}") throw std::invalid_argument("missing brace");
            return inside;
        }
        if (!token.empty() && token.front() == ':') {
            const SatpOp op = parseOp(token);
            mark(op);
            if (op == SatpOp::True || op == SatpOp::False)
                return append(boolNode(op == SatpOp::True));
            if (op == SatpOp::Not) {
                SatpNode node; node.kind = Kind::Gate; node.op = op;
                if (peek() == "{") { take(); node.children.push_back(parseExpr("}"));
                    if (take() != "}") throw std::invalid_argument("missing NOT brace"); }
                else node.children.push_back(parseAtom());
                return append(std::move(node));
            }
            if (op == SatpOp::Exists || op == SatpOp::Forall) {
                std::vector<std::size_t> variables;
                const bool paren = peek() == "(";
                if (paren) take();
                do {
                    const std::string variableToken = take();
                    if (variableToken == ",") continue;
                    const std::size_t v = parseSize(variableToken);
                    if (v == 0U || (hasDeclaredVars && v > declaredVars))
                        throw std::invalid_argument("quantified variable out of range");
                    variables.push_back(v - 1U);
                    if (!paren) break;
                } while (peek() != ")" && !peek().empty());
                if (paren && take() != ")") throw std::invalid_argument("missing quantifier )");
                if (variables.empty()) throw std::invalid_argument("empty quantifier binding");
                std::set<std::size_t> unique(variables.begin(), variables.end());
                if (unique.size() != variables.size()) throw std::invalid_argument("duplicate bound variable");
                if (take() != "{") throw std::invalid_argument("quantifier requires braced body");
                const std::size_t body = parseExpr("}");
                if (take() != "}") throw std::invalid_argument("missing quantifier brace");
                SatpNode node; node.kind = Kind::Quantifier; node.op = op;
                node.boundVars = std::move(variables); node.children = {body};
                return append(std::move(node));
            }
            throw std::invalid_argument("binary operator must be infix");
        }
        const std::size_t dot = token.find('.');
        if (dot == std::string::npos || token.find('.', dot + 1U) != std::string::npos)
            throw std::invalid_argument("expected variable.state atom");
        const std::size_t variable = parseSize(std::string_view(token).substr(0U, dot));
        const std::size_t state = parseSize(std::string_view(token).substr(dot + 1U));
        if (variable == 0U || (hasDeclaredVars && variable > declaredVars) || state >= radix)
            throw std::invalid_argument("literal variable/state out of range");
        SatpNode node; node.kind = Kind::Literal; node.var = variable - 1U;
        node.state = static_cast<std::uint64_t>(state);
        return append(std::move(node));
    }
    std::size_t parseExpr(const std::string& stop) {
        std::vector<std::size_t> values{parseAtom()};
        std::vector<SatpOp> ops;
        while (pos < tokens.size() && peek() != stop && !peek().empty() && peek()[0] == ':') {
            const SatpOp op = parseOp(take());
            if (isPrefix(op)) throw std::invalid_argument("prefix operator in infix position");
            mark(op); ops.push_back(op); values.push_back(parseAtom());
        }
        for (std::size_t i = 0; i < ops.size(); ++i) {
            if ((ops[i] == SatpOp::Iff || ops[i] == SatpOp::Implies) &&
                ((i > 0U && ops[i - 1U] == ops[i]) ||
                 (i + 1U < ops.size() && ops[i + 1U] == ops[i])))
                throw std::invalid_argument("IFF/IMPLIES are non-associative");
        }
        const auto precedence = [](SatpOp op) {
            switch (op) {
            case SatpOp::And: case SatpOp::Nand: return 5;
            case SatpOp::Xor: return 4;
            case SatpOp::Or: case SatpOp::Nor: return 3;
            case SatpOp::Implies: return 2;
            case SatpOp::Iff: return 1;
            default: return 0;
            }
        };
        for (int level = 5; level > 0; --level) {
            std::size_t j = 0U;
            while (j < ops.size()) {
                if (precedence(ops[j]) != level) { ++j; continue; }
                const SatpOp op = ops[j];
                if (op == SatpOp::Iff || op == SatpOp::Implies) {
                    SatpNode n; n.kind = Kind::Gate; n.op = op; n.children = {values[j], values[j + 1U]};
                    values[j] = append(std::move(n));
                    values.erase(values.begin() + static_cast<std::ptrdiff_t>(j + 1U));
                    ops.erase(ops.begin() + static_cast<std::ptrdiff_t>(j));
                    continue;
                }
                std::size_t end = j + 1U;
                if (op == SatpOp::Nand || op == SatpOp::Nor)
                    while (end < ops.size() && ops[end] == op) ++end;
                SatpNode n; n.kind = Kind::Gate; n.op = op;
                n.children.insert(n.children.end(), values.begin() + static_cast<std::ptrdiff_t>(j),
                                  values.begin() + static_cast<std::ptrdiff_t>(end + 1U));
                values[j] = append(std::move(n));
                values.erase(values.begin() + static_cast<std::ptrdiff_t>(j + 1U),
                             values.begin() + static_cast<std::ptrdiff_t>(end + 1U));
                ops.erase(ops.begin() + static_cast<std::ptrdiff_t>(j),
                          ops.begin() + static_cast<std::ptrdiff_t>(end));
            }
        }
        if (!ops.empty() || values.size() != 1U) throw std::invalid_argument("malformed expression");
        return values.front();
    }
};

bool evalNode(const SatpFormula& f, std::size_t id, const DigitAssignment& a,
              std::vector<std::optional<std::uint64_t>>& env) {
    const SatpNode& n = f.nodes[id];
    if (n.kind == Kind::Constant) return n.value;
    if (n.kind == Kind::Literal) return env[n.var].value_or(a[n.var]) == n.state;
    if (n.kind == Kind::Quantifier) {
        const auto visit = [&](auto&& self, std::size_t index) -> bool {
            if (index == n.boundVars.size()) return evalNode(f, n.children[0], a, env);
            const std::size_t var = n.boundVars[index];
            const auto previous = env[var];
            bool aggregate = n.op == SatpOp::Forall;
            for (std::uint64_t state = 0U; state < f.radix; ++state) {
                env[var] = state;
                const bool branch = self(self, index + 1U);
                if (n.op == SatpOp::Exists) aggregate = aggregate || branch;
                else aggregate = aggregate && branch;
            }
            env[var] = previous;
            return aggregate;
        };
        return visit(visit, 0U);
    }
    std::vector<bool> args;
    for (const std::size_t child : n.children) args.push_back(evalNode(f, child, a, env));
    switch (n.op) {
    case SatpOp::Not: return !args[0];
    case SatpOp::And: { bool r = true; for (bool x : args) r = r && x; return r; }
    case SatpOp::Or: { bool r = false; for (bool x : args) r = r || x; return r; }
    case SatpOp::Xor: { bool r = false; for (bool x : args) r = r != x; return r; }
    case SatpOp::Nand: { bool r = true; for (bool x : args) r = r && x; return !r; }
    case SatpOp::Nor: { bool r = false; for (bool x : args) r = r || x; return !r; }
    case SatpOp::Iff: return args[0] == args[1];
    case SatpOp::Implies: return !args[0] || args[1];
    default: throw std::invalid_argument("invalid gate");
    }
}

std::size_t appendNode(SatpFormula& f, SatpNode node);
std::size_t appendGateFold(SatpFormula& f, SatpOp op, std::vector<std::size_t> children);

SatpFormula expanded(const SatpFormula& f) {
    SatpFormula out; out.numVars = f.numVars; out.radix = f.radix;
    const auto clone = [&](auto&& self, std::size_t id,
                           std::vector<std::optional<std::uint64_t>>& env) -> std::size_t {
        const SatpNode& src = f.nodes[id];
        if (src.kind == Kind::Literal && env[src.var])
            return appendNode(out, boolNode(*env[src.var] == src.state));
        if (src.kind == Kind::Quantifier) {
            const auto branches = [&](auto&& recur, std::size_t index) -> std::size_t {
                if (index == src.boundVars.size()) return self(self, src.children[0], env);
                const std::size_t var = src.boundVars[index];
                const auto previous = env[var];
                std::vector<std::size_t> children;
                children.reserve(static_cast<std::size_t>(f.radix));
                for (std::uint64_t state = 0U; state < f.radix; ++state) {
                    env[var] = state; children.push_back(recur(recur, index + 1U));
                }
                env[var] = previous;
                return appendGateFold(out, src.op == SatpOp::Exists ? SatpOp::Or : SatpOp::And,
                                      std::move(children));
            };
            return branches(branches, 0U);
        }
        SatpNode node = src;
        node.children.clear();
        for (const std::size_t child : src.children) node.children.push_back(self(self, child, env));
        if (node.kind == Kind::Gate) return appendGateFold(out, node.op, std::move(node.children));
        return appendNode(out, std::move(node));
    };
    std::vector<std::optional<std::uint64_t>> env(f.numVars);
    for (const std::size_t root : f.expressions) out.expressions.push_back(clone(clone, root, env));
    return out;
}

std::size_t appendNode(SatpFormula& f, SatpNode node) {
    f.nodes.push_back(std::move(node)); return f.nodes.size() - 1U;
}

std::size_t appendGateFold(SatpFormula& f, SatpOp op, std::vector<std::size_t> children) {
    if (op == SatpOp::Not) {
        const SatpNode& c = f.nodes[children[0]];
        if (c.kind == Kind::Constant) return appendNode(f, boolNode(!c.value));
    } else {
        const bool conjunction = op == SatpOp::And || op == SatpOp::Nand;
        const bool disjunction = op == SatpOp::Or || op == SatpOp::Nor;
        if (conjunction || disjunction) {
            const bool decisive = conjunction ? false : true;
            const bool identity = !decisive;
            std::vector<std::size_t> kept;
            for (const std::size_t child : children) {
                const SatpNode& c = f.nodes[child];
                if (c.kind == Kind::Constant) {
                    if (c.value == decisive) return appendNode(f, boolNode(op == SatpOp::Nand || op == SatpOp::Nor ? !decisive : decisive));
                    if (c.value == identity) continue;
                }
                kept.push_back(child);
            }
            if (kept.empty()) return appendNode(f, boolNode(op == SatpOp::And || op == SatpOp::Nor));
            if (kept.size() == 1U) {
                if (op == SatpOp::Nand || op == SatpOp::Nor) return appendGateFold(f, SatpOp::Not, std::move(kept));
                return kept.front();
            }
            children = std::move(kept);
        } else if (op == SatpOp::Iff || op == SatpOp::Implies) {
            const SatpNode& left = f.nodes[children[0]];
            const SatpNode& right = f.nodes[children[1]];
            if (left.kind == Kind::Constant && right.kind == Kind::Constant) {
                const bool value = op == SatpOp::Iff ? left.value == right.value : (!left.value || right.value);
                return appendNode(f, boolNode(value));
            }
            if (left.kind == Kind::Constant) {
                if (op == SatpOp::Implies) return left.value ? children[1] : appendNode(f, boolNode(true));
                return left.value ? children[1] : appendGateFold(f, SatpOp::Not, {children[1]});
            }
            if (right.kind == Kind::Constant) {
                if (op == SatpOp::Implies) return right.value ? appendNode(f, boolNode(true)) : appendGateFold(f, SatpOp::Not, {children[0]});
                return right.value ? children[0] : appendGateFold(f, SatpOp::Not, {children[0]});
            }
        } else {
            bool parity = false;
            std::vector<std::size_t> kept;
            for (const std::size_t child : children) {
                const SatpNode& c = f.nodes[child];
                if (c.kind == Kind::Constant) parity = parity != c.value;
                else kept.push_back(child);
            }
            if (kept.empty()) return appendNode(f, boolNode(parity));
            if (kept.size() == 1U) return parity ? appendGateFold(f, SatpOp::Not, std::move(kept)) : kept.front();
            children = std::move(kept);
            if (parity) {
                SatpNode xorNode; xorNode.kind = Kind::Gate; xorNode.op = SatpOp::Xor;
                xorNode.children = std::move(children);
                const std::size_t inner = appendNode(f, std::move(xorNode));
                return appendGateFold(f, SatpOp::Not, {inner});
            }
        }
    }
    SatpNode node; node.kind = Kind::Gate; node.op = op; node.children = std::move(children);
    return appendNode(f, std::move(node));
}

} // namespace

CompSATInstance parseDimacsCnf(std::istream& input) {
    const auto tokens = tokenize(input, true);
    if (tokens.size() < 4U || tokens[0] != "p" || tokens[1] != "cnf")
        throw std::invalid_argument("invalid DIMACS header");
    CompSATInstance cnf;
    cnf.numVars = parseSize(tokens[2]);
    const std::size_t clauseCount = parseSize(tokens[3]);
    CompClause clause;
    for (std::size_t i = 4U; i < tokens.size(); ++i) {
        std::size_t used = 0U;
        long long literal = 0;
        try { literal = std::stoll(tokens[i], &used); }
        catch (...) { throw std::invalid_argument("invalid DIMACS literal"); }
        if (used != tokens[i].size()) throw std::invalid_argument("invalid DIMACS literal");
        if (literal == 0) { cnf.clauses.push_back(std::move(clause)); clause.clear(); continue; }
        if (literal == std::numeric_limits<long long>::min())
            throw std::invalid_argument("DIMACS literal overflow");
        const auto magnitude = static_cast<unsigned long long>(literal < 0 ? -literal : literal);
        if (magnitude > cnf.numVars) throw std::invalid_argument("DIMACS variable out of range");
        clause.push_back({static_cast<std::size_t>(magnitude - 1U), literal > 0});
    }
    if (!clause.empty() || cnf.clauses.size() != clauseCount)
        throw std::invalid_argument("DIMACS clause count mismatch");
    return cnf;
}
CompSATInstance parseDimacsCnf(const std::string& text) {
    std::istringstream input(text); return parseDimacsCnf(input);
}

void loadImportedLibrary(const std::filesystem::path& path, SatpLibrary& library,
                         std::set<std::filesystem::path>& active) {
    const auto canonical = std::filesystem::weakly_canonical(path);
    if (!active.insert(canonical).second) throw std::invalid_argument("circular SATP library import");
    std::ifstream file(canonical);
    if (!file) throw std::invalid_argument("cannot open SATP import: " + canonical.string());
    const auto tokens = tokenize(file);
    for (std::size_t i = 0U; i < tokens.size(); ++i) {
        if (tokens[i] != "@import" && tokens[i] != "import") continue;
        if (i + 1U >= tokens.size()) throw std::invalid_argument("import requires a path");
        std::string name = tokens[++i];
        if (name.size() >= 2U && name.front() == '"' && name.back() == '"') name = name.substr(1U, name.size() - 2U);
        loadImportedLibrary(canonical.parent_path() / name, library, active);
    }
    SatpLibrary parsed = parseDefinitions(tokens);
    library.definitions.insert(library.definitions.end(), parsed.definitions.begin(), parsed.definitions.end());
    active.erase(canonical);
}

// Parse SATP text and its optional imported/inline library context into a validated AST.
// Inputs are source text, an initial library, a base directory, and active imports;
// the output is a formula, while malformed input raises std::invalid_argument.
SatpFormula parseSatpText(const std::string& text, SatpLibrary initialLibrary,
                          const std::filesystem::path& baseDir,
                          std::set<std::filesystem::path>& active) {
    std::istringstream source(text);
    std::vector<std::string> raw = tokenize(source);
    SatpLibrary library = std::move(initialLibrary);
    std::vector<std::string> formulaTokens;
    std::size_t i = 0U;
    while (i < raw.size()) {
        if (raw[i] != "[") { formulaTokens.push_back(raw[i++]); continue; }
        ++i;
        std::vector<std::string> rules;
        for (; i < raw.size() && raw[i] != "]"; ++i) rules.push_back(raw[i]);
        if (i == raw.size()) throw std::invalid_argument("unterminated SATP rule block");
        ++i;
        for (std::size_t r = 0U; r < rules.size(); ++r) {
            if (rules[r] != "@import" && rules[r] != "import") continue;
            if (r + 1U >= rules.size()) throw std::invalid_argument("import requires a path");
            std::string importPath = rules[++r];
            if (importPath.size() >= 2U && importPath.front() == '"' && importPath.back() == '"') importPath = importPath.substr(1U, importPath.size() - 2U);
            const std::filesystem::path resolved = baseDir / importPath;
            loadImportedLibrary(resolved, library, active);
            if (r + 1U < rules.size() && rules[r + 1U] == ";") ++r;
        }
        SatpLibrary local = parseDefinitions(rules);
        library.definitions.insert(library.definitions.end(), local.definitions.begin(), local.definitions.end());
    }
    MacroMap macroMap;
    for (const SatpMacroDef& def : library.definitions) {
        if (!def.id.empty() && !macroMap.emplace(def.id, def).second)
            throw std::invalid_argument("duplicate SATP macro identifier");
        if (!def.name.empty() && !macroMap.emplace(def.name, def).second)
            throw std::invalid_argument("duplicate SATP macro identifier");
    }
    // Reject cycles in the definition graph even when a cyclic rule is only
    // declared in the header and never expanded by this particular formula.
    std::set<std::string> checkedMacros;
    std::set<std::string> activeMacros;
    const auto checkMacroCycles = [&](auto&& self, const SatpMacroDef& def) -> void {
        const std::string key = !def.id.empty() ? def.id : def.name;
        if (activeMacros.count(key) != 0U)
            throw std::invalid_argument("recursive SATP macro expansion");
        if (!checkedMacros.insert(key).second) return;
        activeMacros.insert(key);
        std::istringstream bodyInput(def.body);
        for (const std::string& token : tokenize(bodyInput)) {
            if (token.size() <= 1U || token.front() != ':') continue;
            const auto found = macroMap.find(token.substr(1U));
            if (found != macroMap.end()) self(self, found->second);
        }
        activeMacros.erase(key);
    };
    for (const SatpMacroDef& def : library.definitions) checkMacroCycles(checkMacroCycles, def);
    std::set<std::string> referencedMacros;
    std::size_t rawBodyStart = 0U;
    if (formulaTokens.size() >= 2U && formulaTokens[0] == "p" && formulaTokens[1] == "satp") {
        rawBodyStart = 3U;
        if (rawBodyStart < formulaTokens.size() && formulaTokens[rawBodyStart] == "q") rawBodyStart += 2U;
        else if (rawBodyStart < formulaTokens.size() && formulaTokens[rawBodyStart] != "ops") ++rawBodyStart;
        if (rawBodyStart < formulaTokens.size() && formulaTokens[rawBodyStart] == "ops") ++rawBodyStart;
        while (rawBodyStart < formulaTokens.size() && !formulaTokens[rawBodyStart].empty() &&
               formulaTokens[rawBodyStart].front() == ':' &&
               !(rawBodyStart + 1U < formulaTokens.size() && formulaTokens[rawBodyStart + 1U] == "(" &&
                 macroMap.count(formulaTokens[rawBodyStart].substr(1U)) != 0U) &&
               (!isBooleanConstantToken(formulaTokens[rawBodyStart]) ||
                isBooleanHeaderDeclaration(formulaTokens, rawBodyStart))) ++rawBodyStart;
        if (rawBodyStart < formulaTokens.size() &&
            (formulaTokens[rawBodyStart] == "body" || formulaTokens[rawBodyStart] == "clauses")) ++rawBodyStart;
    }
    std::vector<std::string> pendingMacroReferences;
    for (std::size_t j = rawBodyStart; j < formulaTokens.size(); ++j) {
        const std::string& token = formulaTokens[j];
        if (token.size() > 1U && token.front() == ':' && macroMap.count(token.substr(1U)) != 0U)
            pendingMacroReferences.push_back(token.substr(1U));
    }
    while (!pendingMacroReferences.empty()) {
        const std::string key = std::move(pendingMacroReferences.back());
        pendingMacroReferences.pop_back();
        if (!referencedMacros.insert(key).second) continue;
        std::istringstream bodyInput(macroMap.at(key).body);
        for (const std::string& token : tokenize(bodyInput))
            if (token.size() > 1U && token.front() == ':' && macroMap.count(token.substr(1U)) != 0U)
                pendingMacroReferences.push_back(token.substr(1U));
    }
    // `ops` describes operators referenced by the formula source, not the
    // implementation details introduced by expanding a declared macro. Keep
    // this set from the unexpanded body: Parser::usedOps is necessarily built
    // from the expanded AST and would incorrectly require every built-in in
    // each macro body to be repeated in the caller's header.
    std::set<int> sourceOps;
    for (std::size_t j = rawBodyStart; j < formulaTokens.size(); ++j) {
        const std::string& token = formulaTokens[j];
        if (token.size() <= 1U || token.front() != ':' ||
            macroMap.count(token.substr(1U)) != 0U ||
            isBooleanConstantToken(token))
            continue;
        sourceOps.insert(static_cast<int>(parseOp(token)));
    }
    std::vector<std::string> macroStack;
    Parser parser;
    parser.tokens = expandTokens(formulaTokens, macroMap, macroStack);
    if (parser.tokens.empty()) throw std::invalid_argument("empty SATP input");
    const bool hasHeader = parser.tokens.size() >= 2U && parser.tokens[0] == "p" && parser.tokens[1] == "satp";
    bool hasOpsDeclarations = false;
    if (hasHeader) {
        parser.pos = 2U;
        parser.declaredVars = parseSize(parser.take());
        parser.hasDeclaredVars = true;
        if (parser.peek() == "q") { parser.take(); parser.radix = parseRadix(parser.take()); }
        else if (parser.peek() == "ops") { /* default radix two */ }
        else { parser.radix = parseRadix(parser.take()); }
        if (parser.take() != "ops") throw std::invalid_argument("SATP header missing ops");
        // Enable declaration checks only when at least one operator is listed;
        // a bare `ops` header is accepted with unspecified operator declarations.
        hasOpsDeclarations = !parser.peek().empty() && parser.peek().front() == ':' &&
            (!isBooleanConstantToken(parser.peek()) ||
             isBooleanHeaderDeclaration(parser.tokens, parser.pos));
        while (!parser.peek().empty() && parser.peek().front() == ':' &&
               !(parser.pos + 1U < parser.tokens.size() && parser.tokens[parser.pos + 1U] == "(" &&
                 macroMap.count(parser.peek().substr(1U)) != 0U) &&
               (!isBooleanConstantToken(parser.peek()) ||
                isBooleanHeaderDeclaration(parser.tokens, parser.pos))) {
            const std::string symbol = parser.take().substr(1U);
            const bool numeric = !symbol.empty() && std::all_of(symbol.begin(), symbol.end(), [](unsigned char c){ return std::isdigit(c) != 0; });
            if (macroMap.count(symbol) != 0U) {
                parser.declaredMacros.insert(symbol);
                continue;
            }
            if (numeric && parseSize(symbol) >= 10U) {
                throw std::invalid_argument("unknown custom SATP operator declaration :" + symbol + " (no matching rule definition)");
            }
            if (!numeric) {
                // Names are accepted as aliases for built-ins.
                const SatpOp op = parseOp(":" + symbol);
                if (!parser.declaredOps.insert(static_cast<int>(op)).second) throw std::invalid_argument("duplicate header operator");
                continue;
            }
            const SatpOp op = parseOp(":" + symbol);
            if (!parser.declaredOps.insert(static_cast<int>(op)).second) throw std::invalid_argument("duplicate header operator");
        }
        if (parser.peek() == "body" || parser.peek() == "clauses") parser.take();
    } else {
        parser.pos = 0U;
        for (const std::string& token : parser.tokens) {
            if (token == "end") continue;
            const std::size_t dot = token.find('.');
            if (dot != std::string::npos) {
                const std::size_t var = parseSize(std::string_view(token).substr(0U, dot));
                const std::size_t state = parseSize(std::string_view(token).substr(dot + 1U));
                if (var == 0U) throw std::invalid_argument("variable indices start at 1");
                parser.declaredVars = std::max(parser.declaredVars, var);
                if (state == std::numeric_limits<std::size_t>::max()) throw std::invalid_argument("state overflow");
                parser.radix = std::max(parser.radix, static_cast<std::uint64_t>(state + 1U));
            }
        }
        for (std::size_t i = 0; i + 2U < parser.tokens.size(); ++i) {
            if (parser.tokens[i] == ":7" || parser.tokens[i] == ":8" ||
                parser.tokens[i] == ":exists" || parser.tokens[i] == ":forall") {
                std::size_t j = i + 1U;
                const bool paren = parser.tokens[j] == "(";
                if (paren) ++j;
                while (j < parser.tokens.size() && (!paren || parser.tokens[j] != ")")) {
                    if (parser.tokens[j] == ",") { ++j; continue; }
                    const std::size_t v = parseSize(parser.tokens[j++]);
                    if (v == 0U) throw std::invalid_argument("variable indices start at 1");
                    parser.declaredVars = std::max(parser.declaredVars, v);
                    if (!paren) break;
                }
            }
        }
        parser.hasDeclaredVars = false;
        parser.declaredOps.clear();
        for (const std::string& token : parser.tokens) {
            if (token.size() > 1U && token.front() == ':') {
                const SatpOp op = parseOp(token);
                parser.declaredOps.insert(static_cast<int>(op));
            }
        }
    }
    parser.formula.numVars = parser.declaredVars;
    parser.formula.radix = parser.radix;
    while (parser.peek() != "end") {
        if (parser.peek().empty()) throw std::invalid_argument("missing SATP end marker");
        parser.formula.expressions.push_back(parser.parseExpr("end"));
    }
    if (parser.take() != "end" || parser.pos != parser.tokens.size()) throw std::invalid_argument("missing or trailing SATP end");
    if (parser.formula.expressions.empty()) throw std::invalid_argument("SATP formula has no expressions");
    if (hasHeader) {
        // A bare `ops` header leaves ordinary operator declarations unspecified,
        // but quantifiers must be declared to preserve their binding semantics.
        for (const int op : sourceOps)
            if (parser.declaredOps.count(op) == 0U &&
                (hasOpsDeclarations || op == static_cast<int>(SatpOp::Exists) ||
                 op == static_cast<int>(SatpOp::Forall)))
                throw std::invalid_argument("SATP operator declaration mismatch");
        for (const std::string& key : referencedMacros) {
            const SatpMacroDef& def = macroMap.at(key);
            if ((def.id.empty() || parser.declaredMacros.count(def.id) == 0U) &&
                (def.name.empty() || parser.declaredMacros.count(def.name) == 0U) &&
                hasOpsDeclarations)
                throw std::invalid_argument("custom SATP operator declaration mismatch");
        }
    }
    parser.formula.macros = library.definitions;
    parser.formula.numVars = parser.declaredVars;
    parser.formula.radix = parser.radix;
    validateFormula(parser.formula);
    return parser.formula;
}
SatpFormula parseSatp(std::istream& input) {
    std::ostringstream text; text << input.rdbuf();
    std::set<std::filesystem::path> active;
    return parseSatpText(text.str(), SatpLibrary{}, std::filesystem::current_path(), active);
}
SatpFormula parseSatp(const std::string& text) { std::set<std::filesystem::path> active; return parseSatpText(text, SatpLibrary{}, std::filesystem::current_path(), active); }
SatpFormula parseSatp(const std::string& text, const std::filesystem::path& baseDir) { std::set<std::filesystem::path> active; return parseSatpText(text, SatpLibrary{}, baseDir, active); }
SatpFormula parseSatpFile(const std::filesystem::path& path) {
    std::ifstream input(path); if (!input) throw std::runtime_error("open failed");
    std::ostringstream text; text << input.rdbuf();
    std::set<std::filesystem::path> active;
    return parseSatpText(text.str(), SatpLibrary{}, path.parent_path(), active);
}

SatpLibrary parseSatpLibrary(std::istream& input) {
    const auto tokens = tokenize(input);
    return parseDefinitions(tokens);
}
SatpLibrary parseSatpLibrary(const std::string& text) {
    std::istringstream input(text); return parseSatpLibrary(input);
}
SatpFormula parseSatp(std::istream& input, const SatpLibrary& library) {
    std::ostringstream text; text << input.rdbuf();
    std::set<std::filesystem::path> active;
    return parseSatpText(text.str(), library, std::filesystem::current_path(), active);
}
SatpFormula parseSatp(const std::string& text, const SatpLibrary& library) {
    std::set<std::filesystem::path> active;
    return parseSatpText(text, library, std::filesystem::current_path(), active);
}

bool evaluateSatp(const SatpFormula& formula, const DigitAssignment& assignment) {
    validateFormula(formula);
    if (!isValidAssignment(assignment, formula.numVars, formula.radix))
        throw std::invalid_argument("invalid SATP assignment");
    std::vector<std::optional<std::uint64_t>> env(formula.numVars);
    for (const std::size_t root : formula.expressions)
        if (!evalNode(formula, root, assignment, env)) return false;
    return true;
}
bool evaluateSatp(const SatpFormula& formula, const std::vector<bool>& assignment) {
    if (formula.radix != 2U || assignment.size() != formula.numVars)
        throw std::invalid_argument("Boolean assignment requires radix 2 and matching size");
    DigitAssignment digits; digits.reserve(assignment.size());
    for (const bool value : assignment) digits.push_back(value ? 1U : 0U);
    return evaluateSatp(formula, digits);
}

std::vector<std::size_t> freeVariables(const SatpFormula& formula) {
    validateFormula(formula);
    std::vector<std::size_t> bounds(formula.numVars);
    std::vector<bool> found(formula.numVars);
    const auto walk = [&](auto&& self, std::size_t id) -> void {
        const SatpNode& node = formula.nodes[id];
        if (node.kind == Kind::Literal) { if (bounds[node.var] == 0U) found[node.var] = true; return; }
        if (node.kind == Kind::Quantifier) {
            for (const std::size_t var : node.boundVars) ++bounds[var];
            self(self, node.children[0]);
            for (const std::size_t var : node.boundVars) --bounds[var];
            return;
        }
        for (const std::size_t child : node.children) self(self, child);
    };
    for (const std::size_t root : formula.expressions) walk(walk, root);
    std::vector<std::size_t> result;
    for (std::size_t i = 0; i < found.size(); ++i) if (found[i]) result.push_back(i);
    return result;
}
SatpFormula eliminateQuantifiers(const SatpFormula& formula) {
    validateFormula(formula);
    SatpFormula result = expanded(formula);
    result.numVars = formula.numVars;
    return result;
}

void writeSatp(std::ostream& out, const SatpFormula& formula,
               const SatpFormatOptions& options) {
    validateFormula(formula);
    std::set<int> used;
    const auto collect = [&](auto&& self, std::size_t id) -> void {
        const SatpNode& node = formula.nodes[id];
        if (node.kind == Kind::Gate || node.kind == Kind::Quantifier) used.insert(static_cast<int>(node.op));
        if (node.kind == Kind::Constant) used.insert(static_cast<int>(node.value ? SatpOp::True : SatpOp::False));
        for (const std::size_t child : node.children) self(self, child);
    };
    for (const std::size_t root : formula.expressions) collect(collect, root);
    if (options.emitHeader) {
        out << "p satp " << formula.numVars << ' ' << formula.radix << " ops";
        for (const int op : used) {
            // :10 and :11 are custom macro IDs, never numeric built-ins.
            // Constants therefore need their named aliases in the header.
            if (op == static_cast<int>(SatpOp::True)) out << " :true";
            else if (op == static_cast<int>(SatpOp::False)) out << " :false";
            else out << " :" << op;
        }
        out << " body\n";
    }
    if (options.emitRuleBlock && !formula.macros.empty()) {
        out << "[" << (options.compact ? " " : "\n");
        for (const SatpMacroDef& definition : formula.macros) {
            if (!definition.id.empty()) out << ':' << definition.id << ' ';
            if (!definition.name.empty()) out << ':' << definition.name;
            if (!definition.parameters.empty()) {
                out << '(';
                for (std::size_t i = 0U; i < definition.parameters.size(); ++i) {
                    if (i != 0U) out << ',';
                    out << definition.parameters[i];
                }
                out << ')';
            }
            out << " := " << definition.body << ';' << (options.compact ? " " : "\n");
        }
        out << "]" << (options.compact ? "\n" : "\n");
    }
    const auto opName = [&](SatpOp op) -> std::string {
        if (!options.symbolicOps) return ":" + std::to_string(static_cast<int>(op));
        switch (op) {
        case SatpOp::And: return ":and"; case SatpOp::Or: return ":or";
        case SatpOp::Xor: return ":xor"; case SatpOp::Nand: return ":nand";
        case SatpOp::Nor: return ":nor"; case SatpOp::Iff: return ":iff";
        case SatpOp::Implies: return ":imp"; case SatpOp::Exists: return ":exists";
        case SatpOp::Forall: return ":forall"; case SatpOp::Not: return ":not";
        case SatpOp::True: return ":true"; case SatpOp::False: return ":false";
        }
        throw std::invalid_argument("invalid operator for serialization");
    };
    const auto emit = [&](auto&& self, std::size_t id, std::size_t depth) -> void {
        const SatpNode& n = formula.nodes[id];
        const std::size_t spaces = options.compact ? 0U : depth;
        const std::string indent(spaces, ' ');
        const std::string newline = options.compact ? "" : "\n";
        if (n.kind == Kind::Literal) { out << indent << n.var + 1U << '.' << n.state; return; }
        if (n.kind == Kind::Constant) { out << indent << (n.value ? ":true" : ":false"); return; }
        if (n.kind == Kind::Quantifier) {
            out << indent << opName(n.op) << " (";
            for (std::size_t i = 0; i < n.boundVars.size(); ++i) { if (i != 0U) out << ' '; out << n.boundVars[i] + 1U; }
            out << ") {" << newline; self(self, n.children[0], depth + options.indentSpaces); out << newline << indent << '}'; return;
        }
        if (n.op == SatpOp::Not) { out << indent << opName(n.op) << " {" << newline; self(self, n.children[0], depth + options.indentSpaces); out << newline << indent << '}'; return; }
        out << indent << "{" << newline; self(self, n.children[0], depth + options.indentSpaces);
        for (std::size_t i = 1; i < n.children.size(); ++i) {
            out << ' ' << opName(n.op) << (options.compact ? " " : "\n"); self(self, n.children[i], depth + options.indentSpaces);
        }
        out << newline << indent << '}';
    };
    for (const std::size_t root : formula.expressions) {
        out << "{" << (options.compact ? " " : "\n");
        emit(emit, root, options.indentSpaces);
        out << (options.compact ? " } " : "\n}\n");
    }
    out << "end\n";
    if (!out) throw std::runtime_error("write failure");
}
void writeSatp(std::ostream& out, const SatpFormula& formula, bool includeHeader) {
    SatpFormatOptions options;
    options.emitHeader = includeHeader;
    writeSatp(out, formula, options);
}
std::string serializeSatp(const SatpFormula& formula, bool includeHeader) {
    std::ostringstream out; writeSatp(out, formula, includeHeader); return out.str();
}
std::string serializeSatp(const SatpFormula& formula, const SatpFormatOptions& options) {
    std::ostringstream out; writeSatp(out, formula, options); return out.str();
}
void writeDimacsCnf(std::ostream& out, const CompSATInstance& cnf) {
    if (cnf.baseQ != 2U || !isWellFormed(cnf)) throw std::invalid_argument("invalid Boolean CNF");
    out << "p cnf " << cnf.numVars << ' ' << cnf.clauses.size() << '\n';
    for (const CompClause& clause : cnf.clauses) {
        for (const CompLiteral& lit : clause) out << (lit.polarity ? "" : "-") << lit.varIdx + 1U << ' ';
        out << "0\n";
    }
    if (!out) throw std::runtime_error("write failure");
}
std::string serializeDimacsCnf(const CompSATInstance& cnf) { std::ostringstream out; writeDimacsCnf(out, cnf); return out.str(); }
SatpFormula cnfToSatp(const CompSATInstance& cnf) {
    if (cnf.baseQ != 2U || !isWellFormed(cnf)) throw std::invalid_argument("invalid Boolean CNF");
    SatpFormula formula; formula.numVars = cnf.numVars; formula.radix = 2U;
    for (const CompClause& clause : cnf.clauses) {
        if (clause.empty()) { formula.nodes.push_back(boolNode(false)); formula.expressions.push_back(formula.nodes.size() - 1U); continue; }
        SatpNode gate; gate.kind = Kind::Gate; gate.op = SatpOp::Or;
        for (const CompLiteral& lit : clause) {
            SatpNode atom; atom.kind = Kind::Literal; atom.var = lit.varIdx; atom.state = lit.polarity ? 1U : 0U;
            formula.nodes.push_back(std::move(atom)); gate.children.push_back(formula.nodes.size() - 1U);
        }
        formula.nodes.push_back(std::move(gate)); formula.expressions.push_back(formula.nodes.size() - 1U);
    }
    return formula;
}

namespace {
using Literal = CompLiteral;
Literal negated(Literal lit) { lit.polarity = !lit.polarity; return lit; }
}

CnfLoweringResult satpToCnf(const SatpFormula& formula) {
    const SatpFormula q = eliminateQuantifiers(formula);
    validateFormula(q);
    CnfLoweringResult result;
    result.originalVariables = formula.numVars;
    result.originalNumVars = formula.numVars;
    result.originalRadix = formula.radix;
    result.cnf.baseQ = 2U;
    if (formula.radix == 2U) {
        result.cnf.numVars = formula.numVars;
    } else {
        if (formula.numVars > std::numeric_limits<std::size_t>::max() / static_cast<std::size_t>(formula.radix))
            throw std::overflow_error("one-hot variable count overflow");
        result.cnf.numVars = formula.numVars * static_cast<std::size_t>(formula.radix);
        for (std::size_t var = 0; var < formula.numVars; ++var) {
            CompClause atleast;
            for (std::uint64_t state = 0; state < formula.radix; ++state) {
                const std::size_t index = var * static_cast<std::size_t>(formula.radix) + static_cast<std::size_t>(state);
                atleast.push_back({index, true});
            }
            result.cnf.clauses.push_back(std::move(atleast));
            for (std::uint64_t a = 0; a < formula.radix; ++a)
                for (std::uint64_t b = a + 1U; b < formula.radix; ++b) {
                    const std::size_t ia = var * static_cast<std::size_t>(formula.radix) + static_cast<std::size_t>(a);
                    const std::size_t ib = var * static_cast<std::size_t>(formula.radix) + static_cast<std::size_t>(b);
                    result.cnf.clauses.push_back({{ia, false}, {ib, false}});
                }
        }
    }
    const auto addClause = [&result](CompClause c) { result.cnf.clauses.push_back(std::move(c)); };
    const auto fresh = [&result]() {
        if (result.cnf.numVars == std::numeric_limits<std::size_t>::max()) throw std::overflow_error("CNF variable overflow");
        return result.cnf.numVars++;
    };
    struct Lit { std::size_t var; bool positive; };
    const auto invert = [](Lit lit) { lit.positive = !lit.positive; return lit; };
    const auto encode = [&](auto&& self, std::size_t id) -> Lit {
        const SatpNode& node = q.nodes[id];
        if (node.kind == Kind::Literal) {
            if (formula.radix == 2U) return {node.var, node.state == 1U};
            return {node.var * static_cast<std::size_t>(formula.radix) + static_cast<std::size_t>(node.state), true};
        }
        if (node.kind == Kind::Constant) {
            const std::size_t var = fresh(); addClause({{var, node.value}}); return {var, true};
        }
        if (node.kind == Kind::Quantifier) throw std::logic_error("quantifier expansion failed");
        std::vector<Lit> args; for (const std::size_t child : node.children) args.push_back(self(self, child));
        if (node.op == SatpOp::Not) return invert(args[0]);
        const SatpOp base = node.op == SatpOp::Nand ? SatpOp::And : node.op == SatpOp::Nor ? SatpOp::Or : node.op;
        if (base == SatpOp::And || base == SatpOp::Or || base == SatpOp::Xor) {
            Lit current = args[0];
            for (std::size_t i = 1; i < args.size(); ++i) {
                const Lit output{fresh(), true};
                if (base == SatpOp::And) {
                    addClause({negated({output.var, output.positive}), {current.var,current.positive}});
                    addClause({negated({output.var, output.positive}), {args[i].var,args[i].positive}});
                    addClause({{output.var,output.positive},negated({current.var,current.positive}),negated({args[i].var,args[i].positive})});
                } else if (base == SatpOp::Or) {
                    addClause({{output.var,output.positive},negated({current.var,current.positive})});
                    addClause({{output.var,output.positive},negated({args[i].var,args[i].positive})});
                    addClause({negated({output.var,output.positive}),{current.var,current.positive},{args[i].var,args[i].positive}});
                } else {
                    addClause({negated({output.var,output.positive}),negated({current.var,current.positive}),negated({args[i].var,args[i].positive})});
                    addClause({negated({output.var,output.positive}),{current.var,current.positive},{args[i].var,args[i].positive}});
                    addClause({{output.var,output.positive},negated({current.var,current.positive}),{args[i].var,args[i].positive}});
                    addClause({{output.var,output.positive},{current.var,current.positive},negated({args[i].var,args[i].positive})});
                }
                current = output;
            }
            return node.op == SatpOp::Nand || node.op == SatpOp::Nor ? invert(current) : current;
        }
        const Lit output{fresh(), true}; const Lit left = args[0], right = args[1];
        // CompLiteral aggregate field order is {varIdx, polarity}.
        const Literal l{left.var, left.positive};
        const Literal r{right.var, right.positive};
        const Literal o{output.var, true};
        if (node.op == SatpOp::Implies) {
            addClause({{o.varIdx, true}, {l.varIdx, l.polarity}});
            addClause({{o.varIdx, true}, {r.varIdx, !r.polarity}});
            addClause({{o.varIdx, false}, {l.varIdx, !l.polarity}, {r.varIdx, r.polarity}});
        } else if (node.op == SatpOp::Iff) {
            addClause({{o.varIdx, false}, {l.varIdx, !l.polarity}, {r.varIdx, r.polarity}});
            addClause({{o.varIdx, false}, {l.varIdx, l.polarity}, {r.varIdx, !r.polarity}});
            addClause({{o.varIdx, true}, {l.varIdx, l.polarity}, {r.varIdx, r.polarity}});
            addClause({{o.varIdx, true}, {l.varIdx, !l.polarity}, {r.varIdx, !r.polarity}});
        } else throw std::invalid_argument("invalid gate in CNF lowering");
        return output;
    };
    const auto assertTrue = [&](auto&& self, std::size_t id) -> void {
        const SatpNode& node = q.nodes[id];
        if (node.kind == Kind::Gate && node.op == SatpOp::And) { for (const std::size_t c : node.children) self(self,c); return; }
        if (node.kind == Kind::Constant) { if (!node.value) addClause({}); return; }
        if (node.kind == Kind::Literal) {
            const Lit lit = encode(encode,id); addClause({{lit.var,lit.positive}}); return;
        }
        if (node.kind == Kind::Gate && (node.op == SatpOp::Or || node.op == SatpOp::Nand || node.op == SatpOp::Nor)) {
            if (node.op == SatpOp::Nor) { for (const std::size_t c : node.children) { const Lit l=encode(encode,c); addClause({{l.var,!l.positive}}); } return; }
            CompClause clause;
            for (const std::size_t c : node.children) { const Lit l=encode(encode,c); clause.push_back({l.var,node.op==SatpOp::Nand?!l.positive:l.positive}); }
            addClause(std::move(clause)); return;
        }
        if (node.kind == Kind::Gate && node.op == SatpOp::Xor) {
            std::vector<Lit> args; for (const std::size_t c : node.children) args.push_back(encode(encode,c));
            if (args.size()==2U) { addClause({{args[0].var,args[0].positive},{args[1].var,args[1].positive}}); addClause({{args[0].var,!args[0].positive},{args[1].var,!args[1].positive}}); return; }
            Lit current=args[0];
            for (std::size_t i=1U;i+1U<args.size();++i) {
                const Lit out{fresh(),true};
                addClause({{out.var,false},{current.var,!current.positive},{args[i].var,!args[i].positive}});
                addClause({{out.var,false},{current.var,current.positive},{args[i].var,args[i].positive}});
                addClause({{out.var,true},{current.var,!current.positive},{args[i].var,args[i].positive}});
                addClause({{out.var,true},{current.var,current.positive},{args[i].var,!args[i].positive}}); current=out;
            }
            addClause({{current.var,current.positive},{args.back().var,args.back().positive}});
            addClause({{current.var,!current.positive},{args.back().var,!args.back().positive}}); return;
        }
        if (node.kind == Kind::Gate && node.op == SatpOp::Implies) {
            const Lit a=encode(encode,node.children[0]), b=encode(encode,node.children[1]); addClause({{a.var,!a.positive},{b.var,b.positive}}); return;
        }
        if (node.kind == Kind::Gate && node.op == SatpOp::Iff) {
            const Lit a=encode(encode,node.children[0]), b=encode(encode,node.children[1]);
            addClause({{a.var,!a.positive},{b.var,b.positive}}); addClause({{a.var,a.positive},{b.var,!b.positive}}); return;
        }
        const Lit lit=encode(encode,id); addClause({{lit.var,lit.positive}});
    };
    for (const std::size_t root : q.expressions) assertTrue(assertTrue,root);
    result.numTransitionVars = result.cnf.numVars - (formula.radix == 2U ? formula.numVars : formula.numVars * static_cast<std::size_t>(formula.radix));
    return result;
}

std::vector<std::vector<bool>> CnfLoweringResult::projectSolutionsToOriginalVars(
    const std::vector<std::vector<bool>>& solutions) const {
    if (originalRadix != 2U) throw std::invalid_argument("Boolean projection requires radix 2");
    std::vector<std::vector<bool>> result;
    for (const auto& solution : solutions) {
        if (solution.size() != cnf.numVars) throw std::invalid_argument("solution width mismatch");
        std::vector<bool> projected(solution.begin(), solution.begin() + static_cast<std::ptrdiff_t>(originalVariables));
        if (std::find(result.begin(), result.end(), projected) == result.end()) result.push_back(std::move(projected));
    }
    return result;
}
std::vector<std::vector<bool>> CnfLoweringResult::projectSolutions(
    const std::vector<std::vector<bool>>& solutions) const { return projectSolutionsToOriginalVars(solutions); }
DigitAssignment CnfLoweringResult::decodeAssignment(
    const std::vector<bool>& boolCnfModel) const {
    if (originalRadix < 2U) throw std::invalid_argument("invalid original radix");
    if (boolCnfModel.size() != cnf.numVars)
        throw std::invalid_argument("solution width mismatch");
    DigitAssignment digits(originalVariables);
    if (originalRadix == 2U) {
        if (originalVariables > boolCnfModel.size())
            throw std::invalid_argument("CNF model lacks original variables");
        for (std::size_t i = 0U; i < originalVariables; ++i)
            digits[i] = boolCnfModel[i] ? 1U : 0U;
    } else {
        if (originalVariables > std::numeric_limits<std::size_t>::max() /
                                    static_cast<std::size_t>(originalRadix))
            throw std::overflow_error("one-hot width overflow");
        const std::size_t width = originalVariables *
                                  static_cast<std::size_t>(originalRadix);
        if (width > boolCnfModel.size())
            throw std::invalid_argument("CNF model lacks one-hot variables");
        for (std::size_t i = 0U; i < originalVariables; ++i) {
            std::size_t count = 0U;
            for (std::size_t state = 0U;
                 state < static_cast<std::size_t>(originalRadix); ++state) {
                if (boolCnfModel[i * static_cast<std::size_t>(originalRadix) + state]) {
                    digits[i] = static_cast<std::uint64_t>(state);
                    ++count;
                }
            }
            if (count != 1U)
                throw std::invalid_argument("Boolean model violates exact-one encoding");
        }
    }
    return digits;
}

std::vector<DigitAssignment> CnfLoweringResult::projectToQarySolutions(
    const std::vector<std::vector<bool>>& solutions) const {
    std::vector<DigitAssignment> result;
    for (const auto& solution : solutions) {
        DigitAssignment digits = decodeAssignment(solution);
        if (std::find(result.begin(), result.end(), digits) == result.end())
            result.push_back(std::move(digits));
    }
    return result;
}

SATPlusInstance satpToSATPlusInstance(const SatpFormula& formula) {
    const SatpFormula q = eliminateQuantifiers(formula);
    validateFormula(q);
    SATPlusInstance out; out.numVars = q.numVars; out.baseQ = formula.radix;
    std::vector<FormulaId> roots;
    const auto build = [&](auto&& self, std::size_t id) -> FormulaId {
        const SatpNode& n=q.nodes[id];
        if (n.kind==Kind::Literal) {
            if (n.state > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))
                throw std::overflow_error("state exceeds SAT+ arithmetic range");
            return addVarEqual(out,n.var,static_cast<std::int64_t>(n.state));
        }
        if (n.kind==Kind::Constant) return addBoolConstant(out,n.value);
        if (n.kind==Kind::Quantifier) throw std::logic_error("quantifier expansion failed");
        std::vector<FormulaId> children; for (const std::size_t c:n.children) children.push_back(self(self,c));
        GateOp op=GateOp::Not;
        switch(n.op) { case SatpOp::And:op=GateOp::And;break;case SatpOp::Or:op=GateOp::Or;break;
        case SatpOp::Xor:op=GateOp::Xor;break;case SatpOp::Nand:op=GateOp::Nand;break;case SatpOp::Nor:op=GateOp::Nor;break;
        case SatpOp::Iff:op=GateOp::Iff;break;case SatpOp::Implies:op=GateOp::Implies;break;case SatpOp::Not:op=GateOp::Not;break;
        default: throw std::invalid_argument("invalid SATP gate"); }
        return addGate(out,op,children);
    };
    for (const std::size_t root:q.expressions) roots.push_back(build(build,root));
    out.root=addGate(out,GateOp::And,roots);
    return out;
}

CompSATInstance readDimacsCnfFile(const std::string& path) { std::ifstream in(path); if(!in)throw std::runtime_error("open failed"); return parseDimacsCnf(in); }
SatpFormula readSatpFile(const std::string& path) { std::ifstream in(path); if(!in)throw std::runtime_error("open failed"); return parseSatp(in); }
void writeDimacsCnfFile(const std::string& path,const CompSATInstance& cnf) { std::ofstream out(path); if(!out)throw std::runtime_error("open failed"); writeDimacsCnf(out,cnf); }
void writeSatpFile(const std::string& path,const SatpFormula& formula) { std::ofstream out(path); if(!out)throw std::runtime_error("open failed"); writeSatp(out,formula); }

} // namespace sat_plus
