# SAT+

**SAT+** is a pure C++20 library for finite-domain ($Q$-ary) satisfiability (`SAT+`), providing the `SATP` I/O format, CNF/AST conversion, and algebraic/spectral components over finite fields ($\mathbb{F}_p$) and Residue Number Systems (RNS). The current code implements exact multi-prime arithmetic, tensor-projector moment computation, and two distinct solution-family approaches. It remains a hand-written implementation—not code extracted or verified from Lean—and depends on an explicitly supplied faithful Boolean-indicator projector for the spectral SAT+ route.

## Current Implementation Status & Remaining Work

### Implemented: exact code-space bounds and RNS/CRT

There is no longer a 64-bit limit on the code-space bound $Q^n$: it is represented by `BigUint`, with a multi-prime RNS plan and exact Garner reconstruction. The feature tests include an unconstrained, multi-solution instance with $n=70$. This removes the former integer-width ceiling; it does not make worst-case family traversal polynomial.

### Implemented: two solution-family paths

- **Projector-based Q-ary families:** `solveTensorProjectorFamiliesRNS` returns `DigitSolutionFamily` cubes. It counts completions of fixed prefixes using the zeroth-moment DP (`dpPrefixMomentModP` / `globalMomentDPModP` in the Lean reference), evaluates the count over enough selected primes, and reconstructs it exactly with RNS/`BigUint`. Zero-count prefixes are pruned. If a prefix count equals $Q^{\text{free}}$, that entire suffix is emitted as one cube; otherwise the traversal branches. Variable order is fixed. `maxFamilies` is an output cap and exceeding it throws `std::length_error`—it does not truncate results. This avoids the $(m_0)^k$ root-tuple matching bottleneck, but it can still visit exponentially many prefixes.
- **Boolean DPLL cube cover:** `solveCompSATFamilies` returns `CompSolutionFamily`, a separate exact Boolean cube-cover implementation and cross-check. It is not the Lean projector-family extraction algorithm and has its own worst-case exponential behavior.

### Projector construction and workspace

The legacy `buildClauseTensorProjectorModP` is unchanged: its clause subset expansion has rank $2^m$ for $m$ clauses and preserves the `maxRank` cap. The opt-in `buildCoalescedClauseTensorProjectorModP` merges identical terms before applying its cap; it may lower rank but can still be exponential. These correspond to Lean's `singleClauseTensorProjector` and `tensorProjectorIntersection`; they do not establish a general polynomial-rank constructor. In the supplied `partSAT.tex`, `lm:TrichotomieZehfussIdempotence` covers restricted regimes only; no general polynomial-rank projector constructor was found in the referenced Lean implementation or `partSAT.tex`.

Tensor-moment storage uses two rolling prefix rows, reuses buffers across primes/calls, and exposes `estimateTensorMomentWorkspaceCells` plus `TensorMomentWorkspaceModP::maxWorkspaceCells`. Exceeding the configured cap reports an explicit error. The cap/estimator counts `uint64_t` payload cells only—not allocator/control overhead or caller-owned projector weights.

### Lean concept → C++ function → status

| Lean concept / scope | C++ function(s) | Status |
|---|---|---|
| `singleClauseTensorProjector`, `tensorProjectorIntersection` | `buildClauseTensorProjectorModP` | **done** (literal rank-$2^m$ construction; rank cap, no general polynomial bound) |
| Coalescing identical clause-projector terms | `buildCoalescedClauseTensorProjectorModP` | **partial** (opt-in reduction; worst-case exponential) |
| `dpPrefixMomentModP`, `globalMomentDPModP` zeroth moment and exact prefix count | `solveTensorProjectorFamiliesRNS` | **partial** (implemented with exact RNS/`BigUint`; prefix search may be $O(Q^n)$) |
| Compact full-subtree representation when all suffixes satisfy | `DigitSolutionFamily`, `solveTensorProjectorFamiliesRNS` | **done** (within the supplied projector's fidelity assumptions and `maxFamilies` cap) |
| Separate Boolean DPLL cube cover | `CompSolutionFamily`, `solveCompSATFamilies` | **done** (independent cross-check; not Lean projector extraction) |
| General SAT+ AST-to-faithful-projector compiler / general polynomial-rank guarantee | — | **not done** |

### Raised implementation caveats

- The family traversal may visit $O(Q^n)$ prefixes. `maxFamilies` bounds emitted cubes, **not** search work; fixed variable order is used, with no dynamic branching heuristic.
- Exact family counts and full-cube inference require the supplied projector to be a faithful Boolean-valued indicator of the SAT+ instance. These conclusions do not apply to arbitrary weighted tensors.
- Coalescing does not prevent exponentially many distinct projector terms; legacy rank remains $2^m$.
- `maxWorkspaceCells` measures `uint64_t` payload cells only. Workspace allocation overhead and caller-owned projector weights are outside that count.
- No sanitizer run has been performed in this environment. Nine test banks currently pass according to the latest build/test state; the documented sanitizer command is provided for users to run locally.

## Remaining work

A general `SATPlusInstance` AST-to-projector compiler and a general polynomial-rank bound remain open. The single-assignment recovery API `solveTensorProjectorRNS` is distinct from the family API and still has root-degree/count constraints. Neither the family traversal nor unrestricted projector construction carries a polynomial-time or polynomial-rank guarantee.

## Finite-Field Architecture & Relation to Lean 4

This repository is a hand-written C++20 implementation of components corresponding to the algebraic algorithm formalized in Lean 4 in [`ThEqRiemann/P_NP`](https://github.com/drecland/ThEqRiemann/tree/master/ThEqRiemann/P_NP) (`P_NP_AlgorithmeImplementation.lean`). The Lean complexity bounds below are formalization results; they are not general complexity guarantees for this C++ implementation, whose projector rank and family traversal may be exponential.

### Lean complexity results and C++ implementation scope
The Lean formalization analyzes a tensor-DP and finite-field pipeline without enumerating all $Q^n$ assignments. In C++, `computeTensorMomentsModP` likewise computes moments without a $Q^n$ table for a caller-supplied rank-$R$ projector. The single-assignment recovery API `solveTensorProjectorRNS` uses that machinery subject to projector, root-degree, and prime constraints; the separate family API may visit $O(Q^n)$ prefixes. These are not a general end-to-end polynomial-time guarantee.

For the corresponding algebraic stages, the Lean pipeline uses word-sized prime fields $\mathbb{F}_p$ and exact integer reconstruction via the Chinese Remainder Theorem (Garner's algorithm):

1. **Tensor-Factored Moment DP (No $Q^n$ Enumeration):** Given a faithful rank-$R$ tensor projector (`TensorRankRProjectorModP`), power-sum
   moments $\sum_x \lambda(x)^k \pmod p$ are computed by dynamic programming in $O(R \cdot n \cdot (M+1) \cdot (Q+M+1))$ field operations—polynomial
   in $(R, n, M, Q)$ and independent of $Q^n$.
2. **Algebraic Root Extraction over $\mathbb{F}_p$:** Newton–Girard identities recover the characteristic polynomial of the solution encodings in $\mathbb{F}_p[X]$,
   and Cantor–Zassenhaus extracts its roots and multiplicities in polynomial time in the degree and $\log p$.
3. **RNS / CRT Reconstruction:** Repeating across enough primes $p_i$ reconstructs canonical integers exactly. In the single-assignment root-recovery path, candidate base-$Q$ codes are recovered subject to its root/count limits; the distinct prefix-family path can traverse exponentially many nodes.

In `P_NP_AlgorithmeImplementation.lean`, this pipeline is formally bounded by:
- $\text{Time} \le 15(L+1)^2 n + 1$ and $\text{Space} \le 5(L+1)^2 n + 1$ (and $\text{Time} \le 16(S+1)^3$, $\text{Space} \le 6(S+1)^3$).

### Fidelity & Differences Compared to the Lean 4 Formalization
The C++20 codebase implements the algebraic pipeline with explicit limitations and engineering differences to keep in mind:

1. **Two Entry Points (`solveTensorProjectorRNS` vs. `solveSATPlus`):**
   - `solveTensorProjectorRNS` is the explicit-projector algebraic path (it does not enumerate the full $Q^n$ space), but its rank and solution-count constraints prevent a general polynomial-time guarantee.
   - `solveSATPlus` and its specified variants do not compile an implicit projector or fall back to exponential enumeration; they reject SAT+ listing requests without the explicit projector route. Use `solveTensorProjectorRNS` with faithful projector data. Its current output is individual assignments, and root recovery has degree/count limits.
2. **Caller-Supplied Tensor Projector:** Just as the Lean complexity theorem relies on explicit structural hypotheses (existence of a faithful low-rank tensor representation), `solveTensorProjectorRNS` expects the caller to provide `TensorRankRProjectorModP`.
3. **Hand-Written C++20 (Not Extracted):** The library is a manual, pointer-free C++20 implementation (using `BigUint`, RNS/Garner, and Cantor–Zassenhaus over word-sized primes) rather than machine-extracted code from Lean; detailed module-by-module correspondences are documented in [Relation to the Lean 4 Formalization](#relation-to-the-lean-4-formalization-theqriemannp_np) below.


### Current Limitation: Projectors and Output Families

The CRT machinery handles code-space bounds larger than `uint64_t`, and `solveTensorProjectorFamiliesRNS` provides a compact prefix-cube family output when supplied a faithful Boolean-indicator projector. This does not provide a projector for arbitrary inputs or guarantee efficient traversal: the family search can visit $O(Q^n)$ prefixes, while `maxFamilies` bounds output size only. General SAT+ AST-to-projector compilation and a general polynomial-rank bound remain open.

## Repository map

All implementation files are ordinary C++ translation units with corresponding public headers; include the project directory when compiling.

| File | Purpose |
|---|---|
| `modular_arith.hpp/.cpp` | Portable overflow-safe modular arithmetic, extended GCD/inverses, deterministic 64-bit primality testing, prime allocation, arbitrary-precision 
`BigUint`, mixed-radix digits, and Garner CRT reconstruction. |
| `poly_mod.hpp/.cpp` | Canonical univariate `PolyMod` polynomials over `Z/pZ`: arithmetic, evaluation, derivative, Euclidean division/GCD, quotient-ring powers, root deflation, 
and Newton–Girard coefficient synthesis. |
| `sat_plus_instance.hpp/.cpp` | Checked little-endian Q-ary codecs; classical `CompSATInstance`; SAT+ arithmetic and formula AST arenas, builders, validation and evaluators; 
conversion from classical CNF. |
| `spectral_solver.hpp/.cpp` | Coordinate transfer operator and modular moments, a rank-R tensor-moment dynamic program, spectral-polynomial construction, split-socle isolation 
and roots with multiplicities. |
| `rns_crt_solver.hpp/.cpp` | Dedicated deterministic multi-prime RNS plan, arbitrary-precision exact bound, Garner reconstruction and tensor-projector recovery pipeline. |
| `sat_plus_solver.hpp/.cpp` | SAT+/CompSAT listing APIs and rank-R tensor-projector recovery; SAT+ listing requires explicit projector data and does not silently enumerate. |
| `sat_plus_io.hpp/.cpp` | DIMACS CNF and SATP parsing/serialization, evaluation, custom-rule libraries/imports, SATP-to-SAT+ conversion, quantifier elimination, and exact Boolean-CNF 
lowering/model projection. |
| `test_rns_crt.cpp` | Deterministic BigUint/Garner, RNS plan, tensor moments/workspace, projector construction, explicit-projector recovery, and no-enumeration contract tests. |
| `test_sat_plus_solver.cpp` | SAT+ and CompSAT listing/API regression tests, including the explicit-projector/no-enumeration contract. |
| `test_sat_plus_io.cpp` | Assertion-based parser, evaluator, serialization, macro/import, quantifier, radix, CNF-lowering, and optional solver-integration regression suite. |

The named APIs in the headers are the public C++ surface. The code uses value types and checked operations; malformed input and invalid dimensions are generally reported as standard exceptions.

## Algorithm outline

### Finite domains and instance evaluation

`DigitAssignment` stores one digit per variable, each in `[0,Q)`. `encodeQAry` uses little-endian encoding, `k = sum(digits[i] * Q^i)`, and `decodeQAry` is its checked inverse. 
In the SAT+ AST, arithmetic and formula nodes live in separate indexed arenas; references point only to earlier nodes. `isWellFormed` checks the radix, root, arities, variable bounds, 
operand types and backward-only references. Arithmetic evaluation uses checked `int64_t` add/subtract/multiply/power (negative exponents are rejected); formula evaluation supports comparisons, 
membership in a finite set, nonzero tests, and gates. `resolventIndicator` evaluates the instance at the assignment decoded from a code and returns `0` or `1`.

Classical CNF uses Boolean literals and clauses. In `evalCompCNFDigits`, a Q-ary digit is Booleanized as `digit != 0`. This bridge is distinct from SATP's `var.state` atoms, which test 
equality to an individual state.

### Modular arithmetic and polynomial stages

`modular_arith` performs addition, subtraction, multiplication and binary powering modulo a 64-bit modulus without overflowing an intermediate product. It also supplies deterministic 
primality decisions for 64-bit values, inverses/Bezout results, prime selection and `BigUint` for products and canonical reconstructions larger than `uint64_t`. `allocateModularPrimes` 
returns ascending distinct odd primes above a bound until their product exceeds the requested target; Garner-table functions reconstruct the unique canonical value modulo that product.

`PolyMod` stores coefficients in ascending degree order, normalized modulo its modulus. It implements polynomial-ring operations and Euclidean algorithms; operations requiring inverses 
need the relevant leading coefficient to be invertible (and the spectral/Newton routines require a prime modulus). `newtonGirardPoly` synthesizes the polynomial from power sums; its 
Newton–Girard recurrence requires `degree < p`, so each recurrence index is invertible in `F_p`. Quotient-ring powering computes powers without constructing a huge unreduced monomial. 
Root extraction first isolates the split square-free part using `gcd(P, X^p-X mod P)`, splits distinct roots deterministically, then repeatedly divides by `(X-root)` to recover multiplicities.

### Transfer operator and spectral pipeline

For a validated CNF or SAT+ instance, `buildTransferOperatorModP(instance, p, localBound)` uses coordinates `z = 0 .. min(p, localBound)-1`. Its `m0Vec[z]` is the instance indicator 
at the corresponding base-Q code (CNF uses the Booleanized digits); `tShift[z] = z mod p`. The order-`k` moment is

`mu_k = sum_z m0Vec[z] * tShift[z]^k (mod p)`.

`computeNewtonSumsModP` takes `mu_0` and the following power sums up to `degree = min(mu_0, operator dimension)`. The pipeline applies Newton–Girard to obtain a spectral polynomial, 
extracts its finite-field roots with multiplicities, and can combine modular information with prime allocation and Garner CRT. The selected coordinate window matters: a bounded 
operator is not, by itself, a claim that its support contains every satisfying code. `solveCompSATSpectral` and `solveSATPlusSpectral` expose this bounded STEP 3–5 pipeline.

The separate `computeTensorMomentsModP` computes moments using local weights and binomial-convolution prefix DP. It does not scan all `Q^n` codes and has cost polynomial in 
the supplied rank, variable count, radix and maximum exponent. Its reusable `TensorMomentWorkspaceModP` has explicit cell-count bounds before prefix/binomial allocation. The caller must supply a correctly dimensioned **faithful** rank-R projector whose diagonal weight is exactly one on satisfying assignments and zero elsewhere (also modulo the selected primes); the library does not yet derive such a decomposition for arbitrary SAT instances.

### What the listing solver actually does

`solveSATPlus` and its specified variants validate inputs and then reject the request with `std::logic_error` when no explicit projector is available; they no longer invoke hidden exponential enumeration or the old $Q^n \le 4096$ path. `solveTensorProjectorRNS` takes caller-supplied faithful rank-R projector data, uses the RNS/CRT module, decodes candidates and certifies them against the SAT+ evaluator. Root recovery currently requires the satisfying-code count to fit the supported Newton degree and be below each selected prime; enumerating a very large solution set remains a separate representation bottleneck.

## SATP format

SATP is a whitespace- and line-break-insensitive formula language. A normal header is:

```text
p satp <variables> <radix> ops <operator declarations...>
<formula expression(s)>
end
```

For example, `p satp 4 14 ops :0 :1` declares four variables over fourteen states. A legacy header may omit the radix (`p satp <variables> ops ...`), 
in which case radix 2 is used. The parser also accepts `q <radix>` in the radix position. An `ops` keyword is required in a header. A bare `ops` leaves 
ordinary operator declarations unspecified; once declarations are listed, operators used directly by the formula must be declared. Quantifiers must be declared. 
Each top-level expression before `end` is conjoined with the others. The headerless parser infers variable/radix bounds from atoms and quantifier bindings where possible; 
explicit headers are clearer and enforce bounds.

### Atoms, operators and grouping

An atom is `variable.state`: variable numbers are **one-based**, state numbers **zero-based**. Thus `4.13` means variable 4 is in state 13, 
and requires radix at least 14. The equivalent multi-state example below demonstrates state labels as decimal integers, not floating-point values:

```text
p satp 4 14 ops :0 :1 :2
{{1.1 :or 2.0 :and 3.2 } :and 4.13}
end
```

Braces `{ ... }` group an expression. Whitespace inside braces is immaterial. The native numeric codes and named forms are:

| Code | Names | Meaning / arity |
|---|---|---|
| `:0` | `:and` | n-ary conjunction; at least 2 operands |
| `:1` | `:or` | n-ary disjunction; at least 2 operands |
| `:2` | `:xor` | n-ary parity/XOR; at least 2 operands |
| `:3` | `:nand` | n-ary NAND; at least 2 operands |
| `:4` | `:nor` | n-ary NOR; at least 2 operands |
| `:5` | `:iff`, `:eq` | binary equivalence |
| `:6` | `:imp`, `:implies` | binary implication |
| `:7` | `:exists` | existential quantifier |
| `:8` | `:forall` | universal quantifier |
| `:9` | `:not` | unary negation |

Binary gate calls use infix form such as `{1.1 :and 2.0}`. `:not` is prefix, e.g. `:not {1.1 :or 2.0}`. Precedence, highest to lowest, is `and`/`nand`, `xor`, `or`/`nor`, 
implication, equivalence. Implication and equivalence are non-associative; add braces to make chaining explicit. Repeated NAND or NOR is parsed as one n-ary gate. `:true` and `:false` 
are named Boolean constants. Numeric `:10` and `:11` are **not** constants: those numbers are available for custom operators.

Quantifiers bind variable IDs and require a braced body:

```text
:forall(1,2) { {1.0 :or 2.1} }
:exists(1) { 1.2 }
```

Bindings must be nonempty, unique, and in range. Quantifier evaluation ranges over all radix values for every bound variable; evaluation can therefore add a factor of `Q^k` for `k` 
bound variables. `eliminateQuantifiers` expands quantifiers, which can likewise grow with the quantified domain.

### Formatting and DIMACS

`serializeSatp`/`writeSatp` support pretty and compact output via `SatpFormatOptions` (`compact`, `symbolicOps`, indentation and header/rule-block controls). 
Compactness changes formatting, not meaning. Both styles retain the `end` marker; serialization round trips are covered by the tests. SATP is not DIMACS syntax: `parseDimacsCnf`/`writeDimacsCnf` 
independently read/write classical `p cnf ...` files, and `cnfToSatp` converts a classical CNF instance into a Boolean-radix SATP formula. DIMACS literals use the standard signed integer 
representation and terminating zero; SATP state atoms do not use that representation.

## Custom operators and rule libraries

Custom operators are macros expanded into ordinary SATP AST expressions before parsing. A definition has the syntax **`:=`** (not a bare equals sign):

```text
[ :10 :imp ($A, $B) := { {:not $A} :or $B };
  :11 :maj3 ($A, $B, $C) :=
    { {$A :and $B} :or {$A :and $C} :or {$B :and $C} };
]
p satp 3 2 ops :9 :1 :10 :11
:imp(1.1, 2.1) :and :maj3(1.1, 2.1, 3.1)
end
```

Definitions go in square brackets. Each rule has an ID, optionally a name, a parenthesized parameter list, `:=`, a template expression and a terminating semicolon. 
Parameters are conventionally written `$A`, `$B`; the implementation substitutes named parameter tokens. IDs `:0`–`:9` are reserved; custom numeric IDs must be at least `:10`.
A name without a numeric ID is also accepted. A custom operation may be used in infix form (`{1.1 :10 2.1}` or `{1.1 :imp 2.1}`) or prefix/function form (`:10(1.1,2.1)` / `:imp(1.1,2.1)`). 
Function syntax supports any nonzero arity. Parentheses and commas delimit arguments. Macro arguments may be braced formula expressions or atoms. The body expands into ordinary built-in nodes; 
nested macro references are allowed subject to cycle checks.

Header declarations name the custom macro used by the source formula, by ID or name. Also declare built-ins explicitly used in the formula source. 
Built-ins used only inside a macro template are implementation details and do not have to be repeated in the caller's `ops` list. Named Boolean constants 
are `:true`/`:false`; they are not custom macro IDs.

A separate rule library can be stored in a `.satplib` (or other text) file containing definitions, for example `rules.satplib`:

```text
:10 :imp ($A, $B) := { {:not $A} :or $B };
:11 :both ($A, $B) := { $A :and $B };
```

Import it from a rule block before the formula, using either supported spelling:

```text
[ @import "rules.satplib"; ]
p satp 2 2 ops :10
{1.1 :10 2.1}
end
```

`import "rules.satplib";` is also accepted. Paths resolve relative to the parser's base directory; an imported library's own imports resolve relative to 
that library. Circular imports are rejected. Imported and inline definitions share a macro namespace, so duplicate identifiers are invalid. For a text buffer with a 
chosen directory use `parseSatp(text, baseDir)`; `parseSatpFile(path)` uses the file's parent directory. C++ callers can load a rule library directly with 
`parseSatpLibrary(streamOrText)` and pass it to `parseSatp(streamOrText, library)`.

The parser validates malformed definitions, duplicate/empty parameters, reserved or unknown custom IDs, duplicate identifiers, missing semicolons, arity mismatches, 
undeclared source operators/custom macro calls, recursive macro expansion/cycles, malformed quantifiers, and atom/header ranges. Imports that cannot be opened and 
circular imports fail with exceptions. Import syntax is intended inside the square-bracket rule block.

## Build and run tests

The project uses standard C++20. The current checkout has nine standalone `test_*.cpp` banks. From the directory containing the sources, compile all implementation units and run each bank:

```sh
SRC="modular_arith.cpp poly_mod.cpp sat_plus_instance.cpp sat_plus_io.cpp sat_plus_solver.cpp spectral_solver.cpp rns_crt_solver.cpp"
for test in test_*.cpp; do
  exe="${test%.cpp}"
  g++ -std=c++20 -O2 -Wall -Wextra -pedantic $SRC "$test" -o "$exe" && "./$exe" || exit 1
done
```

To build and run the banks with AddressSanitizer and UndefinedBehaviorSanitizer (this command is provided for local validation; sanitizer runs have not yet been performed in the current environment):

```sh
SRC="modular_arith.cpp poly_mod.cpp sat_plus_instance.cpp sat_plus_io.cpp sat_plus_solver.cpp spectral_solver.cpp rns_crt_solver.cpp"
for test in test_*.cpp; do
  exe="${test%.cpp}_san"
  g++ -std=c++20 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
    -Wall -Wextra -pedantic $SRC "$test" -o "$exe" && "./$exe" || exit 1
done
```

Alternatively, use the standalone `build.sh`, which compiles and runs every `test_*.cpp` bank and reports a per-bank summary; `Makefile` is also included. The nine banks currently pass according to the latest project test state.

## C++ quick start

This example parses SATP and lowers the formula to a `SATPlusInstance`. SAT+ listing requires explicit faithful projector input; `solveSATPlus` alone intentionally rejects unsupported implicit requests. A concrete projector must be derived/provided for the instance before calling `solveTensorProjectorRNS`.

```cpp
#include "sat_plus_io.hpp"
#include "sat_plus_solver.hpp"

#include <iostream>

int main() {
    const auto formula = sat_plus::parseSatp(R"SATP(
        p satp 2 2 ops :0 :1
        {1.1 :or 2.1}
        end
    )SATP");

    const sat_plus::SATPlusInstance instance =
        sat_plus::satpToSATPlusInstance(formula);
    sat_plus::SolverConfig config;
    // No solveSATPlus call here: it requires a caller-supplied faithful
    // tensor projector, which this generic AST example does not construct.
    (void)instance;
    (void)config;
    std::cout << "SAT+ projector data must be supplied explicitly\n";
}
```

`evaluateSatp` can evaluate a parsed formula directly, while `evalSATPlus` checks a lowered instance. The C++ API also provides `satpToCnf` for exact Boolean-CNF lowering and projection back to Q-ary assignments. This parsing example does not imply that a general AST-to-projector compiler is already available.

## Relation to the Lean 4 Formalization (`ThEqRiemann/P_NP`)

This C++ implementation follows the algorithmic pipeline formalized in Lean 4 in the [ThEqRiemann (`P_NP`)](https://github.com/drecland/ThEqRiemann/tree/master/ThEqRiemann/P_NP) repository, 
centered around [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean).

### Module-to-Lean Correspondence

| C++ Module | Primary Lean Counterpart | Shared Concepts & Key Definitions |
|---|---|---|
| `sat_plus_instance.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Step 1), 
[`P_NP_Definitions.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_Definitions.lean) | `CompSATInstance`, $Q$-ary state encoding/decoding, Boolean CNF and 
SAT+ AST evaluation, `resolventIndicator`. |
| `modular_arith.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Steps 2 & 6), 
[`P_NP_addonsToConclude.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_addonsToConclude.lean) | Modular arithmetic, extended GCD / modular inverses, 
prime allocation, `BigUint` CRT products, Garner mixed-radix reconstruction. |
| `poly_mod.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Steps 4–5), 
[`P_NP_addonsToConclude.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_addonsToConclude.lean) | Normalized modular polynomials, division/GCD, quotient-ring powers, 
Newton–Girard synthesis, linear-root deflation. |
| `spectral_solver.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Steps 3–5), 
[`P_NP_AlgorithmeAddon.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeAddon.lean) | Transfer operator (`buildTransferOperatorModP`), 
moments (`computeMomentOrderK`), Newton sums (`computeNewtonSumsModP`), split-socle isolation, root extraction with multiplicity, and tensor-rank moment DP 
(`TensorRankRProjectorModP` ↔ `FaithfulPolyTensorSATDecomposition_Addon`). |
| `rns_crt_solver.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Steps 6–7) | 
Arbitrary-precision code-space bound, deterministic multi-prime plan, Garner reconstruction and tensor-projector RNS recovery. |
| `sat_plus_solver.hpp/.cpp` | [`P_NP_AlgorithmeImplementation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeImplementation.lean) (Steps 6–7) | 
Explicit-projector entry point, candidate reconstruction and SAT+ verification; no inferred AST projector. |

### Supporting Lean Files

- [`P_NP_AlgorithmeAddon.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_AlgorithmeAddon.lean): Formalizes the faithful polynomial-tensor decomposition
- (`FaithfulPolyTensorSATDecomposition_Addon`), branch compression, and `uniform_poly_tensor_compression_Addon`, corresponding to the caller-supplied `TensorRankRProjectorModP` path in
- `spectral_solver.hpp`.
- [`PvsNP.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/PvsNP.lean): Operator/moment identities and step-cost analysis providing the mathematical background
- for the spectral pipeline.
- [`P_NP_CycleTransformation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_CycleTransformation.lean)
- & [`P_NP_FinalFormalisation.lean`](https://github.com/drecland/ThEqRiemann/blob/master/ThEqRiemann/P_NP/P_NP_FinalFormalisation.lean): Reduced instances, packet generators,
- and high-level formalization statements (`P_eq_NP_iff_exists_cyclicPacketTransform`, `Effective_Standard_P_eq_NP`).

### Proof Scope & Implementation Notes

- **Soundness**: In `P_NP_AlgorithmeImplementation.lean` (Step 7), `reconstructAndVerifyCandidates_sound` and `solveSATComputable_sound` prove that any assignment returned by the
  reconstruction/verification pipeline satisfies the input instance.
- **Tensor-projector hypothesis**: In C++, the tensor-rank recovery path accepts a caller-supplied `TensorRankRProjectorModP` and assumes it is faithful to the instance (matching the
explicit faithfulness and rank-bound fields of `FaithfulPolyTensorSATDecomposition_Addon` in Lean); it does not automatically derive a low-rank projector for arbitrary SAT instances.
- **Completeness / complexity statements**: In the Lean development, completeness and complexity-level statements (`SAT_in_P`, `P_eq_NP_master`) are formulated under explicit
  structural/reduction hypotheses; the C++ codebase implements the concrete algebraic/spectral execution pipeline rather than a verified extraction from Lean.



### Avoiding Exponential Enumeration and Hidden Oracles

A central requirement of the formalization in `P_NP_AlgorithmeImplementation.lean` is that the spectral/algebraic pipeline must **never** 
iterate over the $Q^n$ assignment space and must **never** rely on an unmodeled hidden oracle to obtain moments. The C++ implementation mirrors this architecture directly:

1. **No $Q^n$ Enumeration — Tensor-Rank Moment DP (`computeTensorMomentsModP` ↔ `satMomentFromTensorDP`)**
   - Given a rank-$R$ tensor projector (`TensorRankRProjectorModP`), `computeTensorMomentsModP` (`spectral_solver.cpp`) computes the exact modular moments $S_k \pmod p$ for $k = 0, \dots, M$
     by computing local per-variable $\tau$-moments and combining them through a prefix/binomial-convolution dynamic program across the $n$ variables.
   - Its exact operation count is bounded by `dpMomentTotalOps_poly_bound` in Lean:
     $$R \cdot n \cdot (M + 1) \cdot (Q + M + 1)$$
     which is strictly polynomial in $(R, n, M, Q)$ and completely independent of $Q^n$.
   - In Lean, `satMomentFromTensorDP_eq_exact` establishes that this DP matches the exact algebraic moments, and `satDecision_iff_zero_moment_pos` links satisfiability directly to the
     zeroth moment without enumerating assignments.

2. **No Hidden Oracles — Explicit End-to-End Recovery (`solveTensorProjectorRNS`)**
   - Every stage in `solveTensorProjectorRNS` (`sat_plus_solver.cpp`) is explicit and computable:
     1. Compute modular moments via `computeTensorMomentsModP` for each RNS prime $p_i$.
     2. Synthesize the characteristic/locator polynomial via Newton–Girard (`poly_mod.cpp`).
     3. Extract roots and multiplicities modulo $p_i$ (split-socle isolation and linear-root deflation).
     4. Align residues across primes and lift candidate $Q$-ary codes via Garner mixed-radix CRT (`modular_arith.cpp`).
     5. Decode and directly verify each candidate assignment against the SAT+ instance (`reconstructAndVerifyCandidates_sound`).
   - No external witness oracle or brute-force scan over $Q^n$ is invoked anywhere in this path.

3. **Bounded Local Operator (`buildTransferOperatorModP_no_exp_blowup`) & Reference Fallback**
   - For the direct/bounded transfer-operator path (`buildTransferOperatorModP` / `solveSATPlusSpectral`), the coordinate-vector dimension is explicitly capped at
     $\min(p, \text{localBound})$, preventing exponential memory blowup (`buildTransferOperatorModP_no_exp_blowup`).
   - Note on `solveSATPlus`: SAT+ listing without explicit faithful projector data is rejected; there is no hidden Q^n enumeration fallback. `solveTensorProjectorRNS` is the explicit-projector non-enumerating route, subject to the rank and solution-count limits described above.

### Polynomial Complexity Bounds (from `P_NP_AlgorithmeImplementation.lean`)

At the end of `P_NP_AlgorithmeImplementation.lean` (Steps 8–9), the formalization establishes explicit polynomial time and space bounds for the full pipeline 
(`solveSATComputable_cost_bound_general`, `SAT_Explicit_Constants_Time_Space_Bounds`, and `SAT_Explicit_Numeric_Constants_Master_Corollary`):

- **Tensor DP moment cost (`dpMomentTotalOps_poly_bound`)**:
  $$\text{Ops}_{\text{DP}} \le R \cdot n \cdot (M + 1) \cdot (Q + M + 1)$$
- **Explicit numeric constants (`SAT_Explicit_Numeric_Constants_Master_Corollary`, with $d_{\max} = 2, c_{\max} = 5$)**:
  - In terms of literal size $L = \text{compFormulaLitSize}$ and variable count $n = \text{numVars}$:
    - **Time**: $\le 15 \cdot (L + 1)^2 \cdot n + 1$
    - **Space**: $\le 5 \cdot (L + 1)^2 \cdot n + 1$
  - In terms of problem size $S = \text{SATDecisionProblemClean\_bis.size}$:
    - **Time**: $\le 16 \cdot (S + 1)^3$
    - **Space**: $\le 6 \cdot (S + 1)^3$

These bounds are packaged in the closing synthesis theorems (`SAT_Algorithm_TimeSpace_Master_Synthesis`, `Global_Document_Conclusion_Synthesis`, and `P_eq_NP_Master`). In C++, `computeTensorMomentsModP` implements the tensor-DP stage for a supplied rank-$R$ `TensorRankRProjectorModP`, and `solveTensorProjectorRNS` exposes single-assignment recovery with its degree/count constraints. General projector construction and polynomial-rank guarantees are not implemented; family output is available through `solveTensorProjectorFamiliesRNS`, with the traversal limits described above.


## Pure C++20, Pointer-Free Design & Memory Safety

The entire library is written in **pure standard C++20** with **zero manual memory management**:
- No `new` / `delete`, no `malloc` / `free`.
- No owning raw pointers, and not even heap-allocated smart-pointer graphs (`std::unique_ptr` / `std::shared_ptr`).
- Every data structure uses **RAII value semantics** and standard containers (`std::vector`, `std::string`, `std::array`, `std::optional`, `std::map`, `std::unordered_map`, `std::set`),
  eliminating memory leaks, double frees, and dangling-pointer bugs by construction.
- The test suites use assertion-based regression banks and can be built with `-Wall -Wextra -Wpedantic` and `-fsanitize=address,undefined` (`ASan` + `UBSan`); sanitizer runs have not yet been performed in the current environment.



### How Each Module Achieves Pointer-Free Memory Management

| Module | Data Structures & Ownership Strategy |
|---|---|
| `modular_arith.hpp/.cpp` | `BigUint` stores its limbs directly in a value-owned `std::vector`. Prime tables, Garner tables, and mixed-radix digits are passed and returned 
as `std::vector`, `std::string`, and fixed-size `std::array` lookup tables—no raw pointers anywhere. |
| `poly_mod.hpp/.cpp` | `PolyMod` owns its modular coefficients in a `std::vector`. Potentially absent degrees use `std::optional`, and polynomial division / Newton–Girard / root-finding 
routines return plain value structs and vectors. |
| `sat_plus_instance.hpp/.cpp` | Instead of pointer-based AST trees, arithmetic and formula ASTs are stored in **flat `std::vector` arenas** (`nodes`), with child links represented by typed 
integer indices (`ArithExprId`, `FormulaId`). Clauses and assignments are plain `std::vector`s, guaranteeing contiguous storage and automatic cleanup. |
| `spectral_solver.hpp/.cpp` | Transfer operators, rank-$R$ tensor weights (`TensorRankRProjectorModP`), bounded reusable moment workspaces, modular moments, and extracted roots with multiplicities are all represented 
with nested `std::vector` value types. |
| `rns_crt_solver.hpp/.cpp` | RNS plans, prime channels, Garner tables and exact `BigUint` reconstruction are value-owned vectors and values. |
| `sat_plus_solver.hpp/.cpp` | Solver outputs (`SatPlusSolution`), pinned masks (`MaskSpec`), and candidate buffers use `std::vector`, `std::vector<std::optional<...>>`, 
and `std::vector<bool>`, with zero heap pointers. |
| `sat_plus_io.hpp/.cpp` | Parsed SATP formulas (`SatpFormula`) use the same **vector-arena + index-ID** pattern as `sat_plus_instance`. Macro libraries (`SatpRuleLibrary`), 
operator registries, and cycle checks rely solely on `std::vector`, `std::string`, `std::map`, `std::unordered_map`, `std::set`, `std::optional`, and `std::filesystem::path` / standard I/O streams. |


## Included Test & Build Files

The test suites (`test_*.cpp`) and compilation files have been intentionally kept in the repository so anyone can inspect how each module is verified, 
reproduce the test runs (including the RNS/CRT test bank, explicit-projector contract tests, and `-fsanitize=address,undefined` builds), and see concrete usage examples of the C++ API and SATP I/O format.
