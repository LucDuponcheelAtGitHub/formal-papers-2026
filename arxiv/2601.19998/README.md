# Total Positivity of Analytic Bases through Symmetric Functions (`arXiv:2601.19998v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified when formalizing Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases through Symmetric Functions* (`main.tex`, `arXiv:2601.19998v1`, submitted `2026-01-27`, updated `2026-01-29`). Each entry below cites the exact compiled source location, describes the discrepancy and its repair, and references a compiling Lean counterexample on canonical carriers satisfying all standing assumptions of the preprint.

---

### 1. Vandermonde determinant sign convention (Eq. (5) vs Theorems 3.1, 3.2, 4.1, 4.2 and Examples 2–3)

- **Source location**: `main.tex`, Section 2, Eq. (5) (lines 175–177), compared against Section 3 Theorem 3.1 (Eq. (9), Eq. (10), lines 241–250; proof step `(6)`, line 270), Theorem 3.2 proof (line 349), Section 4 Theorem 4.2 proof (line 427), Example 2 Eq. (22) (line 489), and Example 3 (line 534).
- **Note**: Eq. (5) defines $V(x_1, \dots, x_n) := \det(x_j^{n-i})_{i,j=1}^n$ (`fallingVandermondeDet`), which satisfies
  $$\det(x_j^{n-i})_{i,j=1}^n = (-1)^{n(n-1)/2} \prod_{1 \le i < j \le n} (x_j - x_i)$$
  (`fallingVandermondeDet_eq` in [`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean)). When $n \equiv 2, 3 \pmod 4$ and $x_1 < \dots < x_n$, this falling-power determinant is negative rather than positive (`fallingVandermondeDet_fin_two_example`), whereas Theorems 3.1 and 3.2, the positivity claims in Sections 3–4, and the product identifications Eq. (22) and line 534 use the rising-power Vandermonde determinant $\prod_{1 \le i < j \le n} (x_j - x_i)$ (`vandermondeDet`). Note that in Eq. (6) itself, the sign $(-1)^{n(n-1)/2}$ cancels between numerator and denominator.
- **Lean counterexample**: `fallingVandermondeDet_fin_two_example` in [`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean) (`fallingVandermondeDet ![1, (2 : ℝ)] = -1`) and `erratum_eq_V_sign_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean) (for the basis `(1, x)` at `x = (1, 2)`, `initialMinor = 1`, while the literal Eq. (9) right-hand side using `fallingVandermondeDet` equals `-1`).
- **Amended formalization**: `vandermondeDet` is used throughout [`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean), [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean), [`CauchyIdentities.lean`](Papers/arxiv_2601_19998/CauchyIdentities.lean), and [`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean), with explicit conversion `fallingVandermondeDet_eq` and falling-power bialternant identity `det_fallingExp_eq_schurEval_mul_fallingVandermondeDet` in [`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean).

---

### 2. Maclaurin convergence radius in Theorem 3.1 and Theorem 3.2

- **Source location**: `main.tex`, Section 3, Theorem 3.1 (lines 239–255) and Theorem 3.2 (lines 343–351).
- **Note**:
  1. Theorem 3.1 states the Maclaurin–Schur expansions Eq. (9) and Eq. (10) assuming only that $\mathbf{f}$ is a system of analytic functions on $I \subseteq \mathbb{R}$ and $x_1 < \dots < x_n$ in $I$. Real analyticity on $I$ (even on all of $\mathbb{R}$) does not guarantee convergence of the Maclaurin series at $x_k \in I$.
  2. Theorem 3.2 states that if $\mathbf{f}$ is analytic on $I \subseteq \mathbb{R}$ and $W_{\mathbf{f}}$ is totally nonnegative, then $\mathbf{f}$ is totally positive on $(0, \infty)$. When $I$ is a proper neighborhood of $0$, $\mathbf{f}$ need not even be nonnegative or convergent outside its Maclaurin convergence ball.
- **Lean counterexamples**:
  - `erratum_thm1_convergence_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean): $f_0(x) = (1 + x^2)^{-1}$ is real analytic on all of $\mathbb{R}$ (`AnalyticOnNhd ℝ (f 0) Set.univ`), yet at $x_1 = 2$, `initialMinor = 1 / 5` while the Maclaurin–Schur series fails to converge (its $(2m)$-th term has absolute value $4^m \ge 1$).
  - `erratum_thm2_domain_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean): $f_0(x) = (1 - x)^{-1}$ is real analytic on $I = (-1, 1)$ with totally nonnegative infinite Wronskian $(k!)_{k \ge 0}$ at $0$, yet $f_0(2) = -1 < 0$, so `f` is not TP on $(0, \infty)$.
- **Amended formalization**:
  - Theorem 3.1 is proved around $0$ (`initialMinor_collocationMatrix_hasSum`, `initialTransposeMinor_collocationMatrix_hasSum`, `initialMinor_collocationMatrix_tsum_of_analyticOn`) and around any center $a$ (`initialMinor_collocationMatrix_hasSum_at`, `initialTransposeMinor_collocationMatrix_hasSum_at`) in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean) under explicit `HasFPowerSeriesOnBall` (or analyticity plus convergence-radius) hypotheses covering the nodes.
  - Theorem 3.2 is proved on $\{y : \mathbb{R} \mid 0 < y \land y \in \mathrm{eball}(0, r)\}$ (`isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian`), on $(0, R)$ (`isTPSystemOn_Ioo_of_isTotallyNonnegRect_infiniteWronskian`), and on $(0, \infty)$ when $r = \top$ (`isTPSystemOn_Ioi_of_isTotallyNonnegRect_infiniteWronskian`) in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean), and around general $a$ (`isTPSystemOn_at_of_isTotallyNonnegRect_infiniteWronskianAt`) in [`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean).

---

### 3. Index and variable-slice mismatch in Corollary 1 (Eq. (13))

- **Source location**: `main.tex`, Section 3, Corollary 1, Eq. (13) (lines 316–320).
- **Note**: Eq. (13) writes
  $$\det M_{\mathbf{f},\mathbf{x}}^t[i-j+1, \dots, i \mid 1, \dots, j] = V(x_1, \dots, x_j) \sum_{\lambda \in \Lambda_{n-j}} A[j, \lambda]\, s_\lambda(x_{i-j+1}, \dots, x_i).$$
  This swaps two parameters compared with Eq. (10) and Eq. (14): the polynomial coefficient minor must be $A[i, \lambda]$ (matching the contiguous functions $p_{i-j+1}, \dots, p_i$ in $M_{\mathbf{p},\mathbf{x}}^t$), and the Schur polynomial must be evaluated at the leading nodes $(x_1, \dots, x_j)$ (matching the Vandermonde prefactor $V(x_1, \dots, x_j)$). It also writes $M_{\mathbf{f},\mathbf{x}}^t$ in place of $M_{\mathbf{p},\mathbf{x}}^t$.
- **Lean counterexample**: `erratum_corollary1_initialtransP_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean) (together with `erratum_corollary1_basis_det_ne_zero` in [`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean) verifying $\det A = 1 \neq 0$): for $n = 2$, the basis $p_1(x) = 1 + x$, $p_2(x) = x$, indices $j = 1, i = 2$, and nodes $x = (1, 2)$, the actual transpose initial minor equals $1$, whereas the literal right-hand side of Eq. (13) evaluates to $3$.
- **Amended formalization**: `initialTransposeMinor_polyBasis_eq_sum` and `initialTransposeMinor_polyBasis_eq_tsum` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean), using `finitePartitionMinor A j i` ($A[i, \lambda]$) and `schurEval μ (leadingNodes x j ...)` ($s_\lambda(x_1, \dots, x_j)$).

---

### 4. Domain restriction in the derivative-system Wronskian equivalence (Section 3, Theorem 3.3)

- **Source location**: `main.tex`, Section 3, third theorem (lines 355–358).
- **Note**: The theorem states that for an analytic system $\mathbf{f}$ on $I \subseteq \mathbb{R}$, $W_{\mathbf{f}}$ (evaluated at $0$) is totally nonnegative if and only if every derivative system $\mathbf{f}_k = (f_1^{(k)}, \dots, f_n^{(k)})$ is totally positive on $I$. Over an arbitrary set $I \subseteq \mathbb{R}$, neither implication holds:
  - *Forward direction*: $W_{\mathbf{f}}$ at $0$ is totally nonnegative does not imply $\mathbf{f}_k$ is TP on domains containing negative points (or points outside the Maclaurin convergence ball).
  - *Converse direction*: total positivity of every $\mathbf{f}_k$ on an interval $I$ not containing $0$ in its closure (inside the expansion ball) does not force total nonnegativity of $W_{\mathbf{f}}$ at $0$.
- **Lean counterexamples**:
  - `erratum_thm3_domain_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean): the polynomial basis $(1, x)$ on $I = \mathbb{R}$ has totally nonnegative infinite Wronskian at $0$, yet `collocationMatrix f ![-2, -1]` has negative entry $-2$.
  - `erratum_thm3_converse_counterexample` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean): $f_0(x) = x - 1$ is real analytic on $I = (1, \infty)$ (indeed on $\mathbb{R}$) and every derivative system $\mathbf{f}_k$ is TP on $(1, \infty)$, yet `(infiniteWronskian f) 0 0 = -1 < 0`.
- **Amended formalization**:
  - Forward implication on $\{y : \mathbb{R} \mid 0 < y \land y \in \mathrm{eball}(0, r)\}$ and $(0, \infty)$: `isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian` and `isTPSystemOn_Ioi_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian` in [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean).
  - Full equivalence on $\{y : \mathbb{R} \mid 0 < y \land y \in \mathrm{eball}(0, r)\}$ ($0 < r$), $(0, R)$ ($0 < R$), $(0, \infty)$ ($r = \top$), and around any center $a$: `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv`, `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioo`, `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi`, and `isTotallyNonnegRect_infiniteWronskianAt_iff_iteratedDeriv` in [`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean).

---

### 5. Value of $(1 - x^2)^{-1}$ at $x = 0$ in Example 3

- **Source location**: `main.tex`, Section 4, Example 3 (line 501).
- **Note**: The text states $f(0) = 0$ for $f(x) = \frac{1}{1 - x^2}$, whereas $f(0) = 1$. The subsequent derivative formula, $F_\lambda$ computation, and Cauchy-type identities Eq. (23) and Eq. (24) use the correct value $f^{(0)}(0) = 1$ (and $0$ only for odd $k$).
- **Lean verification**: `inv_one_sub_sq_zero` in [`CauchyIdentities.lean`](Papers/arxiv_2601_19998/CauchyIdentities.lean) (`((1 - (0 : ℝ) ^ 2)⁻¹ : ℝ) = 1`).
- **Amended formalization**: `iteratedDeriv_inv_one_sub_sq_zero`, `cauchy_even_sub_tsum`, and `cauchy_even_add_tsum` in [`CauchyIdentities.lean`](Papers/arxiv_2601_19998/CauchyIdentities.lean).

## Source & Attribution

- **Title**: *Total Positivity of Analytic Bases through Symmetric Functions*
- **Author(s)**: Pablo Díaz, Esmeralda Mainar
- **Copyright**: Copyright © 2026 Pablo Díaz, Esmeralda Mainar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19998v1 (`arXiv:2601.19998v1`, submitted `2026-01-27`, updated `2026-01-29`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases through Symmetric Functions* (`arXiv:2601.19998v1`, submitted `2026-01-27`, updated `2026-01-29`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2601_19998` and exported via `Papers/arxiv_2601_19998.lean`.

### Conventions & Terminology

- **Total positivity (TP) and strict total positivity (STP)**: Following the paper's terminology (Section 2), a real matrix is *totally positive (TP)* when all its minors are nonnegative and *strictly totally positive (STP)* when all its minors are strictly positive. Accordingly, `IsTPSystemOn` corresponds to `Matrix.IsTotallyNonneg` (`Matrix.IsTotallyNonnegRect` for infinite Wronskians) and `IsSTPSystemOn` corresponds to `Matrix.IsTotallyPositive`.
- **0-based indexing and partitions**: Matrix row/column indices use `Fin n` (0-indexed), and integer partitions are modeled canonically via Mathlib's `YoungDiagram` (`μ.rowLen`, `μ.colLen`, `μ.card`, `μ.betaNumber`).
- **Scope and amended statements**: All definitions, theorems, corollaries, remarks, and explicit examples in Sections 1–4 of the source preprint are formalized. Where literal statements in the source preprint omit convergence-ball or domain restrictions, invert Vandermonde signs, swap transpose indices/arguments, or contain an evaluation typo (specifically in Eq. (5), Theorem 3.1, Corollary 1 Eq. (13), Theorems 3.2–3.3, and Example 3), the formalization records explicit Lean counterexamples and proves the sharp amended statements; see `## Formalization Notes`. In particular, the converse direction of Theorem 3.3 is proved directly from first principles in Lean via small-node Schur limits and a `(m + 3) × (m + 2)` Plücker condensation recursion.

## Module & Section Mapping

| Preprint Section | Source Labels / Topics | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1–2 | Initial minors (Eq. (2)), symmetries, collocation (Eq. (3)), partitions (Eq. (4)), Vandermonde (Eq. (5)), Schur polynomials (Eq. (6)), infinite Wronskian (Eq. (8), Eq. (11)) | [`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean) | `IsSymmetricFn`, `IsAlternatingFn`, `isAlternatingFn_iff_exists_isSymmetricFn_mul`, `collocationMatrix`, `IsTPSystemOn`, `IsSTPSystemOn`, `initialMinor`, `initialTransposeMinor`, `vandermondeDet`, `fallingVandermondeDet`, `PartitionsBounded`, `schurEval`, `det_fallingExp_eq_schurEval_mul_fallingVandermondeDet`, `infinitePartitionMinor`, `finitePartitionMinor`, `partitionFactorialProd`, `infiniteWronskianAt`, `infiniteWronskian` |
| Section 3 (Main expansions & forward criteria) | Theorem 3.1 (Eq. (9), Eq. (10)), center-`a` remark, Corollary 1 (Eq. (12), Eq. (13)), Theorem 3.2, forward Theorem 3.3 | [`InitialMinors.lean`](Papers/arxiv_2601_19998/InitialMinors.lean) | `det_collocationMatrix_hasSum`, `initialMinor_collocationMatrix_hasSum`, `initialTransposeMinor_collocationMatrix_hasSum`, `initialMinor_collocationMatrix_tsum_of_analyticOn`, `boundedYoungDiagrams`, `initialMinor_polyBasis_eq_sum`, `initialTransposeMinor_polyBasis_eq_sum`, `isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian`, `isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian` |
| Section 4 | Scaled systems (Eq. (16)), Theorem 4.1 (Eq. (17), Eq. (19), Eq. (20)), Theorem 4.2, Corollary 2 (Eq. (21)), symmetries, Examples 1–3 (Eq. (22), Eq. (15), Eq. (23), Eq. (24)) | [`CauchyIdentities.lean`](Papers/arxiv_2601_19998/CauchyIdentities.lean) | `scaledSystem`, `derivPartitionProd`, `infinitePartitionMinor_scaledSystem`, `initialMinor_scaledSystem_div_tsum`, `initialTransposeMinor_scaledSystem_div_tsum`, `isTPSystemOn_scaledSystem`, `isTPSystemOn_Ioo_scaledSystem`, `det_collocationMatrix_scaledSystem_div_tsum`, `det_collocationMatrix_scaledSystem_comp_perm`, `det_collocationMatrix_scaledSystem_swap`, `maclaurin_recovery_of_scaledSystem`, `det_cauchy_one_sub`, `cauchy_identity_tsum`, `isTPSystemOn_Ioo_inv_one_sub_mul`, `PartitionsEven`, `cauchy_even_sub_tsum`, `isTPSystemOn_Ioo_inv_one_sub_sq_mul`, `cauchy_even_add_tsum` |
| Section 3 (Converse & center-`a`) & Section 4 (`(-R/a_n, R/a_n)`) | Converse of Theorem 3.3, center-`a` criteria, symmetric-interval specializations, non-vacuity witnesses | [`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean) | `infinitePartitionMinor_nonneg_of_minimal_weight`, `det_submatrix_plucker_three_term`, `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv`, `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioo`, `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi`, `isTPSystemOn_at_of_isTotallyNonnegRect_infiniteWronskianAt`, `isTotallyNonnegRect_infiniteWronskianAt_iff_iteratedDeriv`, `initialMinor_scaledSystem_div_tsum_Ioo`, `det_collocationMatrix_scaledSystem_div_tsum_Ioo`, `benchmark_exp_system_fin_two`, `benchmark_cauchy_system_fin_two` |
| Umbrella | Re-exports all four modules | [`../arxiv_2601_19998.lean`](Papers/arxiv_2601_19998/) | Exports `Papers.arxiv_2601_19998.*` |

## Non-Vacuity Benchmarks

Concrete non-degenerate witnesses verifying joint consistency of the main hypotheses and explicit determinant identities live in:
- `benchmark_linear_basis_fin_two` ([`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean)): explicit `2 × 2` evaluation of initial minor, Wronskian partition minor, factorial product, Schur evaluation, and rising Vandermonde determinant.
- `isSTPSystemOn_exp_mul` ([`Defs.lean`](Papers/arxiv_2601_19998/Defs.lean)) and `benchmark_exp_system_fin_two` ([`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean)): transcendental exponential system `(e^{x}, e^{2x})` satisfying global Maclaurin analyticity (`r = ⊤`), total nonnegativity of its infinite Wronskian via the derivative-system equivalence, and strictly positive collocation determinant.
- `benchmark_cauchy_system_fin_two` ([`WronskianCriterion.lean`](Papers/arxiv_2601_19998/WronskianCriterion.lean)): rational Cauchy system `((1 - x)⁻¹, (1 - 2x)⁻¹)` jointly satisfying `IsTPSystemOn` on `(0, 1/2)` and the rational Cauchy determinant formula (`32 / 63 > 0`).
