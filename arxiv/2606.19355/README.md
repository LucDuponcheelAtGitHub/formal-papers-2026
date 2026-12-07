# `arxiv-2606.19355` — Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> K. Mahesh Krishna, *Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials*, `arXiv:2606.19355v1` (`CAUCHY.tex`).

## Formalization Notes

Source file: `CAUCHY.tex` (K. Mahesh Krishna, *Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials*, `arXiv:2606.19355v1`).

---

### Note 1: Mixed Left/Right Coefficient Order in Corollary 2.7

1. **Source location and statement (Section 2, Corollary 2.7)**:
   - Corollary 2.7 states:
     > Let $\mathcal{A}$ be a unital C*-algebra. Let
     > $$p(z) = a_0 + a_1 z + \cdots + z^{n-1} a_{n-1} + z^n a_n \in \mathcal{A}[z], \quad a_n \text{ is invertible}.$$
     > Let $u \in \mathcal{A}$ be such that $p(u) = 0$ and $u$ is normal or self-adjoint. Then
     > $$\|u\| < 1 + \max_{0 \leq j \leq n-1} \|a_j a_n^{-1}\| \leq 1 + \|a_n^{-1}\| \max_{0 \leq j \leq n-1} \|a_j\|.$$

2. **Mathematical explanation of the discrepancy**:
   - Following the two right-coefficient results Theorems 2.5 and 2.6 ($p(z) = a_0 + z a_1 + \cdots + z^{n-1} a_{n-1} + z^n a_n$), Corollary 2.7 prints $a_1 z$ (coefficient on the left of $z$) instead of $z a_1$ (coefficient on the right of $z$).
   - When $n = 2$ in the noncommutative C*-algebra $M_2(\mathbb{C})$ (with the $L^2$-operator norm), $a_0 + a_1 u + u^2 a_2 = 0$ does not imply $\|u\| < 1 + \max\{\|a_0 a_2^{-1}\|, \|a_1 a_2^{-1}\|\}$. Explicitly, let
     $$u = \begin{bmatrix} 4 & 0 \\ 0 & 0 \end{bmatrix}, \quad a_0 = 0, \quad a_1 = \begin{bmatrix} -4 & -1 \\ 0 & 0 \end{bmatrix}, \quad a_2 = \begin{bmatrix} 1 & 0 \\ 4 & 1 \end{bmatrix}.$$
     Then $u$ is self-adjoint (hence normal) with $\|u\| = 4$, $a_2$ is invertible with $a_2^{-1} = \begin{bmatrix} 1 & 0 \\ -4 & 1 \end{bmatrix}$, and
     $$a_0 + a_1 u + u^2 a_2 = \begin{bmatrix} -16 & 0 \\ 0 & 0 \end{bmatrix} + \begin{bmatrix} 16 & 0 \\ 0 & 0 \end{bmatrix} = 0,$$
     whereas $a_1 a_2^{-1} = \begin{bmatrix} 0 & -1 \\ 0 & 0 \end{bmatrix}$ has operator norm $1$, giving $1 + \max\{\|a_0 a_2^{-1}\|, \|a_1 a_2^{-1}\|\} = 2 < 4 = \|u\|$.
   - Writing $p(z)$ uniformly with coefficients on the right ($\sum_{j=0}^n z^j a_j$) makes Corollary 2.7 hold for every unital C*-algebra.

3. **Compiling Lean counterexample (`Papers/arxiv_2606_19355/ErrataAndWitnesses.lean`)**:
   - `Papers.arxiv_2606_19355.CStarAlgebra.mixed_right_cauchy_counterexample` constructs $u, a_0, a_1, a_2$ in `Matrix (Fin 2) (Fin 2) ℂ` (equipped with `Matrix.Norms.L2Operator`) and proves `IsSelfAdjoint u`, `IsStarNormal u`, `a 0 + a 1 * u + u ^ 2 * a 2 = 0`, and `¬ (‖u‖ < 1 + (((Finset.range 2).sup fun j ↦ ‖a j * ↑a2⁻¹‖₊ : ℝ≥0) : ℝ))`.

4. **Amended statements (`Papers/arxiv_2606_19355/CauchyBounds.lean`)**:
   - `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_right` and `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_right` establish the bound under the uniform right-coefficient polynomial equation `∑ j ∈ Finset.range (n + 1), u ^ j * a j = 0`.

---

### Note 2: Strict Inequality in Corollary 2.9

1. **Source location and statement (Section 2, Corollary 2.9)**:
   - Corollary 2.9 states:
     > Let $\mathcal{A}$ be a unital Banach algebra. Let
     > $$p(z) = a_0 + a_1 z + \cdots + a_{n-1} z^{n-1} + a_n z^n \in \mathcal{A}[z], \quad a_n \text{ is invertible}.$$
     > Let $u \in \mathcal{A}$ be such that $p(u) = 0$ and $\|u^n\| = \|u\|^n$. Then
     > $$\|u\| < \max\left\{1, \sum_{j=0}^{n-1} \|a_n^{-1} a_j\|\right\} \leq \max\left\{1, \|a_n^{-1}\| \sum_{j=0}^{n-1} \|a_j\|\right\}.$$

2. **Mathematical explanation of the discrepancy**:
   - The preceding monic result Theorem 2.8 concludes with non-strict inequality $\|u\| \leq \max\{1, \sum_{j=0}^{n-1} \|a_j\|\}$ (just as in Section 1, Theorem 1.4 and Corollary 1.5), whereas Corollary 2.9 prints a strict inequality $<$.
   - Equality can hold even on non-scalar self-adjoint $2 \times 2$ complex matrices: for $n = 2$, $u = \begin{bmatrix} 2 & 0 \\ 0 & 0 \end{bmatrix} \in M_2(\mathbb{C})$, $a_0 = 0$, $a_1 = -u$, and $a_2 = I_2$, one has $a_0 + a_1 u + a_2 u^2 = 0$, $\|u^2\| = 4 = \|u\|^2$, and
     $$\|u\| = 2 = \max\{1, \|a_2^{-1} a_0\| + \|a_2^{-1} a_1\|\},$$
     so the strict inequality $\|u\| < 2$ is false.

3. **Compiling Lean counterexample (`Papers/arxiv_2606_19355/ErrataAndWitnesses.lean`)**:
   - `Papers.arxiv_2606_19355.NormedRing.strict_montel_corollary_counterexample` verifies on $u = \mathrm{diag}(2, 0)$ in `Matrix (Fin 2) (Fin 2) ℂ` (`Matrix.Norms.L2Operator`) that `∑ j ∈ Finset.range 3, a j * u ^ j = 0`, `‖u ^ 2‖ = ‖u‖ ^ 2`, `¬ (‖u‖ < max 1 (∑ j ∈ Finset.range 2, ‖↑a2⁻¹ * a j‖))`, and `‖u‖ ≤ max 1 (∑ j ∈ Finset.range 2, ‖↑a2⁻¹ * a j‖)`.

4. **Amended statement (`Papers/arxiv_2606_19355/MontelBounds.lean`)**:
   - `Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_mul_inv_of_left` establishes the non-strict bound `‖u‖ ≤ max 1 (∑ j ∈ Finset.range n, ‖↑an⁻¹ * a j‖) ≤ max 1 (‖↑an⁻¹‖ * ∑ j ∈ Finset.range n, ‖a j‖)`.

---

### Standing-Assumption and Formalization Notes

- In Section 2, the three noncommutative lower bounds (Theorems 2.3, 2.6, and 2.12: `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_left`, `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_right`, and `Papers.arxiv_2606_19355.NormedRing.montel_lower_bound_of_left`) explicitly assume `[Nontrivial A]` (the standard convention excluding the zero ring $\{0\}$, in which $1 / \|u^{-1}\| = 1 / 0 = 0 < 1$ would fail).
- In all five lower-bound theorems (Theorems 1.3, 1.6, 2.3, 2.6, and 2.12), the printed nonvanishing/invertibility of $a_n$ is omitted because only $a_0 \neq 0$ (respectively, invertibility of $a_0$) is used in the reciprocal polynomial reduction, yielding strictly stronger statements.

## Source & Attribution

- **Title**: *Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials*
- **Author**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under the source license)
- **Source**: [arXiv:2606.19355v1](https://arxiv.org/abs/2606.19355v1) (`https://arxiv.org/abs/2606.19355v1`, `arXiv:2606.19355v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including the `.lean` modules under `Papers/arxiv_2606_19355/` and `Papers/arxiv_2606_19355.lean`, as well as `README.md`) is an AI-generated adaptation translating the statements and proofs of `CAUCHY.tex` into Lean 4 and documenting two formalization discrepancies in Section 2 (Corollaries 2.7 and 2.9). No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all 18 compiled mathematical statements (Theorems 1.1–1.6 and 2.1–2.12, including Corollaries 1.2, 1.5, 2.2, 2.4, 2.7, 2.9, and 2.11) in Sections 1 and 2 of `CAUCHY.tex` (Section 3 consists of summary bullets). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, external theorem axioms, or unproven conjectures.

Notes on scope and generality:
- Section 2 normed-algebra statements are proved for any unital `[NormedRing A]` (strictly generalizing complete unital Banach algebras over `ℂ` or `ℝ`, and requiring `[Nontrivial A]` only on the three lower bounds Theorems 2.3, 2.6, and 2.12 where `1 / ‖u⁻¹‖ > 1 / ...` fails in the zero ring).
- The five lower-bound theorems (Theorems 1.3, 1.6, 2.3, 2.6, and 2.12) strictly generalize the printed statements by omitting the unused hypothesis `a_n ≠ 0` (respectively, invertibility of `a_n`).
- Two compiled-source discrepancies in Section 2 (Corollary 2.7 and Corollary 2.9) are amended in `CauchyBounds.lean` and `MontelBounds.lean` and documented with compiling `M₂(ℂ)` counterexamples in `## Formalization Notes` and `ErrataAndWitnesses.lean`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2606_19355.lean`](Papers/arxiv_2606_19355/) | Pure re-export umbrella for all four leaf modules. |
| [`ComplexBounds.lean`](Papers/arxiv_2606_19355/ComplexBounds.lean) | Section 1 classical complex Cauchy and Montel upper and lower bounds (`Papers.arxiv_2606_19355.Complex.*`, bridging Theorem 1.1 to Mathlib's `Polynomial.IsRoot.norm_lt_cauchyBound`). |
| [`CauchyBounds.lean`](Papers/arxiv_2606_19355/CauchyBounds.lean) | Section 2 left- and right-coefficient noncommutative Cauchy upper and lower bounds over `[NormedRing A]` (`Papers.arxiv_2606_19355.NormedRing.*`, via `MulOpposite`) and `[CStarAlgebra A]` (`Papers.arxiv_2606_19355.CStarAlgebra.*`, via `CFC.norm_pow`). |
| [`MontelBounds.lean`](Papers/arxiv_2606_19355/MontelBounds.lean) | Section 2 noncommutative Montel upper bounds (`‖u ^ n‖ = ‖u‖ ^ n` and invertible `u`) and lower bound over `[NormedRing A]` (`Papers.arxiv_2606_19355.NormedRing.*`). |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2606_19355/ErrataAndWitnesses.lean) | Compiling `Matrix (Fin 2) (Fin 2) ℂ` (`Matrix.Norms.L2Operator`) counterexamples for Formalization Notes 1 & 2 (Corollaries 2.7 and 2.9) together with non-scalar normal non-self-adjoint and self-adjoint joint witnesses. |

## Source Correspondence Table

| Source item (`CAUCHY.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_of_monic_isRoot` | Monic Cauchy upper bound over `ℂ`, bridged to `Polynomial.IsRoot.norm_lt_cauchyBound`. |
| Section 1, Corollary 1.2 | `Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_div_of_isRoot` | General nonzero leading coefficient Cauchy upper bound with both RHS expressions. |
| Section 1, Theorem 1.3 | `Papers.arxiv_2606_19355.Complex.cauchy_lower_bound_of_isRoot` | Generalizes Theorem 1.3 by omitting unused `a_n ≠ 0`; includes all three RHS expressions. |
| Section 1, Theorem 1.4 | `Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_of_monic_isRoot` | Monic Montel upper bound over `ℂ`. |
| Section 1, Corollary 1.5 | `Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_div_of_isRoot` | General nonzero leading coefficient Montel upper bound with both RHS expressions. |
| Section 1, Theorem 1.6 | `Papers.arxiv_2606_19355.Complex.montel_lower_bound_of_isRoot` | Generalizes Theorem 1.6 by omitting unused `a_n ≠ 0`; includes all three RHS expressions. |
| Section 2, Theorem 2.1 | `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_left` | Monic noncommutative left-coefficient Cauchy upper bound under `‖u ^ n‖ = ‖u‖ ^ n`. |
| Section 2, Corollary 2.2 | `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_left` | General invertible `a_n` left-coefficient Cauchy upper bound under `‖u ^ n‖ = ‖u‖ ^ n`. |
| Section 2, Theorem 2.3 | `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_left` | Left-coefficient Cauchy lower bound under `[Nontrivial A]` (omits unused invertibility of `a_n`). |
| Section 2, Corollary 2.4 | `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_left`, `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_left` | Normal and self-adjoint C*-algebra left-coefficient Cauchy upper bounds via `CFC.norm_pow`. |
| Section 2, Theorem 2.5 | `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_right`, `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_right` | Right-coefficient Cauchy upper bound proved via `MulOpposite`. |
| Section 2, Theorem 2.6 | `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_right` | Right-coefficient Cauchy lower bound under `[Nontrivial A]` (omits unused invertibility of `a_n`). |
| Section 2, Corollary 2.7 | `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_right`, `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_right`, `Papers.arxiv_2606_19355.CStarAlgebra.mixed_right_cauchy_counterexample` | Repaired using uniform right evaluation `∑ j, u ^ j * a_j = 0`; mixed `a₁ z` refuted in `## Formalization Notes` (Note 1). |
| Section 2, Theorem 2.8 | `Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_of_monic_left` | Monic left-coefficient Montel upper bound under `‖u ^ n‖ = ‖u‖ ^ n`. |
| Section 2, Corollary 2.9 | `Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_mul_inv_of_left`, `Papers.arxiv_2606_19355.NormedRing.strict_montel_corollary_counterexample` | Repaired with non-strict `≤`; strict `<` refuted in `## Formalization Notes` (Note 2). |
| Section 2, Theorem 2.10 | `Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_of_monic_left` | Invertible-root monic Montel upper bound in `[NormedRing A]` (via `one_le_norm_one`). |
| Section 2, Corollary 2.11 | `Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_mul_inv_of_left` | Invertible-root Montel upper bound with invertible `a_n`. |
| Section 2, Theorem 2.12 | `Papers.arxiv_2606_19355.NormedRing.montel_lower_bound_of_left` | Noncommutative Montel lower bound under `[Nontrivial A]` (omits unused invertibility of `a_n`). |
