# Commutator-Based Solutions to $AXA = XAX$ when $A^n = tA^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.09720v1` (submitted 2026-06-27; single staged preprint version in
`Djordjevic_Dincic_Djuric-Manuscript.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no custom axioms.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing the compiled
manuscript `Djordjevic_Dincic_Djuric-Manuscript.tex` (`arXiv:2607.09720v1`,
submitted 2026-06-27). Each item below is accompanied by a machine-checked counterexample on
`Matrix m m ℂ` in `Papers/arxiv_2607_09720/Errata.lean` satisfying all standing assumptions of the
corresponding section, together with the amended theorem proved in the main formalization.

---

### 1. Corollary 2.1 (Section 2, lines 134–143)

- **Manuscript statement**: For a non-commuting solution $X_0 \in \mathcal{S}_A$ with
  $Y_0 := A X_0 - X_0 A$:
  - *(a)* If $f$ is holomorphic on a region containing $\sigma(A)$ with no zeros in $\sigma(A)$,
    then $f(A) X_0 f(A)^{-1} \in \mathcal{S}_A(f(A)^{-1} Y_0 f(A))$.
  - *(b)* If $f, g$ are holomorphic on a region containing $\sigma(A)$ and satisfy $f(z) g(z) = 1$
    for $z \in \sigma(A)$, then $f(A) X_0 g(A) \in \mathcal{S}_A(g(A) Y_0 f(A))$.
- **Note**:
  1. Since $f(A)$ and $g(A)$ commute with $A$, the commutator of $f(A) X_0 g(A)$ with $A$ is
     $A (f(A) X_0 g(A)) - (f(A) X_0 g(A)) A = f(A) (A X_0 - X_0 A) g(A) = f(A) Y_0 g(A)$, rather
     than $g(A) Y_0 f(A)$ (and $f(A) Y_0 f(A)^{-1}$ rather than $f(A)^{-1} Y_0 f(A)$ in *(a)*).
  2. In *(b)*, when $A$ has a non-semisimple eigenvalue (such as $0$ on a $J_2(0)$ Jordan block),
     assuming $f(z) g(z) = 1$ only pointwise at the eigenvalues $z \in \sigma(A)$ does not imply
     $f(A) g(A) = I$ unless $(f g)'(\lambda) = 0$ at higher-order poles of the resolvent (for
     instance, when $f(z) g(z) = 1$ on an open neighborhood of $\sigma(A)$).
- **Verified counterexamples (`Errata.lean`)**:
  - `erratum_sec2_cor_a_counterexample`: $A = \mathrm{diag}(1, 0)$ ($A^3 = A^2$),
    $X_0 = E_{12} \in \mathcal{S}_A(E_{12})$, and $f(z) = 1 + z$ yield
    $f(A) X_0 f(A)^{-1} = 2 E_{12} \in \mathcal{S}_A(2 E_{12})$, whereas
    $f(A)^{-1} Y_0 f(A) = \tfrac{1}{2} E_{12} \neq 2 E_{12}$.
  - `erratum_sec2_cor_b_counterexample` and `erratum_sec2_cor_b_sqc_counterexample`: for
    $A = J_2(1) \oplus 0$ (and square-cyclic $A = J_2(0) \oplus 1$ satisfying $A^3 = A^2$),
    entire functions $f(z) = 1 + z$ and $g(z) = 1 - \tfrac{1}{2} z$ satisfy $f(z) g(z) = 1$ at
    every $z \in \sigma(A) = \{0, 1\}$, yet $f(A) g(A) \neq I$ and $f(A) X_0 g(A)$ fails the stated
    membership.
- **Formalized repair (`CommutatorReduction.lean`)**: `commutatorSolSet_holomorphic_inv` and
  `commutatorSolSet_holomorphic_mul` conclude membership in
  `commutatorSolSet A (fA * Y₀ * fA⁻¹)` and `commutatorSolSet A (fA * Y₀ * gA)` when
  `restrict hVU f * restrict hVU g = 1` on an open neighborhood `V` of `spectrum ℂ A`.

---

### 2. Remark 3.1 (Section 3, lines 629–631)

- **Manuscript statement**: States that for $A_1 = (I_k \otimes J_2(0)) \oplus 0$, the consistency
  condition $(I - A_1 A_1^\dagger) Y_1 (I - A_1^\dagger A_1) = 0$ can be rewritten as $Y_{22} = 0$,
  $Y_1(\mathcal{N}(A_1)) \subset \mathcal{R}(A_1)$, and
  $(\mathcal{R}(A_1^\dagger))^\perp \subset \mathcal{N}(Y_1)$.
- **Note**: Because $I - A_1^\dagger A_1$ projects orthogonally onto
  $(\mathcal{R}(A_1^\dagger))^\perp = \mathcal{N}(A_1)$ while $I - A_1 A_1^\dagger$ projects onto
  $\mathcal{R}(A_1)^\perp$, the condition $(I - A_1 A_1^\dagger) Y_1 (I - A_1^\dagger A_1) = 0$
  asserts $Y_1(\mathcal{N}(A_1)) \subseteq \mathcal{R}(A_1)$ (and implies $Y_{22} = 0$), which is
  strictly weaker than $Y_1(\mathcal{N}(A_1)) = \{0\}$, i.e.
  $(\mathcal{R}(A_1^\dagger))^\perp \subseteq \mathcal{N}(Y_1)$.
- **Counterexample (`Errata.lean`)**: `erratum_sec3_remark_counterexample` exhibits
  $A_1 = J_2(0) \oplus 0 \in \mathbb{C}^{3 \times 3}$,
  $Y_1 = \mathrm{diag}(1, -1, 0)$ satisfying both $A_1 Y_1 + Y_1 A_1 = 0$ and
  $(I - A_1 A_1^\dagger) Y_1 (I - A_1^\dagger A_1) = 0$, and $v = e_1 \in (\mathcal{R}(A_1^\dagger))^\perp$
  with $Y_1 v = e_1 \neq 0$.
- **Formalized repair (`NilpotentSylvester.lean`)**: `acca2_iff_mapsTo_ker_range`,
  `acca2_iff_toBlocks₂₂_eq_zero_of_acca1`, and `range_pinv_orthogonal_eq_ker` formalize all valid
  equivalences of the remark.

---

### 3. Example 3.1 (Section 3, lines 665–670)

- **Manuscript statement**: Evaluates the particular solution $X_0 = A_1^\dagger Y_1 - J Y_1 A_1^\dagger$
  from Theorem 3.2 on $A_1 = J_2(0) \oplus 0$ as having second row $[0\;\; y_{12}\;\; 0]$.
- **Note**: Since $A_1^\dagger = E_{21}$, left-multiplying $Y_1$ by $A_1^\dagger$ copies the
  entire first row $[y_{11}\;\; y_{12}\;\; y_{13}]$ of $Y_1$ into row 2 of $A_1^\dagger Y_1$ while
  $J Y_1 A_1^\dagger$ only affects row 3. Dropping $y_{11}$ and $y_{13}$ fails to solve
  $A_1 X_0 - X_0 A_1 = Y_1$ whenever $y_{11} \neq 0$ or $y_{13} \neq 0$.
- **Counterexample (`Errata.lean`)**: `erratum_ex1_counterexample` (and
  `ex1_source_particular_ne_of_ne_zero` in `NilpotentSylvester.lean`) verifies that for
  $Y_1 = \mathrm{diag}(1, -1, 0)$, the truncated matrix does not solve $A_1 X - X A_1 = Y_1$.
- **Formalized repair (`NilpotentSylvester.lean`)**: `ex1_particular_eq` and `ex1_particular_sol`
  prove $A_1^\dagger Y_1 - J Y_1 A_1^\dagger = \begin{bmatrix} 0 & 0 & 0 \\ y_{11} & y_{12} & y_{13} \\ -y_{32} & 0 & 0 \end{bmatrix}$
  and verify that it solves $A_1 X_0 - X_0 A_1 = Y_1$.

---

### 4. Theorem 3.3 (Section 3.1, lines 728, 747, 770, 844)

- **Manuscript statement**: Defines $R_1(X_{21}) := [\,B_{11}\;\; X_{21} - B_{12}\;\; B_{13}\,]$
  and writes equations (40)–(42) ($-X_{11} X_{21} = B_{11}$,
  $X_{21} - X_{11} X_{22} = B_{12}$, $-X_{11} X_{23} = B_{13}$) as $X_{11} M = R_1(X_{21})$.
- **Note**: Rearranging (40)–(42) for $X_{11} [\,X_{21}\;\; X_{22}\;\; X_{23}\,]$
  yields $X_{11} X_{21} = -B_{11}$, $X_{11} X_{22} = X_{21} - B_{12}$, and
  $X_{11} X_{23} = -B_{13}$, so the first and third blocks of $R_1(X_{21})$ require minus signs:
  $R_1(X_{21}) = [\,-B_{11}\;\; X_{21} - B_{12}\;\; -B_{13}\,]$.
- **Counterexample (`Errata.lean`)**: `erratum_inhomYBMEsol_counterexample` constructs the
  consistent $2 \times 2$ instance ($r = 1, w = 0, S = I_2$) with $A_1 = J_2(0)$ and
  $B_1 = \begin{bmatrix} -1 & 1 \\ -1 & 0 \end{bmatrix}$ (solved by
  $X_1 = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$ with $X_{21} = 1$), showing that the unnegated
  formula produces $X_{11} = -1$ and $A_1 X_1^{\mathrm{src}} A_1 - X_1^{\mathrm{src}} A_1 X_1^{\mathrm{src}} \neq B_1$.
- **Formalized repair (`NilpotentYangBaxter.lean`)**: `inhomR₁` defines
  `blockRow3 (-B₁₁) (X₂₁ - B₁₂) (-B₁₃)`, under which `inhomYBMEsol_consistent_iff` and
  `inhomYBMEsol_params_iff` hold as exact equivalences.

---

### 5. Theorem 3.4 & Corollary 3.1 (Section 3.1, lines 878–930)

- **Manuscript statement**:
  - *(a)* Theorem 3.4 (`B_1 = 0`) parameterizes solutions for nonzero nilpotent
    $X_{21}$ ($X_{21}^2 = 0$) by choosing arbitrary $Z_{22}, Z_{23}$, setting
    $X_{22} = (I - X_{21}^- X_{21}) Z_{22}$, $X_{23} = (I - X_{21}^- X_{21}) Z_{23}$,
    $M = [\,X_{21}\;\; X_{22}\;\; X_{23}\,]$, and $X_{11} = [\,0\;\; X_{21}\;\; 0\,] M^- + Z_{11}(I - M M^-)$,
    without retaining the range condition $[\,0\;\; X_{21}\;\; 0\,] = [\,0\;\; X_{21}\;\; 0\,] M^- M$
    from (39).
  - *(b)* Corollary 3.1 (lines 922–930) states that the solutions to
    $A_1 X_1 A_1 = X_1 A_1 X_1$ with $A_1^2 = 0$ have $X_{21} = 0$ (with minor symbol typos
    $X_{22}, X_{23}$ vs. $Z_{22}, Z_{23}$ and $M_{32}, M_{33}$ vs. $Z_{32}, Z_{33}$), which covers
    only the $X_{21} = 0$ branch.
- **Note**:
  - In *(a)*, $X_{11} M = [\,0\;\; X_{21}\;\; 0\,]$ is solvable for $X_{11}$ if and only if the row
    space of $[\,0\;\; X_{21}\;\; 0\,]$ is contained in that of $M$, i.e.,
    $[\,0\;\; X_{21}\;\; 0\,] = [\,0\;\; X_{21}\;\; 0\,] M^- M$ (for example, choosing $Z_{22} = 0$
    and $Z_{23} = 0$ forces $X_{22} = 0$ so $X_{11} X_{22} = 0 \neq X_{21}$ whenever $X_{21} \neq 0$).
  - In *(b)*, when $\mathrm{rank}(A_1) = r \ge 3$, genuine homogeneous solutions with $X_{21} \neq 0$
    and $X_{21}^2 = 0$ exist alongside the $X_{21} = 0$ branch.
- **Verified counterexamples (`Errata.lean`)**:
  - `erratum_ybme_nil_2_thm_counterexample` ($r = 2, w = 0, N_1 = 4$): $X_{21} = E_{12} \neq 0$
    ($X_{21}^2 = 0$) and $Z_{22} = E_{11}, Z_{23} = 0$ satisfy all hypotheses of Theorem 3.4
    yet violate $[\,0\;\; X_{21}\;\; 0\,] = [\,0\;\; X_{21}\;\; 0\,] M^\dagger M$
    and fail $A_1 X_1 A_1 = X_1 A_1 X_1$.
  - `erratum_ybme_nil_2_cor_counterexample` ($r = 3, w = 0, N_1 = 6$): $X_{11} = E_{12}$,
    $X_{21} = E_{13} \neq 0$, $X_{22} = E_{23}$ yields a non-commuting solution
    $X_1 \in \mathcal{S}_{A_1}$ with nonzero $(2, 1)$-block $X_{21}$.
- **Formalized repair (`NilpotentYangBaxter.lean`)**: `ybme_nil_2_iff` and `ybme_nil_2_conj_iff`
  include the exact range condition `blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M⁻ * M`;
  `ybme_nil_2_zero_branch` characterizes the $X_{21} = 0$ branch of the Corollary; and
  `ybme_nil_2_union_iff` / `ybme_nil_2_conj_union_iff` give the complete union of the $X_{21} = 0$
  and $X_{21} \neq 0, X_{21}^2 = 0$ branches.

---

### Minor Typographical Notes (Non-Substantive)

- **Section 6, Example 6.2 (line 1583)**: In the displayed $3 \times 3$ matrix
  $\widetilde{X}_1$, the $(3, 2)$ entry is printed as $w_{23}$ while line 1585 lists the free
  parameters as $w_{12}, w_{13}, w_{32}, w_{33}$ (matching $x_{32}$ at line 1497 and line 1610).
  In `WorkedExamples.lean` (`ex4_inhom_X₁_iff`), this parameter is named `w₃₂`. Also at line 1589,
  the four solutions $0, A_2, A_2 P_i, A_2 P_{-i}$ of $A_2 X_4 A_2 = X_4 A_2 X_4$ are the solutions
  within the diagonal commuting class $X_4^\sigma$ established at line 1501 / line 1514 (`ex4_hom_X₄_iff`
  includes `ex4A₂ * X₄ - X₄ * ex4A₂ = 0` explicitly).

## Source & Attribution

- **Title**: *Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$*
- **Author(s)**: Bogdan D. Djordjevic, Nebojsa C. Dincic, Mihailo Djuric
- **Copyright**: Copyright © 2026 Bogdan D. Djordjevic, Nebojsa C. Dincic, Mihailo Djuric (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09720 (`arXiv:2607.09720v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All theorems, propositions, lemmas, corollaries, remarks, and worked examples in the compiled
manuscript (`Djordjevic_Dincic_Djuric-Manuscript.tex`, lines 1–1686) are formalized inside
`namespace Papers.arxiv_2607_09720` on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- Rectangular and block matrices `Matrix m n ℂ`, `Matrix.fromBlocks`, `Matrix.fromBlocks3`,
  `Matrix.blockDiagonal'`, Kronecker products `⊗ₖ`, and column-stacking `Matrix.vec`.
- Penrose inner inverses `Matrix.IsInnerInverse`, Moore–Penrose pseudoinverses
  `Matrix.IsMoorePenroseInverse` / `Matrix.pinv`, and Sylvester operators `Matrix.sylvesterMap`
  (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`,
  `PaperLib.LinearAlgebra.Matrix.Kronecker`).
- Nilpotent Jordan block $J_2(0) = \mathrm{TauCeti.superdiagonalShift}\;2$, Fitting kernel-range
  splittings (`PaperLib.LinearAlgebra.Eigenspace.Fitting`), and the Riesz–Dunford holomorphic
  functional calculus `TauCeti.holomorphicCalculusOn`
  (`TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic`).

Where minor sign, subscript, or hypothesis discrepancies appear in the preprint, both the repaired
statement and a concrete complex-matrix counterexample to the literal text are formalized; see
`## Formalization Notes` and `Papers/arxiv_2607_09720/Errata.lean`.

## Module Structure & Source Correspondence

| Module | Manuscript sections | Main formalized results |
|:--- |:--- |:--- |
| `Preliminaries.lean` | §1, §1.1 (Theorem 1.1, Proposition 1.1) | `ybmeSolSet`, `inhomYbmeSolSet`, `commutatorSolSet`, `vec_mul_mul`, `exists_mul_mul_eq_iff_exists_isInnerInverse`, `isInnerInverse_mul_mul_eq_iff_exists`, `pinv_superdiagonalShift_two`, `kronecker_properties` |
| `CommutatorReduction.lean` | §2, §2.1 (Corollary 2.1, Lemma 2.1, Theorem 2.1, Theorem 2.2, Lemma 2.2, (27)) | Repaired holomorphic invariance (`commutatorSolSet_holomorphic_inv`, `commutatorSolSet_holomorphic_mul`), `necesY`, `core_nilpotent_decomp`, `nil_inv_Syl_left`, `nil_inv_Syl_right`, `hatY₂`, `hatY₃`, `necesY1Y4`, `mem_commutatorSolSet_fromBlocks_iff` |
| `CoupledSystem.lean` | §2.2 (Theorem 2.3) & §5 (Theorem 5.1, Theorem 5.2) | `coupledMatrix`, `coupled_consistent_iff_exists_isInnerInverse`, `coupled_solutions_iff_exists`, `mem_commutatorSolSet_blockDiag_Y_iff`, `singular`, `mem_commutatorSolSet_Y3_zero_iff`, `mem_commutatorSolSet_Y2_zero_iff`, `quad_final`, `quad_final_of_sqc` |
| `NilpotentSylvester.lean` | §3 (Theorem 3.1, Theorem 3.2, Remark 3.1, Example 3.1) | `prvaSyl`, `th3_2_iff`, `th3_2_particular`, `acca2_iff_mapsTo_ker_range`, `range_pinv_orthogonal_eq_ker`, `ex1_sylvester_iff`, `ex1_particular_eq`, `ex1_particular_sol` |
| `NilpotentYangBaxter.lean` | §3.1 (Theorem 3.3, Theorem 3.4, Corollary 3.1, Example 3.2) | `exists_nilpStdA_decomp`, `inhomYBMEsol_consistent_iff`, `inhomYBMEsol_params_iff`, `not_exists_sq_eq_superdiagonalShift_two`, `ybme_nil_2_iff`, `ybme_nil_2_zero_branch`, `ybme_nil_2_union_iff`, `ex1_commutatorSolSet_eq_families_iff` |
| `InvertibleEquations.lean` | §4 (Theorem 4.1, Lemma 4.1, Theorem 4.2, Corollary 4.1, Corollary 4.2) | `exists_spectral_diag_of_isUnit_pow_eq_smul_sq`, `th4_1_proj`, `th4_1_blockDiag`, `lemma_AAXAXA`, `lemma_AXAXAA`, `sylCondtX4`, `invHomYBME`, `unique_syl_and_atMostOne_ybme` |
| `WorkedExamples.lean` | §6 (Example 6.1, Example 6.2) | `ex3_caseA_consistent_iff`, `ex3_caseA_sol_iff`, `ex3_caseB_consistent_iff`, `ex3_caseB_sol_iff`, `ex4_main_iff`, `ex4_main_fin5_iff`, `ex4_commutatorSolSet_fin5_nonempty` |
| `Errata.lean` | §2, §3, §3.1 statement notes | Complex-matrix counterexamples `erratum_sec2_cor_a_counterexample`, `erratum_sec2_cor_b_counterexample`, `erratum_sec2_cor_b_sqc_counterexample`, `erratum_sec3_remark_counterexample`, `erratum_ex1_counterexample`, `erratum_inhomYBMEsol_counterexample`, `erratum_ybme_nil_2_thm_counterexample`, `erratum_ybme_nil_2_cor_counterexample` |
