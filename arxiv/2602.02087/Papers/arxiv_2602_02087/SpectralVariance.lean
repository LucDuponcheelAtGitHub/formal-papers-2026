module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.BarycentricSpanner
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2602_02087.MultiScaleProtocol

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Co-Occurrence Spectral Bounds, Orthogonal Projection, and Barycentric Spanner Exploration

This module develops the spectral and Moore–Penrose pseudo-inverse analysis of action
co-occurrence matrices $\Sigma(p) = \sum_{M \in A} p(M) M M^\top$ for combinatorial bandits in
Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in
Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.minEigenvalue`, `Papers.arxiv_2602_02087.nonzeroEigenvalueIndices`,
  `Papers.arxiv_2602_02087.minNonzeroEigenvalue`: minimum eigenvalue and minimum nonzero
  eigenvalue of symmetric real $d \times d$ matrices, together with Rayleigh quotient bounds,
  Loewner monotonicity, positive-definite characterizations, and Moore–Penrose pseudo-inverse
  eigenbasis diagonalization (`covariancePseudoInverse_mulVec_eigenvector`,
  `dotProduct_pseudoInverse_sq_le`, `abs_dotProduct_pseudoInverse_mulVec_le`,
  `minNonzeroEigenvalue_mono_of_range_eq`).
- `Papers.arxiv_2602_02087.IsSpanningExplorationDist`,
  `Papers.arxiv_2602_02087.coOccurrenceMatrix_mul_pseudoInverse_eq_orthProj`,
  `Papers.arxiv_2602_02087.pseudoInverse_mul_coOccurrenceMatrix_eq_orthProj`,
  `Papers.arxiv_2602_02087.dotProduct_pseudoInverse_mul_coOccurrenceMatrix_eq`: range identity
  for $\Sigma(p)$, spanning exploration distributions, orthogonal projection onto
  $\mathrm{span}(A)$, and minimum nonzero eigenvalue domination under $\gamma$-exploration.
- `Papers.arxiv_2602_02087.sum_pmf_dotProduct_pseudoInverse_sq_le`,
  `Papers.arxiv_2602_02087.expect_master_pseudoInverse_sq_le`: one-step and trajectory-level
  bounds on $\mathbb{E}[M^\top \Sigma^{+2} M] \le d \lambda_{\min}(\Sigma)^{-1}$.
- `Papers.arxiv_2602_02087.spanner_mem`, `Papers.arxiv_2602_02087.spannerUniformPMF`,
  `Papers.arxiv_2602_02087.spanner_minEigenvalue_ge_div`,
  `Papers.arxiv_2602_02087.spanner_minEigenvalue_ge_inv_cube_of_exists`,
  `Papers.arxiv_2602_02087.exists_uniformCombActionSet_spanner_minEigenvalue_lt`: uniform
  exploration over a $C$-approximate barycentric spanner, relative eigenvalue transfer from any
  reference distribution $\mu'$, conditional $1 / (C^2 d^3)$ bound under John-type $1/d$
  exploration, and a genuine $d = 20, m = 9$ counterexample to the unrestricted $1 / (4 d^3)$
  statement.

## Source correspondence

- `appendix.tex:744–746` (Lemma G.1):
  `range_toEuclideanLin_coOccurrenceMatrix`, `IsSpanningExplorationDist`,
  `coOccurrenceMatrix_mul_pseudoInverse_eq_orthProj`,
  `pseudoInverse_mul_coOccurrenceMatrix_eq_orthProj`,
  `dotProduct_pseudoInverse_mul_coOccurrenceMatrix_eq`.
- `5-combcp.tex:146–150` (Lemma 3.13) & `appendix.tex:239–269` (Lemma E.1):
  `sum_pmf_dotProduct_pseudoInverse_sq_le`, `sum_pmf_dotProduct_pseudoInverse_pow_two_le`,
  `expect_master_pseudoInverse_sq_le`.
- `5-combcp.tex:61–65` (Lemma 3.5) & `appendix.tex:311–352` (Lemma F.3):
  `spannerUniformPMF`, `spanner_minEigenvalue_ge_div`,
  `spanner_minEigenvalue_ge_inv_cube_of_exists`,
  `spanner_minEigenvalue_ge_inv_four_cube_of_exists`,
  `exists_uniformCombActionSet_spanner_minEigenvalue_lt`.

## Formalization Notes

In `5-combcp.tex:61–65` (Lemma 3.5) and `appendix.tex:311–352` (Lemma F.3),
`arXiv:2602.02087v1` states $\lambda_{\min}(\mu) \ge 1 / (C^2 d^3)$ (and $1 / (4 d^3)$ for
$C = 2$) for the uniform distribution $\mu$ over any
$C$-approximate barycentric spanner of $A \subseteq \mathbb{R}^d$. Its proof (`appendix.tex:348`)
correctly establishes $\lambda_{\min}(\mu) \ge \lambda_{\min}(\mu') / (C^2 d^2)$ for every
distribution $\mu'$ on $A$, and then invokes John's theorem on $A \subseteq \{0, 1\}^d$ to claim
$\sup_{\mu'} \lambda_{\min}(\mu') \ge 1 / d$. Because `0 ∉ A` for uniform combinatorial action
sets ($m \ge 1$), John's ellipsoid theorem on the centrally symmetrized hull $\mathrm{conv}(A \cup
-A)$ does not generally yield a distribution supported on $A$ alone with
$\lambda_{\min} \ge 1 / d$: in `exists_uniformCombActionSet_spanner_minEigenvalue_lt` we construct
a spanning uniform combinatorial action set $A \subseteq \{0, 1\}^{20}$ with $m = 9$ and an exact
($1$-approximate, hence $2$-approximate) barycentric spanner whose uniform distribution has
$\lambda_{\min}(\Sigma(\mu)) \le 1 / 37420 < 1 / (4 \cdot 20^3)$. Both the exact transfer
inequality (`spanner_minEigenvalue_ge_div`) and the conditional $1 / (C^2 d^3)$ bound under
$\exists \mu', \lambda_{\min}(\Sigma(\mu')) \ge 1 / d$
(`spanner_minEigenvalue_ge_inv_cube_of_exists`) are proved here.
-/

public section

open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2602_02087

/-! ### 1. Eigenvalues and Moore–Penrose Pseudo-Inverse Spectral Bounds -/

/-- Minimum eigenvalue of a real Hermitian $d \times d$ matrix for $d \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def minEigenvalue {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues

theorem minEigenvalue_def {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    minEigenvalue hd hS =
      let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues := by rfl

/-- `minEigenvalue` is a lower bound on every eigenvalue of `S`. -/
theorem minEigenvalue_le_eigenvalues {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (i : Fin d) :
    minEigenvalue hd hS ≤ hS.eigenvalues i := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Finset.inf'_le hS.eigenvalues (Finset.mem_univ i)

/-- Universal lower-bound characterization of `minEigenvalue`. -/
theorem le_minEigenvalue_iff {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {c : ℝ} :
    c ≤ minEigenvalue hd hS ↔ ∀ i : Fin d, c ≤ hS.eigenvalues i := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simp [minEigenvalue_def]

/-- Attainment of `minEigenvalue` at some eigenpair index `i : Fin d`. -/
theorem exists_eigenvalue_eq_minEigenvalue {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    ∃ i : Fin d, hS.eigenvalues i = minEigenvalue hd hS := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty hS.eigenvalues with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

/-- For a positive semidefinite matrix, `minEigenvalue` is nonnegative. -/
theorem minEigenvalue_nonneg_of_posSemidef {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : 0 ≤ minEigenvalue hd hS.isHermitian :=
  (le_minEigenvalue_iff hd hS.isHermitian).mpr hS.eigenvalues_nonneg

/-- Set of eigenpair indices with nonzero eigenvalues for a real Hermitian matrix. -/
@[nolint defsWithUnderscore]
noncomputable def nonzeroEigenvalueIndices {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ hS.eigenvalues i ≠ 0

theorem nonzeroEigenvalueIndices_def {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    nonzeroEigenvalueIndices hS = Finset.univ.filter fun i ↦ hS.eigenvalues i ≠ 0 := by rfl

@[simp]
theorem mem_nonzeroEigenvalueIndices_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {i : Fin d} :
    i ∈ nonzeroEigenvalueIndices hS ↔ hS.eigenvalues i ≠ 0 := by
  simp [nonzeroEigenvalueIndices_def]

/-- Minimum nonzero eigenvalue of a real Hermitian matrix (equal to `0` when all eigenvalues
vanish). -/
@[nolint defsWithUnderscore]
noncomputable def minNonzeroEigenvalue {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  if hne : (nonzeroEigenvalueIndices hS).Nonempty then
    (nonzeroEigenvalueIndices hS).inf' hne hS.eigenvalues
  else
    0

theorem minNonzeroEigenvalue_def {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    minNonzeroEigenvalue hS =
      if hne : (nonzeroEigenvalueIndices hS).Nonempty then
        (nonzeroEigenvalueIndices hS).inf' hne hS.eigenvalues
      else
        0 := by rfl

private theorem minNonzeroEigenvalue_eq_inf_of_nonempty {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hne : (nonzeroEigenvalueIndices hS).Nonempty) :
    minNonzeroEigenvalue hS = (nonzeroEigenvalueIndices hS).inf' hne hS.eigenvalues := by
  rw [minNonzeroEigenvalue_def]
  split_ifs
  rfl

/-- `minNonzeroEigenvalue hS` bounds every nonzero eigenvalue from below. -/
theorem minNonzeroEigenvalue_le_of_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {i : Fin d} (hi : hS.eigenvalues i ≠ 0) :
    minNonzeroEigenvalue hS ≤ hS.eigenvalues i := by
  have himem : i ∈ nonzeroEigenvalueIndices hS :=
    (mem_nonzeroEigenvalueIndices_iff hS).mpr hi
  rw [minNonzeroEigenvalue_eq_inf_of_nonempty hS ⟨i, himem⟩]
  exact Finset.inf'_le hS.eigenvalues himem

/-- For a positive semidefinite matrix, `minNonzeroEigenvalue` is nonnegative. -/
theorem minNonzeroEigenvalue_nonneg_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : 0 ≤ minNonzeroEigenvalue hS.isHermitian := by
  rw [minNonzeroEigenvalue_def]
  split_ifs with hne
  · exact Finset.le_inf' hne _ fun i _ ↦ hS.eigenvalues_nonneg i
  · exact le_rfl

private theorem inner_euclideanSpace_eq_dotProduct {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private theorem toEuclideanLin_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  rfl

private theorem mulVec_eigenvectorBasis_ofLp {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (i : Fin d) :
    S *ᵥ (hS.eigenvectorBasis i).ofLp =
      hS.eigenvalues i • (hS.eigenvectorBasis i).ofLp := by
  simpa using hS.mulVec_eigenvectorBasis i

private theorem toEuclideanLin_eigenvectorBasis_real {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (i : Fin d) :
    S.toEuclideanLin (hS.eigenvectorBasis i) =
      hS.eigenvalues i • hS.eigenvectorBasis i := by
  ext j
  exact congr_fun (mulVec_eigenvectorBasis_ofLp hS i) j

private theorem dotProduct_self_eq_sum_eigenvectorBasis {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (x : Fin d → ℝ) :
    dotProduct x x =
      ∑ i : Fin d, (dotProduct (hS.eigenvectorBasis i).ofLp x) ^ 2 := by
  let b := hS.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hparseval := b.sum_inner_mul_inner v v
  rw [inner_euclideanSpace_eq_dotProduct] at hparseval
  simpa only [v, WithLp.ofLp_toLp, inner_euclideanSpace_eq_dotProduct,
    dotProduct_comm x _, sq] using hparseval.symm

private theorem dotProduct_mulVec_eq_sum_eigenvalues {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (x : Fin d → ℝ) :
    dotProduct x (S *ᵥ x) =
      ∑ i : Fin d, hS.eigenvalues i * (dotProduct (hS.eigenvectorBasis i).ofLp x) ^ 2 := by
  let b := hS.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hlin : S.toEuclideanLin v = ∑ i : Fin d, (hS.eigenvalues i * ⟪b i, v⟫) • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis_real hS i, smul_smul, mul_comm]
  have hinner : ⟪v, S.toEuclideanLin v⟫ =
      ∑ i : Fin d, hS.eigenvalues i * ⟪b i, v⟫ ^ 2 := by
    rw [hlin, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm v (b i)]
    ring
  rw [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_ofLp] at hinner
  simpa only [v, WithLp.ofLp_toLp, inner_euclideanSpace_eq_dotProduct] using hinner

private theorem dotProduct_eigenvectorBasis_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (i : Fin d) :
    dotProduct (hS.eigenvectorBasis i).ofLp (hS.eigenvectorBasis i).ofLp = 1 := by
  rw [← inner_euclideanSpace_eq_dotProduct, real_inner_self_eq_norm_sq,
    hS.eigenvectorBasis.orthonormal.1 i, one_pow]

private theorem dotProduct_eigenvectorBasis_mulVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (i : Fin d) :
    dotProduct (hS.eigenvectorBasis i).ofLp (S *ᵥ (hS.eigenvectorBasis i).ofLp) =
      hS.eigenvalues i := by
  rw [mulVec_eigenvectorBasis_ofLp, dotProduct_smul, dotProduct_eigenvectorBasis_self,
    smul_eq_mul, mul_one]

/-- Rayleigh quotient lower bound: `minEigenvalue hd hS * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)`. -/
theorem minEigenvalue_mul_dotProduct_le {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (x : Fin d → ℝ) :
    minEigenvalue hd hS * dotProduct x x ≤ dotProduct x (S *ᵥ x) := by
  rw [dotProduct_self_eq_sum_eigenvectorBasis hS, dotProduct_mulVec_eq_sum_eigenvalues hS,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hd hS i) (sq_nonneg _)

/-- Strict positivity of `minEigenvalue` is equivalent to positive definiteness. -/
theorem minEigenvalue_pos_iff_posDef {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    0 < minEigenvalue hd hS ↔ S.PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [minEigenvalue_def, Finset.lt_inf'_iff, hS.posDef_iff_eigenvalues_pos]
  simp

/-- Loewner monotonicity of `minEigenvalue`: if `B - A` is positive semidefinite, then
`minEigenvalue hd hA ≤ minEigenvalue hd hB`. -/
theorem minEigenvalue_mono_of_sub_posSemidef {d : ℕ} (hd : 1 ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) :
    minEigenvalue hd hA ≤ minEigenvalue hd hB := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue hd hB
  let u := (hB.eigenvectorBasis i).ofLp
  have hsub : 0 ≤ dotProduct u ((B - A) *ᵥ u) := by
    simpa using hBA.re_dotProduct_nonneg u
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
  calc
    minEigenvalue hd hA = minEigenvalue hd hA * dotProduct u u := by
      rw [dotProduct_eigenvectorBasis_self, mul_one]
    _ ≤ dotProduct u (A *ᵥ u) := minEigenvalue_mul_dotProduct_le hd hA u
    _ ≤ dotProduct u (B *ᵥ u) := hsub
    _ = minEigenvalue hd hB := by rw [dotProduct_eigenvectorBasis_mulVec, hi]

/-- Nonnegative scalar homogeneity of `minEigenvalue`. -/
theorem minEigenvalue_smul_of_nonneg {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hcS : (c • S).IsHermitian) :
    minEigenvalue hd hcS = c * minEigenvalue hd hS := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue hd hS
    let u := (hS.eigenvectorBasis i).ofLp
    calc
      minEigenvalue hd hcS = minEigenvalue hd hcS * dotProduct u u := by
        rw [dotProduct_eigenvectorBasis_self, mul_one]
      _ ≤ dotProduct u ((c • S) *ᵥ u) := minEigenvalue_mul_dotProduct_le hd hcS u
      _ = c * minEigenvalue hd hS := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_eigenvectorBasis_mulVec, hi]
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue hd hcS
    let u := (hcS.eigenvectorBasis i).ofLp
    calc
      c * minEigenvalue hd hS = c * (minEigenvalue hd hS * dotProduct u u) := by
        rw [dotProduct_eigenvectorBasis_self, mul_one]
      _ ≤ c * dotProduct u (S *ᵥ u) := mul_le_mul_of_nonneg_left
        (minEigenvalue_mul_dotProduct_le hd hS u) hc
      _ = dotProduct u ((c • S) *ᵥ u) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = minEigenvalue hd hcS := by rw [dotProduct_eigenvectorBasis_mulVec, hi]

/-- When `S` is positive definite, `minNonzeroEigenvalue` coincides with `minEigenvalue`. -/
theorem minNonzeroEigenvalue_eq_minEigenvalue_of_posDef {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    minNonzeroEigenvalue hS.isHermitian = minEigenvalue hd hS.isHermitian := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hset : nonzeroEigenvalueIndices hS.isHermitian = Finset.univ := by
    ext i
    simp [(hS.eigenvalues_pos i).ne']
  have hne : (nonzeroEigenvalueIndices hS.isHermitian).Nonempty := by
    rw [hset]
    exact Finset.univ_nonempty
  rw [minNonzeroEigenvalue_eq_inf_of_nonempty hS.isHermitian hne, minEigenvalue_def]
  congr

/-- Eigenbasis diagonalization of `covariancePseudoInverse` on a positive semidefinite matrix:
`S⁺` scales each eigenvector `b i` by `(λ_i)⁻¹` (with `0⁻¹ = 0`). -/
theorem covariancePseudoInverse_mulVec_eigenvector {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (i : Fin d) :
    S.covariancePseudoInverse *ᵥ (hS.isHermitian.eigenvectorBasis i).ofLp =
      (hS.isHermitian.eigenvalues i)⁻¹ • (hS.isHermitian.eigenvectorBasis i).ofLp := by
  have hcfc := hS.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x⁻¹)
    (hS.isHermitian.toEuclideanLin_eigenvectorBasis i)
  rw [← Matrix.covariancePseudoInverse_of_posSemidef hS] at hcfc
  exact congr_arg WithLp.ofLp hcfc

private theorem dotProduct_pseudoInverse_mulVec_eq_sum {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (x : Fin d → ℝ) :
    dotProduct (S.covariancePseudoInverse *ᵥ x) (S.covariancePseudoInverse *ᵥ x) =
      ∑ i : Fin d,
        (hS.isHermitian.eigenvalues i)⁻¹ ^ 2 *
          (dotProduct (hS.isHermitian.eigenvectorBasis i).ofLp x) ^ 2 := by
  let b := hS.isHermitian.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hlin : S.covariancePseudoInverse.toEuclideanLin v =
      ∑ i : Fin d, ((hS.isHermitian.eigenvalues i)⁻¹ * ⟪b i, v⟫) • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have heig : S.covariancePseudoInverse.toEuclideanLin (b i) =
        (hS.isHermitian.eigenvalues i)⁻¹ • b i := by
      ext j
      exact congr_fun (covariancePseudoInverse_mulVec_eigenvector hS i) j
    rw [heig, smul_smul, mul_comm]
  have hparseval : ⟪S.covariancePseudoInverse.toEuclideanLin v,
      S.covariancePseudoInverse.toEuclideanLin v⟫ =
      ∑ i : Fin d, ((hS.isHermitian.eigenvalues i)⁻¹ * ⟪b i, v⟫) ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff : ⟪b i, S.covariancePseudoInverse.toEuclideanLin v⟫ =
        (hS.isHermitian.eigenvalues i)⁻¹ * ⟪b i, v⟫ := by
      rw [hlin, inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · intro j _ hji
        rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [real_inner_comm (b i) (S.covariancePseudoInverse.toEuclideanLin v), hcoeff, sq]
  rw [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_ofLp] at hparseval
  simpa only [v, WithLp.ofLp_toLp, inner_euclideanSpace_eq_dotProduct, mul_pow] using hparseval

/-- Squared Euclidean norm bound for `S.covariancePseudoInverse *ᵥ x` in terms of
`(minNonzeroEigenvalue hS.isHermitian)⁻¹`. -/
theorem dotProduct_pseudoInverse_sq_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (x : Fin d → ℝ) :
    dotProduct (S.covariancePseudoInverse *ᵥ x) (S.covariancePseudoInverse *ᵥ x) ≤
      (minNonzeroEigenvalue hS.isHermitian)⁻¹ ^ 2 * dotProduct x x := by
  rw [dotProduct_pseudoInverse_mulVec_eq_sum hS,
    dotProduct_self_eq_sum_eigenvectorBasis hS.isHermitian, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hi : hS.isHermitian.eigenvalues i = 0
  · rw [hi, inv_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have hpos : 0 < minNonzeroEigenvalue hS.isHermitian := by
      have himem : i ∈ nonzeroEigenvalueIndices hS.isHermitian :=
        (mem_nonzeroEigenvalueIndices_iff hS.isHermitian).mpr hi
      have hne : (nonzeroEigenvalueIndices hS.isHermitian).Nonempty := ⟨i, himem⟩
      rw [minNonzeroEigenvalue_eq_inf_of_nonempty hS.isHermitian hne, Finset.lt_inf'_iff]
      intro j hj
      exact lt_of_le_of_ne (hS.eigenvalues_nonneg j)
        (Ne.symm ((mem_nonzeroEigenvalueIndices_iff hS.isHermitian).mp hj))
    have hinv_le : (hS.isHermitian.eigenvalues i)⁻¹ ≤ (minNonzeroEigenvalue hS.isHermitian)⁻¹ :=
      inv_anti₀ hpos (minNonzeroEigenvalue_le_of_ne_zero hS.isHermitian hi)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hS.eigenvalues_nonneg i)) hinv_le 2

/-- Bilinear Cauchy–Schwarz bound for `S.covariancePseudoInverse`:
`|y ⬝ᵥ (S⁺ *ᵥ x)| ≤ λ_min(S)⁻¹ * √(y ⬝ᵥ y) * √(x ⬝ᵥ x)`. -/
theorem abs_dotProduct_pseudoInverse_mulVec_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (x y : Fin d → ℝ) :
    |dotProduct y (S.covariancePseudoInverse *ᵥ x)| ≤
      (minNonzeroEigenvalue hS.isHermitian)⁻¹ *
        Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct x x) := by
  let uy : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  let uz : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S.covariancePseudoInverse *ᵥ x)
  have hcs : |⟪uy, uz⟫| ≤ ‖uy‖ * ‖uz‖ := abs_real_inner_le_norm uy uz
  have huy : ‖uy‖ = Real.sqrt (dotProduct y y) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [uy, dotProduct, sq]
  have huz : ‖uz‖ =
      Real.sqrt
        (dotProduct (S.covariancePseudoInverse *ᵥ x) (S.covariancePseudoInverse *ᵥ x)) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [uz, dotProduct, sq]
  have hinv_nonneg : 0 ≤ (minNonzeroEigenvalue hS.isHermitian)⁻¹ :=
    inv_nonneg.mpr (minNonzeroEigenvalue_nonneg_of_posSemidef hS)
  have hz_le : ‖uz‖ ≤ (minNonzeroEigenvalue hS.isHermitian)⁻¹ * Real.sqrt (dotProduct x x) := by
    rw [huz]
    calc
      Real.sqrt (dotProduct (S.covariancePseudoInverse *ᵥ x) (S.covariancePseudoInverse *ᵥ x))
        ≤ Real.sqrt ((minNonzeroEigenvalue hS.isHermitian)⁻¹ ^ 2 * dotProduct x x) :=
          Real.sqrt_le_sqrt (dotProduct_pseudoInverse_sq_le hS x)
      _ = Real.sqrt ((minNonzeroEigenvalue hS.isHermitian)⁻¹ ^ 2) *
            Real.sqrt (dotProduct x x) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (minNonzeroEigenvalue hS.isHermitian)⁻¹ * Real.sqrt (dotProduct x x) := by
          rw [Real.sqrt_sq hinv_nonneg]
  rw [inner_euclideanSpace_eq_dotProduct] at hcs
  calc
    |dotProduct y (S.covariancePseudoInverse *ᵥ x)| = |dotProduct uy.ofLp uz.ofLp| := rfl
    _ ≤ ‖uy‖ * ‖uz‖ := hcs
    _ ≤ Real.sqrt (dotProduct y y) *
          ((minNonzeroEigenvalue hS.isHermitian)⁻¹ * Real.sqrt (dotProduct x x)) := by
        rw [huy]
        exact mul_le_mul_of_nonneg_left hz_le (Real.sqrt_nonneg _)
    _ = (minNonzeroEigenvalue hS.isHermitian)⁻¹ *
          Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct x x) := by ring

/-- Every nonzero positive semidefinite matrix has strictly positive `minNonzeroEigenvalue`. -/
theorem minNonzeroEigenvalue_pos_of_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    0 < minNonzeroEigenvalue hS.isHermitian := by
  have heig_ne : hS.isHermitian.eigenvalues ≠ 0 :=
    mt hS.isHermitian.eigenvalues_eq_zero_iff.mp hS0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, hS.isHermitian.eigenvalues i ≠ 0 := by
    by_contra! hall
    exact heig_ne (funext hall)
  have hne : (nonzeroEigenvalueIndices hS.isHermitian).Nonempty :=
    ⟨i, (mem_nonzeroEigenvalueIndices_iff hS.isHermitian).mpr hi⟩
  rw [minNonzeroEigenvalue_eq_inf_of_nonempty hS.isHermitian hne, Finset.lt_inf'_iff]
  intro j hj
  exact lt_of_le_of_ne (hS.eigenvalues_nonneg j)
    (Ne.symm ((mem_nonzeroEigenvalueIndices_iff hS.isHermitian).mp hj))

private theorem smul_minNonzeroEigenvalue_le_of_range_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hBA : (B - c • A).PosSemidef)
    (hrange : A.toEuclideanLin.range = B.toEuclideanLin.range) :
    c * minNonzeroEigenvalue hA.isHermitian ≤ minNonzeroEigenvalue hB.isHermitian := by
  by_cases hneB : (nonzeroEigenvalueIndices hB.isHermitian).Nonempty
  · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
      Finset.exists_mem_eq_inf' hneB hB.isHermitian.eigenvalues
    have hi₀_ne : hB.isHermitian.eigenvalues i₀ ≠ 0 :=
      (mem_nonzeroEigenvalueIndices_iff hB.isHermitian).mp hi₀_mem
    let v : EuclideanSpace ℝ (Fin d) := hB.isHermitian.eigenvectorBasis i₀
    let u : Fin d → ℝ := v.ofLp
    have hv_rangeB : v ∈ B.toEuclideanLin.range := by
      refine ⟨(hB.isHermitian.eigenvalues i₀)⁻¹ • v, ?_⟩
      rw [map_smul, toEuclideanLin_eigenvectorBasis_real hB.isHermitian i₀, smul_smul,
        inv_mul_cancel₀ hi₀_ne, one_smul]
    have hv_rangeA : v ∈ A.toEuclideanLin.range := hrange ▸ hv_rangeB
    rcases hv_rangeA with ⟨w, hw⟩
    have horth_ker : ∀ j : Fin d, hA.isHermitian.eigenvalues j = 0 →
        dotProduct (hA.isHermitian.eigenvectorBasis j).ofLp u = 0 := by
      intro j hj0
      rw [← inner_euclideanSpace_eq_dotProduct, ← hw]
      have hsymm : ⟪hA.isHermitian.eigenvectorBasis j, A.toEuclideanLin w⟫ =
          ⟪A.toEuclideanLin (hA.isHermitian.eigenvectorBasis j), w⟫ := by
        simp only [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_ofLp]
        rw [Matrix.dotProduct_mulVec]
        have hAT : Aᵀ = A := hA.isHermitian
        rw [← Matrix.mulVec_transpose, hAT]
      rw [hsymm, toEuclideanLin_eigenvectorBasis_real hA.isHermitian j, hj0, zero_smul,
        inner_zero_left]
    have hlow : minNonzeroEigenvalue hA.isHermitian * dotProduct u u ≤
        dotProduct u (A *ᵥ u) := by
      rw [dotProduct_self_eq_sum_eigenvectorBasis hA.isHermitian,
        dotProduct_mulVec_eq_sum_eigenvalues hA.isHermitian, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : hA.isHermitian.eigenvalues j = 0
      · simp [horth_ker j hj]
      · exact mul_le_mul_of_nonneg_right
          (minNonzeroEigenvalue_le_of_ne_zero hA.isHermitian hj) (sq_nonneg _)
    have hsub : c * dotProduct u (A *ᵥ u) ≤ dotProduct u (B *ᵥ u) := by
      have hnonneg : 0 ≤ dotProduct u ((B - c • A) *ᵥ u) := by
        simpa using hBA.re_dotProduct_nonneg u
      rwa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hnonneg
    calc
      c * minNonzeroEigenvalue hA.isHermitian
        = c * (minNonzeroEigenvalue hA.isHermitian * dotProduct u u) := by
            rw [dotProduct_eigenvectorBasis_self, mul_one]
      _ ≤ c * dotProduct u (A *ᵥ u) := mul_le_mul_of_nonneg_left hlow hc
      _ ≤ dotProduct u (B *ᵥ u) := hsub
      _ = hB.isHermitian.eigenvalues i₀ := dotProduct_eigenvectorBasis_mulVec hB.isHermitian i₀
      _ = minNonzeroEigenvalue hB.isHermitian := by
            rw [minNonzeroEigenvalue_eq_inf_of_nonempty hB.isHermitian hneB, hi₀_eq]
  · have hB0 : B = 0 := by
      rw [← hB.isHermitian.eigenvalues_eq_zero_iff]
      ext j
      by_contra hj
      exact hneB ⟨j, (mem_nonzeroEigenvalueIndices_iff hB.isHermitian).mpr hj⟩
    have hA_range_bot : A.toEuclideanLin.range = ⊥ := by
      rw [hrange, hB0, map_zero, LinearMap.range_zero]
    have hA0 : A = 0 := by
      have hlin0 : A.toEuclideanLin = 0 := LinearMap.range_eq_bot.mp hA_range_bot
      exact Matrix.toEuclideanLin.injective (by simpa using hlin0)
    have hneA : ¬ (nonzeroEigenvalueIndices hA.isHermitian).Nonempty := by
      rintro ⟨j, hj⟩
      have heig0 : hA.isHermitian.eigenvalues = 0 :=
        hA.isHermitian.eigenvalues_eq_zero_iff.mpr hA0
      exact ((mem_nonzeroEigenvalueIndices_iff hA.isHermitian).mp hj) (congr_fun heig0 j)
    simp [minNonzeroEigenvalue_def, hneA, hneB]

/-- Range-restricted Loewner monotonicity of `minNonzeroEigenvalue`: if `A` and `B` are positive
semidefinite with `B - A` positive semidefinite and identical Euclidean ranges, then
`minNonzeroEigenvalue hA.isHermitian ≤ minNonzeroEigenvalue hB.isHermitian`. -/
theorem minNonzeroEigenvalue_mono_of_range_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : (B - A).PosSemidef)
    (hrange : A.toEuclideanLin.range = B.toEuclideanLin.range) :
    minNonzeroEigenvalue hA.isHermitian ≤ minNonzeroEigenvalue hB.isHermitian := by
  simpa using smul_minNonzeroEigenvalue_le_of_range_eq zero_le_one hA hB (by simpa using hBA)
    hrange

/-! ### 2. Support Span, Exploration Distributions, and Orthogonal Projection -/

/-- The Euclidean range of `coOccurrenceMatrix p` equals the linear span of the support actions
of `p`. -/
theorem range_toEuclideanLin_coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    (coOccurrenceMatrix p).toEuclideanLin.range =
      Submodule.span ℝ
        ((WithLp.toLp 2) '' {M : Fin d → ℝ | ∃ hM : M ∈ A, p ⟨M, hM⟩ ≠ 0}) := by
  let R := (coOccurrenceMatrix p).toEuclideanLin.range
  let W := Submodule.span ℝ ((WithLp.toLp 2) '' {M : Fin d → ℝ | ∃ hM : M ∈ A, p ⟨M, hM⟩ ≠ 0})
  change R = W
  suffices h_orth : Rᗮ = Wᗮ by
    rw [← Submodule.orthogonal_orthogonal R, ← Submodule.orthogonal_orthogonal W, h_orth]
  ext u
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hu w hw
    have hu_quad : dotProduct u.ofLp (coOccurrenceMatrix p *ᵥ u.ofLp) = 0 := by
      have h := hu ((coOccurrenceMatrix p).toEuclideanLin u) ⟨u, rfl⟩
      rwa [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_ofLp, dotProduct_comm] at h
    rw [dotProduct_coOccurrenceMatrix_mulVec] at hu_quad
    have hall : ∀ M : A, p M ≠ 0 → dotProduct M.1 u.ofLp = 0 := by
      intro M hMne
      have hterm0 : (p M).toReal * (dotProduct M.1 u.ofLp) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun M' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hu_quad M (Finset.mem_univ M)
      have hp_pos : 0 < (p M).toReal :=
        ENNReal.toReal_pos hMne (PMF.apply_ne_top p M)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hp_pos.ne')
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨M, ⟨hM, hpM⟩, rfl⟩
      rw [inner_euclideanSpace_eq_dotProduct]
      exact hall ⟨M, hM⟩ hpM
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx
      rw [inner_smul_left, hx, mul_zero]
  · intro hu v hv
    rcases hv with ⟨x, rfl⟩
    rw [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_ofLp,
      mulVec_coOccurrenceMatrix, sum_dotProduct]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    by_cases hpM : p M = 0
    · simp [hpM]
    · have hgen : WithLp.toLp 2 M.1 ∈ W :=
        Submodule.subset_span ⟨M.1, ⟨M.2, hpM⟩, rfl⟩
      have horth := hu (WithLp.toLp 2 M.1) hgen
      rw [inner_euclideanSpace_eq_dotProduct] at horth
      simp [horth]

/-- A probability mass function $\mu$ on $A$ is a spanning exploration distribution if $A$
contains at least one nonzero action and the support of $\mu$ has the same linear span as $A$. -/
@[nolint defsWithUnderscore]
def IsSpanningExplorationDist {d : ℕ} (A : Finset (Fin d → ℝ)) (μ : PMF A) : Prop :=
  (∃ M ∈ A, M ≠ 0) ∧
    Submodule.span ℝ {M : Fin d → ℝ | ∃ hM : M ∈ A, μ ⟨M, hM⟩ ≠ 0} =
      Submodule.span ℝ (A : Set (Fin d → ℝ))

theorem isSpanningExplorationDist_def {d : ℕ} (A : Finset (Fin d → ℝ)) (μ : PMF A) :
    IsSpanningExplorationDist A μ =
      ((∃ M ∈ A, M ≠ 0) ∧
        Submodule.span ℝ {M : Fin d → ℝ | ∃ hM : M ∈ A, μ ⟨M, hM⟩ ≠ 0} =
          Submodule.span ℝ (A : Set (Fin d → ℝ))) := by rfl

@[simp]
theorem isSpanningExplorationDist_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {μ : PMF A} :
    IsSpanningExplorationDist A μ ↔
      (∃ M ∈ A, M ≠ 0) ∧
        Submodule.span ℝ {M : Fin d → ℝ | ∃ hM : M ∈ A, μ ⟨M, hM⟩ ≠ 0} =
          Submodule.span ℝ (A : Set (Fin d → ℝ)) := by rfl

/-- Any distribution placing strictly positive mass on every element of `A` is a spanning
exploration distribution whenever `A` contains a nonzero vector. -/
theorem isSpanningExplorationDist_of_forall_ne_zero {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ : PMF A} (hne0 : ∃ M ∈ A, M ≠ 0) (hsupp : ∀ M : A, μ M ≠ 0) :
    IsSpanningExplorationDist A μ := by
  refine ⟨hne0, congr_arg (Submodule.span ℝ) ?_⟩
  ext M
  exact ⟨fun ⟨hM, _⟩ ↦ hM, fun hM ↦ ⟨hM, hsupp ⟨M, hM⟩⟩⟩

/-- Every uniform combinatorial action set contains a nonzero vector. -/
theorem IsUniformCombActionSet.exists_mem_ne_zero {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) : ∃ M ∈ A, M ≠ 0 := by
  obtain ⟨M, hM⟩ := hA.nonempty
  refine ⟨M, hM, fun h0 ↦ ?_⟩
  have hsum := hA.sum_eq hM
  simp only [h0, Pi.zero_apply, Finset.sum_const_zero] at hsum
  have hm : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hA.one_le
  linarith

/-- If `0 < γ`, `p` dominates `γ * μ` pointwise, and `μ` is a spanning exploration distribution,
then `p` is also a spanning exploration distribution. -/
theorem IsSpanningExplorationDist.of_domination {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) :
    IsSpanningExplorationDist A p := by
  refine ⟨hμ.1, le_antisymm ?_ ?_⟩
  · refine Submodule.span_mono ?_
    rintro M ⟨hM, _⟩
    exact hM
  · rw [← hμ.2]
    refine Submodule.span_mono ?_
    rintro M ⟨hM, hμM⟩
    refine ⟨hM, fun hp0 ↦ ?_⟩
    have hp_real0 : (p ⟨M, hM⟩).toReal = 0 := by simp [hp0]
    have hμ_pos : 0 < (μ ⟨M, hM⟩).toReal :=
      ENNReal.toReal_pos hμM (PMF.apply_ne_top μ ⟨M, hM⟩)
    linarith [hle ⟨M, hM⟩, mul_pos hγ hμ_pos]

private theorem map_toLp_span {d : ℕ} (S : Set (Fin d → ℝ)) :
    Submodule.span ℝ ((WithLp.toLp 2) '' S) =
      (Submodule.span ℝ S).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap := by
  simpa using (LinearMap.map_span (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap S).symm

/-- For any spanning exploration distribution `p`, the Euclidean range of `coOccurrenceMatrix p`
is the linear span of `A`. -/
theorem range_toEuclideanLin_coOccurrenceMatrix_of_spanning {d : ℕ} {A : Finset (Fin d → ℝ)}
    {p : PMF A} (hp : IsSpanningExplorationDist A p) :
    (coOccurrenceMatrix p).toEuclideanLin.range =
      Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ))) := by
  rw [range_toEuclideanLin_coOccurrenceMatrix, map_toLp_span, hp.2, ← map_toLp_span]

/-- Under $\gamma$-exploration domination over a spanning exploration distribution $\mu$, the
Euclidean range of `coOccurrenceMatrix p` equals the linear span of `A`. -/
theorem range_toEuclideanLin_coOccurrenceMatrix_of_domination {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) :
    (coOccurrenceMatrix p).toEuclideanLin.range =
      Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ))) :=
  range_toEuclideanLin_coOccurrenceMatrix_of_spanning (hμ.of_domination hγ hle)

private theorem starProjection_congr_submodule {d : ℕ}
    {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (v : EuclideanSpace ℝ (Fin d)) :
    U₁.starProjection v = U₂.starProjection v := by
  subst hU
  rfl

/-- Orthogonal projection identity: when `p` dominates $\gamma \mu$ for a spanning exploration
distribution $\mu$, $\Sigma(p) \Sigma(p)^+ x$ is the Euclidean orthogonal projection of $x$ onto
$\mathrm{span}(A)$. -/
theorem coOccurrenceMatrix_mul_pseudoInverse_eq_orthProj {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) (x : Fin d → ℝ) :
    (coOccurrenceMatrix p * (coOccurrenceMatrix p).covariancePseudoInverse) *ᵥ x =
      ((Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ)))).starProjection
        (WithLp.toLp 2 x)).ofLp := by
  have hproj := LinearMap.congr_fun
    (Matrix.toEuclideanLin_mul_covariancePseudoInverse (posSemidef_coOccurrenceMatrix p))
    (WithLp.toLp 2 x)
  have hsub := starProjection_congr_submodule
    (range_toEuclideanLin_coOccurrenceMatrix_of_domination hγ hle hμ) (WithLp.toLp 2 x)
  exact congr_arg WithLp.ofLp (hproj.trans hsub)

/-- Commuted orthogonal projection identity: $\Sigma(p)^+ \Sigma(p) x$ is the Euclidean orthogonal
projection of $x$ onto $\mathrm{span}(A)$. -/
theorem pseudoInverse_mul_coOccurrenceMatrix_eq_orthProj {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) (x : Fin d → ℝ) :
    ((coOccurrenceMatrix p).covariancePseudoInverse * coOccurrenceMatrix p) *ᵥ x =
      ((Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ)))).starProjection
        (WithLp.toLp 2 x)).ofLp := by
  rw [← (Matrix.commute_covariancePseudoInverse (coOccurrenceMatrix p)).eq]
  exact coOccurrenceMatrix_mul_pseudoInverse_eq_orthProj hγ hle hμ x

/-- Inner-product preservation on `A`: for every `R : Fin d → ℝ` and every `M ∈ A`,
$((\Sigma(p)^+ \Sigma(p)) R) \cdot M = R \cdot M$. -/
theorem dotProduct_pseudoInverse_mul_coOccurrenceMatrix_eq {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) (R : Fin d → ℝ) {M : Fin d → ℝ} (hM : M ∈ A) :
    dotProduct (((coOccurrenceMatrix p).covariancePseudoInverse * coOccurrenceMatrix p) *ᵥ R) M =
      dotProduct R M := by
  let W := Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ)))
  have hMW : WithLp.toLp 2 M ∈ W := Submodule.subset_span ⟨M, hM, rfl⟩
  rw [pseudoInverse_mul_coOccurrenceMatrix_eq_orthProj hγ hle hμ R]
  change (W.starProjection (WithLp.toLp 2 R)).ofLp ⬝ᵥ (WithLp.toLp 2 M).ofLp =
    (WithLp.toLp 2 R).ofLp ⬝ᵥ (WithLp.toLp 2 M).ofLp
  rw [← inner_euclideanSpace_eq_dotProduct, ← inner_euclideanSpace_eq_dotProduct]
  have horth := Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 R) (WithLp.toLp 2 M) hMW
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- One-step unbiasedness of `rewardEstimate` along every action $M \in A$ whenever `p` dominates
$\gamma \mu$ for a spanning exploration distribution $\mu$. -/
theorem sum_pmf_dotProduct_rewardEstimate_eq {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) (R : Fin d → ℝ) {M : Fin d → ℝ} (hM : M ∈ A) :
    ∑ M' : A, (p M').toReal * dotProduct (rewardEstimate p (dotProduct R M'.1) M'.1) M =
      dotProduct R M := by
  calc
    ∑ M' : A, (p M').toReal * dotProduct (rewardEstimate p (dotProduct R M'.1) M'.1) M
      = dotProduct (∑ M' : A, (p M').toReal • rewardEstimate p (dotProduct R M'.1) M'.1) M := by
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun M' _ ↦ ?_
        rw [smul_dotProduct, smul_eq_mul]
    _ = dotProduct
          (((coOccurrenceMatrix p).covariancePseudoInverse * coOccurrenceMatrix p) *ᵥ R) M := by
        rw [sum_pmf_smul_rewardEstimate]
    _ = dotProduct R M :=
        dotProduct_pseudoInverse_mul_coOccurrenceMatrix_eq hγ hle hμ R hM

/-- The co-occurrence matrix of a spanning exploration distribution is nonzero. -/
theorem coOccurrenceMatrix_ne_zero_of_spanning {d : ℕ} {A : Finset (Fin d → ℝ)} {μ : PMF A}
    (hμ : IsSpanningExplorationDist A μ) :
    coOccurrenceMatrix μ ≠ 0 := by
  intro h0
  obtain ⟨M₀, hM₀A, hM₀ne⟩ := hμ.1
  have hrange0 : (coOccurrenceMatrix μ).toEuclideanLin.range = ⊥ := by
    rw [h0, map_zero, LinearMap.range_zero]
  rw [range_toEuclideanLin_coOccurrenceMatrix_of_spanning hμ] at hrange0
  have hmem : WithLp.toLp 2 M₀ ∈
      Submodule.span ℝ ((WithLp.toLp 2) '' (A : Set (Fin d → ℝ))) :=
    Submodule.subset_span ⟨M₀, hM₀A, rfl⟩
  rw [hrange0, Submodule.mem_bot] at hmem
  exact hM₀ne (congr_arg WithLp.ofLp hmem)

/-- Every spanning exploration distribution has strictly positive `minNonzeroEigenvalue`. -/
theorem minNonzeroEigenvalue_coOccurrenceMatrix_pos {d : ℕ} {A : Finset (Fin d → ℝ)} {μ : PMF A}
    (hμ : IsSpanningExplorationDist A μ) :
    0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
  minNonzeroEigenvalue_pos_of_ne_zero (posSemidef_coOccurrenceMatrix μ)
    (coOccurrenceMatrix_ne_zero_of_spanning hμ)

/-- Minimum nonzero eigenvalue lower bound under $\gamma$-exploration domination:
$\gamma \lambda_{\min}(\Sigma(\mu)) \le \lambda_{\min}(\Sigma(p))$. -/
theorem mul_minNonzeroEigenvalue_le_of_domination {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) :
    γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) ≤
      minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p) := by
  have hrange_eq :
      (coOccurrenceMatrix μ).toEuclideanLin.range =
        (coOccurrenceMatrix p).toEuclideanLin.range := by
    rw [range_toEuclideanLin_coOccurrenceMatrix_of_spanning hμ,
      range_toEuclideanLin_coOccurrenceMatrix_of_domination hγ hle hμ]
  exact smul_minNonzeroEigenvalue_le_of_range_eq hγ.le (posSemidef_coOccurrenceMatrix μ)
    (posSemidef_coOccurrenceMatrix p) (posSemidef_coOccurrenceMatrix_sub_smul hle) hrange_eq

/-! ### 3. Spectral Second-Moment Bounds for the Pseudo-Inverse Estimator -/

/-- Symmetry identity `(Σ⁺ *ᵥ M) ⬝ᵥ (Σ⁺ *ᵥ M) = M ⬝ᵥ ((Σ⁺ ^ 2) *ᵥ M)`. -/
theorem dotProduct_pseudoInverse_mulVec_self_eq_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (x : Fin d → ℝ) :
    dotProduct (S.covariancePseudoInverse *ᵥ x) (S.covariancePseudoInverse *ᵥ x) =
      dotProduct x ((S.covariancePseudoInverse ^ 2) *ᵥ x) := by
  have hsymm : S.covariancePseudoInverseᵀ = S.covariancePseudoInverse :=
    (Matrix.posSemidef_covariancePseudoInverse S).isHermitian
  rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
    dotProduct_comm]

/-- Exact trace-like identity for the expected squared pseudo-inverse action norm:
$\sum_{M \in A} p(M) \|\Sigma(p)^+ M\|_2^2 = \sum_{i = 1}^d \lambda_i(\Sigma(p))^{-1}$. -/
theorem sum_pmf_dotProduct_pseudoInverse_sq_eq_sum_inv {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) :
    ∑ M : A,
        (p M).toReal *
          dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1) =
      ∑ i : Fin d, ((isHermitian_coOccurrenceMatrix p).eigenvalues i)⁻¹ := by
  let hS := isHermitian_coOccurrenceMatrix p
  have hS_psd := posSemidef_coOccurrenceMatrix p
  simp_rw [dotProduct_pseudoInverse_mulVec_eq_sum hS_psd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull :
      ∑ M : A,
          (p M).toReal *
            ((hS.eigenvalues i)⁻¹ ^ 2 * (dotProduct (hS.eigenvectorBasis i).ofLp M.1) ^ 2) =
        (hS.eigenvalues i)⁻¹ ^ 2 *
          ∑ M : A, (p M).toReal * (dotProduct M.1 (hS.eigenvectorBasis i).ofLp) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [dotProduct_comm _ M.1]
    ring
  rw [hpull, ← dotProduct_coOccurrenceMatrix_mulVec, dotProduct_eigenvectorBasis_mulVec]
  by_cases hi : hS.eigenvalues i = 0
  · simp [hi]
  · rw [sq, mul_assoc, inv_mul_cancel₀ hi, mul_one]

/-- One-step spectral variance bound: for any distribution $p \in \Delta(A)$,
$\mathbb{E}_{M \sim p}[\|\Sigma(p)^+ M\|_2^2] \le d \lambda_{\min}(\Sigma(p))^{-1}$. -/
theorem sum_pmf_dotProduct_pseudoInverse_sq_le {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    ∑ M : A,
        (p M).toReal *
          dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1) ≤
      (d : ℝ) * (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ := by
  let hS := isHermitian_coOccurrenceMatrix p
  have hS_psd := posSemidef_coOccurrenceMatrix p
  rw [sum_pmf_dotProduct_pseudoInverse_sq_eq_sum_inv]
  calc
    ∑ i : Fin d, (hS.eigenvalues i)⁻¹
      ≤ ∑ _i : Fin d, (minNonzeroEigenvalue hS)⁻¹ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : hS.eigenvalues i = 0
        · simp [hi, inv_nonneg.mpr (minNonzeroEigenvalue_nonneg_of_posSemidef hS_psd)]
        · have hpos : 0 < minNonzeroEigenvalue hS := by
            have hne : (nonzeroEigenvalueIndices hS).Nonempty :=
              ⟨i, (mem_nonzeroEigenvalueIndices_iff hS).mpr hi⟩
            rw [minNonzeroEigenvalue_eq_inf_of_nonempty hS hne, Finset.lt_inf'_iff]
            intro j hj
            exact lt_of_le_of_ne (hS_psd.eigenvalues_nonneg j)
              (Ne.symm ((mem_nonzeroEigenvalueIndices_iff hS).mp hj))
          exact inv_anti₀ hpos (minNonzeroEigenvalue_le_of_ne_zero hS hi)
    _ = (d : ℝ) * (minNonzeroEigenvalue hS)⁻¹ := by simp

/-- Quadratic-form version $\mathbb{E}_{M \sim p}[M^\top (\Sigma(p)^+)^2 M] \le
d \lambda_{\min}(\Sigma(p))^{-1}$. -/
theorem sum_pmf_dotProduct_pseudoInverse_pow_two_le {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) :
    ∑ M : A,
        (p M).toReal *
          dotProduct M.1 (((coOccurrenceMatrix p).covariancePseudoInverse ^ 2) *ᵥ M.1) ≤
      (d : ℝ) * (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ := by
  simp_rw [← dotProduct_pseudoInverse_mulVec_self_eq_sq]
  exact sum_pmf_dotProduct_pseudoInverse_sq_le p

/-- Whenever every scale learner's policy dominates $\gamma \mu$, the Master Multi-Scale
step kernel at every round $t$ along any trajectory $\omega$ also dominates $\gamma \mu$. -/
theorem masterStepKernel_ge_mul_exploration {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ}
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (R : Fin T → Fin d → ℝ) (t : Fin T) (ω : Fin T → A) (M : A) :
    γ * (μ M).toReal ≤
      (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
        (takePrefix t ω) M).toReal := by
  rw [banditStepKernel_multiScaleMasterLearner_eq K H hK hH scaleAlg R t ω]
  refine le_toReal_uniformMixturePMF_of_forall_le hK fun k ↦ ?_
  rw [scaleMetaDayPolicy_def]
  exact hdom k _ _ _ M

/-- Prefix-weighted trajectory bound on $\mathbb{E}[f(\omega_{<t}) \|\Sigma_t^+ M_t\|_2^2]$ along
`multiScaleMasterLearner` when all scale policies dominate $\gamma \mu$. -/
theorem expect_master_prefix_mul_pseudoInverse_sq_le {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (R : Fin T → Fin d → ℝ) (t : Fin T) {f : (Fin t → A) → ℝ} (hf : ∀ hist, 0 ≤ f hist) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          (f (takePrefix t ω) *
            dotProduct
              ((coOccurrenceMatrix
                (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
                  (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
              ((coOccurrenceMatrix
                (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
                  (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)) ≤
      ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) *
        ∑ ω : Fin T → A,
          (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
            f (takePrefix t ω) := by
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  rw [expect_bandit_cond_prefix_mul_step master R t f
    (fun hist M ↦
      dotProduct
        ((coOccurrenceMatrix (banditStepKernel master R t hist)).covariancePseudoInverse *ᵥ M.1)
        ((coOccurrenceMatrix (banditStepKernel master R t hist)).covariancePseudoInverse *ᵥ M.1))]
  rw [Finset.mul_sum]
  have hlμ : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  let p := banditStepKernel master R t (takePrefix t ω)
  have hp_dom : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal :=
    masterStepKernel_ge_mul_exploration hK hH hdom R t ω
  have hlp : γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) ≤
      minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p) :=
    mul_minNonzeroEigenvalue_le_of_domination hγ hp_dom hμ
  have hcond :
      ∑ M : A, (p M).toReal *
          dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1) ≤
        (d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
    calc
      ∑ M : A, (p M).toReal *
          dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
        ≤ (d : ℝ) * (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ :=
          sum_pmf_dotProduct_pseudoInverse_sq_le p
      _ ≤ (d : ℝ) * (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hγ hlμ) hlp) (Nat.cast_nonneg d)
      _ = (d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) :=
          (div_eq_mul_inv _ _).symm
  calc
    (banditTrajectoryPMF master R ω).toReal *
        (f (takePrefix t ω) *
          ∑ M : A, (p M).toReal *
            dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1)
              ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1))
      ≤ (banditTrajectoryPMF master R ω).toReal *
          (f (takePrefix t ω) *
            ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcond (hf (takePrefix t ω)))
          ENNReal.toReal_nonneg
    _ = (d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) *
          ((banditTrajectoryPMF master R ω).toReal * f (takePrefix t ω)) := by ring

/-- Trajectory expectation bound $\mathbb{E}[M_t^\top \Sigma_t^{+2} M_t] \le
d / (\gamma \lambda_{\min}(\Sigma(\mu)))$ along `multiScaleMasterLearner` at any round $t$. -/
theorem expect_master_pseudoInverse_sq_le {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (R : Fin T → Fin d → ℝ) (t : Fin T) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          dotProduct
            ((coOccurrenceMatrix
              (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
                (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
            ((coOccurrenceMatrix
              (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
                (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1) ≤
      (d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  have : Nonempty A := hA.to_subtype
  have h := expect_master_prefix_mul_pseudoInverse_sq_le hK hH hγ hμ hdom R t
    (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  simpa only [one_mul, mul_one, PMF.sum_toReal_eq_one] using h

/-! ### 4. Barycentric Spanner Exploration Eigenvalue Transfer and Counterexample -/

/-- Each vector `b j` of an approximate barycentric spanner of `(A : Set (Fin d → ℝ))` belongs to
the finite set `A`. -/
theorem spanner_mem {d : ℕ} {A : Finset (Fin d → ℝ)} {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b) (j : Fin d) :
    b j ∈ A :=
  Finset.mem_coe.mp ((Optimization.isApproxBarycentricSpanner_iff.mp hb).1 j)

/-- The vectors of any approximate barycentric spanner on a spanning subset `A ⊆ (Fin d → ℝ)` are
pairwise distinct (`Function.Injective b`). -/
theorem injective_of_isApproxBarycentricSpanner {d : ℕ} {C : ℝ} {A : Set (Fin d → ℝ)}
    {b : Fin d → Fin d → ℝ} (hb : Optimization.IsApproxBarycentricSpanner C A b)
    (hspan : Submodule.span ℝ A = ⊤) :
    Function.Injective b := by
  intro j₁ j₂ hjj
  let B := Optimization.barycentricSpannerMatrix b
  have hunit : IsUnit B.det := hb.isUnit_det hspan
  have hmul : B *ᵥ Pi.single j₁ (1 : ℝ) = B *ᵥ Pi.single j₂ (1 : ℝ) := by
    rw [Optimization.barycentricSpannerMatrix_mulVec,
      Optimization.barycentricSpannerMatrix_mulVec,
      Fintype.sum_eq_single j₁ (fun k hk ↦ by simp [hk]),
      Fintype.sum_eq_single j₂ (fun k hk ↦ by simp [hk])]
    simp [hjj]
  have hinv := congr_arg (B⁻¹ *ᵥ ·) hmul
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec] at hinv
  have hval := congr_fun hinv j₁
  by_contra hne
  simp [hne] at hval

private noncomputable def spannerUniformWeights {d : ℕ} {A : Finset (Fin d → ℝ)}
    (b : Fin d → Fin d → ℝ) (M : A) : ℝ := by
  classical
  exact if M.1 ∈ Set.range b then (d : ℝ)⁻¹ else 0

private theorem spannerUniformWeights_of_mem {d : ℕ} {A : Finset (Fin d → ℝ)}
    {b : Fin d → Fin d → ℝ} {M : A} (hM : M.1 ∈ Set.range b) :
    spannerUniformWeights b M = (d : ℝ)⁻¹ := by
  classical
  change (if M.1 ∈ Set.range b then (d : ℝ)⁻¹ else 0) = (d : ℝ)⁻¹
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hM)

private theorem spannerUniformWeights_of_notMem {d : ℕ} {A : Finset (Fin d → ℝ)}
    {b : Fin d → Fin d → ℝ} {M : A} (hM : M.1 ∉ Set.range b) :
    spannerUniformWeights b M = 0 := by
  classical
  change (if M.1 ∈ Set.range b then (d : ℝ)⁻¹ else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hM h)

private theorem isProbDist_spannerUniform {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d) {C : ℝ}
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    ProbabilityTheory.IsProbDist (spannerUniformWeights (A := A) b) := by
  classical
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun M ↦ ?_, ?_⟩
  · by_cases hM : M.1 ∈ Set.range b
    · rw [spannerUniformWeights_of_mem hM]
      exact inv_nonneg.mpr (Nat.cast_nonneg d)
    · rw [spannerUniformWeights_of_notMem hM]
  · let g : Fin d → A := fun j ↦ ⟨b j, spanner_mem hb j⟩
    have hginj : Function.Injective g := fun j₁ j₂ h ↦
      injective_of_isApproxBarycentricSpanner hb hspan (congr_arg Subtype.val h)
    have hmem : ∀ M : A, spannerUniformWeights b M =
        if M ∈ Finset.univ.image g then (d : ℝ)⁻¹ else 0 := by
      intro M
      have hiff : M.1 ∈ Set.range b ↔ M ∈ Finset.univ.image g := by
        simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩,
          fun ⟨j, hj⟩ ↦ ⟨j, congr_arg Subtype.val hj⟩⟩
      by_cases hMr : M.1 ∈ Set.range b
      · rw [spannerUniformWeights_of_mem hMr,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mp hMr))]
      · rw [spannerUniformWeights_of_notMem hMr,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hMr (hiff.mpr h))]
    simp_rw [hmem]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset A).filter (· ∈ Finset.univ.image g) =
        Finset.univ.image g := by
      ext M
      simp
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
    rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ hginj, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd0]

/-- Uniform exploration probability mass function on $A$ supported on the $d$ vectors of a
$C$-approximate barycentric spanner $b$ of a spanning action set $A \subseteq \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def spannerUniformPMF {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d) {C : ℝ}
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) : PMF A :=
  (isProbDist_spannerUniform hd hb hspan).toPMF

/-- Actions in `Set.range b` receive probability mass `1 / d` under `spannerUniformPMF`. -/
theorem toReal_spannerUniformPMF_of_mem_range {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) {M : A} (hM : M.1 ∈ Set.range b) :
    (spannerUniformPMF hd hb hspan M).toReal = (d : ℝ)⁻¹ := by
  rw [spannerUniformPMF,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_spannerUniform hd hb hspan) M,
    spannerUniformWeights_of_mem hM]

/-- Actions outside `Set.range b` receive probability mass `0` under `spannerUniformPMF`. -/
theorem toReal_spannerUniformPMF_of_notMem_range {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) {M : A} (hM : M.1 ∉ Set.range b) :
    (spannerUniformPMF hd hb hspan M).toReal = 0 := by
  rw [spannerUniformPMF,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_spannerUniform hd hb hspan) M,
    spannerUniformWeights_of_notMem hM]

/-- Each spanner vector `b j` receives probability mass `1 / d` under `spannerUniformPMF`. -/
theorem toReal_spannerUniformPMF_spanner {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d) {C : ℝ}
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) (j : Fin d) :
    (spannerUniformPMF hd hb hspan ⟨b j, spanner_mem hb j⟩).toReal = (d : ℝ)⁻¹ :=
  toReal_spannerUniformPMF_of_mem_range hd hb hspan ⟨j, rfl⟩

/-- `spannerUniformPMF` equals the uniform mixture of point masses at `b j`. -/
theorem spannerUniformPMF_eq_uniformMixturePMF {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    spannerUniformPMF hd hb hspan =
      uniformMixturePMF hd fun j : Fin d ↦ PMF.pure ⟨b j, spanner_mem hb j⟩ := by
  classical
  ext M
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ M) (PMF.apply_ne_top _ M),
    toReal_uniformMixturePMF_apply]
  by_cases hM : M.1 ∈ Set.range b
  · rw [toReal_spannerUniformPMF_of_mem_range hd hb hspan hM]
    rcases hM with ⟨j₀, hj₀⟩
    have hMj₀ : (⟨b j₀, spanner_mem hb j₀⟩ : A) = M := Subtype.ext hj₀
    have hinj := injective_of_isApproxBarycentricSpanner hb hspan
    rw [Fintype.sum_eq_single j₀]
    · simp [PMF.pure_apply, hMj₀]
    · intro j hj
      have hne : M ≠ ⟨b j, spanner_mem hb j⟩ := by
        intro heq
        exact hj (hinj (hj₀.trans (congr_arg Subtype.val heq)).symm)
      simp [PMF.pure_apply, hne]
  · rw [toReal_spannerUniformPMF_of_notMem_range hd hb hspan hM]
    have hsum0 : ∑ j : Fin d, (PMF.pure (⟨b j, spanner_mem hb j⟩ : A) M).toReal = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : M ≠ ⟨b j, spanner_mem hb j⟩ :=
        fun heq ↦ hM ⟨j, (congr_arg Subtype.val heq).symm⟩
      simp [PMF.pure_apply, hne]
    rw [hsum0, mul_zero]

/-- The co-occurrence matrix of `spannerUniformPMF` equals
`Optimization.spannerCoOccurrence b`. -/
theorem coOccurrenceMatrix_spannerUniformPMF {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    coOccurrenceMatrix (spannerUniformPMF hd hb hspan) = Optimization.spannerCoOccurrence b := by
  rw [spannerUniformPMF_eq_uniformMixturePMF, coOccurrenceMatrix_uniformMixturePMF,
    Optimization.spannerCoOccurrence_eq_sum_outer, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  classical
  rw [coOccurrenceMatrix_def, Fintype.sum_eq_single (⟨b j, spanner_mem hb j⟩ : A)]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_smul, outerProdMatrix_def]
  · intro M hM
    rw [PMF.pure_apply_of_ne _ _ hM, ENNReal.toReal_zero, zero_smul]

/-- The co-occurrence matrix of `spannerUniformPMF` is strictly positive definite. -/
theorem posDef_coOccurrenceMatrix_spannerUniformPMF {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    (coOccurrenceMatrix (spannerUniformPMF hd hb hspan)).PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [coOccurrenceMatrix_spannerUniformPMF]
  exact Optimization.spannerCoOccurrence_posDef (hb.isUnit_det hspan)

/-- `spannerUniformPMF` is a spanning exploration distribution on `A`. -/
theorem isSpanningExplorationDist_spannerUniformPMF {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    IsSpanningExplorationDist A (spannerUniformPMF hd hb hspan) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  have hb0_ne : b ⟨0, hd⟩ ≠ 0 := by
    intro h0
    have hdet0 : (Optimization.barycentricSpannerMatrix b).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, hd⟩ fun i ↦ ?_
      simpa using congr_fun h0 i
    exact (hb.isUnit_det hspan).ne_zero hdet0
  refine ⟨⟨b ⟨0, hd⟩, spanner_mem hb ⟨0, hd⟩, hb0_ne⟩, ?_⟩
  rw [hspan]
  have hsupp_eq : {M : Fin d → ℝ | ∃ hM : M ∈ A, spannerUniformPMF hd hb hspan ⟨M, hM⟩ ≠ 0} =
      Set.range b := by
    ext M
    constructor
    · rintro ⟨hM, hne⟩
      by_contra hnot
      have hreal0 := toReal_spannerUniformPMF_of_notMem_range hd hb hspan (M := ⟨M, hM⟩) hnot
      exact (ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)).ne' hreal0
    · rintro ⟨j, rfl⟩
      refine ⟨spanner_mem hb j, fun h0 ↦ ?_⟩
      have hreal := toReal_spannerUniformPMF_spanner hd hb hspan j
      rw [h0, ENNReal.toReal_zero] at hreal
      exact inv_ne_zero hd0 hreal.symm
  rw [hsupp_eq]
  exact hb.span_range_eq_top hspan

/-- For `spannerUniformPMF`, `minNonzeroEigenvalue` coincides with `minEigenvalue`. -/
theorem minNonzeroEigenvalue_spannerUniformPMF_eq {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) :
    minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) =
      minEigenvalue hd (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) :=
  minNonzeroEigenvalue_eq_minEigenvalue_of_posDef hd
    (posDef_coOccurrenceMatrix_spannerUniformPMF hd hb hspan)

/-- Relative eigenvalue transfer for a $C$-approximate barycentric spanner: for every reference
distribution $\mu'$ on $A$ and $C > 0$,
$\lambda_{\min}(\Sigma(\mu')) / (C^2 d^2) \le \lambda_{\min}(\Sigma(\mu))$. -/
theorem spanner_minEigenvalue_ge_div {d : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    {C : ℝ} (hC : 0 < C) {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤) (μ' : PMF A) :
    minEigenvalue hd (isHermitian_coOccurrenceMatrix μ') / (C ^ 2 * (d : ℝ) ^ 2) ≤
      minEigenvalue hd (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdenom_pos : 0 < C ^ 2 * (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hdenom_pos, mul_comm _ (C ^ 2 * (d : ℝ) ^ 2)]
  let c := C ^ 2 * (d : ℝ) ^ 2
  have hloewner :
      (c • coOccurrenceMatrix (spannerUniformPMF hd hb hspan) -
        coOccurrenceMatrix μ').PosSemidef := by
    rw [coOccurrenceMatrix_spannerUniformPMF, coOccurrenceMatrix_def]
    simpa [c, Fintype.card_fin, outerProdMatrix_def] using
      Optimization.spannerCoOccurrence_sub_sum_outer_posSemidef hb
        (w := fun M : A ↦ (μ' M).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg)
        μ'.sum_toReal_eq_one
        (f := fun M : A ↦ M.1)
        (fun M ↦ M.2)
  have hc_herm : (c • coOccurrenceMatrix (spannerUniformPMF hd hb hspan)).IsHermitian :=
    ((posSemidef_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)).smul
      hdenom_pos.le).isHermitian
  rw [← minEigenvalue_smul_of_nonneg hd
    (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) hdenom_pos.le hc_herm]
  exact minEigenvalue_mono_of_sub_posSemidef hd (isHermitian_coOccurrenceMatrix μ') hc_herm
    hloewner

/-- Repaired $1 / (C^2 d^3)$ minimum-eigenvalue lower bound for `spannerUniformPMF` whenever $A$
admits a reference distribution $\mu'$ with $\lambda_{\min}(\Sigma(\mu')) \ge 1 / d$. -/
theorem spanner_minEigenvalue_ge_inv_cube_of_exists {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A, 1 / (d : ℝ) ≤ minEigenvalue hd (isHermitian_coOccurrenceMatrix μ')) :
    1 / (C ^ 2 * (d : ℝ) ^ 3) ≤
      minEigenvalue hd (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) := by
  rcases hjohn with ⟨μ', hμ'⟩
  have hdenom_nonneg : 0 ≤ C ^ 2 * (d : ℝ) ^ 2 := by positivity
  calc
    1 / (C ^ 2 * (d : ℝ) ^ 3) = (1 / (d : ℝ)) / (C ^ 2 * (d : ℝ) ^ 2) := by
      rw [div_div]
      ring_nf
    _ ≤ minEigenvalue hd (isHermitian_coOccurrenceMatrix μ') / (C ^ 2 * (d : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hμ' hdenom_nonneg
    _ ≤ minEigenvalue hd (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) :=
      spanner_minEigenvalue_ge_div hd hC hb hspan μ'

/-- Specialization of `spanner_minEigenvalue_ge_inv_cube_of_exists` to $C = 2$, giving
$1 / (4 d^3) \le \lambda_{\min}(\Sigma(\mu))$. -/
theorem spanner_minEigenvalue_ge_inv_four_cube_of_exists {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A, 1 / (d : ℝ) ≤ minEigenvalue hd (isHermitian_coOccurrenceMatrix μ')) :
    1 / (4 * (d : ℝ) ^ 3) ≤
      minEigenvalue hd (isHermitian_coOccurrenceMatrix (spannerUniformPMF hd hb hspan)) := by
  have h := spanner_minEigenvalue_ge_inv_cube_of_exists hd (by norm_num : (0 : ℝ) < 2) hb hspan
    hjohn
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-! ### 5. Counterexample ($d = 20, m = 9$) to Unrestricted $1 / (4 d^3)$ Spanner Bound -/

private theorem sum_fin_twenty (f : Fin 20 → ℝ) :
    ∑ i : Fin 20, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  ring_nf
  rfl

private def counterexampleSpanner (j i : Fin 20) : ℝ :=
  if j.1 < 10 then
    if i.1 < 10 then
      if i.1 = j.1 ∨ (i.1 < j.1 ∧ (j.1 - i.1) % 2 = 1) then 1 else 0
    else
      if i.1 - 10 < 8 - (j.1 + 1) / 2 then 1 else 0
  else
    if i.1 < 10 then 0
    else if i.1 ≠ j.1 then 1 else 0

private noncomputable def counterexampleActionSet : Finset (Fin 20 → ℝ) := by
  classical
  exact Finset.univ.image counterexampleSpanner

private def counterexampleTestVec : Fin 20 → ℝ :=
  ![1, -1, 1, -2, 3, -5, 8, -13, 21, -34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem mem_counterexampleActionSet (j : Fin 20) :
    counterexampleSpanner j ∈ counterexampleActionSet := by
  classical
  change counterexampleSpanner j ∈ Finset.univ.image counterexampleSpanner
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private theorem isUniformCombActionSet_counterexample :
    IsUniformCombActionSet 9 counterexampleActionSet := by
  classical
  rw [isUniformCombActionSet_iff]
  refine ⟨⟨counterexampleSpanner 0, mem_counterexampleActionSet 0⟩,
    by decide, by decide, ?_⟩
  intro M hM
  change M ∈ Finset.univ.image counterexampleSpanner at hM
  rcases Finset.mem_image.mp hM with ⟨j, _, rfl⟩
  refine ⟨isBinaryVector_iff.mpr fun i ↦ ?_, ?_⟩
  · simp only [counterexampleSpanner]
    split_ifs <;> simp
  · rw [sum_fin_twenty]
    fin_cases j <;> simp [counterexampleSpanner] <;> norm_num

private theorem ker_counterexampleSpanner_eq_zero (a : Fin 20 → ℝ)
    (ha : Optimization.barycentricSpannerMatrix counterexampleSpanner *ᵥ a = 0) :
    a = 0 := by
  have hrow : ∀ i : Fin 20,
      ∑ j : Fin 20, counterexampleSpanner j i * a j = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun ha i
  simp only [sum_fin_twenty, counterexampleSpanner] at hrow
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6; have h7 := hrow 7
  have h8 := hrow 8; have h9 := hrow 9; have h10 := hrow 10; have h11 := hrow 11
  have h12 := hrow 12; have h13 := hrow 13; have h14 := hrow 14; have h15 := hrow 15
  have h16 := hrow 16; have h17 := hrow 17; have h18 := hrow 18; have h19 := hrow 19
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  norm_num at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  ext i
  rw [Pi.zero_apply]
  fin_cases i <;> dsimp <;> linarith

private theorem span_counterexampleActionSet_eq_top :
    Submodule.span ℝ (counterexampleActionSet : Set (Fin 20 → ℝ)) = ⊤ := by
  let B := Optimization.barycentricSpannerMatrix counterexampleSpanner
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    exact ker_counterexampleSpanner_eq_zero a ha
  have hsurj : Function.Surjective B.mulVecLin := LinearMap.surjective_of_injective hinj
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, rfl⟩ := hsurj y
  change B *ᵥ a ∈ Submodule.span ℝ (counterexampleActionSet : Set (Fin 20 → ℝ))
  rw [Optimization.barycentricSpannerMatrix_mulVec]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (a j) (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (mem_counterexampleActionSet j)

private theorem isOneApproxSpanner_counterexample :
    Optimization.IsApproxBarycentricSpanner 1 (counterexampleActionSet : Set (Fin 20 → ℝ))
      counterexampleSpanner := by
  classical
  rw [Optimization.isApproxBarycentricSpanner_iff]
  refine ⟨fun j ↦ Finset.mem_coe.mpr (mem_counterexampleActionSet j), ?_⟩
  intro x hx
  have hx' : x ∈ Finset.univ.image counterexampleSpanner := Finset.mem_coe.mp hx
  rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
  refine ⟨Pi.single j 1, fun k ↦ ?_, ?_⟩
  · by_cases hkj : k = j <;> simp [hkj]
  · rw [Optimization.barycentricSpannerMatrix_mulVec,
      Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])]
    simp

private theorem dotProduct_counterexampleSpanner_testVec (j : Fin 20) :
    dotProduct (counterexampleSpanner j) counterexampleTestVec = if j = 0 then 1 else 0 := by
  rw [dotProduct, sum_fin_twenty]
  fin_cases j <;> simp [counterexampleSpanner, counterexampleTestVec] <;> norm_num

private theorem dotProduct_counterexampleTestVec_self :
    dotProduct counterexampleTestVec counterexampleTestVec = 1871 := by
  rw [dotProduct, sum_fin_twenty]
  simp [counterexampleTestVec]
  norm_num

/-- Genuine counterexample ($d = 20, m = 9$) showing that on a spanning uniform combinatorial
action set $A \subseteq \{0, 1\}^{20}$ of action size $m = 9$, even an exact ($1$-approximate,
hence $2$-approximate) barycentric spanner can have uniform co-occurrence minimum eigenvalue
strictly below $1 / (4 \cdot 20^3)$ (and hence strictly below $1 / 20^3$). -/
theorem exists_uniformCombActionSet_spanner_minEigenvalue_lt :
    ∃ (A : Finset (Fin 20 → ℝ)) (b : Fin 20 → Fin 20 → ℝ)
      (hb₁ : Optimization.IsApproxBarycentricSpanner 1 (A : Set (Fin 20 → ℝ)) b)
      (hb₂ : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin 20 → ℝ)) b)
      (hspan : Submodule.span ℝ (A : Set (Fin 20 → ℝ)) = ⊤),
      IsUniformCombActionSet 9 A ∧
        minEigenvalue (by decide : 1 ≤ 20)
          (isHermitian_coOccurrenceMatrix (spannerUniformPMF (by decide : 1 ≤ 20) hb₂ hspan)) <
          1 / (4 * (20 : ℝ) ^ 3) ∧
        minEigenvalue (by decide : 1 ≤ 20)
          (isHermitian_coOccurrenceMatrix (spannerUniformPMF (by decide : 1 ≤ 20) hb₁ hspan)) <
          1 / ((20 : ℝ) ^ 3) := by
  have hb₁ := isOneApproxSpanner_counterexample
  have hb₂ : Optimization.IsApproxBarycentricSpanner 2
      (counterexampleActionSet : Set (Fin 20 → ℝ)) counterexampleSpanner :=
    hb₁.mono (by norm_num)
  have hspan := span_counterexampleActionSet_eq_top
  refine ⟨counterexampleActionSet, counterexampleSpanner, hb₁, hb₂, hspan,
    isUniformCombActionSet_counterexample, ?_⟩
  have hquad_spanner :
      dotProduct counterexampleTestVec
        (Optimization.spannerCoOccurrence counterexampleSpanner *ᵥ counterexampleTestVec) =
        1 / 20 := by
    rw [Optimization.spannerCoOccurrence_eq_sum_outer, Fintype.card_fin, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ j : Fin 20,
        dotProduct counterexampleTestVec
          (Matrix.of (fun i k ↦ counterexampleSpanner j i * counterexampleSpanner j k) *ᵥ
            counterexampleTestVec) =
          (dotProduct (counterexampleSpanner j) counterexampleTestVec) ^ 2 := fun j ↦ by
      rw [← outerProdMatrix_def]
      exact dotProduct_outerProdMatrix_mulVec (counterexampleSpanner j) counterexampleTestVec
    simp_rw [hterm, dotProduct_counterexampleSpanner_testVec]
    rw [Fintype.sum_eq_single (0 : Fin 20) (fun j hj ↦ by simp [hj])]
    norm_num
  have hle_bound : ∀ {C : ℝ}
      (hb : Optimization.IsApproxBarycentricSpanner C
        (counterexampleActionSet : Set (Fin 20 → ℝ)) counterexampleSpanner),
      minEigenvalue (by decide : 1 ≤ 20)
        (isHermitian_coOccurrenceMatrix (spannerUniformPMF (by decide : 1 ≤ 20) hb hspan)) ≤
        1 / 37420 := by
    intro C hb
    let ev := minEigenvalue (by decide : 1 ≤ 20)
      (isHermitian_coOccurrenceMatrix (spannerUniformPMF (by decide : 1 ≤ 20) hb hspan))
    have hray : ev * dotProduct counterexampleTestVec counterexampleTestVec ≤
        dotProduct counterexampleTestVec
          (coOccurrenceMatrix (spannerUniformPMF (by decide : 1 ≤ 20) hb hspan) *ᵥ
            counterexampleTestVec) :=
      minEigenvalue_mul_dotProduct_le (by decide : 1 ≤ 20) _ counterexampleTestVec
    rw [dotProduct_counterexampleTestVec_self, coOccurrenceMatrix_spannerUniformPMF,
      hquad_spanner] at hray
    change ev ≤ 1 / 37420
    linarith
  exact ⟨lt_of_le_of_lt (hle_bound hb₂) (by norm_num),
    lt_of_le_of_lt (hle_bound hb₁) (by norm_num)⟩

end Papers.arxiv_2602_02087
