module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Raj Bhandari, Adarsh Singh, Jianxi
   Gao, Soham Dan, Vivek Gupta, "Improving Robustness of Tabular Retrieval via Representational
   Stability", arXiv:2604.24040 (v2), https://arxiv.org/abs/2604.24040v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24040.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Norm

import TauCeti.LinearAlgebra.AffineSpace.Centroid

/-!
# Centroid-Based Representations as Stable Anchors for Tabular Retrieval

This module formalizes the geometric and perturbation-theoretic framework of *Improving Robustness
of Tabular Retrieval via Representational Stability* (`arXiv:2604.24040v2`) on the definitions in
`Papers.arxiv_2604_24040.Defs` under standard Lean axioms:

1. **Euclidean optimality and first-order stationarity** (Theorem 1,
`Paper/MainPaper/mathematical_framework.tex`, Appendix D in
   `Paper/Appendix/centroid_theoritical.tex`): arithmetic-mean formula, zero centered sum,
   quadratic expansion, exact Fréchet derivative, first-order stationarity, parallel-axis
   identity, global minimization, and `ExistsUnique` uniqueness.
2. **Centered perturbation model and semantic recovery** (`\label{Section:assumption1}`,
Appendix D in `Paper/Appendix/centroid_theoritical.tex`):
   exact decomposition `c(T) = μ(T) + δ̄(T)`, plus formal refinements of the source's approximate
   recovery (`≈`) and shift-suppression claims via exact (`avgShift = 0`) and `ε`-approximate
   recovery as well as strict/weak mean-squared semantic error reduction.
3. **Transformation-family averaging and query score stabilization** (`Proposition 2`, `Corollary 1`
   in `Paper/MainPaper/mathematical_framework.tex`): reindexing over a finite transformation
   family, query-table inner-product decomposition, and formal refinements of Corollary 1's `≈` and
   score-variance reduction claims via Cauchy–Schwarz error bounds, score MSE reduction, and zero
   serialization-induced `sampleVariance`.
4. **Empirical format-specific shift decomposition and category centroids**
   (`\label{eq:systematic_bias}`, `\label{eq:random_residual}` in Appendix B
   `Paper/Appendix/evaluation_metric.tex` and Appendix A
   `Paper/Appendix/dataset_and_embedding_models.tex`, Table 4): zero-sum and optimality identities
   for `empiricalFormatShift`, `tableIndependentShift`, and `tableDependentResidual`, disjoint
   category aggregation, and the 17-format Appendix A identity.

## Main declarations

- **Euclidean optimality & stationarity** (`Papers.arxiv_2604_24040`):
  `centroid_eq_inv_card_smul_sum`, `tableCentroid_eq_inv_card_smul_sum`,
  `sum_centroid_sub_eq_zero`, `sum_norm_sub_sq_eq_quadratic`, `hasFDerivAt_sum_norm_sub_sq`,
  `stationary_sum_norm_sub_sq_iff`, `sum_norm_sub_sq_eq_centroid_add`,
  `centroid_euclidean_optimality`, `centroid_euclidean_unique_minimizer`,
  `existsUnique_centroid_minimizer`, `tableCentroid_euclidean_optimality`,
  `tableCentroid_unique_minimizer`.
- **Semantic recovery**: `avgShift_eq_inv_card_smul_sum`, `centroid_eq_semantic_add_avgShift`,
  `tableCentroid_eq_semantic_add_avgShift`, `centroid_eq_semantic_of_avgShift_eq_zero`,
  `norm_centroid_sub_semantic_eq`, `norm_centroid_sub_semantic_le`,
  `sq_norm_centroid_sub_semantic_add_var_eq`, `sq_norm_centroid_sub_semantic_le_avg`,
  `sq_norm_centroid_sub_semantic_lt_avg_of_ne`.
- **Transformation averaging & score stabilization**: `centroid_eq_transformation_family_avg`,
  `tableCentroid_eq_transformation_family_avg`, `inner_query_view_eq`, `inner_query_centroid_eq`,
  `inner_query_tableCentroid_eq`, `abs_inner_query_centroid_sub_le`,
  `abs_inner_query_tableCentroid_sub_le`, `inner_query_centroid_eq_of_avgShift_eq_zero`,
  `centroid_score_mse_le_avg`, `centroid_score_sampleVariance_eq_zero`,
  `view_score_sampleVariance_eq_shift_sampleVariance`.
- **Format-shift decomposition & category centroids**: `sum_empiricalFormatShift_eq_zero`,
  `tableIndependentShift_eq_inv_card_smul_sum`, `sum_tableDependentResidual_eq_zero`,
  `tableIndependentShift_unique_minimizer`, `norm_tableIndependentShift_le_mean_norm`,
  `meanResidualMagnitude_nonneg`, `avgShift_decomp_systematic_plus_residual`,
  `centroid_partition_eq_weighted_sum`, `centroid_partition_eq_weighted_avg`,
  `tableCentroid_all_eq_weighted_categories`.

## Source correspondence

- Section 3 (`Paper/MainPaper/mathematical_framework.tex`): centroid formulas
  (`centroid_eq_inv_card_smul_sum`, `tableCentroid_eq_inv_card_smul_sum`,
  `sum_centroid_sub_eq_zero`); Assumption 1 & Proposition 1 (`prop:semantic_recovery`, Appendix D in
  `Paper/Appendix/centroid_theoritical.tex`: `avgShift_eq_inv_card_smul_sum`,
  `centroid_eq_semantic_*`, `tableCentroid_eq_semantic_add_avgShift`,
  `norm_centroid_sub_semantic_*`, `sq_norm_centroid_sub_semantic_*`); Theorem 1
  (`thm:centroid_euclidean`, Appendix D in `Paper/Appendix/centroid_theoritical.tex`:
  `sum_norm_sub_sq_eq_quadratic`, `hasFDerivAt_sum_norm_sub_sq`, `stationary_sum_norm_sub_sq_iff`,
  `sum_norm_sub_sq_eq_centroid_add`, `centroid_euclidean_*`, `existsUnique_centroid_minimizer`,
  `tableCentroid_euclidean_optimality`, `tableCentroid_unique_minimizer`); Proposition 2 &
  Corollary 1 (`centroid_eq_transformation_family_avg`,
  `tableCentroid_eq_transformation_family_avg`, `inner_query_*`, `abs_inner_query_*`,
  `centroid_score_*`, `view_score_sampleVariance_eq_shift_sampleVariance`).
- Appendix B (`Paper/Appendix/evaluation_metric.tex`, `eq:systematic_bias`, `eq:random_residual`):
  `sum_empiricalFormatShift_eq_zero`, `tableIndependentShift_eq_inv_card_smul_sum`,
  `sum_tableDependentResidual_eq_zero`, `tableIndependentShift_unique_minimizer`,
  `norm_tableIndependentShift_le_mean_norm`, `meanResidualMagnitude_nonneg`,
  `avgShift_decomp_systematic_plus_residual`.
- Appendix A (`Paper/Appendix/dataset_and_embedding_models.tex`, Table 4):
  `centroid_partition_eq_weighted_sum`, `centroid_partition_eq_weighted_avg`,
  `tableCentroid_all_eq_weighted_categories`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24040

open scoped RealInnerProductSpace
open ProbabilityTheory

/-! ### Euclidean Centroid Formula, Gradient, and Optimality -/

section CentroidOptimality

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any nonempty finite family `S`, Mathlib's `S.centroid ℝ z` equals the arithmetic average
`(S.card : ℝ)⁻¹ • ∑ s ∈ S, z s`. -/
theorem centroid_eq_inv_card_smul_sum {S : Finset ι} (hS : S.Nonempty) (z : ι → E) :
    S.centroid ℝ z = (S.card : ℝ)⁻¹ • ∑ s ∈ S, z s := by
  have h := Finset.centroid_vsub_eq_smul_sum_vsub ℝ (p := z) hS (0 : E)
  simpa only [vsub_eq_sub, sub_zero] using h

/-- Explicit arithmetic-mean formula for `tableCentroid` on a nonempty serialization family. -/
theorem tableCentroid_eq_inv_card_smul_sum {TableT Ser : Type*}
    (f : String → E) (ser : Ser → TableT → String) {S : Finset Ser} (hS : S.Nonempty)
    (T : TableT) :
    tableCentroid f ser S T = (S.card : ℝ)⁻¹ • ∑ s ∈ S, viewEmbedding f ser s T := by
  rw [tableCentroid_def]; exact centroid_eq_inv_card_smul_sum hS _

/-- On any nonempty finite family `S`, the centered deviations `S.centroid ℝ z - z s` sum to `0`. -/
theorem sum_centroid_sub_eq_zero {S : Finset ι} (hS : S.Nonempty) (z : ι → E) :
    ∑ s ∈ S, (S.centroid ℝ z - z s) = 0 := by
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    centroid_eq_inv_card_smul_sum hS, smul_smul, mul_inv_cancel₀ hS0, one_smul, sub_self]

/-- Quadratic expansion of the sum of squared Euclidean distances
`J(u) = ∑ s ∈ S, ‖u - z s‖ ^ 2`. -/
theorem sum_norm_sub_sq_eq_quadratic (S : Finset ι) (z : ι → E) (u : E) :
    ∑ s ∈ S, ‖u - z s‖ ^ 2 =
      (S.card : ℝ) * ‖u‖ ^ 2 - 2 * ⟪u, ∑ s ∈ S, z s⟫ + ∑ s ∈ S, ‖z s‖ ^ 2 := by
  have hterm (s : ι) : ‖u - z s‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, z s⟫ + ‖z s‖ ^ 2 :=
    norm_sub_sq_real u (z s)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]

/-- Exact Fréchet derivative of `J(u) = ∑ s ∈ S, ‖u - z s‖ ^ 2` at `u`, namely
`innerSL ℝ ((2 * |S|) • u - 2 • ∑ s ∈ S, z s)`. -/
theorem hasFDerivAt_sum_norm_sub_sq (S : Finset ι) (z : ι → E) (u : E) :
    HasFDerivAt (fun u ↦ ∑ s ∈ S, ‖u - z s‖ ^ 2)
      (innerSL ℝ ((2 * (S.card : ℝ)) • u - 2 • ∑ s ∈ S, z s)) u := by
  refine (HasFDerivAt.fun_sum fun s _ ↦ TauCeti.hasFDerivAt_norm_sq_sub (z s) u).congr_fderiv ?_
  ext v
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 (∑ s ∈ S, z s), Nat.cast_ofNat]
  simp only [sum_apply, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- First-order stationarity characterization: on a nonempty family `S`, the gradient vector
`(2 * |S|) • u - 2 • ∑ s ∈ S, z s` vanishes iff `u = S.centroid ℝ z`. -/
theorem stationary_sum_norm_sub_sq_iff {S : Finset ι} (hS : S.Nonempty) (z : ι → E) (u : E) :
    (2 * (S.card : ℝ)) • u - 2 • ∑ s ∈ S, z s = 0 ↔ u = S.centroid ℝ z := by
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [centroid_eq_inv_card_smul_sum hS, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ 2,
    Nat.cast_ofNat, mul_smul, smul_right_inj (two_ne_zero (α := ℝ)), eq_inv_smul_iff₀ hS0]

/-- Parallel-axis (bias-variance) decomposition around `c = S.centroid ℝ z`:
`∑ s ∈ S, ‖u - z s‖ ^ 2 = ∑ s ∈ S, ‖c - z s‖ ^ 2 + S.card * ‖u - c‖ ^ 2`. -/
theorem sum_norm_sub_sq_eq_centroid_add {S : Finset ι} (hS : S.Nonempty) (z : ι → E) (u : E) :
    ∑ s ∈ S, ‖u - z s‖ ^ 2 =
      ∑ s ∈ S, ‖S.centroid ℝ z - z s‖ ^ 2 + (S.card : ℝ) * ‖u - S.centroid ℝ z‖ ^ 2 := by
  set c := S.centroid ℝ z
  have hsplit (s : ι) :
      ‖u - z s‖ ^ 2 = ‖u - c‖ ^ 2 + 2 * ⟪u - c, c - z s⟫ + ‖c - z s‖ ^ 2 := by
    rw [show u - z s = (u - c) + (c - z s) by abel, norm_add_sq_real]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← inner_sum]
  rw [sum_centroid_sub_eq_zero hS z, inner_zero_right, mul_zero, add_zero, add_comm]

/-- Global Euclidean optimality of the centroid on a nonempty finite family `S`. -/
theorem centroid_euclidean_optimality {S : Finset ι} (hS : S.Nonempty) (z : ι → E) (u : E) :
    ∑ s ∈ S, ‖S.centroid ℝ z - z s‖ ^ 2 ≤ ∑ s ∈ S, ‖u - z s‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq_centroid_add hS z u]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Uniqueness of the Euclidean least-squares minimizer: any `u : E` achieving at most the
centroid's sum of squared distances equals `S.centroid ℝ z`. -/
theorem centroid_euclidean_unique_minimizer {S : Finset ι} (hS : S.Nonempty) (z : ι → E)
    {u : E} (hu : ∑ s ∈ S, ‖u - z s‖ ^ 2 ≤ ∑ s ∈ S, ‖S.centroid ℝ z - z s‖ ^ 2) :
    u = S.centroid ℝ z := by
  rw [sum_norm_sub_sq_eq_centroid_add hS] at hu
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsq_le : ‖u - S.centroid ℝ z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hcard_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u - S.centroid ℝ z‖]))

/-- Existence and uniqueness of the Euclidean least-squares minimizer. -/
theorem existsUnique_centroid_minimizer {S : Finset ι} (hS : S.Nonempty) (z : ι → E) :
    ∃! c : E, ∀ u : E, ∑ s ∈ S, ‖c - z s‖ ^ 2 ≤ ∑ s ∈ S, ‖u - z s‖ ^ 2 :=
  ⟨S.centroid ℝ z, centroid_euclidean_optimality hS z,
    fun _ hu ↦ centroid_euclidean_unique_minimizer hS z (hu (S.centroid ℝ z))⟩

/-- Table-level Euclidean optimality of `tableCentroid` for a nonempty serialization family `S`. -/
theorem tableCentroid_euclidean_optimality {TableT Ser : Type*}
    (f : String → E) (ser : Ser → TableT → String) {S : Finset Ser} (hS : S.Nonempty)
    (T : TableT) (u : E) :
    ∑ s ∈ S, ‖tableCentroid f ser S T - viewEmbedding f ser s T‖ ^ 2 ≤
      ∑ s ∈ S, ‖u - viewEmbedding f ser s T‖ ^ 2 := by
  rw [tableCentroid_def]; exact centroid_euclidean_optimality hS _ u

/-- Table-level uniqueness of `tableCentroid` as the Euclidean least-squares minimizer. -/
theorem tableCentroid_unique_minimizer {TableT Ser : Type*}
    (f : String → E) (ser : Ser → TableT → String) {S : Finset Ser} (hS : S.Nonempty)
    (T : TableT) :
    ∃! c : E, ∀ u : E,
      ∑ s ∈ S, ‖c - viewEmbedding f ser s T‖ ^ 2 ≤
        ∑ s ∈ S, ‖u - viewEmbedding f ser s T‖ ^ 2 :=
  existsUnique_centroid_minimizer hS (fun s ↦ viewEmbedding f ser s T)

end CentroidOptimality

/-! ### Centered Perturbations and Semantic Recovery -/

section SemanticRecovery

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit arithmetic-mean formula for `avgShift` on a nonempty family `S`. -/
lemma avgShift_eq_inv_card_smul_sum {S : Finset ι} (hS : S.Nonempty) (δ : ι → E) :
    avgShift S δ = (S.card : ℝ)⁻¹ • ∑ s ∈ S, δ s := by
  rw [avgShift_def]; exact centroid_eq_inv_card_smul_sum hS δ

/-- Exact additive decomposition `S.centroid ℝ z = μ + avgShift S δ` under `z s = μ + δ s`. -/
theorem centroid_eq_semantic_add_avgShift {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    S.centroid ℝ z = μ + avgShift S δ := by
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [centroid_eq_inv_card_smul_sum hS, avgShift_eq_inv_card_smul_sum hS,
    Finset.sum_congr rfl hz, Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, smul_smul, inv_mul_cancel₀ hS0, one_smul]

/-- Table-level additive decomposition `c(T) = μ + δ̄` for `tableCentroid`. -/
theorem tableCentroid_eq_semantic_add_avgShift {TableT Ser : Type*}
    (f : String → E) (ser : Ser → TableT → String) {S : Finset Ser} (hS : S.Nonempty)
    (T : TableT) {μ : E} {δ : Ser → E}
    (hz : ∀ s ∈ S, viewEmbedding f ser s T = μ + δ s) :
    tableCentroid f ser S T = μ + avgShift S δ := by
  rw [tableCentroid_def]; exact centroid_eq_semantic_add_avgShift hS hz

/-- Exact semantic recovery when the format-specific shifts cancel (`avgShift = 0`). -/
theorem centroid_eq_semantic_of_avgShift_eq_zero {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) (h0 : avgShift S δ = 0) :
    S.centroid ℝ z = μ := by
  rw [centroid_eq_semantic_add_avgShift hS hz, h0, add_zero]

/-- Exact error identity `‖S.centroid ℝ z - μ‖ = ‖avgShift S δ‖`. -/
theorem norm_centroid_sub_semantic_eq {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    ‖S.centroid ℝ z - μ‖ = ‖avgShift S δ‖ := by
  rw [centroid_eq_semantic_add_avgShift hS hz, add_sub_cancel_left]

/-- Quantitative recovery: if `‖avgShift S δ‖ ≤ ε`, then `‖S.centroid ℝ z - μ‖ ≤ ε`. -/
theorem norm_centroid_sub_semantic_le {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} {ε : ℝ} (hz : ∀ s ∈ S, z s = μ + δ s) (hε : ‖avgShift S δ‖ ≤ ε) :
    ‖S.centroid ℝ z - μ‖ ≤ ε := by rwa [norm_centroid_sub_semantic_eq hS hz]

/-- Exact MSE identity for semantic recovery:
`‖c - μ‖ ^ 2 + S.card⁻¹ * ∑ s ∈ S, ‖δ s - δ̄‖ ^ 2 = S.card⁻¹ * ∑ s ∈ S, ‖z s - μ‖ ^ 2`. -/
theorem sq_norm_centroid_sub_semantic_add_var_eq {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    ‖S.centroid ℝ z - μ‖ ^ 2 + (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖δ s - avgShift S δ‖ ^ 2 =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖z s - μ‖ ^ 2 := by
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hsum := sum_norm_sub_sq_eq_centroid_add hS δ 0
  simp only [zero_sub, norm_neg] at hsum
  have hshift_eq : ∑ s ∈ S, ‖S.centroid ℝ δ - δ s‖ ^ 2 = ∑ s ∈ S, ‖δ s - avgShift S δ‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [avgShift_def, norm_sub_rev]
  have hz_eq : ∑ s ∈ S, ‖z s - μ‖ ^ 2 = ∑ s ∈ S, ‖δ s‖ ^ 2 :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hz s hs, add_sub_cancel_left]
  rw [hz_eq, hsum, hshift_eq, norm_centroid_sub_semantic_eq hS hz, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hS0, one_mul, ← avgShift_def, add_comm]

/-- Mean-squared semantic recovery error of the centroid is at most the average squared error
across individual serializations. -/
theorem sq_norm_centroid_sub_semantic_le_avg {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    ‖S.centroid ℝ z - μ‖ ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖z s - μ‖ ^ 2 := by
  rw [← sq_norm_centroid_sub_semantic_add_var_eq hS hz]
  exact le_add_of_nonneg_right (by positivity)

/-- Strict MSE reduction whenever two serializations have distinct format-specific shifts. -/
theorem sq_norm_centroid_sub_semantic_lt_avg_of_ne {S : Finset ι} (hS : S.Nonempty)
    {z δ : ι → E} {μ : E} (hz : ∀ s ∈ S, z s = μ + δ s)
    {s₁ s₂ : ι} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : δ s₁ ≠ δ s₂) :
    ‖S.centroid ℝ z - μ‖ ^ 2 < (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖z s - μ‖ ^ 2 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hpos_term : 0 < ∑ s ∈ S, ‖δ s - avgShift S δ‖ ^ 2 := by
    by_cases h1 : δ s₁ = avgShift S δ
    · have h2 : δ s₂ ≠ avgShift S δ := fun h ↦ hne (h1.trans h.symm)
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨s₂, hs₂, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))⟩
    · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨s₁, hs₁, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1))⟩
  linarith [sq_norm_centroid_sub_semantic_add_var_eq hS hz,
    mul_pos (inv_pos.mpr hS_pos) hpos_term]

end SemanticRecovery

/-! ### Transformation-Family Averaging and Query Score Stabilization -/

section TransformationAndScores

variable {G Ser TableT E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between a serialization-family centroid and averaging over a finite
transformation family `G_T` in bijection with `S`. -/
theorem centroid_eq_transformation_family_avg
    {G_T : Finset G} (hG : G_T.Nonempty) {S : Finset Ser}
    {φ : G → Ser} (hbij : Set.BijOn φ (G_T : Set G) (S : Set Ser))
    {z : Ser → E} {w : G → E} (hzw : ∀ g ∈ G_T, z (φ g) = w g) :
    S.centroid ℝ z = (G_T.card : ℝ)⁻¹ • ∑ g ∈ G_T, w g := by
  classical
  have himg : G_T.image φ = S := by
    ext s; simp only [Finset.mem_image]
    exact ⟨fun ⟨g, hg, heq⟩ ↦ heq ▸ hbij.mapsTo hg, fun hs ↦ hbij.surjOn hs⟩
  have hS : S.Nonempty := ⟨φ hG.choose, hbij.mapsTo hG.choose_spec⟩
  rw [centroid_eq_inv_card_smul_sum hS, ← himg, Finset.sum_image hbij.injOn,
    Finset.card_image_of_injOn hbij.injOn, Finset.sum_congr rfl hzw]

/-- Table-level formulation connecting `tableCentroid` to averaging `f` over a finite family of
meaning-preserving table transformations `act : G → TableT → TableT`. -/
theorem tableCentroid_eq_transformation_family_avg
    (f : String → E) (ser : Ser → TableT → String) (render : TableT → String)
    (act : G → TableT → TableT) {G_T : Finset G} (hG : G_T.Nonempty) {S : Finset Ser}
    {φ : G → Ser} (hbij : Set.BijOn φ (G_T : Set G) (S : Set Ser)) (T : TableT)
    (hcompat : ∀ g ∈ G_T, ser (φ g) T = render (act g T)) :
    tableCentroid f ser S T = (G_T.card : ℝ)⁻¹ • ∑ g ∈ G_T, f (render (act g T)) := by
  rw [tableCentroid_def]
  exact centroid_eq_transformation_family_avg hG hbij fun g hg ↦ by
    rw [viewEmbedding_def, hcompat g hg]

/-- Inner-product retrieval score decomposition `⟪q, z_s(T)⟫ = ⟪q, μ⟫ + ⟪q, δ s⟫`. -/
theorem inner_query_view_eq (f : String → E) (ser : Ser → TableT → String) (s : Ser) (T : TableT)
    (q μ δs : E) (hz : viewEmbedding f ser s T = μ + δs) :
    ⟪q, viewEmbedding f ser s T⟫ = ⟪q, μ⟫ + ⟪q, δs⟫ := by rw [hz, inner_add_right]

/-- Centroid retrieval score `⟪q, S.centroid ℝ z⟫ = ⟪q, μ⟫ + ⟪q, avgShift S δ⟫`. -/
theorem inner_query_centroid_eq {S : Finset Ser} (hS : S.Nonempty)
    {z δ : Ser → E} {q μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    ⟪q, S.centroid ℝ z⟫ = ⟪q, μ⟫ + ⟪q, avgShift S δ⟫ := by
  rw [centroid_eq_semantic_add_avgShift hS hz, inner_add_right]

/-- Table-level centroid retrieval score decomposition for `tableCentroid`. -/
theorem inner_query_tableCentroid_eq (f : String → E) (ser : Ser → TableT → String)
    {S : Finset Ser} (hS : S.Nonempty) (T : TableT) {q μ : E} {δ : Ser → E}
    (hz : ∀ s ∈ S, viewEmbedding f ser s T = μ + δ s) :
    ⟪q, tableCentroid f ser S T⟫ = ⟪q, μ⟫ + ⟪q, avgShift S δ⟫ := by
  rw [tableCentroid_def]; exact inner_query_centroid_eq hS hz

/-- Cauchy–Schwarz error bound `|⟪q, S.centroid ℝ z⟫ - ⟪q, μ⟫| ≤ ‖q‖ * ‖avgShift S δ‖`. -/
theorem abs_inner_query_centroid_sub_le {S : Finset Ser} (hS : S.Nonempty)
    {z δ : Ser → E} {q μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    |⟪q, S.centroid ℝ z⟫ - ⟪q, μ⟫| ≤ ‖q‖ * ‖avgShift S δ‖ := by
  rw [inner_query_centroid_eq hS hz, add_sub_cancel_left]
  exact abs_real_inner_le_norm q (avgShift S δ)

/-- Table-level Cauchy–Schwarz error bound for `tableCentroid` retrieval scores. -/
theorem abs_inner_query_tableCentroid_sub_le (f : String → E) (ser : Ser → TableT → String)
    {S : Finset Ser} (hS : S.Nonempty) (T : TableT) {q μ : E} {δ : Ser → E}
    (hz : ∀ s ∈ S, viewEmbedding f ser s T = μ + δ s) :
    |⟪q, tableCentroid f ser S T⟫ - ⟪q, μ⟫| ≤ ‖q‖ * ‖avgShift S δ‖ := by
  rw [tableCentroid_def]; exact abs_inner_query_centroid_sub_le hS hz

/-- Exact semantic score recovery when `avgShift S δ = 0`. -/
theorem inner_query_centroid_eq_of_avgShift_eq_zero {S : Finset Ser} (hS : S.Nonempty)
    {z δ : Ser → E} {q μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) (h0 : avgShift S δ = 0) :
    ⟪q, S.centroid ℝ z⟫ = ⟪q, μ⟫ := by
  rw [inner_query_centroid_eq hS hz, h0, inner_zero_right, add_zero]

/-- Mean-squared retrieval score error of the centroid does not exceed the average squared score
error across individual serializations. -/
theorem centroid_score_mse_le_avg {S : Finset Ser} (hS : S.Nonempty)
    {z δ : Ser → E} {q μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    (⟪q, S.centroid ℝ z⟫ - ⟪q, μ⟫) ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, (⟪q, z s⟫ - ⟪q, μ⟫) ^ 2 := by
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hdiff_c : ⟪q, S.centroid ℝ z⟫ - ⟪q, μ⟫ = (S.card : ℝ)⁻¹ * ∑ s ∈ S, ⟪q, δ s⟫ := by
    rw [inner_query_centroid_eq hS hz, add_sub_cancel_left, avgShift_eq_inv_card_smul_sum hS,
      inner_smul_right, inner_sum]
  have hrhs : ∑ s ∈ S, (⟪q, z s⟫ - ⟪q, μ⟫) ^ 2 = ∑ s ∈ S, ⟪q, δ s⟫ ^ 2 :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hz s hs, inner_add_right, add_sub_cancel_left]
  rw [hdiff_c, hrhs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun s ↦ ⟪q, δ s⟫)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    ((S.card : ℝ)⁻¹ * ∑ s ∈ S, ⟪q, δ s⟫) ^ 2
      = (S.card : ℝ)⁻¹ ^ 2 * (∑ s ∈ S, ⟪q, δ s⟫) ^ 2 := mul_pow _ _ 2
    _ ≤ (S.card : ℝ)⁻¹ ^ 2 * ((S.card : ℝ) * ∑ s ∈ S, ⟪q, δ s⟫ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (S.card : ℝ)⁻¹ * ∑ s ∈ S, ⟪q, δ s⟫ ^ 2 := by field_simp [hS0]

/-- Using the centroid eliminates serialization-induced score variance across views (`Var = 0`). -/
theorem centroid_score_sampleVariance_eq_zero {S : Finset Ser} (z : Ser → E) (q : E) :
    ProbabilityTheory.sampleVariance (fun _ : S ↦ ⟪q, S.centroid ℝ z⟫) = 0 :=
  ProbabilityTheory.sampleVariance_const _

/-- Empirical variance of view scores `⟪q, z s⟫` equals that of shift projections `⟪q, δ s⟫`. -/
theorem view_score_sampleVariance_eq_shift_sampleVariance (S : Finset Ser)
    {z δ : Ser → E} {q μ : E} (hz : ∀ s ∈ S, z s = μ + δ s) :
    ProbabilityTheory.sampleVariance (fun s : S ↦ ⟪q, z s⟫) =
      ProbabilityTheory.sampleVariance (fun s : S ↦ ⟪q, δ s⟫) := by
  have hfun : (fun s : S ↦ ⟪q, z s⟫) = fun s : S ↦ ⟪q, δ s⟫ + ⟪q, μ⟫ := by
    ext s; rw [hz s.1 s.2, inner_add_right, add_comm]
  rw [hfun, ProbabilityTheory.sampleVariance_add_const]

end TransformationAndScores

/-! ### Empirical Format-Specific Shift Decomposition and Category Centroids -/

section ResidualDecomposition

variable {TableT Ser E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Across a nonempty family `S`, the empirical shifts around `tableCentroid` sum to `0`. -/
theorem sum_empiricalFormatShift_eq_zero (f : String → E) (ser : Ser → TableT → String)
    {S : Finset Ser} (hS : S.Nonempty) (T : TableT) :
    ∑ s ∈ S, empiricalFormatShift f ser S s T = 0 := by
  have hneg : ∑ s ∈ S, empiricalFormatShift f ser S s T =
      -∑ s ∈ S, (S.centroid ℝ (fun s ↦ viewEmbedding f ser s T) - viewEmbedding f ser s T) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [empiricalFormatShift_def, tableCentroid_def, neg_sub]
  rw [hneg, sum_centroid_sub_eq_zero hS (fun s ↦ viewEmbedding f ser s T), neg_zero]

/-- Explicit arithmetic-mean formula for `tableIndependentShift` on a nonempty corpus `𝒯`. -/
lemma tableIndependentShift_eq_inv_card_smul_sum {𝒯 : Finset TableT} (h𝒯 : 𝒯.Nonempty)
    (δs : TableT → E) : tableIndependentShift 𝒯 δs = (𝒯.card : ℝ)⁻¹ • ∑ T ∈ 𝒯, δs T := by
  rw [tableIndependentShift_def]; exact centroid_eq_inv_card_smul_sum h𝒯 δs

/-- On any nonempty corpus `𝒯`, the table-dependent residuals `ε_s(T)` sum to `0`. -/
theorem sum_tableDependentResidual_eq_zero {𝒯 : Finset TableT} (h𝒯 : 𝒯.Nonempty)
    (δs : TableT → E) : ∑ T ∈ 𝒯, tableDependentResidual 𝒯 δs T = 0 := by
  have hneg : ∑ T ∈ 𝒯, tableDependentResidual 𝒯 δs T = -∑ T ∈ 𝒯, (𝒯.centroid ℝ δs - δs T) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun T _ ↦ by
      rw [tableDependentResidual_def, tableIndependentShift_def, neg_sub]
  rw [hneg, sum_centroid_sub_eq_zero h𝒯 δs, neg_zero]

/-- `tableIndependentShift 𝒯 δs` is the unique Euclidean minimizer of
`∑ T ∈ 𝒯, ‖u - δ_s(T)‖ ^ 2`. -/
theorem tableIndependentShift_unique_minimizer {𝒯 : Finset TableT} (h𝒯 : 𝒯.Nonempty)
    (δs : TableT → E) :
    ∃! μs : E, ∀ u : E, ∑ T ∈ 𝒯, ‖μs - δs T‖ ^ 2 ≤ ∑ T ∈ 𝒯, ‖u - δs T‖ ^ 2 :=
  existsUnique_centroid_minimizer h𝒯 δs

/-- Triangle-inequality bound `‖μ_{δ_s}‖ ≤ |𝒯|⁻¹ * ∑ T ∈ 𝒯, ‖δ_s(T)‖`. -/
theorem norm_tableIndependentShift_le_mean_norm {𝒯 : Finset TableT} (h𝒯 : 𝒯.Nonempty)
    (δs : TableT → E) : ‖tableIndependentShift 𝒯 δs‖ ≤ (𝒯.card : ℝ)⁻¹ * ∑ T ∈ 𝒯, ‖δs T‖ := by
  rw [tableIndependentShift_eq_inv_card_smul_sum h𝒯, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le 𝒯 δs) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Nonnegativity of `meanResidualMagnitude`. -/
theorem meanResidualMagnitude_nonneg (𝒯 : Finset TableT) (δs : TableT → E) :
    0 ≤ meanResidualMagnitude 𝒯 δs := by
  rw [meanResidualMagnitude_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Exact cancellation/persistence identity: the average format shift is the average systematic
bias plus the average table-dependent residual. -/
theorem avgShift_decomp_systematic_plus_residual {S : Finset Ser} (hS : S.Nonempty)
    (𝒯 : Finset TableT) (δ : Ser → TableT → E) (T : TableT) :
    avgShift S (fun s ↦ δ s T) =
      avgShift S (fun s ↦ tableIndependentShift 𝒯 (δ s)) +
        avgShift S (fun s ↦ tableDependentResidual 𝒯 (δ s) T) := by
  rw [avgShift_eq_inv_card_smul_sum hS, avgShift_eq_inv_card_smul_sum hS,
    avgShift_eq_inv_card_smul_sum hS, ← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [tableDependentResidual_def, add_sub_cancel]

/-- Category centroid aggregation identity expressing the centroid of a disjoint partition of
serialization families as the card-weighted sum of category centroids. -/
theorem centroid_partition_eq_weighted_sum {Cat : Type*}
    {K : Finset Cat} {P : Cat → Finset Ser} (hdisj : Set.PairwiseDisjoint (K : Set Cat) P)
    (hnonempty : ∀ k ∈ K, (P k).Nonempty) (z : Ser → E) :
    ((K.disjiUnion P hdisj).card : ℝ) • (K.disjiUnion P hdisj).centroid ℝ z =
      ∑ k ∈ K, ((P k).card : ℝ) • (P k).centroid ℝ z := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  · obtain ⟨s₀, hs₀⟩ := hnonempty k₀ hk₀
    have hunion : (K.disjiUnion P hdisj).Nonempty := ⟨s₀, Finset.mem_disjiUnion.mpr ⟨k₀, hk₀, hs₀⟩⟩
    have hunion0 : ((K.disjiUnion P hdisj).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hunion.card_ne_zero
    rw [centroid_eq_inv_card_smul_sum hunion, smul_smul, mul_inv_cancel₀ hunion0, one_smul,
      Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : ((P k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnonempty k hk).card_ne_zero
    rw [centroid_eq_inv_card_smul_sum (hnonempty k hk), smul_smul, mul_inv_cancel₀ hk0, one_smul]

/-- Weighted-average form of `centroid_partition_eq_weighted_sum` whenever the disjoint union
`K.disjiUnion P hdisj` is nonempty. -/
theorem centroid_partition_eq_weighted_avg {Cat : Type*}
    {K : Finset Cat} {P : Cat → Finset Ser} (hdisj : Set.PairwiseDisjoint (K : Set Cat) P)
    (hunion : (K.disjiUnion P hdisj).Nonempty)
    (hnonempty : ∀ k ∈ K, (P k).Nonempty) (z : Ser → E) :
    (K.disjiUnion P hdisj).centroid ℝ z =
      ∑ k ∈ K, (((P k).card : ℝ) / ((K.disjiUnion P hdisj).card : ℝ)) • (P k).centroid ℝ z := by
  have hunion0 : ((K.disjiUnion P hdisj).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hunion.card_ne_zero
  rw [← inv_smul_smul₀ hunion0 ((K.disjiUnion P hdisj).centroid ℝ z),
    centroid_partition_eq_weighted_sum hdisj hnonempty z, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, inv_mul_eq_div]

/-- Category centroid decomposition relating the global 17-format centroid to the four category
centroids: `17 • c_all = 3 • c_popular + 8 • c_data + 3 • c_structural + 3 • c_schema`. -/
theorem tableCentroid_all_eq_weighted_categories
    (f : String → E) (ser : SerializationFormat → TableT → String) (T : TableT) :
    (17 : ℝ) • tableCentroid f ser SerializationFormat.allFormats T =
      (3 : ℝ) • tableCentroid f ser (SerializationFormat.categoryFormats .popular) T +
        (8 : ℝ) • tableCentroid f ser (SerializationFormat.categoryFormats .data) T +
        (3 : ℝ) • tableCentroid f ser (SerializationFormat.categoryFormats .structural) T +
        (3 : ℝ) • tableCentroid f ser (SerializationFormat.categoryFormats .schema) T := by
  simp only [tableCentroid_def]
  have hpart := centroid_partition_eq_weighted_sum
    SerializationFormat.pairwiseDisjoint_categoryFormats
    (fun k _ ↦ SerializationFormat.categoryFormats_nonempty k) (fun s ↦ viewEmbedding f ser s T)
  rw [← SerializationFormat.allFormats_eq_disjiUnion, SerializationFormat.allFormats_card] at hpart
  have hall : SerializationFormat.allCategories = {.popular, .data, .structural, .schema} := by
    ext k; cases k <;> simp
  rw [hall, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    SerializationFormat.categoryFormats_card_popular, SerializationFormat.categoryFormats_card_data,
    SerializationFormat.categoryFormats_card_structural,
    SerializationFormat.categoryFormats_card_schema] at hpart
  norm_num at hpart; rw [hpart]; abel

end ResidualDecomposition

end Papers.arxiv_2604_24040
