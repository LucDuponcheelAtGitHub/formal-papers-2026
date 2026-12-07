/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Storror Carter, "Parameterising
   Gaussian Graphical Models", arXiv:2609.00288 (v1), https://arxiv.org/abs/2609.00288v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_00288.HubAndRegression
public import Papers.arxiv_2609_00288.SigmaEstimation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Sample Covariance, Eigenvalue–VIF Bounds, Existence Conjecture, and Notes

This module formalizes Section 7 and the source discrepancy counterexamples and repairs from
Jack Storror Carter, *Parameterising Gaussian Graphical Models* (`arXiv:2609.00288v1`) under
standard Lean axioms:

1. **Singular `S` and non-existence of unpenalised / `\Delta`-penalised MLEs**:
   `precLogLik_tendsto_atTop_of_not_posDef`, `not_exists_precMLE_of_not_posDef`,
   `not_exists_diagPartCorrMLE_of_not_posDef`, `singularEquicorr`, and
   `penDiagPartCorrObj_unbounded_even_boundary_diverge` (failure of separable off-diagonal `\Delta`
   penalties even when `pen(x) → +∞` as `|x| → 1`).
2. **Eigenvalue–VIF characterization**: `minEigenvalue`, `inv_card_mul_minEigenvalue_le_sup_vif`,
   `vif_le_inv_minEigenvalue`, and `tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero`
   (`max_i ψ_i → ∞ ↔ λ_min(Δ) → 0`).
3. **Section 7 open conjecture predicate**: `nullity`, `nullity_one`, `nullity_singularEquicorr`,
   and `PenalizedVifExistenceConjecture` (Carter & Molinari 2025, `arXiv:2510.25712`).
4. **Source discrepancy counterexamples and sharp characterizations**:
   - Section 6.2 (`main.tex:218`): `not_isCorrelationMatrix_inv_convexComb_finTwo`,
     `not_sigmaFOC_double_inv_finTwo`, `exists_invCorrMatrix_sigmaFOC_not_linearComb`,
     `isCorrelationMatrix_inv_sigmaFOC_finTwo_iff`, and
     `isCorrelationMatrix_inv_sigmaFOC_sqrt_diag_finTwo_iff`.
   - Sections 2 and 3 (`main.tex:112–120, 140–144`):
     `cov2cor_scaleMatrix_ne_zero_counterexample`.

## Main declarations

- `precLogLik_tendsto_atTop_of_not_posDef`, `not_exists_precMLE_of_not_posDef`,
  `not_exists_diagPartCorrMLE_of_not_posDef`
- `singularEquicorr`, `posSemidef_singularEquicorr`, `not_posDef_singularEquicorr`,
  `penDiagPartCorrObj_unbounded_even_boundary_diverge`
- `minEigenvalue`, `inv_card_mul_minEigenvalue_le_sup_vif`, `vif_le_inv_minEigenvalue`,
  `tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero`
- `nullity`, `nullity_one`, `nullity_singularEquicorr`, `PenalizedVifExistenceConjecture`
- `not_isCorrelationMatrix_inv_convexComb_finTwo`, `not_sigmaFOC_double_inv_finTwo`,
  `exists_invCorrMatrix_sigmaFOC_not_linearComb`, `isCorrelationMatrix_inv_sigmaFOC_finTwo_iff`,
  `isCorrelationMatrix_inv_sigmaFOC_sqrt_diag_finTwo_iff`,
  `cov2cor_scaleMatrix_ne_zero_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`):
- Section 7 (`lines 240–263`)
- Section 6.2 (`line 218`)
- Section 2 and Section 3 (`lines 112–120, 140–144`)

## Formalization Notes

Formalizes counterexamples and sharp repairs for the two source discrepancies documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix Filter Topology

/-! ### 1. Singular `S` and Unboundedness of Unpenalised / `Δ`-Penalised Likelihoods -/

section SingularUnbounded

private lemma posSemidef_vecMulVec_self_real {ι : Type*} (v : ι → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

private lemma det_one_add_smul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (u v : ι → ℝ) :
    (1 + t • vecMulVec u v).det = 1 + t * (v ⬝ᵥ u) := by
  rw [← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow (by simp : IsUnit (1 : Matrix ι ι ℝ).det),
    Matrix.det_one, one_mul, inv_one, Matrix.mul_one]
  simp [Matrix.det_unique, Matrix.mul_apply, dotProduct, Finset.mul_sum]

private lemma exists_unit_eigenvector_zero_of_not_posDef {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hnot : ¬ S.PosDef) :
    ∃ v : ι → ℝ, (∑ i, v i ^ 2 = 1) ∧ S *ᵥ v = 0 := by
  classical
  have hneg : ¬ ∀ i, 0 < hS.isHermitian.eigenvalues i := by
    rwa [← hS.isHermitian.posDef_iff_eigenvalues_pos]
  push Not at hneg
  obtain ⟨k, hk_le⟩ := hneg
  have hk_zero : hS.isHermitian.eigenvalues k = 0 :=
    le_antisymm hk_le (hS.eigenvalues_nonneg k)
  let v : ι → ℝ := ⇑(hS.isHermitian.eigenvectorBasis k)
  refine ⟨v, ?_, ?_⟩
  · have hnorm : ‖hS.isHermitian.eigenvectorBasis k‖ = 1 :=
      hS.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hsq : ∑ i, ‖v i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (hS.isHermitian.eigenvectorBasis k), hnorm, one_pow]
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  · have hmul := hS.isHermitian.mulVec_eigenvectorBasis k
    rwa [hk_zero, zero_smul] at hmul

private lemma posDef_one_add_smul_vecMulVec {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • vecMulVec v v).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_vecMulVec_self_real v).smul ht)

private lemma mul_vecMulVec_eq_zero_of_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} {v : ι → ℝ} (hv : S *ᵥ v = 0) (w : ι → ℝ) :
    S * vecMulVec v w = 0 := by
  rw [Matrix.mul_vecMulVec, hv, zero_vecMulVec]

/-- **Singular `S` likelihood blow-up**: if `S.PosSemidef` and `¬ S.PosDef`, there exists a unit
kernel vector `v` (`S *ᵥ v = 0`) such that along `Θ t = 1 + t • vecMulVec v v`, `Θ t` is positive
definite (`t ≥ 0`), `‖(Θ t).diag‖ → ∞`, at least one diagonal entry diverges, and
`precLogLik (Θ t) S → +∞` as `t → +∞`. -/
theorem precLogLik_tendsto_atTop_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hnot : ¬ S.PosDef) :
    ∃ v : ι → ℝ, (∑ i, v i ^ 2 = 1) ∧ S *ᵥ v = 0 ∧
      (∀ t : ℝ, 0 ≤ t → (1 + t • vecMulVec v v).PosDef) ∧
      (∃ i : ι, Tendsto (fun t : ℝ ↦ (1 + t • vecMulVec v v) i i) atTop atTop) ∧
      Tendsto (fun t : ℝ ↦ ‖(1 + t • vecMulVec v v).diag‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ precLogLik (1 + t • vecMulVec v v) S) atTop atTop := by
  obtain ⟨v, hv_norm, hv_ker⟩ := exists_unit_eigenvector_zero_of_not_posDef hS hnot
  have hv_dot : v ⬝ᵥ v = 1 := by simpa only [dotProduct, sq] using hv_norm
  have hdiag_pos : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum0 : (∑ i, v i ^ 2) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hdiag_pos
  have hdiag_tend : Tendsto (fun t : ℝ ↦ (1 + t • vecMulVec v v) i₀ i₀) atTop atTop := by
    have hfun : (fun t : ℝ ↦ (1 + t • vecMulVec v v) i₀ i₀) = fun t ↦ 1 + v i₀ ^ 2 * t := by
      ext t; simp [vecMulVec_apply, sq, mul_comm]
    rw [hfun]
    exact tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (sq_pos_of_ne_zero hi₀))
  have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖(1 + t • vecMulVec v v).diag‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) hdiag_tend
    calc (1 + t • vecMulVec v v) i₀ i₀ ≤ |(1 + t • vecMulVec v v).diag i₀| := le_abs_self _
      _ ≤ ‖(1 + t • vecMulVec v v).diag‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i₀
  have hlik_tend : Tendsto (fun t : ℝ ↦ precLogLik (1 + t • vecMulVec v v) S) atTop atTop := by
    have hfun : (fun t : ℝ ↦ precLogLik (1 + t • vecMulVec v v) S) =
        fun t ↦ Real.log (1 + t) + -S.trace := by
      ext t
      rw [precLogLik_def, det_one_add_smul_vecMulVec, hv_dot, mul_one, Matrix.mul_add,
        Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec_eq_zero_of_mulVec_eq_zero hv_ker,
        smul_zero, add_zero, sub_eq_add_neg]
    rw [hfun]
    exact (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)).atTop_add
      tendsto_const_nhds
  exact ⟨v, hv_norm, hv_ker, fun t ht ↦ posDef_one_add_smul_vecMulVec v ht,
    ⟨i₀, hdiag_tend⟩, hnorm_tend, hlik_tend⟩

/-- When `S` is positive semidefinite but not positive definite, no unpenalised precision MLE
exists. -/
theorem not_exists_precMLE_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hnot : ¬ S.PosDef) :
    ¬ ∃ Θhat : Matrix ι ι ℝ, Θhat.PosDef ∧
      ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → precLogLik Θ S ≤ precLogLik Θhat S := by
  rintro ⟨Θhat, _, hmax⟩
  obtain ⟨v, _, _, hpd, _, _, htend⟩ := precLogLik_tendsto_atTop_of_not_posDef hS hnot
  obtain ⟨t, ht0, htgt⟩ :=
    ((htend.eventually (eventually_gt_atTop (precLogLik Θhat S))).and
      (eventually_ge_atTop (0 : ℝ))).exists
  exact absurd (hmax _ (hpd t htgt)) ht0.not_ge

/-- When `S` is positive semidefinite but not positive definite, no unpenalised `(\theta, \Delta)`
MLE exists. -/
theorem not_exists_diagPartCorrMLE_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hnot : ¬ S.PosDef) :
    ¬ ∃ (θHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ), (∀ i, 0 < θHat i) ∧ IsCorrelationMatrix ΔHat ∧
      ∀ θ Δ, (∀ i, 0 < θ i) → IsCorrelationMatrix Δ →
        diagPartCorrLogLik θ Δ S ≤ diagPartCorrLogLik θHat ΔHat S := by
  rintro ⟨θHat, ΔHat, hθHat, hΔHat, hmax⟩
  apply not_exists_precMLE_of_not_posDef hS hnot
  refine ⟨diagPartCorrToPrec θHat ΔHat, diagPartCorrToPrec_posDef hθHat hΔHat.posDef, fun Θ hΘ ↦ ?_⟩
  have hθ : ∀ i, 0 < Θ.diag i := fun i ↦ hΘ.diag_pos
  have hΔ : IsCorrelationMatrix (negPartialCorr Θ) :=
    PosDef.isCorrelationMatrix_negPartialCorr hΘ
  have h1 := diagPartCorrLogLik_eq_precLogLik hθ hΔ.posDef S
  rw [diagPartCorrToPrec_precToDiagPartCorr hΘ] at h1
  have h2 := diagPartCorrLogLik_eq_precLogLik hθHat hΔHat.posDef S
  linarith [hmax Θ.diag (negPartialCorr Θ) hθ hΔ]

/-- Unpenalised `IsPenDiagPartCorrEstimator (fun _ ↦ 0) (fun _ ↦ 0) S` does not exist when
`S` is singular PSD. -/
theorem not_exists_penDiagPartCorrEstimator_zero_of_not_posDef {ι : Type*} [Fintype ι]
    [LinearOrder ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hnot : ¬ S.PosDef) :
    ¬ ∃ (θHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ),
      IsPenDiagPartCorrEstimator (fun _ ↦ 0) (fun _ ↦ 0) S θHat ΔHat := by
  rintro ⟨θHat, ΔHat, hhat⟩
  rw [isPenDiagPartCorrEstimator_iff] at hhat
  apply not_exists_diagPartCorrMLE_of_not_posDef hS hnot
  refine ⟨θHat, ΔHat, hhat.1, hhat.2.1, fun θ Δ hθ hΔ ↦ ?_⟩
  simpa [penDiagPartCorrObj_def] using hhat.2.2 θ Δ hθ hΔ

/-- Singular `p × p` equicorrelation matrix with diagonal `1` and off-diagonals `-(p - 1)⁻¹`. -/
def singularEquicorr (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -((p - 1 : ℝ)⁻¹)

/-- Unapplied definition of `singularEquicorr`. -/
theorem singularEquicorr_def (p : ℕ) :
    singularEquicorr p = Matrix.of fun i j ↦ if i = j then 1 else -((p - 1 : ℝ)⁻¹) :=
  (rfl)

/-- Entrywise formula for `singularEquicorr`. -/
@[simp, grind =]
theorem singularEquicorr_apply (p : ℕ) (i j : Fin p) :
    singularEquicorr p i j = if i = j then 1 else -((p - 1 : ℝ)⁻¹) :=
  (rfl)

/-- Diagonal entries of `singularEquicorr p` equal `1`. -/
theorem singularEquicorr_diag (p : ℕ) (i : Fin p) : singularEquicorr p i i = 1 := by simp

/-- For `3 ≤ p`, all off-diagonal entries of `singularEquicorr p` satisfy `|Δ_{ij}| ≤ 1 / 2`. -/
theorem singularEquicorr_offDiag_abs_le_half {p : ℕ} (hp : 3 ≤ p) {i j : Fin p} (hij : i ≠ j) :
    |singularEquicorr p i j| ≤ 1 / 2 := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  rw [singularEquicorr_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), abs_neg,
    abs_of_pos (inv_pos.mpr (by linarith))]
  exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hp1 |>.trans_eq (by norm_num)

/-- For `3 ≤ p`, all off-diagonal entries of `singularEquicorr p` lie strictly in `(-1, 1)`. -/
theorem singularEquicorr_offDiag_abs_lt_one {p : ℕ} (hp : 3 ≤ p) {i j : Fin p} (hij : i ≠ j) :
    |singularEquicorr p i j| < 1 :=
  (singularEquicorr_offDiag_abs_le_half hp hij).trans_lt (by norm_num)

private lemma singularEquicorr_eq_sub_vecMulVec {p : ℕ} (hp : 2 ≤ p) :
    singularEquicorr p =
      ((p : ℝ) / ((p : ℝ) - 1)) • (1 : Matrix (Fin p) (Fin p) ℝ) -
        ((p : ℝ) - 1)⁻¹ • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [singularEquicorr_apply, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, vecMulVec_apply]
    field_simp [hpm1]
  · simp [singularEquicorr_apply, hij, vecMulVec_apply]

/-- Explicit sum-of-squares formula for the quadratic form of `singularEquicorr p` (`2 ≤ p`). -/
theorem singularEquicorr_quadraticForm {p : ℕ} (hp : 2 ≤ p) (x : Fin p → ℝ) :
    x ⬝ᵥ singularEquicorr p *ᵥ x =
      ((p : ℝ) / ((p : ℝ) - 1)) * ∑ i, (x i - (∑ j, x j) / (p : ℝ)) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  set s : ℝ := ∑ j, x j
  have hL : x ⬝ᵥ singularEquicorr p *ᵥ x =
      ((p : ℝ) / ((p : ℝ) - 1)) * (∑ i, x i ^ 2) - ((p : ℝ) - 1)⁻¹ * s ^ 2 := by
    rw [singularEquicorr_eq_sub_vecMulVec hp, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul]
    have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
    have h1x : (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ x = s := by simp [dotProduct, s]
    have hx1 : x ⬝ᵥ (fun _ : Fin p ↦ (1 : ℝ)) = s := by simp [dotProduct, s]
    simp only [op_smul_eq_smul, smul_eq_mul, hxx, h1x, hx1]
    ring
  have hR : ∑ i, (x i - s / (p : ℝ)) ^ 2 = (∑ i, x i ^ 2) - s ^ 2 / (p : ℝ) := by
    have hsq : ∀ i, (x i - s / (p : ℝ)) ^ 2 = x i ^ 2 - 2 * (s / p) * x i + (s / p) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ i, x i ^ 2) - 2 * (s / p) * s + p * (s / p) ^ 2 = _
    field_simp [hp_pos.ne']
    ring
  rw [hL, hR]
  field_simp [hp_pos.ne', hpm1]

/-- `singularEquicorr p` is positive semidefinite for `2 ≤ p` (hence `3 ≤ p`). -/
theorem posSemidef_singularEquicorr {p : ℕ} (hp : 2 ≤ p) :
    (singularEquicorr p).PosSemidef := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; by_cases hij : i = j <;> simp [conjTranspose_apply, hij, Ne.symm]
  · simp only [star_trivial, singularEquicorr_quadraticForm hp x]
    exact mul_nonneg (div_pos hp_pos hpm1_pos).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The all-ones vector lies in the kernel of `singularEquicorr p` (`2 ≤ p`). -/
theorem singularEquicorr_mulVec_ones {p : ℕ} (hp : 2 ≤ p) :
    singularEquicorr p *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  ext i
  rw [singularEquicorr_eq_sub_vecMulVec hp, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    vecMulVec_mulVec]
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, dotProduct,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hpm1]
  ring

/-- `singularEquicorr p` is not positive definite for `2 ≤ p` (hence `3 ≤ p`). -/
theorem not_posDef_singularEquicorr {p : ℕ} (hp : 2 ≤ p) :
    ¬ (singularEquicorr p).PosDef := by
  intro hpd
  let _ : NeZero p := ⟨by omega⟩
  have hne : (fun _ : Fin p ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hpos := hpd.dotProduct_mulVec_pos hne
  simp only [star_trivial, singularEquicorr_mulVec_ones hp, dotProduct_zero, lt_self_iff_false]
    at hpos

/-- **Failure of separable off-diagonal `Δ` penalties**: for `3 ≤ p`, taking the rank-1 PSD
matrix `S = (1 / p) • 1_{p×p}` with positive diagonal and ANY off-diagonal penalty `pen` bounded
above on `[-1/2, 1/2]` (in particular any continuous penalty on `(-1, 1)` even with
`pen(x) → +∞` as `|x| → 1`), along `Θ t = 1 + t • singularEquicorr p` (`t ≥ 0`), `Θ t` is `PosDef`,
every off-diagonal of `negPartialCorr (Θ t)` stays in `[-1/2, 1/2]`, and the `Δ`-penalised
likelihood diverges to `+∞` as `t → +∞`, so no maximizer exists. -/
theorem penDiagPartCorrObj_unbounded_even_boundary_diverge {p : ℕ} (hp : 3 ≤ p)
    {pen : ℝ → ℝ} (hpen_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), pen x ≤ M) :
    let S : Matrix (Fin p) (Fin p) ℝ := (1 / (p : ℝ)) • Matrix.of fun _ _ ↦ 1
    let Θ : ℝ → Matrix (Fin p) (Fin p) ℝ := fun t ↦ 1 + t • singularEquicorr p
    S.PosSemidef ∧ ¬ S.PosDef ∧ (∀ i, 0 < S i i) ∧
      (∀ t : ℝ, 0 ≤ t → (Θ t).PosDef) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin p, i ≠ j → |negPartialCorr (Θ t) i j| ≤ 1 / 2) ∧
      Tendsto (fun t : ℝ ↦ diagPartCorrLogLik (Θ t).diag (negPartialCorr (Θ t)) S -
        ∑ i, ∑ j ∈ Finset.Ioi i, pen (negPartialCorr (Θ t) i j)) atTop atTop ∧
      ¬ ∃ (θHat : Fin p → ℝ) (ΔHat : Matrix (Fin p) (Fin p) ℝ),
        IsPenDiagPartCorrEstimator (fun _ ↦ 0) pen S θHat ΔHat := by
  intro S Θ
  let _ : NeZero p := ⟨by omega⟩
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hS_psd : S.PosSemidef := by
    have hS_eq : S = (1 / (p : ℝ)) • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
      ext i j; simp [S, vecMulVec_apply]
    rw [hS_eq]
    exact (posSemidef_vecMulVec_self_real _).smul (by positivity)
  have hS_diag : ∀ i : Fin p, 0 < S i i := fun i ↦ by
    simp only [S, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, one_div]
    exact inv_pos.mpr hp_pos
  have hS_not_pd : ¬ S.PosDef := by
    intro hpd
    let u : Fin p → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
    have hu_ne : u ≠ 0 := fun h ↦ by simpa [u] using congrFun h 0
    have h01 : (0 : Fin p) ≠ 1 := by
      intro h; have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
    have hu_sum : ∑ j : Fin p, u j = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have h1m : (1 : Fin p) ∈ Finset.univ.erase 0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
      rw [← Finset.add_sum_erase _ _ h1m]
      have hrest : ∑ j ∈ (Finset.univ.erase 0).erase 1, u j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [u, hj0, hj1]
      simp [u, h01.symm, hrest]
    have hmul0 : S *ᵥ u = 0 := by
      ext i; simp [S, Matrix.mulVec, dotProduct, ← Finset.mul_sum, hu_sum]
    have hpos := hpd.dotProduct_mulVec_pos hu_ne
    simp only [star_trivial, hmul0, dotProduct_zero, lt_self_iff_false] at hpos
  have hΘ_pd : ∀ t : ℝ, 0 ≤ t → (Θ t).PosDef := fun t ht ↦
    Matrix.PosDef.one.add_posSemidef ((posSemidef_singularEquicorr (by omega)).smul ht)
  have hΔ_bd : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin p, i ≠ j →
      |negPartialCorr (Θ t) i j| ≤ 1 / 2 := by
    intro t ht i j hij
    have hdiag_t : ∀ k : Fin p, (Θ t) k k = 1 + t := fun k ↦ by simp [Θ]
    have hoff_t : (Θ t) i j = t * singularEquicorr p i j := by simp [Θ, Matrix.one_apply_ne hij]
    rw [negPartialCorr_apply, hdiag_t i, hdiag_t j, hoff_t, Real.sqrt_mul_self (by linarith),
      abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by linarith : 0 < 1 + t)]
    have ht_frac : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc t * |singularEquicorr p i j| / (1 + t)
        = (t / (1 + t)) * |singularEquicorr p i j| := by ring
      _ ≤ 1 * (1 / 2) := mul_le_mul ht_frac (singularEquicorr_offDiag_abs_le_half hp hij)
          (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  have hS_mul_eq : S * singularEquicorr p = 0 := by
    ext i k
    simp only [S, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.mul_sum, Matrix.zero_apply]
    have hcol : ∑ j : Fin p, singularEquicorr p j k = 0 := by
      have hsym : ∀ j, singularEquicorr p j k = singularEquicorr p k j := fun j ↦ by
        simp [singularEquicorr_apply, eq_comm]
      simp_rw [hsym]
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (singularEquicorr_mulVec_ones (by omega : 2 ≤ p)) k
    rw [hcol, mul_zero]
  have hdet_eq : ∀ t : ℝ, 0 ≤ t →
      (Θ t).det = (1 + ((p : ℝ) / ((p : ℝ) - 1)) * t) ^ (p - 1) := by
    intro t ht
    let a : ℝ := 1 + ((p : ℝ) / ((p : ℝ) - 1)) * t
    have ha_pos : 0 < a := by positivity
    let b : ℝ := (t * ((p : ℝ) - 1)⁻¹) / a
    have hΘ_eq : Θ t = a • (1 + (-b) • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) := by
      rw [show Θ t = 1 + t • singularEquicorr p from rfl,
        singularEquicorr_eq_sub_vecMulVec (by omega : 2 ≤ p), smul_sub, smul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, a, b]
      field_simp [ha_pos.ne']; ring
    rw [hΘ_eq, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_vecMulVec]
    have hdot : (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin p ↦ (1 : ℝ)) = (p : ℝ) := by
      simp [dotProduct]
    have h1bp : 1 + -b * (p : ℝ) = a⁻¹ := by
      dsimp only [b, a]; field_simp [ha_pos.ne', hpm1_pos.ne']; ring
    rw [hdot, h1bp]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
    conv_lhs => rw [hp1, pow_succ, mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
  have hlog_tend : Tendsto (fun t : ℝ ↦ precLogLik (Θ t) S) atTop atTop := by
    have hev : ∀ᶠ t : ℝ in atTop,
        precLogLik (Θ t) S =
          (p - 1 : ℕ) * Real.log (1 + ((p : ℝ) / ((p : ℝ) - 1)) * t) + (-1 : ℝ) := by
      refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      have htr : (S * Θ t).trace = 1 := by
        rw [show Θ t = 1 + t • singularEquicorr p from rfl, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, hS_mul_eq, smul_zero, add_zero]
        simp [S, Matrix.trace, Matrix.diag, hp_pos.ne']
      rw [precLogLik_def, hdet_eq t ht, Real.log_pow, htr, sub_eq_add_neg]
    refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hc_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp_pos hpm1_pos
    exact ((Real.tendsto_log_atTop.comp
      (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hc_pos))).const_mul_atTop
        hp1_pos).atTop_add tendsto_const_nhds
  obtain ⟨M, hM⟩ := hpen_bdd
  have hpen_ub : ∀ t : ℝ, 0 ≤ t →
      ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, pen (negPartialCorr (Θ t) i j) ≤
        ∑ _i : Fin p, ∑ _j ∈ Finset.Ioi _i, M := fun t ht ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      hM _ (abs_le.mp (hΔ_bd t ht i j (Finset.mem_Ioi.mp hj).ne))
  let C : ℝ := ∑ _i : Fin p, ∑ _j ∈ Finset.Ioi _i, M
  have hobj_tend : Tendsto (fun t : ℝ ↦
      diagPartCorrLogLik (Θ t).diag (negPartialCorr (Θ t)) S -
        ∑ i, ∑ j ∈ Finset.Ioi i, pen (negPartialCorr (Θ t) i j)) atTop atTop := by
    have hle : ∀ᶠ t : ℝ in atTop, precLogLik (Θ t) S + (-C) ≤
        diagPartCorrLogLik (Θ t).diag (negPartialCorr (Θ t)) S -
          ∑ i, ∑ j ∈ Finset.Ioi i, pen (negPartialCorr (Θ t) i j) := by
      refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      have hpd := hΘ_pd t ht
      have heq := diagPartCorrLogLik_eq_precLogLik (θ := (Θ t).diag) (fun _ ↦ hpd.diag_pos)
        (PosDef.isCorrelationMatrix_negPartialCorr hpd).posDef S
      rw [diagPartCorrToPrec_precToDiagPartCorr hpd] at heq
      rw [heq, ← sub_eq_add_neg]
      exact sub_le_sub_left (hpen_ub t ht) _
    exact tendsto_atTop_mono' atTop hle (hlog_tend.atTop_add tendsto_const_nhds)
  refine ⟨hS_psd, hS_not_pd, hS_diag, hΘ_pd, hΔ_bd, hobj_tend, ?_⟩
  rintro ⟨θHat, ΔHat, hhat⟩
  rw [isPenDiagPartCorrEstimator_iff] at hhat
  obtain ⟨t, ht0, htgt⟩ := ((hobj_tend.eventually
    (eventually_gt_atTop (penDiagPartCorrObj (fun _ ↦ 0) pen θHat ΔHat S))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hpd := hΘ_pd t htgt
  have hmax := hhat.2.2 (Θ t).diag (negPartialCorr (Θ t)) (fun _ ↦ hpd.diag_pos)
    (PosDef.isCorrelationMatrix_negPartialCorr hpd)
  have heq_obj : penDiagPartCorrObj (fun _ ↦ 0) pen (Θ t).diag (negPartialCorr (Θ t)) S =
      diagPartCorrLogLik (Θ t).diag (negPartialCorr (Θ t)) S -
        ∑ i, ∑ j ∈ Finset.Ioi i, pen (negPartialCorr (Θ t) i j) := by
    rw [penDiagPartCorrObj_def]
    simp only [Finset.sum_const_zero, sub_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show Finset.univ.filter (fun j : Fin p ↦ i < j) = Finset.Ioi i from by ext; simp]
  linarith

/-- Specialization of `penDiagPartCorrObj_unbounded_even_boundary_diverge` to ANY penalty
`pen` continuous on `(-1, 1)` (even if `pen(x) → +∞` as `|x| → 1`). -/
theorem penDiagPartCorrObj_unbounded_of_continuousOn {p : ℕ} (hp : 3 ≤ p)
    {pen : ℝ → ℝ} (hcont : ContinuousOn pen (Set.Ioo (-1 : ℝ) 1)) :
    ¬ ∃ (θHat : Fin p → ℝ) (ΔHat : Matrix (Fin p) (Fin p) ℝ),
      IsPenDiagPartCorrEstimator (fun _ ↦ 0) pen ((1 / (p : ℝ)) • Matrix.of fun _ _ ↦ 1)
        θHat ΔHat := by
  have hsub : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont.mono hsub)
  exact (penDiagPartCorrObj_unbounded_even_boundary_diverge hp
    ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩).2.2.2.2.2.2

end SingularUnbounded

/-! ### 2. Section 7 Eigenvalue–VIF Characterization -/

section EigenvalueVIF

/-- Minimum eigenvalue of a Hermitian matrix on a nonempty finite index type, defined as the last
entry of the antitone sorted spectrum `hΔ.eigenvalues₀`. -/
def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsHermitian) : ℝ :=
  hΔ.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Unapplied definition of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsHermitian) :
    minEigenvalue hΔ =
      hΔ.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  (rfl)

section EigenvalueVIFProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `minEigenvalue hΔ` bounds every sorted eigenvalue `hΔ.eigenvalues₀ k` from below. -/
theorem minEigenvalue_le_eigenvalues₀ {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    minEigenvalue hΔ ≤ hΔ.eigenvalues₀ k := by
  rw [minEigenvalue_def]
  exact hΔ.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- `minEigenvalue hΔ` bounds every eigenvalue `hΔ.eigenvalues i` from below. -/
theorem minEigenvalue_le_eigenvalues {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsHermitian) (i : ι) :
    minEigenvalue hΔ ≤ hΔ.eigenvalues i :=
  minEigenvalue_le_eigenvalues₀ hΔ _

/-- For a positive-definite matrix `Δ`, `0 < minEigenvalue hΔ.isHermitian`. -/
theorem minEigenvalue_pos {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    0 < minEigenvalue hΔ.isHermitian := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k₀ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heq : minEigenvalue hΔ.isHermitian = hΔ.isHermitian.eigenvalues (e k₀) := by
    rw [minEigenvalue_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rw [heq]
  exact hΔ.eigenvalues_pos (e k₀)

omit [Nonempty ι] in
private lemma inv_eq_eigenvectorUnitary_mul_diagonal {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    Δ⁻¹ = (hΔ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹) *
      star (hΔ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hΔ.isHermitian.eigenvectorUnitary
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hΔ.isHermitian.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hΔ.isHermitian.eigenvectorUnitary
  have hspec : Δ = U * diagonal hΔ.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
      hΔ.isHermitian.spectral_theorem
  have hD : diagonal hΔ.isHermitian.eigenvalues *
      diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hΔ.eigenvalues_pos i).ne']
    · simp [hij]
  refine Matrix.inv_eq_right_inv ?_
  calc
    Δ * (U * diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹) * star U)
      = (U * diagonal hΔ.isHermitian.eigenvalues * star U) *
          (U * diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹) * star U) :=
            congrArg (· * (U * diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹) * star U))
              hspec
    _ = U * (diagonal hΔ.isHermitian.eigenvalues * (star U * U) *
          diagonal (fun j ↦ (hΔ.isHermitian.eigenvalues j)⁻¹)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU1, Matrix.mul_one, hD, Matrix.mul_one, hU2]

omit [Nonempty ι] in
private lemma sum_vif_eq_sum_inv_eigenvalues {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    ∑ i : ι, vif Δ i = ∑ j : ι, (hΔ.isHermitian.eigenvalues j)⁻¹ := by
  have htr : ∑ i : ι, vif Δ i = Δ⁻¹.trace := by simp only [vif_def, Matrix.trace, Matrix.diag]
  rw [htr, inv_eq_eigenvectorUnitary_mul_diagonal hΔ, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self hΔ.isHermitian.eigenvectorUnitary,
    Matrix.one_mul, trace_diagonal]

/-- **Lower bound on maximal VIF in terms of minimum eigenvalue**:
`(p * λ_min(Δ))⁻¹ ≤ sup_i ψ_i` for positive-definite `Δ`. -/
theorem inv_card_mul_minEigenvalue_le_sup'_vif {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    ((Fintype.card ι : ℝ) * minEigenvalue hΔ.isHermitian)⁻¹ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif Δ i) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k₀ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin_eq : minEigenvalue hΔ.isHermitian = hΔ.isHermitian.eigenvalues (e k₀) := by
    rw [minEigenvalue_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have hterm : (minEigenvalue hΔ.isHermitian)⁻¹ ≤ ∑ j : ι, (hΔ.isHermitian.eigenvalues j)⁻¹ := by
    rw [hmin_eq]
    exact Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hΔ.eigenvalues_pos j).le)
      (Finset.mem_univ (e k₀))
  have hsum_le : ∑ i : ι, vif Δ i ≤
      (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif Δ i) := by
    calc ∑ i : ι, vif Δ i
        ≤ ∑ _i : ι, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif Δ i) :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (fun i ↦ vif Δ i) (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif Δ i) := by
          simp
  rw [sum_vif_eq_sum_inv_eigenvalues hΔ] at hsum_le
  have hp_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := le_trans hterm hsum_le
  rw [mul_inv, mul_comm ((Fintype.card ι : ℝ)⁻¹)]
  exact (div_le_iff₀ hp_pos).mpr (by simpa [div_eq_mul_inv, mul_comm] using hmul)

/-- Lower bound `(card ι * minEigenvalue hΔ)⁻¹ ≤ ⨆ i, vif Δ i`. -/
theorem inv_card_mul_minEigenvalue_le_sup_vif {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    ((Fintype.card ι : ℝ) * minEigenvalue hΔ.isHermitian)⁻¹ ≤ ⨆ i : ι, vif Δ i := by
  refine (inv_card_mul_minEigenvalue_le_sup'_vif hΔ).trans ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ vif Δ i)
  rw [hi₀]
  exact le_ciSup (Finite.bddAbove_range _) i₀

/-- Witness form: there exists a coordinate `i` with `(p * λ_min(Δ))⁻¹ ≤ vif Δ i`. -/
theorem exists_inv_card_mul_minEigenvalue_le_vif {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    ∃ i : ι, ((Fintype.card ι : ℝ) * minEigenvalue hΔ.isHermitian)⁻¹ ≤ vif Δ i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ vif Δ i)
  exact ⟨i₀, (inv_card_mul_minEigenvalue_le_sup'_vif hΔ).trans_eq hi₀⟩

/-- **Upper bound on all VIFs in terms of minimum eigenvalue**:
`vif Δ i ≤ (minEigenvalue hΔ.isHermitian)⁻¹` for every coordinate `i`. -/
theorem vif_le_inv_minEigenvalue {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (i : ι) :
    vif Δ i ≤ (minEigenvalue hΔ.isHermitian)⁻¹ := by
  let U : Matrix ι ι ℝ := hΔ.isHermitian.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hΔ.isHermitian.eigenvectorUnitary
  have hrow_sq : ∑ j : ι, U i j ^ 2 = 1 := by
    have h := congrFun (congrFun hU_mul i) i
    simpa only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply_eq, sq] using h
  have hinv_ii : Δ⁻¹ i i = ∑ j : ι, U i j ^ 2 * (hΔ.isHermitian.eigenvalues j)⁻¹ := by
    rw [inv_eq_eigenvectorUnitary_mul_diagonal hΔ]
    simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_apply, star_trivial, U]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmin_pos : 0 < minEigenvalue hΔ.isHermitian := minEigenvalue_pos hΔ
  rw [vif_def, hinv_ii]
  calc ∑ j : ι, U i j ^ 2 * (hΔ.isHermitian.eigenvalues j)⁻¹
      ≤ ∑ j : ι, U i j ^ 2 * (minEigenvalue hΔ.isHermitian)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ (hΔ.eigenvalues_pos j) hmin_pos).mpr
            (minEigenvalue_le_eigenvalues hΔ.isHermitian j))
          (sq_nonneg _)
    _ = (∑ j : ι, U i j ^ 2) * (minEigenvalue hΔ.isHermitian)⁻¹ := by rw [← Finset.sum_mul]
    _ = (minEigenvalue hΔ.isHermitian)⁻¹ := by rw [hrow_sq, one_mul]

/-- **Section 7 Eigenvalue–VIF equivalence**: along any filter `l` where `Δ a` is Hermitian and
eventually positive definite, `max_i ψ_i(Δ a) → +∞` if and only if `λ_min(Δ a) → 0`. -/
theorem tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero {α : Type*} {l : Filter α}
    {Δ : α → Matrix ι ι ℝ} (hHerm : ∀ a, (Δ a).IsHermitian)
    (hpd : ∀ᶠ a in l, (Δ a).PosDef) :
    Tendsto (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif (Δ a) i)) l atTop ↔
      Tendsto (fun a ↦ minEigenvalue (hHerm a)) l (𝓝 0) := by
  have hpos : ∀ᶠ a in l, 0 < minEigenvalue (hHerm a) :=
    hpd.mono fun a ha ↦ minEigenvalue_pos ha
  have hlo : ∀ᶠ a in l,
      (Fintype.card ι : ℝ)⁻¹ * (minEigenvalue (hHerm a))⁻¹ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif (Δ a) i) :=
    hpd.mono fun a ha ↦ by
      simpa [mul_inv, mul_comm] using inv_card_mul_minEigenvalue_le_sup'_vif ha
  have hhi : ∀ᶠ a in l,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif (Δ a) i) ≤
        (minEigenvalue (hHerm a))⁻¹ :=
    hpd.mono fun a ha ↦ Finset.sup'_le _ _ fun i _ ↦ vif_le_inv_minEigenvalue ha i
  constructor
  · intro hsup
    have hcomp := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' l hhi hsup)
    exact hcomp.congr' (hpos.mono fun a _ ↦ by simp [inv_inv])
  · intro hmin
    have hinv_top := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hmin, hpos⟩)
    exact tendsto_atTop_mono' l hlo
      (hinv_top.const_mul_atTop (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)))

/-- Specialization of `tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero` when every `Δ a`
is positive definite everywhere. -/
theorem tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero_of_posDef {α : Type*}
    {l : Filter α} {Δ : α → Matrix ι ι ℝ} (hΔ : ∀ a, (Δ a).PosDef) :
    Tendsto (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vif (Δ a) i)) l atTop ↔
      Tendsto (fun a ↦ minEigenvalue (hΔ a).isHermitian) l (𝓝 0) :=
  tendsto_max_vif_atTop_iff_tendsto_minEigenvalue_zero (fun a ↦ (hΔ a).isHermitian)
    (Filter.Eventually.of_forall hΔ)

end EigenvalueVIFProps

end EigenvalueVIF

/-! ### 3. Section 7 Open Conjecture Predicate -/

section ExistenceConjecture

/-- Nullity `m₀(S)` of a Hermitian matrix `S`: the number of zero eigenvalues counted with
multiplicity. -/
def nullity {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.IsHermitian) : ℕ :=
  Fintype.card {k : Fin (Fintype.card ι) // hS.eigenvalues₀ k = 0}

/-- Unapplied definition of `nullity`. -/
theorem nullity_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.IsHermitian) :
    nullity S hS = Fintype.card {k : Fin (Fintype.card ι) // hS.eigenvalues₀ k = 0} :=
  (rfl)

/-- Rank-nullity identity `nullity S hS + S.rank = Fintype.card ι` for Hermitian matrices. -/
theorem nullity_add_rank_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.IsHermitian) :
    nullity S hS + S.rank = Fintype.card ι := by
  rw [nullity_def, hS.rank_eq_card_non_zero_eigenvalues₀]
  have hcomp := Fintype.card_subtype_compl (fun k : Fin (Fintype.card ι) ↦ hS.eigenvalues₀ k = 0)
  have hle : Fintype.card {k : Fin (Fintype.card ι) // hS.eigenvalues₀ k = 0} ≤ Fintype.card ι :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  simp only [ne_eq, Fintype.card_fin] at hcomp ⊢
  omega

/-- Positive-definite matrices have `nullity = 0`. -/
theorem nullity_eq_zero_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    nullity S hS.isHermitian = 0 := by
  have hfull : S.rank = Fintype.card ι := Matrix.rank_of_det_ne_zero hS.det_pos.ne'
  have h := nullity_add_rank_eq_card S hS.isHermitian
  omega

/-- Non-vacuity check: the identity matrix has `nullity 1 isHermitian_one = 0`. -/
theorem nullity_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    nullity (1 : Matrix ι ι ℝ) isHermitian_one = 0 :=
  nullity_eq_zero_of_posDef Matrix.PosDef.one

/-- Non-vacuity check: for `3 ≤ p`, `singularEquicorr p` has `nullity = 1`. -/
theorem nullity_singularEquicorr {p : ℕ} (hp : 3 ≤ p) :
    nullity (singularEquicorr p) (posSemidef_singularEquicorr (by omega)).isHermitian = 1 := by
  let hpsd := posSemidef_singularEquicorr (by omega : 2 ≤ p)
  have hnull_pos : 0 < nullity (singularEquicorr p) hpsd.isHermitian := by
    by_contra h0
    have hz : nullity (singularEquicorr p) hpsd.isHermitian = 0 := by omega
    rw [nullity_def, Fintype.card_eq_zero_iff] at hz
    have hpd : (singularEquicorr p).PosDef := by
      rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
      intro i
      have hne : hpsd.isHermitian.eigenvalues i ≠ 0 := by
        intro heq
        exact hz.false ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm i, heq⟩
      exact lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) hne.symm
    exact not_posDef_singularEquicorr (by omega) hpd
  have hrank_ge : p - 1 ≤ (singularEquicorr p).rank := by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    let α : ℝ := (p : ℝ) / ((p : ℝ) - 1)
    let β : ℝ := ((p : ℝ) - 1)⁻¹
    have hα_ne : α ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hsum : α • (1 : Matrix (Fin p) (Fin p) ℝ) =
        singularEquicorr p + β • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
      rw [singularEquicorr_eq_sub_vecMulVec (by omega : 2 ≤ p)]; abel
    have hdet : ((α • (1 : Matrix (Fin p) (Fin p) ℝ)).det) ≠ 0 := by
      simp [pow_ne_zero p hα_ne]
    have h1 : (α • (1 : Matrix (Fin p) (Fin p) ℝ)).rank = p :=
      (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin p)
    have hvec_rank :
        (β • vecMulVec (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin p ↦ (1 : ℝ))).rank ≤ 1 := by
      rw [← Matrix.smul_vecMulVec β (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin p ↦ (1 : ℝ))]
      exact Matrix.rank_vecMulVec_le _ _
    have hle := Matrix.rank_add_le (singularEquicorr p)
      (β • vecMulVec (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin p ↦ (1 : ℝ)))
    rw [← hsum, h1] at hle
    omega
  have hsum := nullity_add_rank_eq_card (singularEquicorr p) hpsd.isHermitian
  rw [Fintype.card_fin] at hsum
  omega

/-- **Section 7 Open Conjecture** (Carter & Molinari 2025, `arXiv:2510.25712`; Carter 2026,
Section 7, line 261): for any positive-semidefinite sample covariance `S` with positive diagonal and
nullity `m₀ = nullity S hS.isHermitian`, and any continuous penalties `penD` (on `[1, ∞)`) and `pen`
(nonnegative, `pen 0 = 0`, decreasing on `(-∞, 0]` and increasing on `[0, ∞)`), if
`liminf_{t → ∞} penD t / log t > m₀ / p`, then a global maximizer `(σSqHat, ΔHat)` of
`penVifPartCorrObj penD pen · · S` exists (`IsPenVifPartCorrEstimator`). -/
def PenalizedVifExistenceConjecture : Prop :=
  ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef), (∀ i, 0 < S i i) →
    ∀ (penD pen : ℝ → ℝ),
      ContinuousOn penD (Set.Ici 1) → Continuous pen →
      (∀ x, 0 ≤ pen x) → pen 0 = 0 →
      AntitoneOn pen (Set.Iic 0) → MonotoneOn pen (Set.Ici 0) →
      (∃ c : ℝ, (nullity S hS.isHermitian : ℝ) / Fintype.card ι < c ∧
        ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → c * Real.log t ≤ penD t) →
      ∃ (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ),
        IsPenVifPartCorrEstimator penD pen S σSqHat ΔHat

/-- Unfolding characterization of `PenalizedVifExistenceConjecture`. -/
theorem penalizedVifExistenceConjecture_def.{u} :
    PenalizedVifExistenceConjecture.{u} ↔
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
        (S : Matrix ι ι ℝ) (hS : S.PosSemidef), (∀ i, 0 < S i i) →
        ∀ (penD pen : ℝ → ℝ),
          ContinuousOn penD (Set.Ici 1) → Continuous pen →
          (∀ x, 0 ≤ pen x) → pen 0 = 0 →
          AntitoneOn pen (Set.Iic 0) → MonotoneOn pen (Set.Ici 0) →
          (∃ c : ℝ, (nullity S hS.isHermitian : ℝ) / Fintype.card ι < c ∧
            ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → c * Real.log t ≤ penD t) →
          ∃ (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ),
            IsPenVifPartCorrEstimator penD pen S σSqHat ΔHat :=
  Iff.rfl

/-- Non-vacuity check: the hypotheses of `PenalizedVifExistenceConjecture` are jointly satisfied
by `S = singularEquicorr 3` (`nullity = 1`), `penD t = (1/2) * Real.log t`, and `pen x = |x|`. -/
theorem penalizedVifExistenceConjecture_hypotheses_nonvacuous :
    let S := singularEquicorr 3
    let hS := posSemidef_singularEquicorr (by norm_num : 2 ≤ 3)
    let penD : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log t
    let pen : ℝ → ℝ := fun x ↦ |x|
    (∀ i, 0 < S i i) ∧
      ContinuousOn penD (Set.Ici 1) ∧ Continuous pen ∧
      (∀ x, 0 ≤ pen x) ∧ pen 0 = 0 ∧
      AntitoneOn pen (Set.Iic 0) ∧ MonotoneOn pen (Set.Ici 0) ∧
      (∃ c : ℝ, (nullity S hS.isHermitian : ℝ) / Fintype.card (Fin 3) < c ∧
        ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → c * Real.log t ≤ penD t) := by
  intro S hS penD pen
  refine ⟨fun i ↦ by simp [S], ?_, continuous_abs, abs_nonneg, abs_zero, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul
      (Real.continuousOn_log.mono fun t ht ↦ (by linarith [Set.mem_Ici.mp ht] : t ≠ 0))
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    simpa [pen, abs_of_nonpos hx, abs_of_nonpos hy] using neg_le_neg hxy
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    simpa [pen, abs_of_nonneg hx, abs_of_nonneg hy] using hxy
  · refine ⟨1 / 2, ?_, 2, by norm_num, fun _ _ ↦ le_rfl⟩
    rw [nullity_singularEquicorr (by norm_num), Fintype.card_fin]
    norm_num

end ExistenceConjecture

/-! ### 4. Source Discrepancy Counterexamples and Sharp Characterizations -/

section SourceDiscrepancies

private lemma finTwo_posDef_of_diag_offDiag {a d t : ℝ} (ha : 0 < a) (hdet : t ^ 2 < a * d) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else d) else t).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else d) else t
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  have hq : star x ⬝ᵥ M.mulVec x =
      a * (x 0 + (t / a) * x 1) ^ 2 + (d - t ^ 2 / a) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, M, Matrix.of_apply,
      ↓reduceIte]
    norm_num
    field_simp [ha.ne']; ring
  have hrem : 0 < d - t ^ 2 / a := by rw [sub_pos, div_lt_iff₀ ha]; linarith
  rw [hq]
  by_cases hx1 : x 1 = 0
  · rw [hx1]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_pos ha (sq_pos_of_ne_zero (hx_ne.resolve_right (not_not.mpr hx1)))
  · linarith [mul_nonneg ha.le (sq_nonneg (x 0 + (t / a) * x 1)),
      mul_pos hrem (sq_pos_of_ne_zero hx1)]

private lemma inv_finTwo_symm_eq {a t : ℝ} (hdet : a ^ 2 - t ^ 2 ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else t)⁻¹ =
      (a ^ 2 - t ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then a else -t := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hdet] <;>
    field_simp [hdet] <;> ring

private lemma cTwo_posDef :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2).PosDef := by
  simpa using finTwo_posDef_of_diag_offDiag (a := 1) (d := 1) (t := 1 / 2) one_pos (by norm_num)

private lemma cTwo_inv_eq :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 4 / 3 else -(2 / 3) := by
  rw [inv_finTwo_symm_eq (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- **Discrepancy 1(a) (Section 6.2, `main.tex:218`)**: the convex combination
`K₂ = (1/2) • C₂⁻¹ + (1/2) • 1` satisfies `SigmaFOC C₂ K₂ (fun _ ↦ 1)`, yet
`K₂⁻¹ 0 0 = 14 / 15 ≠ 1`, so `K₂` is not an inverse correlation matrix. -/
theorem not_isCorrelationMatrix_inv_convexComb_finTwo :
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • C₂⁻¹ + (1 / 2 : ℝ) • 1
    C₂.PosDef ∧ IsCorrelationMatrix C₂ ∧ K₂.PosDef ∧ SigmaFOC C₂ K₂ (fun _ ↦ 1) ∧
      K₂⁻¹ 0 0 = 14 / 15 ∧ ¬ IsCorrelationMatrix K₂⁻¹ := by
  intro C₂ K₂
  have hC₂_pd : C₂.PosDef := cTwo_posDef
  have hC₂_corr : IsCorrelationMatrix C₂ :=
    (isCorrelationMatrix_iff C₂).mpr ⟨hC₂_pd, fun i ↦ by simp [C₂]⟩
  have hK₂_eq : K₂ = Matrix.of fun i j : Fin 2 ↦ if i = j then 7 / 6 else -(1 / 3) := by
    dsimp only [K₂, C₂]
    rw [show (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2)⁻¹ = _ from
      cTwo_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hK₂_pd : K₂.PosDef := by
    rw [hK₂_eq]
    simpa using finTwo_posDef_of_diag_offDiag (a := 7 / 6) (d := 7 / 6) (t := -(1 / 3))
      (by norm_num) (by norm_num)
  have hfoc : SigmaFOC C₂ K₂ (fun _ ↦ 1) := by
    have h := sigmaFOC_sqrt_diag_affine hC₂_pd (a := 1 / 2) (b := 1 / 2) (by norm_num)
    rw [hC₂_corr.cov2cor_eq_self] at h
    simpa [K₂, C₂] using h
  have hK₂_inv : K₂⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 14 / 15 else 4 / 15 := by
    rw [hK₂_eq, inv_finTwo_symm_eq (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hK₂_00 : K₂⁻¹ 0 0 = 14 / 15 := by simp [hK₂_inv]
  refine ⟨hC₂_pd, hC₂_corr, hK₂_pd, hfoc, hK₂_00, fun hcorr ↦ ?_⟩
  have h1 := hcorr.diag 0
  linarith

/-- **Discrepancy 1(b) (Section 6.2, `main.tex:218`)**: an arbitrary non-affine positive linear
combination `K₂' = 2 • C₂⁻¹ + 1` fails `SigmaFOC C₂ K₂' (fun _ ↦ 1)`. -/
theorem not_sigmaFOC_double_inv_finTwo :
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    let K₂' : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • C₂⁻¹ + 1
    C₂.PosDef ∧ IsCorrelationMatrix C₂ ∧ K₂'.PosDef ∧ ¬ SigmaFOC C₂ K₂' (fun _ ↦ 1) := by
  intro C₂ K₂'
  have hC₂_pd : C₂.PosDef := cTwo_posDef
  have hC₂_corr : IsCorrelationMatrix C₂ :=
    (isCorrelationMatrix_iff C₂).mpr ⟨hC₂_pd, fun i ↦ by simp [C₂]⟩
  have hK₂'_eq : K₂' = Matrix.of fun i j : Fin 2 ↦ if i = j then 11 / 3 else -(4 / 3) := by
    dsimp only [K₂', C₂]
    rw [show (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2)⁻¹ = _ from
      cTwo_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hK₂'_pd : K₂'.PosDef := by
    rw [hK₂'_eq]
    simpa using finTwo_posDef_of_diag_offDiag (a := 11 / 3) (d := 11 / 3) (t := -(4 / 3))
      (by norm_num) (by norm_num)
  refine ⟨hC₂_pd, hC₂_corr, hK₂'_pd, fun hfoc ↦ ?_⟩
  have h0 := (sigmaFOC_iff C₂ K₂' (fun _ ↦ 1)).mp hfoc |>.2 0
  rw [Fin.sum_univ_two, hK₂'_eq] at h0
  simp only [C₂, Matrix.of_apply, div_one] at h0
  norm_num at h0

/-- **Discrepancy 1(c) (Section 6.2, `main.tex:218`)**: in dimension `p = 3`, there exist genuine
positive-definite correlation matrices `C₃` and `R₃` such that `K₃ = R₃⁻¹` is an inverse
correlation matrix satisfying `SigmaFOC C₃ K₃ (fun _ ↦ 1)`, yet `K₃` is not any linear
combination `a • C₃⁻¹ + b • 1`. -/
theorem exists_invCorrMatrix_sigmaFOC_not_linearComb :
    let C₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 5 else 1 / 2
    let R₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2 else 0
    let K₃ : Matrix (Fin 3) (Fin 3) ℝ := R₃⁻¹
    C₃.PosDef ∧ IsCorrelationMatrix C₃ ∧ K₃.PosDef ∧ IsCorrelationMatrix K₃⁻¹ ∧
      SigmaFOC C₃ K₃ (fun _ ↦ 1) ∧
      ¬ ∃ a b : ℝ, K₃ = a • C₃⁻¹ + b • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro C₃ R₃ K₃
  have hC₃_pd : C₃.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [C₃], fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2])
    have hq : star x ⬝ᵥ C₃ *ᵥ x =
        (x 2 + (x 0 + x 1) / 2) ^ 2 + (7 / 10) * x 0 ^ 2 + (7 / 10) * x 1 ^ 2 +
          (1 / 20) * (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, C₃, Matrix.of_apply]
      norm_num; ring
    rw [hq]
    by_contra hle; push Not at hle
    have hs0 := sq_nonneg (x 2 + (x 0 + x 1) / 2)
    have hs1 := sq_nonneg (x 0); have hs2 := sq_nonneg (x 1); have hs3 := sq_nonneg (x 0 - x 1)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs1)
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs2)
    have hx2 : x 2 = 0 := by
      have hlin : x 2 + (x 0 + x 1) / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs0)
      linarith
    rcases hx_ne with h | h | h <;> contradiction
  have hC₃_corr : IsCorrelationMatrix C₃ :=
    (isCorrelationMatrix_iff C₃).mpr ⟨hC₃_pd, fun i ↦ by simp [C₃]⟩
  have hR₃_pd : R₃.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [R₃], fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2])
    have hq : star x ⬝ᵥ R₃ *ᵥ x = x 0 ^ 2 + (x 1 + x 2 / 2) ^ 2 + (3 / 4) * x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, R₃, Matrix.of_apply]
      norm_num; ring
    rw [hq]
    by_contra hle; push Not at hle
    have hs0 := sq_nonneg (x 0); have hs1 := sq_nonneg (x 1 + x 2 / 2); have hs2 := sq_nonneg (x 2)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs0)
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs2)
    have hx1 : x 1 = 0 := by
      have hlin : x 1 + x 2 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hs1)
      linarith
    rcases hx_ne with h | h | h <;> contradiction
  have hK₃_pd : K₃.PosDef := hR₃_pd.inv
  have hK₃_inv_corr : IsCorrelationMatrix K₃⁻¹ := by
    have hinv : K₃⁻¹ = R₃ := Matrix.nonsing_inv_nonsing_inv R₃ hR₃_pd.det_pos.ne'.isUnit
    rw [hinv]
    exact (isCorrelationMatrix_iff R₃).mpr ⟨hR₃_pd, fun i ↦ by simp [R₃]⟩
  have hK₃_eq : K₃ = Matrix.of fun i j : Fin 3 ↦
      if i = j then (if i = 0 then 1 else 4 / 3)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(2 / 3) else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R₃, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hfoc : SigmaFOC C₃ K₃ (fun _ ↦ 1) := by
    refine (sigmaFOC_iff C₃ K₃ (fun _ ↦ 1)).mpr ⟨fun _ ↦ one_pos, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_three, C₃, hK₃_eq] <;> norm_num
  refine ⟨hC₃_pd, hC₃_corr, hK₃_pd, hK₃_inv_corr, hfoc, ?_⟩
  rintro ⟨a, b, hlin⟩
  have hmul := congrArg (C₃ * ·) hlin
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ hC₃_pd.det_pos.ne'.isUnit, Matrix.mul_one] at hmul
  have h01 := congrFun (congrFun hmul 0) 1
  have h02 := congrFun (congrFun hmul 0) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, C₃, hK₃_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at h01 h02
  norm_num at h01 h02
  linarith

/-- **Sharp `2 × 2` characterization (Section 6.2, `main.tex:218`)**: for `2 × 2` correlation
matrices `C` and `R`, `SigmaFOC C R⁻¹ (fun _ ↦ 1)` holds if and only if `R = C` or `R = 1`. -/
theorem isCorrelationMatrix_inv_sigmaFOC_finTwo_iff {C R : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : IsCorrelationMatrix C) (hR : IsCorrelationMatrix R) :
    SigmaFOC C R⁻¹ (fun _ ↦ 1) ↔ R = C ∨ R = 1 := by
  have hC10 : C 1 0 = C 0 1 := by simpa [star_trivial] using (hC.posDef.isHermitian.apply 1 0).symm
  have hR10 : R 1 0 = R 0 1 := by simpa [star_trivial] using (hR.posDef.isHermitian.apply 1 0).symm
  have hdiagC : ∀ i, 0 < C i i := fun i ↦ hC.posDef.diag_pos
  have hr_sq : R 0 1 ^ 2 < 1 := by
    have hdet : R.det = 1 - R 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hR.diag 0, hR.diag 1, hR10]; ring
    linarith [hR.posDef.det_pos]
  have h1r : 1 - R 0 1 ^ 2 ≠ 0 := by linarith
  have hRinv : R⁻¹ = (1 - R 0 1 ^ 2)⁻¹ •
      Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else -(R 0 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hR.diag 0, hR.diag 1, hR10] <;>
      field_simp [h1r] <;> ring
  have hfoc := sigmaFOC_sqrt_diag_iff hdiagC hR.posDef.inv.isHermitian
  have hones : (fun i : Fin 2 ↦ Real.sqrt (C i i)) = fun _ ↦ 1 := by
    ext i; simp [hC.diag i]
  rw [hones, hC.cov2cor_eq_self] at hfoc
  rw [hfoc, hRinv]
  have hdiag_eq : ∀ i : Fin 2, (C * ((1 - R 0 1 ^ 2)⁻¹ •
      Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else -(R 0 1))) i i =
      (1 - C 0 1 * R 0 1) / (1 - R 0 1 ^ 2) := fun i ↦ by
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hC.diag 0, hC.diag 1, hC10] <;>
      field_simp [h1r] <;> ring
  simp_rw [hdiag_eq, forall_const, div_eq_one_iff_eq h1r]
  constructor
  · intro h
    have hfac : R 0 1 * (R 0 1 - C 0 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hr0 | hrc
    · right; ext a b; fin_cases a <;> fin_cases b <;>
        simp [hR.diag 0, hR.diag 1, hR10, hr0]
    · left; have hrc' : R 0 1 = C 0 1 := sub_eq_zero.mp hrc
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [hR.diag 0, hR.diag 1, hC.diag 0, hC.diag 1, hR10, hC10, hrc']
  · rintro (rfl | rfl) <;> simp [sq]

/-- **General `2 × 2` characterization at `\sigma_i = \sqrt{S_{ii}}` (Section 6.2,
`main.tex:218`)**: for any `2 × 2` positive-definite `S` and correlation matrix `R`,
`SigmaFOC S R⁻¹ (fun i ↦ Real.sqrt (S i i))` holds if and only if `R = cov2cor S` or `R = 1`. -/
theorem isCorrelationMatrix_inv_sigmaFOC_sqrt_diag_finTwo_iff {S R : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (hR : IsCorrelationMatrix R) :
    SigmaFOC S R⁻¹ (fun i ↦ Real.sqrt (S i i)) ↔ R = cov2cor S ∨ R = 1 := by
  have hC : IsCorrelationMatrix (cov2cor S) := PosDef.isCorrelationMatrix_cov2cor hS
  have h1 := sigmaFOC_sqrt_diag_iff (fun _ ↦ hS.diag_pos) hR.posDef.inv.isHermitian
  have h2 := sigmaFOC_sqrt_diag_iff (fun _ ↦ hC.posDef.diag_pos) hR.posDef.inv.isHermitian
  have hones : (fun i : Fin 2 ↦ Real.sqrt (cov2cor S i i)) = fun _ ↦ 1 := by
    ext i; rw [hC.diag i, Real.sqrt_one]
  rw [hones, hC.cov2cor_eq_self] at h2
  rw [h1, ← h2]
  exact isCorrelationMatrix_inv_sigmaFOC_finTwo_iff hC hR

/-- **Discrepancy 2 (Sections 2 and 3, `main.tex:112–120, 140–144`)**: scale invariance of
`cov2cor` and `negPartialCorr` requires uniform sign (e.g. `0 < b_i * b_j`), not merely
`b_i ≠ 0`. -/
theorem cov2cor_scaleMatrix_ne_zero_counterexample :
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    let b₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    S₂.PosDef ∧ (∀ i, b₂ i ≠ 0) ∧ cov2cor (scaleMatrix b₂ S₂) ≠ cov2cor S₂ ∧
      negPartialCorr (scaleMatrix (fun i ↦ (b₂ i)⁻¹) S₂⁻¹) ≠ negPartialCorr S₂⁻¹ := by
  intro S₂ b₂
  refine ⟨cTwo_posDef, fun i ↦ by fin_cases i <;> norm_num [b₂], ?_, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [cov2cor_apply, scaleMatrix_apply, S₂, b₂, Matrix.of_apply] at h01
    norm_num at h01
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hS₂_inv : S₂⁻¹ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 3 : ℝ) else -(2 / 3) :=
      cTwo_inv_eq
    rw [hS₂_inv] at h01
    simp only [negPartialCorr_apply, scaleMatrix_apply, b₂, Matrix.of_apply] at h01
    norm_num at h01

end SourceDiscrepancies

end Papers.arxiv_2609_00288
