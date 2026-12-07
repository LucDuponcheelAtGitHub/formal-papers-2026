module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noel Thomas, "No Subspace to Track:
   Non-Identifiability and Optimizer State in Low-Rank Training", arXiv:2607.05872 (v2),
   https://arxiv.org/abs/2607.05872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_05872.HaarMoments
public import Papers.arxiv_2607_05872.SubspaceGeometry

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Blind-Estimator Lower Bound, Squared-Entry Representation, and Partial-Core Scaling

Weingarten blind-estimator lower bound (`σ(λ)`-measurable & fiberwise), canonical-carry
`(r + 4) / 2` suboptimality, Haar jump variance, squared-entry representation, partial core `k⋆`,
and Haar tail redraw scaling from Noel Thomas, *No Subspace to Track: Non-Identifiability and
Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`).

## Main declarations
- `sampleMean`, `sampleVariance`, `sampleVariance_eq_zero_iff_eq_meanPredictor`,
  `meanPredictorVec`, `transportedSecondMomentVec`,
  `expected_rotated_secondMoment_eq_transported`, `variance_transportedSecondMomentVec_coord`
- `blind_estimator_mse_decomp`, `blind_estimator_lower_bound`,
  `blind_estimator_eq_iff_meanPredictorVec`, `blind_estimator_sigma_measurable_mse_decomp`,
  `blind_estimator_sigma_measurable_lower_bound`, `blind_estimator_sigma_measurable_eq_iff`
- `canonical_carry_mse`, `canonical_carry_eq_factor_mul_floor`,
  `canonical_carry_suboptimality_ratio`, `mean_coord_jump_sq_eq`, `sqEntryMap`,
  `blockCoreOrthogonal`, `partial_core_suboptimality_ratio`, `stdTallFrame`

## Source correspondence
- `sections/appendix.tex`: `\label{app:weingarten}`, `\label{thm:blind_lower_bound}`,
  `\label{eq:blind_lb}`, `\label{eq:vstar_var}`, and `\label{app:forgetting}`.
- `sections/noident.tex`: `\label{sec:noident:gap}` and `\label{sec:noident:kstar}`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_05872

local notation "O(" r ")" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Haar(" r ")" => orthogonalHaarProbMeasure r
local notation "E(" r ")" => EuclideanSpace ℝ (Fin r)

/-! ### Empirical mean, variance, and optimal post-rotation second moment -/
/-- Empirical coordinate mean `(∑ j, lam_j) / r` of `lam : EuclideanSpace ℝ (Fin r)`. -/
noncomputable def sampleMean {r : ℕ} (lam : E(r)) : ℝ := (∑ j : Fin r, lam.ofLp j) / (r : ℝ)
lemma sampleMean_def {r : ℕ} (lam : E(r)) :
    sampleMean lam = (∑ j : Fin r, lam.ofLp j) / (r : ℝ) := by unfold sampleMean; rfl
@[simp] lemma sampleMean_zero (r : ℕ) : sampleMean (0 : E(r)) = 0 := by simp [sampleMean_def]
/-- Empirical coordinate variance `(∑ j, (lam_j - sampleMean lam)^2) / r` of `lam`. -/
noncomputable def sampleVariance {r : ℕ} (lam : E(r)) : ℝ :=
  (∑ j : Fin r, (lam.ofLp j - sampleMean lam) ^ 2) / (r : ℝ)
lemma sampleVariance_def {r : ℕ} (lam : E(r)) : sampleVariance lam =
    (∑ j : Fin r, (lam.ofLp j - sampleMean lam) ^ 2) / (r : ℝ) := by unfold sampleVariance; rfl
@[simp] lemma sampleVariance_zero (r : ℕ) :
    sampleVariance (0 : E(r)) = 0 := by simp [sampleVariance_def]
/-- Constant mean-predictor vector `(sampleMean lam, ..., sampleMean lam)` in `ℝ^r`. -/
noncomputable def meanPredictorVec {r : ℕ} (lam : E(r)) : E(r) :=
  WithLp.toLp 2 (fun _ : Fin r ↦ sampleMean lam)
lemma meanPredictorVec_def {r : ℕ} (lam : E(r)) : meanPredictorVec lam =
    WithLp.toLp 2 (fun _ : Fin r ↦ sampleMean lam) := by unfold meanPredictorVec; rfl
@[simp] lemma meanPredictorVec_apply {r : ℕ} (lam : E(r)) (i : Fin r) :
    (meanPredictorVec lam).ofLp i = sampleMean lam := by simp [meanPredictorVec_def]
/-- Optimal post-rotation second-moment vector `v*(U')_i = ∑_j lam_j R_{j i}^2` in `ℝ^r`. -/
def transportedSecondMomentVec {r : ℕ} (lam : E(r)) (R : Matrix (Fin r) (Fin r) ℝ) : E(r) :=
  WithLp.toLp 2 (fun i : Fin r ↦ ∑ j : Fin r, lam.ofLp j * (R j i) ^ 2)
lemma transportedSecondMomentVec_def {r : ℕ} (lam : E(r)) (R : Matrix (Fin r) (Fin r) ℝ) :
    transportedSecondMomentVec lam R = WithLp.toLp 2 (fun i : Fin r ↦
      ∑ j : Fin r, lam.ofLp j * (R j i) ^ 2) := by unfold transportedSecondMomentVec; rfl
@[simp] lemma transportedSecondMomentVec_apply {r : ℕ} (lam : E(r)) (R : Matrix (Fin r) (Fin r) ℝ)
    (i : Fin r) : (transportedSecondMomentVec lam R).ofLp i =
      ∑ j : Fin r, lam.ofLp j * (R j i) ^ 2 := by simp [transportedSecondMomentVec_def]
local notation3 "tsmv" => transportedSecondMomentVec
local notation3 "smp" => sampleMean
local notation3 "svar" => sampleVariance
local notation3 "mpv" => meanPredictorVec

private lemma mem_orth_of_transpose_mul {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (h : Qᵀ * Q = 1) :
    Q ∈ O(r) := by simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
  Matrix.conjTranspose_eq_transpose_of_trivial] using h
private lemma qt_mul_q_eq_one {r : ℕ} (Q : O(r)) : Q.1ᵀ * Q.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp Q.2
private lemma sum_col_sq_orth {r : ℕ} (Q : O(r)) (i : Fin r) : ∑ j : Fin r, (Q.1 j i) ^ 2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrFun (congrFun (qt_mul_q_eq_one Q) i) i
private lemma sum_row_sq_orth {r : ℕ} (Q : O(r)) (j : Fin r) : ∑ i : Fin r, (Q.1 j i) ^ 2 = 1 := by
  simpa [show ∀ i : Fin r, (Q⁻¹ : O(r)).1 i j = Q.1 j i from fun _ ↦ by simp] using
    sum_col_sq_orth Q⁻¹ j
/-- Nonnegativity of `sampleVariance`. -/
lemma sampleVariance_nonneg {r : ℕ} (lam : E(r)) : 0 ≤ svar lam :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg r)
/-- Squared Euclidean distance from `lam` to `meanPredictorVec lam` is `r * sampleVariance lam`. -/
lemma norm_sub_meanPredictorVec_sq {r : ℕ} (lam : E(r)) : ‖lam - mpv lam‖ ^ 2 = (r : ℝ) * svar lam
    := by
  rw [EuclideanSpace.real_norm_sq_eq, sampleVariance_def]; simp only [WithLp.ofLp_sub,
    Pi.sub_apply, meanPredictorVec_apply]; by_cases hr0 : r = 0; · subst hr0; simp
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr0)).symm
/-- For `1 ≤ r`, `sampleVariance lam = 0` iff `lam = meanPredictorVec lam`. -/
theorem sampleVariance_eq_zero_iff_eq_meanPredictor {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : svar lam = 0
    ↔ lam = mpv lam := by rw [← mul_eq_zero_iff_left (Nat.cast_pos.mpr hr).ne',
  ← norm_sub_meanPredictorVec_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
/-- Identity `r * sampleVariance lam = (∑ j, lam_j^2) - (∑ j, lam_j)^2 / r` (`1 ≤ r`). -/
theorem sampleVariance_eq_sum_sq {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : (r : ℝ) * svar lam =
    (∑ j : Fin r, (lam.ofLp j) ^ 2) - (∑ j : Fin r, lam.ofLp j) ^ 2 / (r : ℝ) := by
  rw [← norm_sub_meanPredictorVec_sq, EuclideanSpace.real_norm_sq_eq]; simp only [WithLp.ofLp_sub,
    Pi.sub_apply, meanPredictorVec_apply, sampleMean_def, sub_sq]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hr).ne']; ring
/-- Uncorrelated `Uᵀ g` with second moments `lam_j` gives rotated second moments `tsmv lam R`. -/
theorem expected_rotated_secondMoment_eq_transported {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r : ℕ} {g : Ω → E(m)} (hg_meas : AEStronglyMeasurable g P)
    (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (U : Matrix (Fin m) (Fin r) ℝ) (lam : E(r))
    (hdiag : ∀ j : Fin r, ∫ ω, ((Uᵀ.toEuclideanLin (g ω)).ofLp j) ^ 2 ∂P = lam.ofLp j)
    (hoff : ∀ j k : Fin r, j ≠ k → ∫ ω, ((Uᵀ.toEuclideanLin (g ω)).ofLp j) *
      ((Uᵀ.toEuclideanLin (g ω)).ofLp k) ∂P = 0) (R : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ∫ ω, (((U * R)ᵀ.toEuclideanLin (g ω)).ofLp i) ^ 2 ∂P = (tsmv lam R).ofLp i := by
  let L := LinearMap.toContinuousLinearMap Uᵀ.toEuclideanLin
  have hpint (j k : Fin r) : Integrable (fun ω ↦ (L (g ω)).ofLp j * (L (g ω)).ofLp k) P := by
    have hcm (a : Fin r) := ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) a).comp
      L.continuous).comp_aestronglyMeasurable hg_meas
    refine (hg_int.const_mul (‖L‖ ^ 2)).mono' ((hcm j).mul (hcm k)) (.of_forall fun ω ↦ ?_)
    have hle (a : Fin r) : ‖(L (g ω)).ofLp a‖ ≤ ‖L‖ * ‖g ω‖ :=
      (PiLp.norm_apply_le (L (g ω)) a).trans (L.le_opNorm (g ω))
    rw [norm_mul]; exact (mul_le_mul (hle j) (hle k) (norm_nonneg _)
      (mul_nonneg (norm_nonneg L) (norm_nonneg _))).trans_eq (by ring)
  have hpt (ω : Ω) : (((U * R)ᵀ.toEuclideanLin (g ω)).ofLp i) ^ 2 = ∑ j : Fin r, ∑ k : Fin r,
      (R j i * R k i) * ((L (g ω)).ofLp j * (L (g ω)).ofLp k) := by
    have hlin : ((U * R)ᵀ.toEuclideanLin (g ω)).ofLp i = ∑ j : Fin r, R j i * (L (g ω)).ofLp j :=
      by rw [Matrix.transpose_mul, show (Rᵀ * Uᵀ).toEuclideanLin (g ω) = Rᵀ.toEuclideanLin (L (g ω))
           by ext a; exact (congrFun (Matrix.mulVec_mulVec _ Rᵀ Uᵀ) a).symm]
         simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, L]
    rw [hlin, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (hpint j k).const_mul _, transportedSecondMomentVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_finsetSum _ fun k _ ↦ (hpint j
    k).const_mul _, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [integral_const_mul, show (fun ω ↦ (L (g ω)).ofLp j * (L (g ω)).ofLp j) = fun ω ↦
      ((Uᵀ.toEuclideanLin (g ω)).ofLp j) ^ 2 by ext; exact (sq _).symm, hdiag j]; ring
  · intro k _ hkj; rw [integral_const_mul, show ∫ ω, (L (g ω)).ofLp j * (L (g ω)).ofLp k ∂P = 0
      from hoff j k hkj.symm, mul_zero]
/-! ### Continuity helpers and Haar moments of the transported second moment -/
private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {k : ℕ} (f : Fin k → α → ℝ)
    (hf : ∀ j, Continuous (f j)) : Continuous (fun x ↦ ∑ j : Fin k, f j x) := by
  suffices ∀ s : Finset (Fin k), Continuous (fun x ↦ ∑ j ∈ s, f j x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact (hf j).add ih
private lemma continuous_orth_entry {r : ℕ} (j i : Fin r) : Continuous (fun R : O(r) ↦ R.1 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
private lemma integrable_haar_cont {r : ℕ} {f : O(r) → ℝ} (hf : Continuous f) :
    Integrable f Haar(r) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integral_sub_const_sq_haar {d : ℕ} {X : O(d) → ℝ} (hX : Continuous X) (c : ℝ) :
    ∫ R, (X R - c) ^ 2 ∂Haar(d) = (∫ R, X R ^ 2 ∂Haar(d)) - 2 * c * (∫ R, X R ∂Haar(d)) + c ^ 2
    := by
  have h1 := integrable_haar_cont (f := fun R ↦ X R ^ 2) (hX.pow 2)
  have h2 := (integrable_haar_cont hX).const_mul (2 * c)
  rw [show (fun R ↦ (X R - c) ^ 2) = fun R ↦ (X R ^ 2 - 2 * c * X R) + c ^ 2 by ext; ring,
    integral_add (f := fun R ↦ X R ^ 2 - 2 * c * X R) (g := fun _ ↦ c ^ 2) (h1.sub h2)
    (integrable_const _), integral_sub h1 h2, integral_const_mul, integral_const, probReal_univ,
    one_smul]
private lemma continuous_transported_coord {r : ℕ} (lam : E(r)) (i : Fin r) :
    Continuous (fun R : O(r) ↦ (tsmv lam R.1).ofLp i) :=
  continuous_sum_fin _ fun j ↦ continuous_const.mul ((continuous_orth_entry j i).pow 2)
/-- First Haar moment `∫ R, v*(U')_i ∂orthogonalHaarProbMeasure r = sampleMean lam` (`1 ≤ r`). -/
theorem integral_transportedSecondMomentVec_coord {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) (i : Fin r) :
    ∫ R : O(r), (tsmv lam R.1).ofLp i ∂Haar(r) = smp lam := by
  simp_rw [transportedSecondMomentVec_apply]; rw [integral_finsetSum _ fun j _ ↦
    (integrable_orthogonalHaar_entry_pow r 2 j i).const_mul _, sampleMean_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, integral_orthogonalHaar_sq hr j i, mul_one_div]
/-- Second Haar moment `∫ R, v*(U')_i^2 ∂Haar(O(r)) = (2 S₂ + S₁^2) / (r (r + 2))` (`1 ≤ r`). -/
theorem integral_sq_transportedSecondMomentVec_coord {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) (i : Fin r) :
    ∫ R : O(r), ((tsmv lam R.1).ofLp i) ^ 2 ∂Haar(r) = (2 * ∑ j : Fin r, (lam.ofLp j) ^ 2 +
      (∑ j : Fin r, lam.ofLp j) ^ 2) / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hexp (R : O(r)) : ((tsmv lam R.1).ofLp i) ^ 2 = ∑ j : Fin r, ∑ k : Fin r,
      (lam.ofLp j * lam.ofLp k) * ((R.1 j i) ^ 2 * (R.1 k i) ^ 2) := by
    rw [transportedSecondMomentVec_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm (j k : Fin r) : ∫ R : O(r), (lam.ofLp j * lam.ofLp k) * ((R.1 j i) ^ 2 *
      (R.1 k i) ^ 2) ∂Haar(r) = ((if j = k then 2 * lam.ofLp j * lam.ofLp k else 0) +
      lam.ofLp j * lam.ofLp k) / ((r : ℝ) * ((r : ℝ) + 2)) := by
    rw [integral_const_mul]; by_cases hjk : j = k
    · subst hjk; rw [show (fun R : O(r) ↦ (R.1 j i) ^ 2 * (R.1 j i) ^ 2) = fun R ↦ (R.1 j i) ^ 4
        by ext; ring, integral_orthogonalHaar_pow_four hr j i]; simp only [↓reduceIte]; ring
    · rw [integral_orthogonalHaar_sq_mul_sq hr hjk i]; simp only [hjk, ↓reduceIte]; ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_orthogonalHaar_sq_mul_sq r j k i).const_mul _, Finset.sum_congr rfl fun j _ ↦
    integral_finsetSum _ fun k _ ↦ (integrable_orthogonalHaar_sq_mul_sq r j k i).const_mul _]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]; congr 1; congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; ring
  · rw [sq, Finset.sum_mul_sum]
/-- Haar variance `∫ R, (v*(U')_i - sampleMean lam)^2 ∂Haar = 2 * sampleVariance lam / (r + 2)`. -/
theorem variance_transportedSecondMomentVec_coord {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) (i : Fin r) :
    ∫ R : O(r), ((tsmv lam R.1).ofLp i - smp lam) ^ 2 ∂Haar(r) = 2 * svar lam / ((r : ℝ) + 2) :=
  by have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
     rw [integral_sub_const_sq_haar (continuous_transported_coord lam i) (smp lam),
       integral_sq_transportedSecondMomentVec_coord hr lam i,
       integral_transportedSecondMomentVec_coord hr lam i]
     have hvar := sampleVariance_eq_sum_sq hr lam; field_simp [hr_ne] at hvar
     rw [sampleMean_def]; field_simp [hr_ne, show (r : ℝ) + 2 ≠ 0 by positivity]
     linear_combination 2 * hvar.symm
/-! ### Weingarten blind-estimator lower bound: fiberwise and `σ(λ)`-measurable -/
private lemma blind_estimator_coord_mse_decomp {r : ℕ} (hr : 1 ≤ r) (lam vHat : E(r))
    (i : Fin r) : ∫ R : O(r), (vHat.ofLp i - (tsmv lam R.1).ofLp i) ^ 2 ∂Haar(r) =
      (vHat.ofLp i - smp lam) ^ 2 + 2 * svar lam / ((r : ℝ) + 2) := by
  have hv := variance_transportedSecondMomentVec_coord hr lam i
  have hs := integral_sub_const_sq_haar (continuous_transported_coord lam i) (vHat.ofLp i)
  rw [integral_sub_const_sq_haar (continuous_transported_coord lam i) (smp lam),
    integral_transportedSecondMomentVec_coord hr lam i] at hv
  rw [integral_transportedSecondMomentVec_coord hr lam i] at hs
  simp_rw [sub_sq_comm (vHat.ofLp i)]; linarith
/-- Bias-variance decomposition for fixed `vHat` against Haar-rotated `v*(U')` (`1 ≤ r`). -/
theorem blind_estimator_mse_decomp {r : ℕ} (hr : 1 ≤ r) (lam vHat : E(r)) :
    ∫ R : O(r), ‖vHat - tsmv lam R.1‖ ^ 2 ∂Haar(r) = ‖vHat - mpv lam‖ ^ 2 + 2 * (r : ℝ) * svar lam
      / ((r : ℝ) + 2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply]
  rw [integral_finsetSum (f := fun i (R : O(r)) ↦ (vHat.ofLp i - (tsmv lam R.1).ofLp i) ^ 2) _
    fun i _ ↦ integrable_haar_cont ((continuous_const.sub (continuous_transported_coord lam i)).pow
    2)]
  simp_rw [blind_estimator_coord_mse_decomp hr lam vHat, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meanPredictorVec_apply]; ring
/-- Fiberwise blind-estimator lower bound: MSE ≥ `2 * r * sampleVariance lam / (r + 2)`. -/
theorem blind_estimator_lower_bound {r : ℕ} (hr : 1 ≤ r) (lam vHat : E(r)) : 2 * (r : ℝ) * svar lam
    / ((r : ℝ) + 2) ≤ ∫ R : O(r), ‖vHat - tsmv lam R.1‖ ^ 2 ∂Haar(r) := by
  rw [blind_estimator_mse_decomp hr lam vHat]; linarith [sq_nonneg ‖vHat - mpv lam‖]
/-- Fixed `vHat` attains the Weingarten lower bound iff `vHat = meanPredictorVec lam` (`1 ≤ r`). -/
theorem blind_estimator_eq_iff_meanPredictorVec {r : ℕ} (hr : 1 ≤ r) (lam vHat : E(r)) :
    ∫ R : O(r), ‖vHat - tsmv lam R.1‖ ^ 2 ∂Haar(r) = 2 * (r : ℝ) * svar lam / ((r : ℝ) + 2) ↔
      vHat = mpv lam := by rw [blind_estimator_mse_decomp hr lam vHat, add_eq_right, sq_eq_zero_iff,
  norm_eq_zero, sub_eq_zero]
private lemma norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_sub_le x y, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y)]
private lemma norm_meanPredictorVec_sq_add_var {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) :
    ‖mpv lam‖ ^ 2 + (r : ℝ) * svar lam = ‖lam‖ ^ 2 := by
  rw [sampleVariance_eq_sum_sq hr lam, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]; simp only [meanPredictorVec_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMean_def]
  field_simp [(Nat.cast_pos.mpr hr).ne']; ring
private lemma continuous_toEuclidean {α : Type*} [TopologicalSpace α] {k : ℕ} (f : Fin k → α → ℝ)
    (hf : ∀ j, Continuous (f j)) : Continuous (fun x ↦ (WithLp.toLp 2 (fun j ↦ f j x) : E(k))) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi hf)
private lemma continuous_sampleVariance {r : ℕ} : Continuous (sampleVariance : E(r) → ℝ) :=
  (continuous_sum_fin _ fun j ↦ ((PiLp.continuous_apply 2 _ j).sub ((continuous_sum_fin _ fun k ↦
    PiLp.continuous_apply 2 _ k).div_const _)).pow 2).div_const _
private lemma continuous_meanPredictorVec {r : ℕ} : Continuous (meanPredictorVec : E(r) → E(r)) :=
  continuous_toEuclidean _ fun _ ↦ (continuous_sum_fin _ fun j ↦
    PiLp.continuous_apply 2 _ j).div_const _
private lemma integrable_bias_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}
    (hr : 1 ≤ r) {lam vHat : Ω → E(r)} (hlam : Measurable lam) (hvHat : Measurable vHat)
    (hlam_int : Integrable (fun ω ↦ ‖lam ω‖ ^ 2) P) (hvHat_int : Integrable (fun ω ↦ ‖vHat ω‖ ^ 2)
    P) : Integrable (fun ω ↦ ‖vHat ω - mpv (lam ω)‖ ^ 2) P := by
  refine ((hvHat_int.const_mul 2).add (hlam_int.const_mul 2)).mono' (((hvHat.sub
    (continuous_meanPredictorVec.measurable.comp hlam)).norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_); rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  linarith [norm_sub_sq_le (vHat ω) (mpv (lam ω)), norm_meanPredictorVec_sq_add_var hr (lam ω),
    mul_nonneg (Nat.cast_nonneg r) (sampleVariance_nonneg (lam ω))]

section SigmaMeasurable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℕ} (hr : 1 ≤ r) {lam vHat : Ω → E(r)} {R : Ω → O(r)} (hlam : Measurable lam)
  (hR : Measurable R) (hR_law : P.map R = Haar(r)) (hindep : ProbabilityTheory.IndepFun lam R P)
  (hvHat : Measurable[MeasurableSpace.comap lam inferInstance] vHat)
  (hlam_int : Integrable (fun ω ↦ ‖lam ω‖ ^ 2) P) (hvHat_int : Integrable (fun ω ↦ ‖vHat ω‖ ^ 2) P)
include hr hlam hR hR_law hindep hvHat hlam_int hvHat_int
/-- Bias-variance decomposition for `σ(lam)`-measurable `vHat` when `R ~ Haar(O(r))` (`1 ≤ r`). -/
theorem blind_estimator_sigma_measurable_mse_decomp :
    ∫ ω, ‖vHat ω - tsmv (lam ω) (R ω).1‖ ^ 2 ∂P = (∫ ω, ‖vHat ω - mpv (lam ω)‖ ^ 2 ∂P) +
      (2 * (r : ℝ) / ((r : ℝ) + 2)) * ∫ ω, svar (lam ω) ∂P := by
  let Z : Ω → E(r) × E(r) := fun ω ↦ (lam ω, vHat ω)
  have hvHat_mΩ : Measurable vHat := hvHat.mono hlam.comap_le le_rfl
  have hZ_mΩ : Measurable Z := hlam.prodMk hvHat_mΩ
  have hZR_indep : ProbabilityTheory.IndepFun Z R P := by
    rw [ProbabilityTheory.IndepFun_iff_Indep] at hindep ⊢
    exact ProbabilityTheory.indep_of_indep_of_le_left hindep
      ((comap_measurable lam).prodMk hvHat).comap_le
  have hprod_map : P.map (fun ω ↦ (Z ω, R ω)) = (P.map Z).prod Haar(r) :=
    hR_law ▸ hZR_indep.map_prod_eq_prod_map_map hZ_mΩ.aemeasurable hR.aemeasurable
  let Φ : (E(r) × E(r)) × O(r) → ℝ := fun p ↦ ‖p.1.2 - tsmv p.1.1 p.2.1‖ ^ 2
  have hΦ_cont : Continuous Φ := ((continuous_snd.comp continuous_fst).sub ((continuous_toEuclidean
    _ fun i ↦ continuous_sum_fin _ fun j ↦ ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j).comp
    continuous_fst).mul (((continuous_orth_entry j i).comp continuous_snd).pow 2)).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).norm.pow 2
  have hΦ_int : Integrable Φ ((P.map Z).prod Haar(r)) := by
    have hdom_Z : Integrable (fun p : E(r) × E(r) ↦ 2 * ‖p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2) (P.map Z) :=
      (integrable_map_measure (((continuous_const.mul (continuous_snd.norm.pow 2)).add
        (continuous_const.mul (continuous_fst.norm.pow 2))).aestronglyMeasurable)
        hZ_mΩ.aemeasurable).mpr ((hvHat_int.const_mul 2).add (hlam_int.const_mul 2))
    refine (hdom_Z.comp_fst (ν := Haar(r))).mono' hΦ_cont.aestronglyMeasurable
      (.of_forall fun p ↦ ?_); rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnorm_le : ‖tsmv p.1.1 p.2.1‖ ^ 2 ≤ ‖p.1.1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin r, ((tsmv p.1.1 p.2.1).ofLp i) ^ 2 ≤ ∑ i : Fin r, ∑ j : Fin r,
          (p.1.1.ofLp j) ^ 2 * (p.2.1 j i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa [transportedSecondMomentVec_apply, mul_assoc, ← sq, mul_pow, sum_col_sq_orth p.2
              i] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ p.1.1.ofLp j *
              p.2.1 j i) (fun j ↦ p.2.1 j i)
        _ = ∑ j : Fin r, (p.1.1.ofLp j) ^ 2 * ∑ i : Fin r, (p.2.1 j i) ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin r, (p.1.1.ofLp j) ^ 2 := by simp_rw [sum_row_sq_orth p.2, mul_one]
    linarith [norm_sub_sq_le p.1.2 (tsmv p.1.1 p.2.1)]
  rw [show ∫ ω, ‖vHat ω - tsmv (lam ω) (R ω).1‖ ^ 2 ∂P = ∫ p, Φ p ∂((P.map Z).prod Haar(r)) by
      rw [← hprod_map, integral_map (hZ_mΩ.prodMk hR).aemeasurable hΦ_cont.aestronglyMeasurable],
    integral_prod _ hΦ_int]; simp_rw [Φ, blind_estimator_mse_decomp hr]
  let ψ : E(r) × E(r) → ℝ := fun lv ↦ ‖lv.2 - mpv lv.1‖ ^ 2 + 2 * (r : ℝ) * svar lv.1 / ((r : ℝ)
    + 2)
  have hψ_cont : Continuous ψ := ((continuous_snd.sub (continuous_meanPredictorVec.comp
    continuous_fst)).norm.pow 2).add ((continuous_const.mul (continuous_sampleVariance.comp
      continuous_fst)).div_const _)
  have hint_var : Integrable (fun ω ↦ svar (lam ω)) P := hlam_int.mono'
    (continuous_sampleVariance.measurable.comp hlam).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sampleVariance_nonneg (lam ω))]
      nlinarith [Nat.one_le_cast (α := ℝ).mpr hr, sampleVariance_nonneg (lam ω),
        norm_meanPredictorVec_sq_add_var hr (lam ω), sq_nonneg ‖mpv (lam ω)‖])
  rw [integral_map hZ_mΩ.aemeasurable hψ_cont.aestronglyMeasurable, show (fun ω ↦ ψ (Z ω)) = fun ω ↦
      ‖vHat ω - mpv (lam ω)‖ ^ 2 + (2 * (r : ℝ) / ((r : ℝ) + 2)) * svar (lam ω) by
      ext; simp only [ψ, Z]; ring,
    integral_add (integrable_bias_sq hr hlam hvHat_mΩ hlam_int hvHat_int) (hint_var.const_mul _),
    integral_const_mul]
/-- Lower bound for any `σ(lam)`-measurable estimator `vHat` independent of `R ~ Haar(O(r))`. -/
theorem blind_estimator_sigma_measurable_lower_bound : (2 * (r : ℝ) / ((r : ℝ) + 2)) * ∫ ω, svar
    (lam ω) ∂P ≤ ∫ ω, ‖vHat ω - tsmv (lam ω) (R ω).1‖ ^ 2 ∂P := by
  rw [blind_estimator_sigma_measurable_mse_decomp hr hlam hR hR_law hindep hvHat hlam_int hvHat_int]
  linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖vHat ω - mpv (lam ω)‖]
/-- Equality in the `σ(lam)`-measurable bound holds iff `vHat =ᵐ[P] (meanPredictorVec ∘ lam)`. -/
theorem blind_estimator_sigma_measurable_eq_iff : ∫ ω, ‖vHat ω - tsmv (lam ω) (R ω).1‖ ^ 2 ∂P =
    (2 * (r : ℝ) / ((r : ℝ) + 2)) * ∫ ω, svar (lam ω) ∂P ↔ vHat =ᵐ[P] fun ω ↦ mpv (lam ω) := by
  rw [blind_estimator_sigma_measurable_mse_decomp hr hlam hR hR_law hindep hvHat hlam_int hvHat_int,
    add_eq_right, integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (integrable_bias_sq hr hlam (hvHat.mono hlam.comap_le le_rfl) hlam_int hvHat_int)]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω)),
    fun h ↦ h.mono fun _ hω ↦ by simp [hω]⟩
end SigmaMeasurable
/-! ### Canonical carry cost, `(r + 4) / 2` suboptimality, and coordinate-jump variance -/
/-- Canonical carry (`vHat = lam`) incurs MSE `r * (r + 4) * sampleVariance lam / (r + 2)`. -/
theorem canonical_carry_mse {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : ∫ R : O(r), ‖lam - tsmv lam R.1‖ ^ 2
    ∂Haar(r) = (r : ℝ) * ((r : ℝ) + 4) * svar lam / ((r : ℝ) + 2) := by
  rw [blind_estimator_mse_decomp hr lam lam, norm_sub_meanPredictorVec_sq]
  field_simp [show (r : ℝ) + 2 ≠ 0 by positivity]; ring
/-- Canonical carry cost equals `((r + 4) / 2)` times the blind-estimator floor (`1 ≤ r`). -/
theorem canonical_carry_eq_factor_mul_floor {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : ∫ R : O(r),
    ‖lam - tsmv lam R.1‖ ^ 2 ∂Haar(r) = (((r : ℝ) + 4) / 2) * (2 * (r : ℝ) * svar lam / ((r : ℝ) +
    2)) := by rw [canonical_carry_mse hr lam]; ring
/-- Canonical carry MSE over the blind-estimator lower bound equals `(r + 4) / 2`. -/
theorem canonical_carry_suboptimality_ratio {r : ℕ} (hr : 1 ≤ r) {lam : E(r)} (hvar : svar lam ≠ 0)
    : (∫ R : O(r), ‖lam - tsmv lam R.1‖ ^ 2 ∂Haar(r)) / (2 * (r : ℝ) * svar lam / ((r : ℝ) + 2)) =
      ((r : ℝ) + 4) / 2 := by
  rw [canonical_carry_eq_factor_mul_floor hr lam, mul_div_cancel_right₀ _ (div_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (Nat.cast_pos.mpr hr).ne') hvar) (by positivity))]
/-- Coordinate-averaged expected squared Haar jump is `((r + 4) / (r + 2)) * sampleVariance lam`. -/
theorem mean_coord_jump_sq_eq {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : (r : ℝ)⁻¹ * (∑ i : Fin r,
    ∫ R : O(r), ((tsmv lam R.1).ofLp i - lam.ofLp i) ^ 2 ∂Haar(r)) = (((r : ℝ) + 4) / ((r : ℝ) +
    2)) * svar lam := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hi (i : Fin r) : ∫ R : O(r), ((tsmv lam R.1).ofLp i - lam.ofLp i) ^ 2 ∂Haar(r) = (lam.ofLp i
      - smp lam) ^ 2 + 2 * svar lam / ((r : ℝ) + 2) := by
    simp_rw [sub_sq_comm _ (lam.ofLp i)]; exact blind_estimator_coord_mse_decomp hr lam lam i
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, show ∑ x : Fin r, (lam.ofLp x - smp lam) ^ 2 = (r : ℝ) * svar lam by
      rw [sampleVariance_def, mul_div_cancel₀ _ hr_ne]]; field_simp [hr_ne]; ring
/-- Coordinate-averaged Haar jump variance lies in `[sampleVariance, 3 * sampleVariance]`. -/
theorem mean_coord_jump_sq_bounds {r : ℕ} (hr : 1 ≤ r) (lam : E(r)) : svar lam ≤ (r : ℝ)⁻¹ *
    (∑ i : Fin r, ∫ R : O(r), ((tsmv lam R.1).ofLp i - lam.ofLp i) ^ 2 ∂Haar(r)) ∧ (r : ℝ)⁻¹ *
    (∑ i : Fin r, ∫ R : O(r), ((tsmv lam R.1).ofLp i - lam.ofLp i) ^ 2 ∂Haar(r)) ≤ 3 * svar lam :=
  by rw [mean_coord_jump_sq_eq hr lam]; have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
     refine ⟨?_, mul_le_mul_of_nonneg_right ((div_le_iff₀ hr2).mpr (by linarith))
       (sampleVariance_nonneg lam)⟩
     simpa using mul_le_mul_of_nonneg_right ((one_le_div hr2).mpr (by linarith))
       (sampleVariance_nonneg lam)
/-! ### Squared-entry representation and partial reproducible core `k⋆` -/
/-- Squared-entry linear action `(M(R) v)_i = ∑_j v_j R_{j i}^2` on `EuclideanSpace ℝ (Fin r)`. -/
def sqEntryMap {r : ℕ} (R : Matrix (Fin r) (Fin r) ℝ) (v : E(r)) : E(r) := tsmv v R
lemma sqEntryMap_def {r : ℕ} (R : Matrix (Fin r) (Fin r) ℝ) (v : E(r)) :
    sqEntryMap R v = tsmv v R := by unfold sqEntryMap; rfl
@[simp] lemma sqEntryMap_apply {r : ℕ} (R : Matrix (Fin r) (Fin r) ℝ) (v : E(r)) (i : Fin r) :
    (sqEntryMap R v).ofLp i = ∑ j : Fin r, v.ofLp j * (R j i) ^ 2 := by simp [sqEntryMap_def]
/-- Every `R ∈ Matrix.orthogonalGroup (Fin r) ℝ` fixes all constant vectors under `sqEntryMap`. -/
theorem sqEntryMap_fixes_const {r : ℕ} (R : O(r)) (c : ℝ) : sqEntryMap R.1 (WithLp.toLp 2
    (fun _ : Fin r ↦ c)) = WithLp.toLp 2 (fun _ : Fin r ↦ c) := by
  ext i; simp [sqEntryMap_apply, ← Finset.mul_sum, sum_col_sq_orth R i]
/-- Every `R ∈ Matrix.orthogonalGroup (Fin r) ℝ` preserves coordinate sums under `sqEntryMap`. -/
theorem sum_sqEntryMap_eq_sum {r : ℕ} (R : O(r)) (v : E(r)) :
    (∑ i : Fin r, (sqEntryMap R.1 v).ofLp i) = ∑ i : Fin r, v.ofLp i := by
  simp_rw [sqEntryMap_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, sum_row_sq_orth R j, mul_one]
/-- A vector `v` is fixed by `sqEntryMap R.1` for all `R ∈ O(r)` iff `v` is constant. -/
theorem forall_orthogonal_sqEntryMap_eq_iff_const {r : ℕ} (v : E(r)) : (∀ R : O(r), sqEntryMap R.1
    v = v) ↔ ∃ c : ℝ, v = WithLp.toLp 2 (fun _ : Fin r ↦ c) := by
  refine ⟨fun hfix ↦ ?_, fun ⟨c, hc⟩ R ↦ hc ▸ sqEntryMap_fixes_const R c⟩; by_cases hr0 : r = 0
  · subst hr0; exact ⟨0, Subsingleton.elim _ _⟩
  · let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩; refine ⟨v.ofLp i₀, ?_⟩; ext i
    let Pswap : O(r) := ⟨Matrix.of fun a b ↦ if Equiv.swap i i₀ a = b then (1 : ℝ) else 0,
      mem_orth_of_transpose_mul <| by
        ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single_of_mem (Equiv.swap i i₀ a) (Finset.mem_univ _)]; · simp
        · intro x _ hx; simp [show Equiv.swap i i₀ x ≠ a from fun h ↦ hx (by simp [← h])]⟩
    have hi := congrArg (fun w : E(r) ↦ w.ofLp i) (hfix Pswap)
    simp only [sqEntryMap_apply, Pswap, Matrix.of_apply] at hi
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)] at hi; · simpa using hi.symm
    · intro b _ hb; simp [show Equiv.swap i i₀ b ≠ i from fun h ↦
        hb ((Equiv.swap i i₀).injective (by simpa using h))]
/-- For `1 ≤ r`, `meanPredictorVec lam` is the unique `O(r)`-fixed vector with sum `∑ i, lam_i`. -/
theorem eq_meanPredictorVec_iff_fixed_and_sum_eq {r : ℕ} (hr : 1 ≤ r) (lam v : E(r)) :
    ((∀ R : O(r), sqEntryMap R.1 v = v) ∧ (∑ i : Fin r, v.ofLp i) = ∑ i : Fin r, lam.ofLp i) ↔
      v = mpv lam := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'; refine ⟨fun ⟨hfix, hsum⟩ ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (forall_orthogonal_sqEntryMap_eq_iff_const v).mp hfix
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    ext i; simp [meanPredictorVec_apply, sampleMean_def, ← hsum, hr_ne]
  · subst hv; exact ⟨fun R ↦ sqEntryMap_fixes_const R (smp lam),
      by simp [meanPredictorVec_apply, sampleMean_def, mul_div_cancel₀ _ hr_ne]⟩
/-- Every linear map intertwining `orthToLinearIsometryEquiv R` and `sqEntryMap R.1` vanishes. -/
theorem eq_zero_of_linear_intertwiner_sqEntryMap {r : ℕ} (T : E(r) →ₗ[ℝ] E(r)) (hT : ∀ (R : O(r))
    (m : E(r)), sqEntryMap R.1 (T m) = T (orthToLinearIsometryEquiv R m)) : T = 0 := by
  let negOne : O(r) := ⟨-1, mem_orth_of_transpose_mul (by simp)⟩; ext m i
  have hneg : orthToLinearIsometryEquiv negOne m = -m := by
    ext j; simp [negOne, orthToLinearIsometryEquiv_apply, Matrix.neg_mulVec]
  have hsq : sqEntryMap negOne.1 (T m) = T m := by
    ext j; simp [sqEntryMap_apply, negOne, Matrix.one_apply]
  have hi := congrArg (fun w : E(r) ↦ w.ofLp i) (hT negOne m)
  rw [hsq, hneg, map_neg] at hi; simp only [WithLp.ofLp_neg, Pi.neg_apply] at hi
  simp [show (T m).ofLp i = 0 by linarith]
/-- Restriction of `v : EuclideanSpace ℝ (Fin (k + d))` to its leading `k` core coordinates. -/
def coreSlice (k d : ℕ) (v : E(k + d)) : E(k) :=
  WithLp.toLp 2 (fun a : Fin k ↦ v.ofLp (Fin.castAdd d a))
lemma coreSlice_def (k d : ℕ) (v : E(k + d)) : coreSlice k d v =
    WithLp.toLp 2 (fun a : Fin k ↦ v.ofLp (Fin.castAdd d a)) := by unfold coreSlice; rfl
@[simp] lemma coreSlice_apply (k d : ℕ) (v : E(k + d)) (a : Fin k) :
    (coreSlice k d v).ofLp a = v.ofLp (Fin.castAdd d a) := by simp [coreSlice_def]
/-- Restriction of `v : EuclideanSpace ℝ (Fin (k + d))` to its trailing `d` tail coordinates. -/
def tailSlice (k d : ℕ) (v : E(k + d)) : E(d) :=
  WithLp.toLp 2 (fun b : Fin d ↦ v.ofLp (Fin.natAdd k b))
lemma tailSlice_def (k d : ℕ) (v : E(k + d)) : tailSlice k d v =
    WithLp.toLp 2 (fun b : Fin d ↦ v.ofLp (Fin.natAdd k b)) := by unfold tailSlice; rfl
@[simp] lemma tailSlice_apply (k d : ℕ) (v : E(k + d)) (b : Fin d) :
    (tailSlice k d v).ofLp b = v.ofLp (Fin.natAdd k b) := by simp [tailSlice_def]
/-- Block-diagonal orthogonal matrix `diag(I_k, R_tail)` in `orthogonalGroup (Fin (k + d)) ℝ`. -/
def blockCoreOrthogonal (k d : ℕ) (R_tail : O(d)) : O(k + d) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 R_tail.1),
    mem_orth_of_transpose_mul <| by rw [Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply]; simp [qt_mul_q_eq_one R_tail,
      Matrix.submatrix_one_equiv]⟩
lemma blockCoreOrthogonal_def (k d : ℕ) (R_tail : O(d)) : (blockCoreOrthogonal k d R_tail).1 =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 R_tail.1) := by
  unfold blockCoreOrthogonal; rfl
@[simp] lemma blockCoreOrthogonal_castAdd_castAdd (k d : ℕ) (R_tail : O(d)) (a₁ a₂ : Fin k) :
    (blockCoreOrthogonal k d R_tail).1 (Fin.castAdd d a₁) (Fin.castAdd d a₂) = if a₁ = a₂ then 1
      else 0 := by simp [blockCoreOrthogonal_def, ← finSumFinEquiv_apply_left, Matrix.one_apply]
@[simp] lemma blockCoreOrthogonal_castAdd_natAdd (k d : ℕ) (R_tail : O(d)) (a : Fin k) (b : Fin d)
    : (blockCoreOrthogonal k d R_tail).1 (Fin.castAdd d a) (Fin.natAdd k b) = 0 := by
  simp [blockCoreOrthogonal_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
@[simp] lemma blockCoreOrthogonal_natAdd_castAdd (k d : ℕ) (R_tail : O(d)) (b : Fin d) (a : Fin k)
    : (blockCoreOrthogonal k d R_tail).1 (Fin.natAdd k b) (Fin.castAdd d a) = 0 := by
  simp [blockCoreOrthogonal_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
@[simp] lemma blockCoreOrthogonal_natAdd_natAdd (k d : ℕ) (R_tail : O(d)) (b₁ b₂ : Fin d) :
    (blockCoreOrthogonal k d R_tail).1 (Fin.natAdd k b₁) (Fin.natAdd k b₂) = R_tail.1 b₁ b₂ := by
  simp [blockCoreOrthogonal_def, ← finSumFinEquiv_apply_right]
/-- Partial-core MSE decomposition (`r = k + d`, `1 ≤ d`) for tail rotation `R_tail ~ Haar`. -/
theorem partial_core_mse_decomp {k d : ℕ} (hd : 1 ≤ d) (lam vHat : E(k + d)) :
    ∫ R_tail : O(d), ‖vHat - tsmv lam (blockCoreOrthogonal k d R_tail).1‖ ^ 2 ∂Haar(d) =
      ‖coreSlice k d vHat - coreSlice k d lam‖ ^ 2 + ‖tailSlice k d vHat - mpv (tailSlice k d
      lam)‖ ^ 2 + 2 * (d : ℝ) * svar (tailSlice k d lam) / ((d : ℝ) + 2) := by
  have hcore (R_tail : O(d)) : coreSlice k d (tsmv lam (blockCoreOrthogonal k d R_tail).1) =
      coreSlice k d lam := by
    ext a; simp [coreSlice_apply, transportedSecondMomentVec_apply, Fin.sum_univ_add]
  have htail (R_tail : O(d)) : tailSlice k d (tsmv lam (blockCoreOrthogonal k d R_tail).1) =
      tsmv (tailSlice k d lam) R_tail.1 := by
    ext b; simp [tailSlice_apply, transportedSecondMomentVec_apply, Fin.sum_univ_add]
  have hsplit (R_tail : O(d)) : ‖vHat - tsmv lam (blockCoreOrthogonal k d R_tail).1‖ ^ 2 =
      ‖coreSlice k d vHat - coreSlice k d lam‖ ^ 2 + ‖tailSlice k d vHat - tsmv (tailSlice k d lam)
      R_tail.1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, ← hcore R_tail, ← htail R_tail]; rfl
  simp_rw [hsplit]
  rw [integral_add (f := fun _ : O(d) ↦ ‖coreSlice k d vHat - coreSlice k d lam‖ ^ 2)
    (g := fun R_tail : O(d) ↦ ‖tailSlice k d vHat - tsmv (tailSlice k d lam) R_tail.1‖ ^ 2)
    (integrable_const _) (integrable_haar_cont ((continuous_const.sub (continuous_toEuclidean _
    fun b ↦ continuous_transported_coord (tailSlice k d lam) b)).norm.pow 2)), integral_const,
    probReal_univ, one_smul, blind_estimator_mse_decomp hd (tailSlice k d lam) (tailSlice k d vHat),
    add_assoc]
/-- Partial-core blind-tail floor (`1 ≤ d`): MSE ≥ `2 * d * sampleVariance(tail) / (d + 2)`. -/
theorem partial_core_blind_tail_floor {k d : ℕ} (hd : 1 ≤ d) (lam vHat : E(k + d)) :
    2 * (d : ℝ) * svar (tailSlice k d lam) / ((d : ℝ) + 2) ≤ ∫ R_tail : O(d), ‖vHat - tsmv lam
      (blockCoreOrthogonal k d R_tail).1‖ ^ 2 ∂Haar(d) := by
  rw [partial_core_mse_decomp hd lam vHat]; linarith [sq_nonneg ‖coreSlice k d vHat -
    coreSlice k d lam‖, sq_nonneg ‖tailSlice k d vHat - mpv (tailSlice k d lam)‖]
/-- Canonical carry tail MSE under a `k`-dimensional core and `d`-tail (`1 ≤ d`). -/
theorem partial_core_canonical_carry_mse {k d : ℕ} (hd : 1 ≤ d) (lam : E(k + d)) :
    ∫ R_tail : O(d), ‖lam - tsmv lam (blockCoreOrthogonal k d R_tail).1‖ ^ 2 ∂Haar(d) =
      (d : ℝ) * ((d : ℝ) + 4) * svar (tailSlice k d lam) / ((d : ℝ) + 2) := by
  rw [partial_core_mse_decomp hd lam lam, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    norm_sub_meanPredictorVec_sq]; field_simp [show (d : ℝ) + 2 ≠ 0 by positivity]; ring
/-- Partial-core canonical carry MSE over the blind-tail floor equals `(d + 4) / 2` (`1 ≤ d`). -/
theorem partial_core_suboptimality_ratio {k d : ℕ} (hd : 1 ≤ d) {lam : E(k + d)}
    (hvar : svar (tailSlice k d lam) ≠ 0) : (∫ R_tail : O(d), ‖lam - tsmv lam (blockCoreOrthogonal k
      d R_tail).1‖ ^ 2 ∂Haar(d)) / (2 * (d : ℝ) * svar (tailSlice k d lam) / ((d : ℝ) + 2)) =
      ((d : ℝ) + 4) / 2 := by
  rw [partial_core_canonical_carry_mse hd lam]
  field_simp [(Nat.cast_pos.mpr hd).ne', show (d : ℝ) + 2 ≠ 0 by positivity, hvar]
/-- At `k = 39`, `d = 89` (`k + d = 128`), the partial-core canonical-carry ratio is `93 / 2`. -/
theorem partial_core_pythia_benchmark_ratio {lam : E(39 + 89)}
    (hvar : svar (tailSlice 39 89 lam) ≠ 0) : (∫ R_tail : O(89), ‖lam - tsmv lam
      (blockCoreOrthogonal 39 89 R_tail).1‖ ^ 2 ∂Haar(89)) / (2 * (89 : ℝ) * svar (tailSlice 39 89
      lam) / ((89 : ℝ) + 2)) = 93 / 2 := by
  have h := partial_core_suboptimality_ratio (k := 39) (d := 89) (by omega) hvar
  norm_num at h ⊢; exact h
/-! ### Haar tail redraw scaling (`r / d → 0`) -/
/-- Standard `d × r` coordinate frame (`r ≤ d`) whose `b`-th column is `e_b ∈ ℝ^d`. -/
def stdTallFrame (d r : ℕ) (hrd : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun a b ↦ if a = Fin.castLE hrd b then (1 : ℝ) else 0
lemma stdTallFrame_def (d r : ℕ) (hrd : r ≤ d) : stdTallFrame d r hrd =
    Matrix.of fun a b ↦ if a = Fin.castLE hrd b then (1 : ℝ) else 0 := by unfold stdTallFrame; rfl
@[simp] lemma stdTallFrame_apply (d r : ℕ) (hrd : r ≤ d) (a : Fin d) (b : Fin r) :
    stdTallFrame d r hrd a b = if a = Fin.castLE hrd b then 1 else 0 := by simp [stdTallFrame_def]
/-- Orthonormality of the columns of `stdTallFrame d r hrd`. -/
theorem isOrthonormalCols_stdTallFrame (d r : ℕ) (hrd : r ≤ d) :
    (stdTallFrame d r hrd).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext b₁ b₂
  simp [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hrd).eq_iff, eq_comm]
private lemma crossGram_mul_stdTallFrame {d r : ℕ} (hrd : r ≤ d) (Q : O(d)) (b₁ b₂ : Fin r) :
    crossGram (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) b₁ b₂ =
      Q.1 (Fin.castLE hrd b₂) (Fin.castLE hrd b₁) := by
  simp [crossGram_apply, Matrix.mul_apply]
/-- Expected reproducible rank `∫ Q, k⋆(Q E, E) ∂Haar(O(d)) = r^2 / d` (`1 ≤ r ≤ d`). -/
theorem integral_reproducibleRank_stdTallFrame {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∫ Q : O(d), reproducibleRank (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) ∂Haar(d) =
      (r : ℝ) ^ 2 / (d : ℝ) := by
  simp_rw [reproducibleRank_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, crossGram_mul_stdTallFrame, ← sq]
  rw [integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦
    integrable_orthogonalHaar_entry_pow d 2 (Fin.castLE hrd b₂) (Fin.castLE hrd b₁)]
  simp_rw [integral_finsetSum _ fun b₂ _ ↦ integrable_orthogonalHaar_entry_pow d 2
    (Fin.castLE hrd b₂) _, integral_orthogonalHaar_sq (hr.trans hrd), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- Expected subspace overlap `∫ Q, ov(Q E, E) ∂Haar(O(d)) = r / d` (`1 ≤ r ≤ d`). -/
theorem integral_subspaceOverlap_stdTallFrame {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∫ Q : O(d), subspaceOverlap (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) ∂Haar(d) =
      (r : ℝ) / (d : ℝ) := by simp_rw [subspaceOverlap_def, ← reproducibleRank_def, div_eq_mul_inv,
  integral_mul_const, integral_reproducibleRank_stdTallFrame hr hrd]; field_simp [(Nat.cast_pos.mpr
  hr).ne']
/-- Expected squared chordal distance of a Haar-redrawn rank-`r` frame in `ℝ^d` (`1 ≤ r ≤ d`)
satisfies `2 * r * (1 - √(r / d)) ≤ ∫ Q, ΔU(Q E, E)^2 ≤ 2 * r`. -/
theorem integral_sq_chordalDistance_stdTallFrame_bounds {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    2 * (r : ℝ) * (1 - √((r : ℝ) / (d : ℝ))) ≤ ∫ Q : O(d), chordalDistance
        (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) ^ 2 ∂Haar(d) ∧
      ∫ Q : O(d), chordalDistance (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) ^ 2 ∂Haar(d)
        ≤ 2 * (r : ℝ) := by
  let μ := Haar(d); let E := stdTallFrame d r hrd
  have hE : E.IsOrthonormalCols := isOrthonormalCols_stdTallFrame d r hrd
  let S : O(d) → ℝ := fun Q ↦ ∑ i : Fin r, (crossGram (Q.1 * E) E).singularValue i
  have hgram_cont : Continuous (fun Q : O(d) ↦ crossGram (Q.1 * E) E) :=
    continuous_pi fun b₁ ↦ continuous_pi fun b₂ ↦ by
      rw [show (fun Q : O(d) ↦ crossGram (Q.1 * E) E b₁ b₂) = fun Q ↦ Q.1 (Fin.castLE hrd b₂)
        (Fin.castLE hrd b₁) from funext fun Q ↦ crossGram_mul_stdTallFrame hrd Q b₁ b₂]
      exact continuous_orth_entry _ _
  have hS_cont : Continuous S := continuous_sum_fin _ fun i ↦
    ((LipschitzWith.of_dist_le_mul (K := 1) (f := fun A : Matrix (Fin r) (Fin r) ℝ ↦
      A.singularValue i) fun A B ↦ by simpa [Real.dist_eq, dist_eq_norm] using
        Matrix.abs_singularValue_sub_le_frobenius_norm A B i).continuous).comp hgram_cont
  have hcd_eq : (fun Q : O(d) ↦ chordalDistance (Q.1 * E) E ^ 2) = fun Q ↦ 2 * (r : ℝ) - 2 * S Q
      := funext fun Q ↦ sq_chordalDistance (by rw [Matrix.isOrthonormalCols_iff,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᵀ Q.1 E, qt_mul_q_eq_one Q,
    Matrix.one_mul, Matrix.isOrthonormalCols_iff.mp hE]) hE
  refine ⟨?_, ?_⟩
  · change _ ≤ ∫ Q, chordalDistance (Q.1 * E) E ^ 2 ∂μ
    rw [hcd_eq, integral_sub (integrable_const _) ((integrable_haar_cont hS_cont).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]; set mS := ∫ Q, S Q ∂μ
    have hcs_pt (Q : O(d)) : S Q ^ 2 ≤ (r : ℝ) * reproducibleRank (Q.1 * E) E := by
      simpa [S, reproducibleRank_eq_sum_sq_singularValue] using Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun _ : Fin r ↦ (1 : ℝ)) fun i ↦ (crossGram (Q.1 * E) E).singularValue i
    have hS2_le : ∫ Q, S Q ^ 2 ∂μ ≤ (r : ℝ) * ((r : ℝ) ^ 2 / (d : ℝ)) :=
      (integral_mono (integrable_haar_cont (hS_cont.pow 2)) (integrable_haar_cont
        (show Continuous fun Q : O(d) ↦ (r : ℝ) * reproducibleRank (Q.1 * E) E by
          simp_rw [reproducibleRank_def]; exact continuous_const.mul (hgram_cont.norm.pow 2)))
        hcs_pt).trans_eq (by rw [integral_const_mul, integral_reproducibleRank_stdTallFrame hr hrd])
    have hmS_sq : mS ^ 2 ≤ ((r : ℝ) * √((r : ℝ) / (d : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [integral_nonneg (μ := μ) fun Q ↦ sq_nonneg (S Q - mS),
        integral_sub_const_sq_haar hS_cont mS,
        show (r : ℝ) ^ 2 * ((r : ℝ) / (d : ℝ)) = (r : ℝ) * ((r : ℝ) ^ 2 / (d : ℝ)) by ring]
    linarith [le_trans (le_abs_self mS)
      ((sq_le_sq.mp hmS_sq).trans_eq (abs_of_nonneg (by positivity)))]
  · change ∫ Q, chordalDistance (Q.1 * E) E ^ 2 ∂μ ≤ _; rw [hcd_eq]
    simpa [μ] using integral_mono (f := fun Q ↦ 2 * (r : ℝ) - 2 * S Q) (g := fun _ ↦ 2 * (r : ℝ))
      ((integrable_const _).sub ((integrable_haar_cont hS_cont).const_mul 2)) (integrable_const _)
      fun Q ↦ by linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin r) _ ↦
        Matrix.singularValue_nonneg (crossGram (Q.1 * E) E) i]
/-- Lower bound `2 * r * (1 - √(r / d)) ≤ ∫ Q, ΔU(Q E, E)^2 ∂Haar(O(d))` (`1 ≤ r ≤ d`). -/
theorem integral_sq_chordalDistance_stdTallFrame_ge {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    2 * (r : ℝ) * (1 - √((r : ℝ) / (d : ℝ))) ≤ ∫ Q : O(d), chordalDistance
      (Q.1 * stdTallFrame d r hrd) (stdTallFrame d r hrd) ^ 2 ∂Haar(d) :=
  (integral_sq_chordalDistance_stdTallFrame_bounds hr hrd).1

end Papers.arxiv_2607_05872
