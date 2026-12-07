module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.HaarProjection

import PaperLib.Probability.Distributions.Elliptical
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Quadratic Haar Expectations, Subspace-Measure Transfers, and Sequential Martingale Bounds

Normalized projection direction `rsNSGDDir`, second-order Haar quadratic expectation
`prop:secondterm` and its effective-rank upper bound, transfer lemmas onto `haarSubspaceMeasure`,
and sequential prefix-disintegration and martingale concentration helpers for the formalization of
`arXiv:2601.20399v2`.

## Main declarations

- **Normalized projection direction**: `rsNSGDDir`, `rsIter_rsNSGDPhi_succ`, `rsNGDIter_succ_eq`,
  `inner_self_rsNSGDDir`, `norm_toEuclideanLin_eq_of_transpose_mul_self`,
  `norm_transpose_toEuclideanLin_le_of_transpose_mul_self`,
  `norm_rsNSGDDir_le_of_transpose_mul_self`.
- **Quadratic expectations (`prop:secondterm`)**: `prop_secondterm`, `prop_secondterm_self`,
  `integral_haarProjection_normalized_quadForm_le`.
- **`haarSubspaceMeasure` transfer API**: `ae_transpose_mul_self_haarSubspaceMeasure`,
  `ae_transpose_mul_self_of_hasLaw`, `haarSubspaceMeasure_real_half_norm_sq_ge`,
  `integral_norm_transpose_haarSubspaceMeasure`, `integral_rsNSGDDir_haarSubspaceMeasure`,
  `inner_div_norm_ge_norm_sub_two_mul`, `integral_inner_rsNSGDDir_ge_haarSubspaceMeasure`,
  `integral_quadForm_rsNSGDDir_le_haarSubspaceMeasure`.
- **Sequential disintegration and martingale concentration**: `prefixTuple`,
  `indepFun_prefixTuple_step`, `hasLaw_prefixTuple_prod_step`, `integral_step_eq_integral_prefix`,
  `measureReal_sum_ge_le_exp_neg_of_step_mgf`, `measureReal_sum_centered_le_of_step_mem_Icc`,
  `hasLaw_step_haar_minibatch`, `rsIterPrefix`, `rsNGDIterPrefix`.

## Source correspondence

- `arxiv.tex:603-615`, `arxiv.tex:2048-2279` (`prop:secondterm`, `app:prop:secondterm`)
- `arxiv.tex:1464-1538`, `arxiv.tex:1679-1731` (multiplicative supermartingale bounds)
- `arxiv.tex:2466-2523` (`eq:inner_descent_lb` alignment lower bound)
- `arxiv.tex:2811-2867`, `arxiv.tex:3282-3338` (bounded-difference martingale concentration)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix ENNReal NNReal

namespace Papers.arxiv_2601_20399

/-! ### 1. Normalized Subspace Direction `rsNSGDDir` and Algebraic Identities -/

section NormalizedDirection

private lemma toEuclideanLin_matrix_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    open scoped Matrix.Norms.L2Operator in ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  open scoped Matrix.Norms.L2Operator in
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm v

private lemma toEuclideanLin_transpose_mulVec_inner_eq {d r : ℕ}
    (P : Matrix (Fin d) (Fin r) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, P.toEuclideanLin (Pᵀ.toEuclideanLin y)⟫_ℝ =
      ⟪Pᵀ.toEuclideanLin x, Pᵀ.toEuclideanLin y⟫_ℝ := by
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

private lemma measurable_matrix_toEuclideanLin {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M)
    {v : α → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have hfun : (fun a ↦ (M a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, M a i j * v a j) := by
    ext a i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
    ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hv))

private lemma measurable_matrix_transpose {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    Measurable (fun a ↦ (M a)ᵀ) :=
  (continuous_id.matrix_transpose :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ).measurable.comp hM

/-- Normalized subspace direction `G(P, v) = φ(Pᵀ v) • P (Pᵀ v)` (`arxiv.tex:2307, 2747, 3094`),
equal to `0` when `Pᵀ v = 0` and `‖Pᵀ v‖⁻¹ • P (Pᵀ v)` otherwise. -/
def rsNSGDDir {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  rsNSGDPhi (Pᵀ.toEuclideanLin v) • P.toEuclideanLin (Pᵀ.toEuclideanLin v)

theorem rsNSGDDir_def {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    rsNSGDDir P v = rsNSGDPhi (Pᵀ.toEuclideanLin v) • P.toEuclideanLin (Pᵀ.toEuclideanLin v) := by
  rfl

/-- `rsNSGDDir P v` coincides unconditionally with `‖Pᵀ v‖⁻¹ • P (Pᵀ v)` since `0⁻¹ = 0` in `ℝ`. -/
theorem rsNSGDDir_eq_inv_norm_smul {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rsNSGDDir P v = ‖Pᵀ.toEuclideanLin v‖⁻¹ • P.toEuclideanLin (Pᵀ.toEuclideanLin v) := by
  rw [rsNSGDDir_def, rsNSGDPhi_def]
  by_cases h0 : Pᵀ.toEuclideanLin v = 0 <;> simp [h0]

@[simp]
theorem rsNSGDDir_zero_right {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    rsNSGDDir P 0 = 0 := by
  rw [rsNSGDDir_eq_inv_norm_smul]
  simp

theorem rsNSGDDir_of_eq_zero {d r : ℕ} {P : Matrix (Fin d) (Fin r) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (h : Pᵀ.toEuclideanLin v = 0) :
    rsNSGDDir P v = 0 := by
  rw [rsNSGDDir_eq_inv_norm_smul, h]
  simp

theorem rsNSGDDir_of_ne_zero {d r : ℕ} {P : Matrix (Fin d) (Fin r) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (h : Pᵀ.toEuclideanLin v ≠ 0) :
    rsNSGDDir P v = ‖Pᵀ.toEuclideanLin v‖⁻¹ • P.toEuclideanLin (Pᵀ.toEuclideanLin v) := by
  rw [rsNSGDDir_def, rsNSGDPhi_of_ne_zero h]

/-- Step recursion for RS-NSGD (`phi = rsNSGDPhi`) in terms of `rsNSGDDir`. -/
theorem rsIter_rsNSGDPhi_succ {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ)
    (xiSeq : ℕ → Fin BBar → Ξ) (k : ℕ) :
    rsIter x0 etaBar rsNSGDPhi gradf Pseq xiSeq (k + 1) =
      let xk := rsIter x0 etaBar rsNSGDPhi gradf Pseq xiSeq k
      let gBar : EuclideanSpace ℝ (Fin d) :=
        ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf xk (xiSeq k j)
      xk - etaBar • rsNSGDDir (Pseq k) gBar := by
  rw [rsIter_succ]
  simp only [rsNSGDDir_def, mul_smul]

/-- Step recursion for deterministic RS-NGD in terms of `rsNSGDDir`. -/
theorem rsNGDIter_succ_eq {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    rsNGDIter gradF x0 etaBar Pseq (k + 1) =
      let xk := rsNGDIter gradF x0 etaBar Pseq k
      xk - etaBar • rsNSGDDir (Pseq k) (gradF xk) := by
  rw [rsNGDIter_succ]
  simp only [rsNSGDDir_def, mul_smul]

/-- Joint measurability of `rsNSGDDir`. -/
theorem measurable_rsNSGDDir {d r : ℕ} {α : Type*} [MeasurableSpace α]
    {P : α → Matrix (Fin d) (Fin r) ℝ} (hP : Measurable P)
    {v : α → EuclideanSpace ℝ (Fin d)} (hv : Measurable v) :
    Measurable (fun a ↦ rsNSGDDir (P a) (v a)) := by
  have hT := measurable_matrix_toEuclideanLin (measurable_matrix_transpose hP) hv
  have hPT := measurable_matrix_toEuclideanLin hP hT
  have heq : (fun a ↦ rsNSGDDir (P a) (v a)) =
      fun a ↦ (rsNSGDPhi ((P a)ᵀ.toEuclideanLin (v a))) • (P a).toEuclideanLin
        ((P a)ᵀ.toEuclideanLin (v a)) :=
    funext fun a ↦ rsNSGDDir_def (P a) (v a)
  rw [heq]
  exact (measurable_rsNSGDPhi.comp hT).smul hPT

/-- Exact inner-product identity `⟪v, rsNSGDDir P v⟫_ℝ = ‖Pᵀ v‖` (`arxiv.tex:3149`). -/
theorem inner_self_rsNSGDDir {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, rsNSGDDir P v⟫_ℝ = ‖Pᵀ.toEuclideanLin v‖ := by
  by_cases h0 : Pᵀ.toEuclideanLin v = 0
  · simp [rsNSGDDir_of_eq_zero h0, h0]
  · rw [rsNSGDDir_of_ne_zero h0, inner_smul_right, toEuclideanLin_transpose_mulVec_inner_eq,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),
      one_mul]

/-- Isometric scaling `‖P u‖ = √(d / r) * ‖u‖` whenever `Pᵀ * P = (d / r) • 1`. -/
theorem norm_toEuclideanLin_eq_of_transpose_mul_self {d r : ℕ}
    {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = ((d : ℝ) / (r : ℝ)) • 1)
    (u : EuclideanSpace ℝ (Fin r)) :
    ‖P.toEuclideanLin u‖ = Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖u‖ := by
  have hsq : ‖P.toEuclideanLin u‖ ^ 2 = (Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖u‖) ^ 2 := by
    have h1 := P.inner_toEuclideanLin_toEuclideanLin 1 u
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h1
    rw [← real_inner_self_eq_norm_sq, h1, hP]
    simp only [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / (r : ℝ))]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Norm bound `‖Pᵀ v‖ ≤ √(d / r) * ‖v‖` whenever `Pᵀ * P = (d / r) • 1`. -/
theorem norm_transpose_toEuclideanLin_le_of_transpose_mul_self {d r : ℕ}
    {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = ((d : ℝ) / (r : ℝ)) • 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Pᵀ.toEuclideanLin v‖ ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖v‖ := by
  by_cases h0 : Pᵀ.toEuclideanLin v = 0
  · rw [h0, norm_zero]
    positivity
  · have hpos : 0 < ‖Pᵀ.toEuclideanLin v‖ := norm_pos_iff.mpr h0
    have hcs : ‖Pᵀ.toEuclideanLin v‖ ^ 2 ≤
        (Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖v‖) * ‖Pᵀ.toEuclideanLin v‖ := by
      calc ‖Pᵀ.toEuclideanLin v‖ ^ 2
          = ⟪v, P.toEuclideanLin (Pᵀ.toEuclideanLin v)⟫_ℝ := by
            rw [toEuclideanLin_transpose_mulVec_inner_eq, real_inner_self_eq_norm_sq]
        _ ≤ ‖v‖ * ‖P.toEuclideanLin (Pᵀ.toEuclideanLin v)‖ := real_inner_le_norm _ _
        _ = ‖v‖ * (Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖Pᵀ.toEuclideanLin v‖) := by
            rw [norm_toEuclideanLin_eq_of_transpose_mul_self hP]
        _ = (Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖v‖) * ‖Pᵀ.toEuclideanLin v‖ := by ring
    exact le_of_mul_le_mul_right (by simpa only [sq] using hcs) hpos

/-- Norm bound `‖rsNSGDDir P v‖ ≤ √(d / r)` whenever `Pᵀ * P = (d / r) • 1`
(`arxiv.tex:2419-2425`). -/
theorem norm_rsNSGDDir_le_of_transpose_mul_self {d r : ℕ}
    {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = ((d : ℝ) / (r : ℝ)) • 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rsNSGDDir P v‖ ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) := by
  by_cases h0 : Pᵀ.toEuclideanLin v = 0
  · rw [rsNSGDDir_of_eq_zero h0, norm_zero]
    positivity
  · have hpos : 0 < ‖Pᵀ.toEuclideanLin v‖ := norm_pos_iff.mpr h0
    rw [rsNSGDDir_of_ne_zero h0, norm_smul, norm_inv, norm_norm,
      norm_toEuclideanLin_eq_of_transpose_mul_self hP, mul_left_comm,
      inv_mul_cancel₀ hpos.ne', mul_one]

/-- Inner-product alignment inequality `⟪a, b⟫_ℝ / ‖b‖ ≥ ‖a‖ - 2 * ‖a - b‖` for `b ≠ 0`
(`arxiv.tex:2512-2515`). -/
theorem inner_div_norm_ge_norm_sub_two_mul {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hb : b ≠ 0) :
    ‖a‖ - 2 * ‖a - b‖ ≤ ⟪a, b⟫_ℝ / ‖b‖ := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ha_eq : a = b + (a - b) := (add_sub_cancel b a).symm
  have htri : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    conv_lhs => rw [ha_eq]
    exact norm_add_le b (a - b)
  have hcs : -‖a - b‖ * ‖b‖ ≤ ⟪a - b, b⟫_ℝ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm (a - b) b)
    linarith
  have hinner : (‖b‖ - ‖a - b‖) * ‖b‖ ≤ ⟪a, b⟫_ℝ := by
    have hexp : ⟪a, b⟫_ℝ = ‖b‖ ^ 2 + ⟪a - b, b⟫_ℝ := by
      conv_lhs => rw [ha_eq]
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    nlinarith
  exact ( by linarith : ‖a‖ - 2 * ‖a - b‖ ≤ ‖b‖ - ‖a - b‖ ).trans
    ((le_div_iff₀ hb_pos).mpr hinner)

end NormalizedDirection

/-! ### 2. Quadratic Expectation (`prop:secondterm`) and `haarSubspaceMeasure` Transfers -/

section SecondTermAndTransfers

private lemma haarProjectionMatrix_mul_left (d r : ℕ) (hr : r ≤ d)
    (U Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    haarProjectionMatrix d r hr (U * Q) =
      (U : Matrix (Fin d) (Fin d) ℝ) * haarProjectionMatrix d r hr Q := by
  rw [haarProjectionMatrix_def, haarProjectionMatrix_def, Matrix.mul_smul,
    Matrix.stiefelProj_mul hr U Q]

private lemma haarProjectionMatrix_self_eq {d : ℕ} (hd : 1 ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    haarProjectionMatrix d d le_rfl Q = (Q : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [haarProjectionMatrix_apply, div_self hd_ne]

private lemma coe_orthogonalGroup_toEuclideanLin {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma coe_orthogonalGroup_transpose {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (U : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      ((U⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma exists_orthogonalGroup_apply_eq_of_norm_eq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (h : ‖u‖ = ‖v‖) :
    ∃ U : Matrix.orthogonalGroup (Fin d) ℝ,
      Matrix.UnitaryGroup.toLinearIsometryEquiv U u = v := by
  obtain ⟨L, hL⟩ := ProbabilityTheory.exists_linearIsometryEquiv_apply_eq_of_norm_eq h
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin d) (𝕜 := ℝ) L
  exact ⟨U, by rw [hU, hL]⟩

private def orthogonalSwap {d : ℕ} (a b : Fin d) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨(Equiv.swap a b).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap a b)⟩

private lemma orthogonalSwap_toLinearIsometryEquiv_apply {d : ℕ} (a b : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (orthogonalSwap a b) v j = v (Equiv.swap a b j) := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
  simp [orthogonalSwap, Matrix.permMatrix_mulVec]

private lemma orthogonalDiagonalReflection_toLinearIsometryEquiv_apply {d : ℕ} (k j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (TauCeti.orthogonalDiagonalReflection ℝ k) v j =
      if j = k then -v j else v j := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
  simp only [TauCeti.coe_orthogonalDiagonalReflection, Matrix.mulVec_diagonal]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma rsNSGDDir_smul_pos {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    rsNSGDDir P (c • x) = rsNSGDDir P x := by
  simp only [rsNSGDDir_eq_inv_norm_smul, map_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul]
  congr 1
  field_simp [hc.ne']

private lemma rsNSGDDir_haarProjectionMatrix_mul_left {d r : ℕ} (hr : r ≤ d)
    (U Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rsNSGDDir (haarProjectionMatrix d r hr (U * Q))
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U x) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U
        (rsNSGDDir (haarProjectionMatrix d r hr Q) x) := by
  have hU_inv : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin
      ((U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) = x := by
    rw [← toEuclideanLin_matrix_mul (U : Matrix (Fin d) (Fin d) ℝ)ᵀ
      (U : Matrix (Fin d) (Fin d) ℝ) x,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp U.2, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hT : (haarProjectionMatrix d r hr (U * Q))ᵀ.toEuclideanLin
      (Matrix.UnitaryGroup.toLinearIsometryEquiv U x) =
      (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x := by
    rw [← coe_orthogonalGroup_toEuclideanLin, haarProjectionMatrix_mul_left, Matrix.transpose_mul,
      toEuclideanLin_matrix_mul, hU_inv]
  rw [rsNSGDDir_eq_inv_norm_smul, rsNSGDDir_eq_inv_norm_smul, hT,
    haarProjectionMatrix_mul_left, toEuclideanLin_matrix_mul,
    coe_orthogonalGroup_toEuclideanLin, map_smul]

private lemma quadForm_rsNSGDDir_eq {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪rsNSGDDir P v, S.toEuclideanLin (rsNSGDDir P v)⟫_ℝ =
      (‖Pᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
        ⟪P.toEuclideanLin (Pᵀ.toEuclideanLin v),
          S.toEuclideanLin (P.toEuclideanLin (Pᵀ.toEuclideanLin v))⟫_ℝ := by
  rw [rsNSGDDir_eq_inv_norm_smul, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, ← mul_assoc, ← mul_inv, ← sq]

private lemma integral_haarProjectionMatrix_mul_transpose_entry {d r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ d) (i j : Fin d) :
    ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j
      ∂ProbabilityTheory.haarOrthogonalMeasure d =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ :=
    (continuous_haarProjectionMatrix d r hr).matrix_mul
      (continuous_haarProjectionMatrix d r hr).matrix_transpose
  have hint : Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ)
      (ProbabilityTheory.haarOrthogonalMeasure d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable ((d : ℝ) / (r : ℝ))
      (ae_of_all _ fun Q ↦ ?_)
    calc ‖haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ‖
        ≤ ‖haarProjectionMatrix d r hr Q‖ * ‖(haarProjectionMatrix d r hr Q)ᵀ‖ :=
          Matrix.l2_opNorm_mul _ _
      _ = Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
            l2_opNorm_haarProjectionMatrix hr hr1 Q]
      _ = (d : ℝ) / (r : ℝ) := Real.mul_self_sqrt (by positivity)
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j
  have heq := L.integral_comp_comm hint
  change ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j
      ∂ProbabilityTheory.haarOrthogonalMeasure d =
    L (∫ Q, haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ
      ∂ProbabilityTheory.haarOrthogonalMeasure d) at heq
  rw [heq, integral_haarProjectionMatrix_mul_transpose hr1 hr]
  rfl

/-- Second-order normalized projection quadratic expectation (`prop:secondterm`,
`arxiv.tex:603-611, 2048-2279`), requiring `2 ≤ d` and `v ≠ 0`. -/
theorem prop_secondterm {d r : ℕ} (hd : 2 ≤ d) (hr1 : 1 ≤ r) (hr : r ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∫ Q, (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
      ⟪(haarProjectionMatrix d r hr Q).toEuclideanLin
          ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v),
        S.toEuclideanLin ((haarProjectionMatrix d r hr Q).toEuclideanLin
          ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v))⟫_ℝ
      ∂ProbabilityTheory.haarOrthogonalMeasure d =
      ((d : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((d : ℝ) - 1))) *
          (⟪v, S.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) +
        (((d : ℝ) - (r : ℝ)) / ((r : ℝ) * ((d : ℝ) - 1))) * S.trace := by
  simp_rw [← quadForm_rsNSGDDir_eq (haarProjectionMatrix d r hr _) S v]
  have hd1 : 1 ≤ d := by omega
  let i0 : Fin d := ⟨0, hd1⟩
  let i1 : Fin d := ⟨1, hd⟩
  have hi10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let u0 : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu0 : ‖u0‖ = 1 := norm_smul_inv_norm hv
  obtain ⟨Qhat, hQhat⟩ := exists_orthogonalGroup_apply_eq_of_norm_eq (he0.trans hu0.symm)
  let Shat : Matrix (Fin d) (Fin d) ℝ :=
    (Qhat : Matrix (Fin d) (Fin d) ℝ)ᵀ * S * (Qhat : Matrix (Fin d) (Fin d) ℝ)
  have hShat_quad (w : EuclideanSpace ℝ (Fin d)) :
      ⟪Matrix.UnitaryGroup.toLinearIsometryEquiv Qhat w,
          S.toEuclideanLin (Matrix.UnitaryGroup.toLinearIsometryEquiv Qhat w)⟫_ℝ =
        ⟪w, Shat.toEuclideanLin w⟫_ℝ := by
    rw [← coe_orthogonalGroup_toEuclideanLin]
    simpa only [Shat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Qhat : Matrix (Fin d) (Fin d) ℝ).inner_toEuclideanLin_toEuclideanLin S w
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let unitFn : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) := fun Q x ↦ rsNSGDDir (haarProjectionMatrix d r hr Q) x
  have hreduce :
      ∫ Q, ⟪unitFn Q v, S.toEuclideanLin (unitFn Q v)⟫_ℝ
          ∂ProbabilityTheory.haarOrthogonalMeasure d =
        ∫ Q, ⟪unitFn Q e0, Shat.toEuclideanLin (unitFn Q e0)⟫_ℝ
          ∂ProbabilityTheory.haarOrthogonalMeasure d := by
    have hv_eq : v = ‖v‖ • u0 := by simp [u0, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    have h1 (Q : Matrix.orthogonalGroup (Fin d) ℝ) : unitFn Q v = unitFn Q u0 := by
      dsimp only [unitFn]
      conv_lhs => rw [hv_eq]
      exact rsNSGDDir_smul_pos _ hv_pos u0
    simp_rw [h1]
    rw [← integral_mul_left_eq_self (μ := ProbabilityTheory.haarOrthogonalMeasure d)
      (fun Q ↦ ⟪unitFn Q u0, S.toEuclideanLin (unitFn Q u0)⟫_ℝ) Qhat]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
    dsimp only [unitFn]
    rw [← hQhat, rsNSGDDir_haarProjectionMatrix_mul_left, hShat_quad]
  let M : Fin d → Fin d → ℝ := fun a b ↦
    ∫ Q, unitFn Q e0 a * unitFn Q e0 b ∂ProbabilityTheory.haarOrthogonalMeasure d
  have hM_int (a b : Fin d) :
      Integrable (fun Q ↦ unitFn Q e0 a * unitFn Q e0 b)
        (ProbabilityTheory.haarOrthogonalMeasure d) := by
    have hunit_meas : Measurable (fun Q ↦ unitFn Q e0) :=
      measurable_rsNSGDDir (measurable_haarProjectionMatrix d r hr) measurable_const
    have hcoord (c : Fin d) : Measurable fun Q ↦ unitFn Q e0 c :=
      (measurable_pi_apply c).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hunit_meas)
    refine Integrable.of_bound ((hcoord a).mul (hcoord b)).aestronglyMeasurable
      ((d : ℝ) / (r : ℝ)) (ae_of_all _ fun Q ↦ ?_)
    have hnorm_c (c : Fin d) : ‖unitFn Q e0 c‖ ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) :=
      (PiLp.norm_apply_le (unitFn Q e0) c).trans
        (norm_rsNSGDDir_le_of_transpose_mul_self
          (haarProjectionMatrix_transpose_mul_self hr hr1 Q) e0)
    rw [norm_mul]
    exact (mul_le_mul (hnorm_c a) (hnorm_c b) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have hShat_expand :
      ∫ Q, ⟪unitFn Q e0, Shat.toEuclideanLin (unitFn Q e0)⟫_ℝ
          ∂ProbabilityTheory.haarOrthogonalMeasure d =
        ∑ a : Fin d, ∑ b : Fin d, Shat a b * M a b := by
    let f_ab : Fin d → Fin d → Matrix.orthogonalGroup (Fin d) ℝ → ℝ := fun a b Q ↦
      Shat a b * (unitFn Q e0 a * unitFn Q e0 b)
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        ⟪unitFn Q e0, Shat.toEuclideanLin (unitFn Q e0)⟫_ℝ =
          ∑ a : Fin d, ∑ b : Fin d, f_ab a b Q := by
      simp only [f_ab, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    conv_lhs =>
      arg 2
      ext Q
      rw [hpt Q]
    rw [integral_finsetSum Finset.univ (f := fun a Q ↦ ∑ b : Fin d, f_ab a b Q)
      fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (hM_int a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ (f := fun b Q ↦ f_ab a b Q)
      fun b _ ↦ (hM_int a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  have hM_off {a b : Fin d} (hab : a ≠ b) : M a b = 0 := by
    let k : Fin d := if a = i0 then b else a
    have hk0 : k ≠ i0 := by
      by_cases ha : a = i0
      · subst ha; simp [k, hab.symm]
      · simp [k, ha]
    let R := TauCeti.orthogonalDiagonalReflection ℝ k
    have hR_e0 : Matrix.UnitaryGroup.toLinearIsometryEquiv R e0 = e0 := by
      ext j
      rw [orthogonalDiagonalReflection_toLinearIsometryEquiv_apply]
      by_cases hjk : j = k
      · subst hjk; simp [e0, hk0]
      · simp [hjk]
    have hR_ab (w : EuclideanSpace ℝ (Fin d)) :
        Matrix.UnitaryGroup.toLinearIsometryEquiv R w a *
            Matrix.UnitaryGroup.toLinearIsometryEquiv R w b =
          -(w a * w b) := by
      rw [orthogonalDiagonalReflection_toLinearIsometryEquiv_apply,
        orthogonalDiagonalReflection_toLinearIsometryEquiv_apply]
      by_cases ha : a = i0
      · have hkb : k = b := by simp [k, ha]
        simp [hkb, hab]
      · have hka : k = a := by simp [k, ha]
        simp [hka, hab.symm]
    have h1 := integral_mul_left_eq_self (μ := ProbabilityTheory.haarOrthogonalMeasure d)
      (fun Q ↦ unitFn Q e0 a * unitFn Q e0 b) R
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        unitFn (R * Q) e0 a * unitFn (R * Q) e0 b = -(unitFn Q e0 a * unitFn Q e0 b) := by
      dsimp only [unitFn]
      conv_lhs => rw [← hR_e0]
      rw [rsNSGDDir_haarProjectionMatrix_mul_left, hR_ab]
    simp_rw [hpt, integral_neg] at h1
    dsimp [M]; linarith
  have hM_diag {i : Fin d} (hi0 : i ≠ i0) : M i i = M i1 i1 := by
    have hσ0 : Equiv.swap i i1 i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi0.symm hi10.symm
    have hU_e0 : Matrix.UnitaryGroup.toLinearIsometryEquiv (orthogonalSwap i i1) e0 = e0 := by
      ext j
      rw [orthogonalSwap_toLinearIsometryEquiv_apply]
      by_cases hj : Equiv.swap i i1 j = i0
      · have hje : j = i0 := by rw [← hσ0] at hj; exact (Equiv.swap i i1).injective hj
        subst hje
        simp [e0, hσ0]
      · have hjne : j ≠ i0 := fun h ↦ hj (h ▸ hσ0)
        simp [e0, hj, hjne]
    dsimp [M]
    rw [← integral_mul_left_eq_self (μ := ProbabilityTheory.haarOrthogonalMeasure d)
      (fun Q ↦ unitFn Q e0 i * unitFn Q e0 i) (orthogonalSwap i i1)]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
    dsimp only [unitFn]
    have hunit : rsNSGDDir (haarProjectionMatrix d r hr (orthogonalSwap i i1 * Q)) e0 =
        Matrix.UnitaryGroup.toLinearIsometryEquiv (orthogonalSwap i i1)
          (rsNSGDDir (haarProjectionMatrix d r hr Q) e0) := by
      conv_lhs => rw [← hU_e0]
      exact rsNSGDDir_haarProjectionMatrix_mul_left hr (orthogonalSwap i i1) Q e0
    rw [hunit, orthogonalSwap_toLinearIsometryEquiv_apply, Equiv.swap_apply_left]
  have hM_00 : M i0 i0 = 1 := by
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        unitFn Q e0 i0 * unitFn Q e0 i0 =
          (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i0 i0 := by
      have hcoord : unitFn Q e0 i0 =
          ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin e0‖ := by
        rw [← show ⟪e0, unitFn Q e0⟫_ℝ = unitFn Q e0 i0 by
          simp [e0, EuclideanSpace.inner_single_left], inner_self_rsNSGDDir]
      rw [hcoord, ← sq, ← real_inner_self_eq_norm_sq, ← toEuclideanLin_transpose_mulVec_inner_eq]
      simp [e0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.inner_single_left,
        Matrix.mul_apply, Matrix.transpose_apply]
    dsimp [M]; simp_rw [hpt]
    simpa [Matrix.one_apply_eq] using integral_haarProjectionMatrix_mul_transpose_entry hr1 hr i0 i0
  have hM_trace : ∑ i : Fin d, M i i = (d : ℝ) / (r : ℝ) := by
    dsimp [M]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hM_int i i]
    have hae_norm : ∀ᵐ Q ∂ProbabilityTheory.haarOrthogonalMeasure d,
        ∑ i : Fin d, unitFn Q e0 i * unitFn Q e0 i = (d : ℝ) / (r : ℝ) := by
      refine (ae_haarProjection_transpose_mulVec_ne_zero hr1 hr
        (by intro h; simp [h] at he0 : e0 ≠ 0)).mono fun Q hQ ↦ ?_
      have hsum_norm : ∑ i : Fin d, unitFn Q e0 i * unitFn Q e0 i = ‖unitFn Q e0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hsum_norm]
      dsimp only [unitFn]
      rw [rsNSGDDir_of_ne_zero hQ, norm_smul, norm_inv, norm_norm,
        norm_toEuclideanLin_eq_of_transpose_mul_self
          (haarProjectionMatrix_transpose_mul_self hr hr1 Q),
        mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ), mul_one,
        Real.sq_sqrt (by positivity)]
    rw [integral_congr_ae hae_norm]; simp
  have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_beta : M i1 i1 = ((d : ℝ) - (r : ℝ)) / ((r : ℝ) * ((d : ℝ) - 1)) := by
    have hsplit : ∑ i : Fin d, M i i = M i0 i0 + ∑ i ∈ Finset.univ.erase i0, M i i :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ M i i) (Finset.mem_univ i0)).symm
    have hrest : ∑ i ∈ Finset.univ.erase i0, M i i = ((d : ℝ) - 1) * M i1 i1 := by
      have hcongr : ∑ i ∈ Finset.univ.erase i0, M i i =
          ∑ _i ∈ Finset.univ.erase i0, M i1 i1 :=
        Finset.sum_congr rfl fun i hi ↦ hM_diag (Finset.mem_erase.mp hi).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
    rw [hsplit, hM_00, hrest] at hM_trace
    have hlin : ((d : ℝ) - 1) * M i1 i1 = (d : ℝ) / (r : ℝ) - 1 := by linarith
    apply mul_left_cancel₀ hd_sub_ne
    rw [hlin]; field_simp [hr_ne, hd_sub_ne]
  have hShat_00 : Shat i0 i0 = ⟪v, S.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 := by
    have h_inner : Shat i0 i0 = ⟪e0, Shat.toEuclideanLin e0⟫_ℝ := by
      simp [e0, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    rw [h_inner, ← hShat_quad e0, hQhat]
    simp only [u0, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [hv_pos.ne']
  have hShat_tr : Shat.trace = S.trace := by
    dsimp [Shat]
    rw [Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff _ _).mp Qhat.2, Matrix.one_mul]
  change ∫ Q, ⟪unitFn Q v, S.toEuclideanLin (unitFn Q v)⟫_ℝ
      ∂ProbabilityTheory.haarOrthogonalMeasure d = _
  rw [hreduce, hShat_expand]
  have hdiag_only :
      ∑ a : Fin d, ∑ b : Fin d, Shat a b * M a b = ∑ a : Fin d, Shat a a * M a a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)
    rw [hM_off hba.symm, mul_zero]
  rw [hdiag_only,
    ← Finset.add_sum_erase Finset.univ (fun a ↦ Shat a a * M a a) (Finset.mem_univ i0)]
  have hrest_S : ∑ a ∈ Finset.univ.erase i0, Shat a a * M a a =
      (Shat.trace - Shat i0 i0) * M i1 i1 := by
    have hcongr : ∑ a ∈ Finset.univ.erase i0, Shat a a * M a a =
        ∑ a ∈ Finset.univ.erase i0, Shat a a * M i1 i1 :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hM_diag (Finset.mem_erase.mp ha).1]
    rw [hcongr, ← Finset.sum_mul]
    congr 1
    have htr_split : Shat.trace = Shat i0 i0 + ∑ a ∈ Finset.univ.erase i0, Shat a a := by
      change ∑ a : Fin d, Shat a a = _
      exact (Finset.add_sum_erase Finset.univ (fun a ↦ Shat a a) (Finset.mem_univ i0)).symm
    linarith
  rw [hM_00, hrest_S, hM_beta, hShat_00, hShat_tr]
  field_simp [hr_ne, hd_sub_ne]
  ring

/-- Self-projection case `r = d` of `prop:secondterm` (`arxiv.tex:603-611`). -/
theorem prop_secondterm_self {d : ℕ} (hd : 1 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∫ Q, (‖(haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
      ⟪(haarProjectionMatrix d d le_rfl Q).toEuclideanLin
          ((haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v),
        S.toEuclideanLin ((haarProjectionMatrix d d le_rfl Q).toEuclideanLin
          ((haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v))⟫_ℝ
      ∂ProbabilityTheory.haarOrthogonalMeasure d = ⟪v, S.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 := by
  have _ := hv
  have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      (‖(haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
        ⟪(haarProjectionMatrix d d le_rfl Q).toEuclideanLin
            ((haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v),
          S.toEuclideanLin ((haarProjectionMatrix d d le_rfl Q).toEuclideanLin
            ((haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v))⟫_ℝ =
        ⟪v, S.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 := by
    have hPQ := haarProjectionMatrix_self_eq hd Q
    have hPPT : (haarProjectionMatrix d d le_rfl Q).toEuclideanLin
        ((haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v) = v := by
      rw [hPQ, ← toEuclideanLin_matrix_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hnorm : ‖(haarProjectionMatrix d d le_rfl Q)ᵀ.toEuclideanLin v‖ = ‖v‖ := by
      rw [hPQ, coe_orthogonalGroup_transpose, coe_orthogonalGroup_toEuclideanLin,
        LinearIsometryEquiv.norm_map]
    rw [hPPT, hnorm, div_eq_inv_mul]
  simp_rw [hpt]; simp

/-- Effective-rank upper bound for the normalized projection quadratic expectation
(`arxiv.tex:612-635`). -/
theorem integral_haarProjection_normalized_quadForm_le {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.L2Operator in
    ∫ Q, (if (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v = 0 then 0
      else (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
        ⟪(haarProjectionMatrix d r hr Q).toEuclideanLin
            ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v),
          S.toEuclideanLin ((haarProjectionMatrix d r hr Q).toEuclideanLin
            ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v))⟫_ℝ)
      ∂ProbabilityTheory.haarOrthogonalMeasure d ≤ ellParam r S * ‖S‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hite (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      (if (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v = 0 then (0 : ℝ)
        else (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
          ⟪(haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v),
            S.toEuclideanLin ((haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v))⟫_ℝ) =
        (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
          ⟪(haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v),
            S.toEuclideanLin ((haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v))⟫_ℝ := by
    by_cases h0 : (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v = 0 <;> simp [h0]
  simp_rw [hite]
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inv_zero, inner_zero_left, mul_zero, integral_zero]
    exact mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_ellParam hr1 hr hS hS0))
      (norm_nonneg S)
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hquad_le : ⟪v, S.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 ≤ ‖S‖ := by
      have hle : ⟪v, S.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * (‖S‖ * ‖v‖) :=
        (real_inner_le_norm v (S.toEuclideanLin v)).trans
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S v) (norm_nonneg v))
      rw [div_le_iff₀ (sq_pos_of_pos hv_pos)]
      linarith [show ‖v‖ * (‖S‖ * ‖v‖) = ‖S‖ * ‖v‖ ^ 2 by ring]
    rcases eq_or_lt_of_le hr with rfl | hr_lt
    · rw [prop_secondterm_self hr1 S hv, ellParam_self, one_mul]; exact hquad_le
    · have hd2 : 2 ≤ d := by omega
      rw [prop_secondterm hd2 hr1 hr S hv, ← coeff_norm_add_coeff_trace_eq_ellParam_mul hd2 hr1 hr
        hS hS0]
      have hcoeff_nn : 0 ≤ (d : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((d : ℝ) - 1)) := by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr_ge))
          (mul_nonneg (by positivity) (by linarith))
      linarith [mul_le_mul_of_nonneg_left hquad_le hcoeff_nn]

/-- Almost-everywhere isometric property `Pᵀ * P = (d / r) • 1` under `haarSubspaceMeasure`. -/
theorem ae_transpose_mul_self_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    ∀ᵐ P ∂haarSubspaceMeasure d r hr, Pᵀ * P = ((d : ℝ) / (r : ℝ)) • 1 := by
  have hclosed : IsClosed {P : Matrix (Fin d) (Fin r) ℝ | Pᵀ * P = ((d : ℝ) / (r : ℝ)) • 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  rw [haarSubspaceMeasure_def,
    ae_map_iff (measurable_haarProjectionMatrix d r hr).aemeasurable hclosed.measurableSet]
  exact ae_of_all _ fun Q ↦ haarProjectionMatrix_transpose_mul_self hr hr1 Q

/-- Almost-everywhere isometric property `P(ω)ᵀ * P(ω) = (d / r) • 1` for any random matrix `P`
with law `haarSubspaceMeasure d r hr`. -/
theorem ae_transpose_mul_self_of_hasLaw {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hr1 : 1 ≤ r) (hr : r ≤ d) {P : Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP : ProbabilityTheory.HasLaw P (haarSubspaceMeasure d r hr) μ) :
    ∀ᵐ ω ∂μ, (P ω)ᵀ * P ω = ((d : ℝ) / (r : ℝ)) • 1 := by
  have hae : ∀ᵐ M ∂μ.map P, Mᵀ * M = ((d : ℝ) / (r : ℝ)) • 1 := by
    rw [hP.map_eq]
    exact ae_transpose_mul_self_haarSubspaceMeasure hr1 hr
  exact ae_of_ae_map hP.aemeasurable hae

/-- Probability lower bound `μ ≤ (haarSubspaceMeasure d r hr).real {(1/2) ‖v‖^2 ≤ ‖Pᵀ v‖^2}`. -/
theorem haarSubspaceMeasure_real_half_norm_sq_ge {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    muConst d r ≤ (haarSubspaceMeasure d r hr).real
      {P | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖Pᵀ.toEuclideanLin v‖ ^ 2} := by
  have hmeas : MeasurableSet
      {P : Matrix (Fin d) (Fin r) ℝ | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖Pᵀ.toEuclideanLin v‖ ^ 2} :=
    measurableSet_le measurable_const
      ((measurable_matrix_toEuclideanLin (measurable_matrix_transpose measurable_id)
        measurable_const).norm.pow_const 2)
  rw [haarSubspaceMeasure_def, Measure.real,
    Measure.map_apply (measurable_haarProjectionMatrix d r hr) hmeas]
  exact haarOrthogonal_real_half_norm_sq_ge hr1 hr v

/-- Expected projected norm `∫ P, ‖Pᵀ v‖ ∂haarSubspaceMeasure = τ * ‖v‖`. -/
theorem integral_norm_transpose_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ P, ‖Pᵀ.toEuclideanLin v‖ ∂haarSubspaceMeasure d r hr = tauConst d r * ‖v‖ := by
  have hmeas : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦ ‖Pᵀ.toEuclideanLin v‖) :=
    (measurable_matrix_toEuclideanLin (measurable_matrix_transpose measurable_id)
      measurable_const).norm
  rw [haarSubspaceMeasure_def,
    integral_map (measurable_haarProjectionMatrix d r hr).aemeasurable hmeas.aestronglyMeasurable,
    integral_norm_haarProjection_transpose_mulVec hr1 hr v]

/-- Integrability of `P ↦ rsNSGDDir P v` under `haarSubspaceMeasure`. -/
theorem integrable_rsNSGDDir_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun P ↦ rsNSGDDir P v) (haarSubspaceMeasure d r hr) := by
  have hm : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦ rsNSGDDir P v) :=
    measurable_rsNSGDDir (P := fun P ↦ P) measurable_id measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt ((d : ℝ) / (r : ℝ))) ?_
  exact (ae_transpose_mul_self_haarSubspaceMeasure hr1 hr).mono fun P hP ↦
    norm_rsNSGDDir_le_of_transpose_mul_self hP v

/-- Expected normalized direction `∫ P, rsNSGDDir P v ∂haarSubspaceMeasure = τ • (‖v‖⁻¹ • v)`
for `v ≠ 0` (`prop:tau`). -/
theorem integral_rsNSGDDir_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∫ P, rsNSGDDir P v ∂haarSubspaceMeasure d r hr = tauConst d r • (‖v‖⁻¹ • v) := by
  have hm : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦ rsNSGDDir P v) :=
    measurable_rsNSGDDir (P := fun P ↦ P) measurable_id measurable_const
  rw [haarSubspaceMeasure_def,
    integral_map (measurable_haarProjectionMatrix d r hr).aemeasurable hm.aestronglyMeasurable]
  simp_rw [rsNSGDDir_eq_inv_norm_smul]
  exact (prop_tau hr1 hr hv).2.2.2.2

/-- Alignment lower bound `∫ P, ⟪u, rsNSGDDir P v⟫_ℝ ∂haarSubspaceMeasure ≥ τ (‖u‖ - 2 ‖v - u‖)`
valid for all `u, v` including `v = 0` (`arxiv.tex:2468-2523`). -/
theorem integral_inner_rsNSGDDir_ge_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (u v : EuclideanSpace ℝ (Fin d)) :
    tauConst d r * (‖u‖ - 2 * ‖v - u‖) ≤
      ∫ P, ⟪u, rsNSGDDir P v⟫_ℝ ∂haarSubspaceMeasure d r hr := by
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  by_cases hv : v = 0
  · subst hv
    simp only [rsNSGDDir_zero_right, inner_zero_right, integral_zero, zero_sub, norm_neg]
    have : ‖u‖ - 2 * ‖u‖ = -‖u‖ := by ring
    rw [this]
    nlinarith [norm_nonneg u]
  · have hcomm := (innerSL ℝ u).integral_comp_comm
      (integrable_rsNSGDDir_haarSubspaceMeasure hr1 hr v)
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, integral_rsNSGDDir_haarSubspaceMeasure hr1 hr hv, inner_smul_right,
      inner_smul_right, ← div_eq_inv_mul, norm_sub_rev v u]
    exact mul_le_mul_of_nonneg_left (inner_div_norm_ge_norm_sub_two_mul hv) htau_pos.le

/-- Effective-rank upper bound `∫ P, ⟪G(P, v), S G(P, v)⟫ ∂haarSubspaceMeasure ≤ ℓ(S) ‖S‖`
(`arxiv.tex:2385-2396, 3190-3197`). -/
theorem integral_quadForm_rsNSGDDir_le_haarSubspaceMeasure {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.L2Operator in
    ∫ P, ⟪rsNSGDDir P v, S.toEuclideanLin (rsNSGDDir P v)⟫_ℝ ∂haarSubspaceMeasure d r hr ≤
      ellParam r S * ‖S‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hG_meas : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦ rsNSGDDir P v) :=
    measurable_rsNSGDDir (P := fun P ↦ P) measurable_id measurable_const
  have hquad_meas : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦
      ⟪rsNSGDDir P v, S.toEuclideanLin (rsNSGDDir P v)⟫_ℝ) :=
    continuous_inner.measurable.comp
      (hG_meas.prodMk (measurable_matrix_toEuclideanLin measurable_const hG_meas))
  rw [haarSubspaceMeasure_def,
    integral_map (measurable_haarProjectionMatrix d r hr).aemeasurable
      hquad_meas.aestronglyMeasurable]
  have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      ⟪rsNSGDDir (haarProjectionMatrix d r hr Q) v,
          S.toEuclideanLin (rsNSGDDir (haarProjectionMatrix d r hr Q) v)⟫_ℝ =
        if (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v = 0 then 0
        else (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2)⁻¹ *
          ⟪(haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v),
            S.toEuclideanLin ((haarProjectionMatrix d r hr Q).toEuclideanLin
              ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v))⟫_ℝ := by
    rw [quadForm_rsNSGDDir_eq]
    by_cases h0 : (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v = 0 <;> simp [h0]
  simp_rw [hpt]
  exact integral_haarProjection_normalized_quadForm_le hr1 hr hS hS0 v

end SecondTermAndTransfers

/-! ### 3. Sequential Disintegration and Martingale Concentration -/

section SequentialMartingale

/-- Finite-prefix tuple `(Z 0 ω, ..., Z (k - 1) ω)` of a discrete-time process `Z : ℕ → Ω → α`. -/
def prefixTuple {Ω α : Type*} (Z : ℕ → Ω → α) (k : ℕ) (ω : Ω) : Fin k → α :=
  fun i ↦ Z i.1 ω

@[simp, grind =]
theorem prefixTuple_apply {Ω α : Type*} (Z : ℕ → Ω → α) (k : ℕ) (ω : Ω) (i : Fin k) :
    prefixTuple Z k ω i = Z i.1 ω := by
  rfl

/-- Prefix restriction `(h 0, ..., h (k - 1))` of a tuple `h : Fin t → α` for `k ≤ t`. -/
def takePrefix {α : Type*} {k t : ℕ} (hkt : k ≤ t) (h : Fin t → α) : Fin k → α :=
  fun i ↦ h ⟨i.1, i.2.trans_le hkt⟩

@[simp]
theorem takePrefix_prefixTuple {Ω α : Type*} (Z : ℕ → Ω → α) {k t : ℕ} (hkt : k ≤ t) (ω : Ω) :
    takePrefix hkt (prefixTuple Z t ω) = prefixTuple Z k ω := by
  rfl

/-- Measurability of `takePrefix hkt`. -/
theorem measurable_takePrefix {α : Type*} [MeasurableSpace α] {k t : ℕ} (hkt : k ≤ t) :
    Measurable (takePrefix (α := α) hkt) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2.trans_le hkt⟩ : Fin t)

/-- Measurability of `prefixTuple Z k`. -/
theorem measurable_prefixTuple {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Z : ℕ → Ω → α} (hZ : ∀ k, Measurable (Z k)) (k : ℕ) :
    Measurable (prefixTuple Z k) :=
  measurable_pi_iff.mpr fun i ↦ hZ i.1

/-- Independence between `prefixTuple Z k` and `Z k` for a mutually independent sequence `Z`. -/
theorem indepFun_prefixTuple_step {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Z : ℕ → Ω → α} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_meas : ∀ k, Measurable (Z k)) (k : ℕ) :
    ProbabilityTheory.IndepFun (prefixTuple Z k) (Z k) P := by
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hfin := hZ_indep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj hZ_meas
  let φ : (Finset.range k → α) → (Fin k → α) :=
    fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  let ψ : (({k} : Finset ℕ) → α) → α :=
    fun g ↦ g ⟨k, Finset.mem_singleton_self k⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range k)
  have hψ : Measurable ψ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  exact hfin.comp hφ hψ

/-- Joint law `(P.map (prefixTuple Z k)).prod (ν k)` of `(prefixTuple Z k, Z k)`. -/
theorem hasLaw_prefixTuple_prod_step {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ν : ℕ → Measure α}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) (ν k) P) (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ (prefixTuple Z k ω, Z k ω))
      ((P.map (prefixTuple Z k)).prod (ν k)) P := by
  have hp_meas := measurable_prefixTuple hZ_meas k
  have hindep := indepFun_prefixTuple_step hZ_indep hZ_meas k
  refine ⟨(hp_meas.prodMk (hZ_meas k)).aemeasurable, ?_⟩
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hp_meas.aemeasurable (hZ_meas k).aemeasurable).mp hindep, (hZ_law k).map_eq]

/-- Fubini disintegration of a single step `f (prefixTuple Z k ω) (Z k ω)`. -/
theorem integral_step_eq_integral_prefix {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ν : ℕ → Measure α}
    [∀ k, IsProbabilityMeasure (ν k)]
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) (ν k) P) (k : ℕ)
    {f : (Fin k → α) → α → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_int : Integrable (fun ω ↦ f (prefixTuple Z k ω) (Z k ω)) P) :
    ∫ ω, f (prefixTuple Z k ω) (Z k ω) ∂P =
      ∫ ω, (∫ z, f (prefixTuple Z k ω) z ∂ν k) ∂P := by
  have hlaw := hasLaw_prefixTuple_prod_step hZ_meas hZ_indep hZ_law k
  have hp_meas := measurable_prefixTuple hZ_meas k
  have hf_prod_int : Integrable (Function.uncurry f) ((P.map (prefixTuple Z k)).prod (ν k)) := by
    rw [← hlaw.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hlaw.aemeasurable).mpr hf_int
  have hswap : StronglyMeasurable (Function.uncurry fun z (h : Fin k → α) ↦ f h z) :=
    (hf_meas.comp measurable_swap).stronglyMeasurable
  have hslice_meas : StronglyMeasurable (fun h : Fin k → α ↦ ∫ z, f h z ∂ν k) :=
    hswap.integral_prod_left
  calc ∫ ω, f (prefixTuple Z k ω) (Z k ω) ∂P
      = ∫ p, Function.uncurry f p ∂((P.map (prefixTuple Z k)).prod (ν k)) := by
        simpa [Function.comp] using (hlaw.integral_comp hf_meas.aestronglyMeasurable)
    _ = ∫ h, (∫ z, f h z ∂ν k) ∂(P.map (prefixTuple Z k)) :=
        integral_prod (Function.uncurry f) hf_prod_int
    _ = ∫ ω, (∫ z, f (prefixTuple Z k ω) z ∂ν k) ∂P :=
        integral_map hp_meas.aemeasurable hslice_meas.aestronglyMeasurable

/-- Multiplicative exponential supermartingale tail bound: if each step log-factor `X k h z`
satisfies `∫ z, exp (X k h z) ∂ν k ≤ 1` for every prefix `h`, then
`P.real {ω | c ≤ ∑_{k < T} X k (prefixTuple Z k ω) (Z k ω)} ≤ exp (-c)`. -/
theorem measureReal_sum_ge_le_exp_neg_of_step_mgf {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ν : ℕ → Measure α}
    [∀ k, IsProbabilityMeasure (ν k)]
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) (ν k) P) (T : ℕ)
    (X : ∀ k : ℕ, (Fin k → α) → α → ℝ)
    (hX_meas : ∀ k < T, Measurable (Function.uncurry (X k)))
    (hX_mgf : ∀ k < T, ∀ h : Fin k → α,
      Integrable (fun z ↦ Real.exp (X k h z)) (ν k) ∧
        ∫ z, Real.exp (X k h z) ∂ν k ≤ 1)
    (c : ℝ) :
    P.real {ω | c ≤ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)} ≤
      Real.exp (-c) := by
  have hlintegral : ∀ t ≤ T,
      ∫⁻ ω, (∏ k ∈ Finset.range t,
        ENNReal.ofReal (Real.exp (X k (prefixTuple Z k ω) (Z k ω)))) ∂P ≤ 1 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        let G : (Fin t → α) → ℝ≥0∞ := fun h ↦
          ∏ i : Fin t, ENNReal.ofReal (Real.exp (X i.1 (takePrefix i.2.le h) (h i)))
        have hG_meas : Measurable G := by
          refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
          exact ((hX_meas i.1 (i.2.trans ht_lt)).comp
            ((measurable_takePrefix i.2.le).prodMk (measurable_pi_apply i))).exp.ennreal_ofReal
        have hG_eq (ω : Ω) : G (prefixTuple Z t ω) =
            ∏ k ∈ Finset.range t,
              ENNReal.ofReal (Real.exp (X k (prefixTuple Z k ω) (Z k ω))) := by
          simpa only [G, takePrefix_prefixTuple, prefixTuple_apply] using
            (Fin.prod_univ_eq_prod_range
              (fun k ↦ ENNReal.ofReal (Real.exp (X k (prefixTuple Z k ω) (Z k ω)))) t)
        let W : (Fin t → α) × α → ℝ≥0∞ :=
          fun p ↦ G p.1 * ENNReal.ofReal (Real.exp (X t p.1 p.2))
        have hW_meas : Measurable W :=
          (hG_meas.comp measurable_fst).mul ((hX_meas t ht_lt).exp.ennreal_ofReal)
        have hlaw := hasLaw_prefixTuple_prod_step hZ_meas hZ_indep hZ_law t
        have hp_meas := measurable_prefixTuple hZ_meas t
        have hstep_le (h : Fin t → α) :
            ∫⁻ z, ENNReal.ofReal (Real.exp (X t h z)) ∂ν t ≤ 1 := by
          obtain ⟨hint, hle⟩ := hX_mgf t ht_lt h
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_one.mpr hle
        have hprod_eq (ω : Ω) :
            (∏ k ∈ Finset.range (t + 1),
              ENNReal.ofReal (Real.exp (X k (prefixTuple Z k ω) (Z k ω)))) =
              W (prefixTuple Z t ω, Z t ω) := by
          rw [Finset.prod_range_succ, ← hG_eq ω]
        simp_rw [hprod_eq]
        have hmap_eq : ∫⁻ ω, W (prefixTuple Z t ω, Z t ω) ∂P =
            ∫⁻ p, W p ∂((P.map (prefixTuple Z t)).prod (ν t)) := by
          rw [← hlaw.map_eq, lintegral_map hW_meas (hp_meas.prodMk (hZ_meas t))]
        rw [hmap_eq, lintegral_prod W hW_meas.aemeasurable]
        have hinner_le (h : Fin t → α) :
            ∫⁻ z, W (h, z) ∂ν t ≤ G h := by
          have hXm : Measurable (fun z : α ↦ ENNReal.ofReal (Real.exp (X t h z))) :=
            ((hX_meas t ht_lt).comp (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal
          change ∫⁻ z, G h * ENNReal.ofReal (Real.exp (X t h z)) ∂ν t ≤ G h
          rw [lintegral_const_mul (G h) hXm]
          calc G h * ∫⁻ z, ENNReal.ofReal (Real.exp (X t h z)) ∂ν t
              ≤ G h * 1 := by gcongr; exact hstep_le h
            _ = G h := mul_one (G h)
        calc ∫⁻ h, (∫⁻ z, W (h, z) ∂ν t) ∂(P.map (prefixTuple Z t))
            ≤ ∫⁻ h, G h ∂(P.map (prefixTuple Z t)) := lintegral_mono hinner_le
          _ = ∫⁻ ω, G (prefixTuple Z t ω) ∂P := lintegral_map hG_meas hp_meas
          _ ≤ 1 := by simp_rw [hG_eq]; exact ih ht_lt.le
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum (Finset.range T) fun k hk ↦ ?_
    exact (hX_meas k (Finset.mem_range.mp hk)).comp
      ((measurable_prefixTuple hZ_meas k).prodMk (hZ_meas k))
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (S ω))
  have hF_eq (ω : Ω) : F ω =
      ∏ k ∈ Finset.range T, ENNReal.ofReal (Real.exp (X k (prefixTuple Z k ω) (Z k ω))) := by
    dsimp only [F, S]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hS_meas.exp.ennreal_ofReal
    (ENNReal.ofReal (Real.exp c))
  have hF_le : ∫⁻ ω, F ω ∂P ≤ 1 := by
    simp_rw [hF_eq]
    exact hlintegral T le_rfl
  have hsub : {ω | c ≤ S ω} ⊆ {ω | ENNReal.ofReal (Real.exp c) ≤ F ω} := fun ω hω ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  have hle1 : ENNReal.ofReal (Real.exp c) * P {ω | c ≤ S ω} ≤ 1 := by
    calc ENNReal.ofReal (Real.exp c) * P {ω | c ≤ S ω}
        ≤ ENNReal.ofReal (Real.exp c) * P {ω | ENNReal.ofReal (Real.exp c) ≤ F ω} := by
          gcongr
      _ ≤ 1 := hmarkov.trans hF_le
  have hreal : Real.exp c * P.real {ω | c ≤ S ω} ≤ 1 := by
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos c).le, ← Measure.real] at htr
  calc P.real {ω | c ≤ S ω}
      = Real.exp (-c) * (Real.exp c * P.real {ω | c ≤ S ω}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c) * 1 := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = Real.exp (-c) := mul_one _

/-- Sequential Hoeffding martingale concentration (`arxiv.tex:2850-2867, 3319-3327`): if for each
`k < T` and prefix `h`, `Y k h z ∈ [a k h, b k h]` `ν k`-almost everywhere, then with probability
at least `1 - δ`, the centered sum is bounded by `(3/4) λ ∑ (b_k - a_k)^2 + (1/λ) log(1/δ)`. -/
theorem measureReal_sum_centered_le_of_step_mem_Icc {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ν : ℕ → Measure α}
    [∀ k, IsProbabilityMeasure (ν k)]
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) (ν k) P) (T : ℕ)
    (Y : ∀ k : ℕ, (Fin k → α) → α → ℝ)
    (a b : ∀ k : ℕ, (Fin k → α) → ℝ)
    (hY_meas : ∀ k < T, Measurable (Function.uncurry (Y k)))
    (ha_meas : ∀ k < T, Measurable (a k))
    (hb_meas : ∀ k < T, Measurable (b k))
    (hab : ∀ k < T, ∀ h : Fin k → α, a k h ≤ b k h)
    (hY_mem : ∀ k < T, ∀ h : Fin k → α, ∀ᵐ z ∂ν k, Y k h z ∈ Set.Icc (a k h) (b k h))
    {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) :
    1 - δ ≤ P.real {ω |
      ∑ k ∈ Finset.range T,
          (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂ν k) ≤
        (3 / 4 : ℝ) * lam *
            ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
          (1 / lam) * Real.log (1 / δ)} := by
  let X : ∀ k : ℕ, (Fin k → α) → α → ℝ := fun k h z ↦
    lam * (Y k h z - ∫ w, Y k h w ∂ν k) - (3 / 4 : ℝ) * lam ^ 2 * (b k h - a k h) ^ 2
  have hX_meas : ∀ k < T, Measurable (Function.uncurry (X k)) := fun k hk ↦ by
    have hswap : StronglyMeasurable (Function.uncurry fun w (h : Fin k → α) ↦ Y k h w) :=
      ((hY_meas k hk).comp measurable_swap).stronglyMeasurable
    have hmean_meas : Measurable (fun h : Fin k → α ↦ ∫ w, Y k h w ∂ν k) :=
      hswap.integral_prod_left.measurable
    have hdiff : Measurable (fun p : (Fin k → α) × α ↦ Y k p.1 p.2 - ∫ w, Y k p.1 w ∂ν k) :=
      (hY_meas k hk).sub (hmean_meas.comp measurable_fst)
    have hsq : Measurable (fun p : (Fin k → α) × α ↦
        (3 / 4 : ℝ) * lam ^ 2 * (b k p.1 - a k p.1) ^ 2) :=
      measurable_const.mul (((hb_meas k hk).sub (ha_meas k hk)).comp measurable_fst |>.pow_const 2)
    exact (measurable_const.mul hdiff).sub hsq
  have hX_mgf : ∀ k < T, ∀ h : Fin k → α,
      Integrable (fun z ↦ Real.exp (X k h z)) (ν k) ∧
        ∫ z, Real.exp (X k h z) ∂ν k ≤ 1 := fun k hk h ↦ by
    have hYm : Measurable (Y k h) := (hY_meas k hk).comp (measurable_const.prodMk measurable_id)
    have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := ν k) hYm.aemeasurable
      (hY_mem k hk h)
    have hint0 := hsubG.integrable_exp_mul lam
    have hmgf0 := hsubG.mgf_le lam
    rw [ProbabilityTheory.mgf] at hmgf0
    dsimp only at hmgf0
    let c : ℝ := -(3 / 4 : ℝ) * lam ^ 2 * (b k h - a k h) ^ 2
    have hrew (z : α) : Real.exp (X k h z) =
        Real.exp c * Real.exp (lam * (Y k h z - ∫ w, Y k h w ∂ν k)) := by
      rw [← Real.exp_add]
      dsimp only [X, c]
      ring_nf
    simp_rw [hrew]
    refine ⟨hint0.const_mul (Real.exp c), ?_⟩
    rw [integral_const_mul]
    have hnnnorm_sq : ((((‖b k h - a k h‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) * lam ^ 2 / 2) =
        (1 / 8 : ℝ) * lam ^ 2 * (b k h - a k h) ^ 2 := by
      push_cast
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hab k hk h))]
      ring
    calc Real.exp c * ∫ z, Real.exp (lam * (Y k h z - ∫ w, Y k h w ∂ν k)) ∂ν k
        ≤ Real.exp c * Real.exp ((((‖b k h - a k h‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hmgf0 (Real.exp_pos c).le
      _ = Real.exp (c + (1 / 8 : ℝ) * lam ^ 2 * (b k h - a k h) ^ 2) := by
          rw [← Real.exp_add, hnnnorm_sq]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          dsimp only [c]
          nlinarith [sq_nonneg (lam * (b k h - a k h))]
  let Ssum : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)
  have hS_meas : Measurable Ssum := by
    refine Finset.measurable_sum (Finset.range T) fun k hk ↦ ?_
    exact (hX_meas k (Finset.mem_range.mp hk)).comp
      ((measurable_prefixTuple hZ_meas k).prodMk (hZ_meas k))
  let bad : Set Ω := {ω | Real.log (1 / δ) < Ssum ω}
  have hbad_meas : MeasurableSet bad := measurableSet_lt measurable_const hS_meas
  have hbad_le : P.real bad ≤ δ := by
    have h1 := measureReal_sum_ge_le_exp_neg_of_step_mgf hZ_meas hZ_indep hZ_law T X hX_meas
      hX_mgf (Real.log (1 / δ))
    have hsub : bad ⊆ {ω | Real.log (1 / δ) ≤ Ssum ω} := fun _ (h : Real.log (1 / δ) < Ssum _) ↦
      h.le
    calc P.real bad ≤ P.real {ω | Real.log (1 / δ) ≤ Ssum ω} := measureReal_mono hsub
      _ ≤ Real.exp (-Real.log (1 / δ)) := h1
      _ = δ := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hcompl_sub : badᶜ ⊆ {ω |
      ∑ k ∈ Finset.range T,
          (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂ν k) ≤
        (3 / 4 : ℝ) * lam *
            ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
          (1 / lam) * Real.log (1 / δ)} := by
    intro ω hω
    simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    have hsum_expand : Ssum ω =
        lam * (∑ k ∈ Finset.range T,
            (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂ν k)) -
          (3 / 4 : ℝ) * lam ^ 2 *
            ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 := by
      dsimp only [Ssum, X]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_expand] at hω
    have hmul : lam * (∑ k ∈ Finset.range T,
          (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂ν k)) ≤
        lam * ((3 / 4 : ℝ) * lam *
          ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
            (1 / lam) * Real.log (1 / δ)) := by
      have hrhs : lam * ((3 / 4 : ℝ) * lam *
            ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
              (1 / lam) * Real.log (1 / δ)) =
          (3 / 4 : ℝ) * lam ^ 2 *
            ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
              Real.log (1 / δ) := by
        field_simp [hlam.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hlam
  calc 1 - δ ≤ 1 - P.real bad := sub_le_sub_left hbad_le 1
    _ = P.real badᶜ := by rw [measureReal_compl hbad_meas, probReal_univ]
    _ ≤ _ := measureReal_mono hcompl_sub

/-- Product law `(haarSubspaceMeasure d r hr).prod (Measure.pi fun _ ↦ D)` for a single step
`(Pseq k ω, fun j ↦ xiSeq k j ω)`. -/
theorem hasLaw_step_haar_minibatch {d r BBar : ℕ} (hr : r ≤ d) {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure Ξ}
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} {xiSeq : ℕ → Fin BBar → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P) (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω))
      ((haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)) P := by
  have hbatch_meas : Measurable (fun ω (j : Fin BBar) ↦ xiSeq k j ω) :=
    measurable_pi_iff.mpr fun j ↦ hxi_meas k j
  have hbatch_map : P.map (fun ω (j : Fin BBar) ↦ xiSeq k j ω) =
      Measure.pi fun _ : Fin BBar ↦ D := by
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      (hxi_meas k j).aemeasurable).mp (hxi_indep k)]
    exact congrArg Measure.pi (funext fun j ↦ (hxi_law k j).map_eq)
  refine ⟨((hP_meas k).prodMk hbatch_meas).aemeasurable, ?_⟩
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (hP_meas k).aemeasurable hbatch_meas.aemeasurable).mp (hPxi_indep k),
    (hP_law k).map_eq, hbatch_map]

/-- Deterministic functional expressing `rsIter ... k` directly on a `k`-step prefix tuple. -/
def rsIterPrefix {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, (Fin k → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x0
  | k + 1 => fun h ↦
    let xk := rsIterPrefix x0 etaBar phi gradf k (fun i ↦ h i.castSucc)
    let Pk := (h (Fin.last k)).1
    let batch := (h (Fin.last k)).2
    let gBar : EuclideanSpace ℝ (Fin d) :=
      ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf xk (batch j)
    let uk : EuclideanSpace ℝ (Fin r) := Pkᵀ.toEuclideanLin gBar
    xk - (etaBar * phi uk) • Pk.toEuclideanLin uk

/-- `rsIterPrefix ... k` evaluated on `prefixTuple` equals `rsIter ... k`. -/
theorem rsIterPrefix_prefixTuple_eq {d r BBar : ℕ} {Ω Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ)
    (xiSeq : ℕ → Fin BBar → Ω → Ξ) (k : ℕ) (ω : Ω) :
    rsIterPrefix x0 etaBar phi gradf k
        (prefixTuple (fun m ω' ↦ (Pseq m ω', fun j ↦ xiSeq m j ω')) k ω) =
      rsIter x0 etaBar phi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k := by
  induction k with
  | zero => rw [rsIterPrefix, rsIter_zero]
  | succ k ih =>
      let Z : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) :=
        fun m ω' ↦ (Pseq m ω', fun j ↦ xiSeq m j ω')
      have hcast : (fun i : Fin k ↦ prefixTuple Z (k + 1) ω i.castSucc) = prefixTuple Z k ω := by
        ext i <;> rfl
      change rsIterPrefix x0 etaBar phi gradf (k + 1) (prefixTuple Z (k + 1) ω) = _
      rw [rsIterPrefix, rsIter_succ]
      dsimp only
      rw [hcast, ih]
      simp only [Z, prefixTuple_apply, Fin.val_last]

/-- Measurability of `rsIterPrefix ... k`. -/
theorem measurable_rsIterPrefix {d r BBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    {phi : EuclideanSpace ℝ (Fin r) → ℝ} (hphi : Measurable phi)
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgradf : Measurable (Function.uncurry gradf)) (k : ℕ) :
    Measurable (rsIterPrefix (r := r) (BBar := BBar) x0 etaBar phi gradf k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hx : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
          rsIterPrefix x0 etaBar phi gradf k (fun i ↦ h i.castSucc)) :=
        ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
      have hP : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
          (h (Fin.last k)).1) :=
        measurable_fst.comp (measurable_pi_apply (Fin.last k))
      have hb (j : Fin BBar) :
          Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
            (h (Fin.last k)).2 j) :=
        (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply (Fin.last k)))
      have hsum : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
          ∑ j : Fin BBar,
            gradf (rsIterPrefix x0 etaBar phi gradf k (fun i ↦ h i.castSucc))
              ((h (Fin.last k)).2 j)) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ hgradf.comp (hx.prodMk (hb j))
      have hgBar : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
          ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar,
            gradf (rsIterPrefix x0 etaBar phi gradf k (fun i ↦ h i.castSucc))
              ((h (Fin.last k)).2 j)) :=
        hsum.const_smul ((BBar : ℝ)⁻¹)
      have hu := measurable_matrix_toEuclideanLin (measurable_matrix_transpose hP) hgBar
      exact hx.sub ((measurable_const.mul (hphi.comp hu)).smul
        (measurable_matrix_toEuclideanLin hP hu))

/-- Deterministic functional expressing `rsNGDIter ... k` directly on a `k`-step matrix prefix. -/
def rsNGDIterPrefix {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ) :
    ∀ k : ℕ, (Fin k → Matrix (Fin d) (Fin r) ℝ) → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x0
  | k + 1 => fun h ↦
    let xk := rsNGDIterPrefix gradF x0 etaBar k (fun i ↦ h i.castSucc)
    xk - etaBar • rsNSGDDir (h (Fin.last k)) (gradF xk)

/-- `rsNGDIterPrefix ... k` evaluated on `prefixTuple Pseq k ω` equals `rsNGDIter ... k`. -/
theorem rsNGDIterPrefix_prefixTuple_eq {d r : ℕ} {Ω : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ) (k : ℕ) (ω : Ω) :
    rsNGDIterPrefix gradF x0 etaBar k (prefixTuple Pseq k ω) =
      rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k := by
  induction k with
  | zero => rw [rsNGDIterPrefix, rsNGDIter_zero]
  | succ k ih =>
      have hcast : (fun i : Fin k ↦ prefixTuple Pseq (k + 1) ω i.castSucc) =
          prefixTuple Pseq k ω := by
        ext i; rfl
      rw [rsNGDIterPrefix, rsNGDIter_succ_eq]
      dsimp only
      rw [hcast, ih, prefixTuple_apply, Fin.val_last]

/-- Measurability of `rsNGDIterPrefix ... k`. -/
theorem measurable_rsNGDIterPrefix {d r : ℕ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradF : Measurable gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ) (k : ℕ) :
    Measurable (rsNGDIterPrefix (r := r) gradF x0 etaBar k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hx : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ ↦
          rsNGDIterPrefix gradF x0 etaBar k (fun i ↦ h i.castSucc)) :=
        ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
      have hP : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ ↦ h (Fin.last k)) :=
        measurable_pi_apply (Fin.last k)
      have hgx : Measurable (fun h : Fin (k + 1) → Matrix (Fin d) (Fin r) ℝ ↦
          gradF (rsNGDIterPrefix gradF x0 etaBar k (fun i ↦ h i.castSucc))) :=
        hgradF.comp hx
      exact hx.sub ((measurable_rsNSGDDir hP hgx).const_smul etaBar)

end SequentialMartingale

end Papers.arxiv_2601_20399

end
