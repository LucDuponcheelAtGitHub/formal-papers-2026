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

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2601_20399.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Distributions.Elliptical
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Haar Random Projection Properties, `τ`, and `μ` Bounds

Wendel's Gamma-ratio bounds, properties (i)–(iv) of the Haar random projection matrix `P`, the
Beta law of `(r / d) * ‖Pᵀ (x / ‖x‖)‖ ^ 2`, alignment identity `prop:tau`, and probability bounds
`1 / 12 ≤ μ ≤ 1` for the formalization of `arXiv:2601.20399v2`.

## Main declarations

- **Wendel's inequality**: `wendel_gamma_add_le`, `wendel_lower_le_gamma_add`,
  `wendel_half_bounds`, `inv_sqrt_two_le_tauConst`.
- **Haar projection properties (i)–(iv)**: `haarSubspaceMeasure_map_mul_left`,
  `haarProjectionMatrix_transpose_mul_self`, `l2_opNorm_haarProjectionMatrix`,
  `norm_haarProjectionMatrix_transpose_mulVec_le`, `integral_haarProjectionMatrix_mul_transpose`.
- **Beta law, `prop:tau`, and `μ` bounds**: `hasLaw_scaled_norm_sq_haarProjection`,
  `ae_haarProjection_transpose_mulVec_ne_zero`, `prop_tau`,
  `integral_norm_haarProjection_transpose_mulVec`, `haarOrthogonal_real_half_norm_sq_ge`,
  `one_twelfth_le_muConst`, `muConst_le_one`.

## Source correspondence

- `arxiv.tex:288-297` (Haar projection properties (i)–(iv))
- `arxiv.tex:489-498`, `arxiv.tex:528-538` (`eq:def_mu`, `1 / 12 ≤ μ ≤ 1`)
- `arxiv.tex:563-588`, `arxiv.tex:1875-2046` (`prop:tau`, `app:prop:tau`)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2601_20399

/-! ### 1. Wendel's Inequality and Lower Bound on `τ` -/

section Wendel

/-- Wendel's upper Gamma-ratio inequality: `Γ(x + s) ≤ x ^ s * Γ(x)` for `x > 0` and
`s ∈ [0, 1]` (`arxiv.tex:1998`). -/
theorem wendel_gamma_add_le {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t) * t ^ (x - 1))
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t) * t ^ x)
  let h : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t) * t ^ (x + s - 1))
  have hf_meas : AEMeasurable f μ :=
    ((Real.measurable_exp.comp measurable_neg).mul
      (measurable_id.pow_const (x - 1))).ennreal_ofReal.aemeasurable
  have hg_meas : AEMeasurable g μ :=
    ((Real.measurable_exp.comp measurable_neg).mul
      (measurable_id.pow_const x)).ennreal_ofReal.aemeasurable
  have hfg : ∀ᵐ t ∂μ, h t = f t ^ (1 - s) * g t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp only [f, g, h]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hs1),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _),
      ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
    have hexp : Real.exp (-t) ^ (1 - s) * Real.exp (-t) ^ s = Real.exp (-t) := by
      rw [← Real.rpow_add (Real.exp_pos _), sub_add_cancel, Real.rpow_one]
    have hpow : t ^ ((x - 1) * (1 - s)) * t ^ (x * s) = t ^ (x + s - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc Real.exp (-t) * t ^ (x + s - 1)
        = (Real.exp (-t) ^ (1 - s) * Real.exp (-t) ^ s) *
            (t ^ ((x - 1) * (1 - s)) * t ^ (x * s)) := by rw [hexp, hpow]
      _ = Real.exp (-t) ^ (1 - s) * t ^ ((x - 1) * (1 - s)) *
            (Real.exp (-t) ^ s * t ^ (x * s)) := by ring
  have hholder := ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas (sub_nonneg.mpr hs1) hs0
    (sub_add_cancel 1 s)
  rw [← lintegral_congr_ae hfg] at hholder
  have hint_f : ∫⁻ t, f t ∂μ = ENNReal.ofReal (Real.Gamma x) := by
    rw [Real.Gamma_eq_integral hx]
    refine (ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hx) ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht; positivity
  have hint_g : ∫⁻ t, g t ∂μ = ENNReal.ofReal (x * Real.Gamma x) := by
    rw [← Real.Gamma_add_one hx.ne', Real.Gamma_eq_integral (add_pos hx one_pos)]
    have heq : (fun t : ℝ ↦ Real.exp (-t) * t ^ (x + 1 - 1)) =
        fun t : ℝ ↦ Real.exp (-t) * t ^ x := by ext t; ring_nf
    rw [heq]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
    · rw [← heq]; exact Real.GammaIntegral_convergent (add_pos hx one_pos)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := ht; positivity
  have hxs : 0 < x + s := add_pos_of_pos_of_nonneg hx hs0
  have hint_h : ∫⁻ t, h t ∂μ = ENNReal.ofReal (Real.Gamma (x + s)) := by
    rw [Real.Gamma_eq_integral hxs]
    refine (ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hxs) ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht; positivity
  rw [hint_h, hint_f, hint_g] at hholder
  have hG_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [ENNReal.ofReal_rpow_of_nonneg hG_pos.le (sub_nonneg.mpr hs1),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hx.le hG_pos.le) hs0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hG_pos.le _)] at hholder
  have hrhs : Real.Gamma x ^ (1 - s) * (x * Real.Gamma x) ^ s = x ^ s * Real.Gamma x := by
    rw [Real.mul_rpow hx.le hG_pos.le]
    calc Real.Gamma x ^ (1 - s) * (x ^ s * Real.Gamma x ^ s)
        = x ^ s * (Real.Gamma x ^ (1 - s) * Real.Gamma x ^ s) := by ring
      _ = x ^ s * Real.Gamma x := by
          rw [← Real.rpow_add hG_pos, sub_add_cancel, Real.rpow_one]
  rw [hrhs] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hx.le s) hG_pos.le)).mp
    hholder

/-- Wendel's lower Gamma-ratio inequality: `(x / (x + s)) ^ (1 - s) * x ^ s * Γ(x) ≤ Γ(x + s)`
for `x > 0` and `0 < s < 1` (`arxiv.tex:1998`). -/
theorem wendel_lower_le_gamma_add {x s : ℝ} (hx : 0 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    (x / (x + s)) ^ (1 - s) * x ^ s * Real.Gamma x ≤ Real.Gamma (x + s) := by
  have hxs : 0 < x + s := add_pos hx hs0
  have hup := wendel_gamma_add_le hxs (sub_nonneg.mpr hs1.le) (by linarith)
  rw [show x + s + (1 - s) = x + 1 by ring, Real.Gamma_add_one hx.ne'] at hup
  have hmul : (x / (x + s)) ^ (1 - s) * x ^ s * (x + s) ^ (1 - s) = x := by
    calc (x / (x + s)) ^ (1 - s) * x ^ s * (x + s) ^ (1 - s)
        = ((x / (x + s)) ^ (1 - s) * (x + s) ^ (1 - s)) * x ^ s := by ring
      _ = ((x / (x + s)) * (x + s)) ^ (1 - s) * x ^ s := by
          rw [← Real.mul_rpow (div_nonneg hx.le hxs.le) hxs.le]
      _ = x ^ (1 - s) * x ^ s := by rw [div_mul_cancel₀ _ hxs.ne']
      _ = x := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hxs (1 - s))
  calc (x / (x + s)) ^ (1 - s) * x ^ s * Real.Gamma x * (x + s) ^ (1 - s)
      = ((x / (x + s)) ^ (1 - s) * x ^ s * (x + s) ^ (1 - s)) * Real.Gamma x := by ring
    _ = x * Real.Gamma x := by rw [hmul]
    _ ≤ (x + s) ^ (1 - s) * Real.Gamma (x + s) := hup
    _ = Real.Gamma (x + s) * (x + s) ^ (1 - s) := mul_comm _ _

/-- Half-integer specialization of Wendel's inequalities (`arxiv.tex:2002-2006`). -/
theorem wendel_half_bounds {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * Real.sqrt (x / (x + 1 / 2)) ≤ Real.Gamma (x + 1 / 2) / Real.Gamma x ∧
      Real.Gamma (x + 1 / 2) / Real.Gamma x ≤ Real.sqrt x := by
  have hG_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hlo := wendel_lower_le_gamma_add hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hhi := wendel_gamma_add_le hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hlo
  rw [← Real.sqrt_eq_rpow] at hhi
  exact ⟨(le_div_iff₀ hG_pos).mpr (by linarith), (div_le_iff₀ hG_pos).mpr hhi⟩

/-- Lower bound `1 / √2 ≤ tauConst d r` for all `1 ≤ r ≤ d` (`arxiv.tex:587, 2008-2044`). -/
theorem inv_sqrt_two_le_tauConst {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    1 / Real.sqrt 2 ≤ tauConst d r := by
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hxr_pos : 0 < (r : ℝ) / 2 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxd_pos : 0 < (d : ℝ) / 2 := by positivity
  obtain ⟨hr_lo, _⟩ := wendel_half_bounds hxr_pos
  obtain ⟨_, hd_hi⟩ := wendel_half_bounds hxd_pos
  have hratio_ge : 1 / 2 ≤ ((r : ℝ) / 2) / ((r : ℝ) / 2 + 1 / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (((r : ℝ) / 2) / ((r : ℝ) / 2 + 1 / 2)) := by
    have h12 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h12]; exact Real.sqrt_le_sqrt hratio_ge
  have hr_gamma :
      (1 / Real.sqrt 2) * Real.sqrt ((r : ℝ) / 2) ≤
        Real.Gamma (((r : ℝ) + 1) / 2) / Real.Gamma ((r : ℝ) / 2) := by
    rw [← show (r : ℝ) / 2 + 1 / 2 = ((r : ℝ) + 1) / 2 by ring]
    calc (1 / Real.sqrt 2) * Real.sqrt ((r : ℝ) / 2)
        = Real.sqrt ((r : ℝ) / 2) * (1 / Real.sqrt 2) := mul_comm _ _
      _ ≤ Real.sqrt ((r : ℝ) / 2) * Real.sqrt (((r : ℝ) / 2) / ((r : ℝ) / 2 + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg _)
      _ ≤ Real.Gamma ((r : ℝ) / 2 + 1 / 2) / Real.Gamma ((r : ℝ) / 2) := hr_lo
  have hGd_pos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hd_gamma :
      1 / Real.sqrt ((d : ℝ) / 2) ≤
        Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring] at hd_hi
    have hle := (div_le_iff₀ (Real.Gamma_pos_of_pos hxd_pos)).mp hd_hi
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hxd_pos) hGd_pos, one_mul, mul_comm]; exact hle
  have hsqrt_dr :
      Real.sqrt ((d : ℝ) / (r : ℝ)) = Real.sqrt ((d : ℝ) / 2) / Real.sqrt ((r : ℝ) / 2) := by
    rw [← Real.sqrt_div hxd_pos.le]; congr 1; field_simp
  rw [tauConst_def, show
      Real.sqrt ((d : ℝ) / (r : ℝ)) *
          (Real.Gamma (((r : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) / 2)) /
          (Real.Gamma ((r : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) =
        Real.sqrt ((d : ℝ) / (r : ℝ)) *
          (Real.Gamma (((r : ℝ) + 1) / 2) / Real.Gamma ((r : ℝ) / 2)) *
          (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) by ring, hsqrt_dr]
  have h1 : 0 ≤ Real.sqrt ((d : ℝ) / 2) / Real.sqrt ((r : ℝ) / 2) := by positivity
  have h2 : 0 ≤ (1 / Real.sqrt 2) * Real.sqrt ((r : ℝ) / 2) := by positivity
  have h3 : 0 ≤ 1 / Real.sqrt ((d : ℝ) / 2) := by positivity
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hr_gamma h1) hd_gamma h3
    (mul_nonneg h1 (le_trans h2 hr_gamma))
  have hcancel :
      (Real.sqrt ((d : ℝ) / 2) / Real.sqrt ((r : ℝ) / 2)) *
          ((1 / Real.sqrt 2) * Real.sqrt ((r : ℝ) / 2)) *
          (1 / Real.sqrt ((d : ℝ) / 2)) = 1 / Real.sqrt 2 := by
    field_simp [(Real.sqrt_pos.mpr hxr_pos).ne', (Real.sqrt_pos.mpr hxd_pos).ne']
  linarith

end Wendel

/-! ### 2. Haar Projection Properties (i)–(iv) and Orthogonal Equivariance -/

section HaarProperties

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

private def orthogonalSwap {d : ℕ} (a b : Fin d) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨(Equiv.swap a b).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap a b)⟩

private lemma orthogonalSwap_conj_diag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ((orthogonalSwap a b : Matrix (Fin d) (Fin d) ℝ) * A *
        (orthogonalSwap a b : Matrix (Fin d) (Fin d) ℝ)ᵀ) a a = A b b := by
  simp [orthogonalSwap, Matrix.mul_apply, Equiv.swap_apply_eq_iff]

private lemma orthogonalDiagonalReflection_toLinearIsometryEquiv_apply {d : ℕ} (k j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (TauCeti.orthogonalDiagonalReflection ℝ k) v j =
      if j = k then -v j else v j := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
  simp only [TauCeti.coe_orthogonalDiagonalReflection, Matrix.mulVec_diagonal]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma orthogonalDiagonalReflection_conj_offDiag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    ((TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin d) (Fin d) ℝ) * A *
        (TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin d) (Fin d) ℝ)ᵀ) i j =
      -A i j := by
  simp [TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hij.symm]

/-- Haar property (i): `haarSubspaceMeasure d r hr` is invariant under left multiplication by any
`U ∈ O(d)` (`arxiv.tex:292`). -/
theorem haarSubspaceMeasure_map_mul_left (d r : ℕ) (hr : r ≤ d)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (haarSubspaceMeasure d r hr).map (fun P ↦ (U : Matrix (Fin d) (Fin d) ℝ) * P) =
      haarSubspaceMeasure d r hr := by
  rw [haarSubspaceMeasure_def]
  have hmul : Measurable (fun P : Matrix (Fin d) (Fin r) ℝ ↦
      (U : Matrix (Fin d) (Fin d) ℝ) * P) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hcomp :
      (fun P ↦ (U : Matrix (Fin d) (Fin d) ℝ) * P) ∘ haarProjectionMatrix d r hr =
        fun Q ↦ haarProjectionMatrix d r hr (U * Q) :=
    funext fun Q ↦ (haarProjectionMatrix_mul_left d r hr U Q).symm
  have hcomp2 :
      (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ haarProjectionMatrix d r hr (U * Q)) =
        haarProjectionMatrix d r hr ∘ (fun Q ↦ U * Q) := rfl
  rw [Measure.map_map hmul (measurable_haarProjectionMatrix d r hr), hcomp, hcomp2,
    ← Measure.map_map (measurable_haarProjectionMatrix d r hr) (measurable_const_mul U),
    map_mul_left_eq_self]

/-- Haar property (iii), algebraic identity: `Pᵀ * P = (d / r) • 1` (`arxiv.tex:294`). -/
theorem haarProjectionMatrix_transpose_mul_self {d r : ℕ} (hr : r ≤ d) (_hr1 : 1 ≤ r)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (haarProjectionMatrix d r hr Q)ᵀ * haarProjectionMatrix d r hr Q =
      ((d : ℝ) / (r : ℝ)) • 1 := by
  rw [haarProjectionMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.transpose_stiefelProj_mul_self hr Q, smul_smul, ← sq, Real.sq_sqrt (by positivity)]

/-- Haar property (iii), L2 operator norm: `‖P‖ = √(d / r)` (`arxiv.tex:294`). -/
theorem l2_opNorm_haarProjectionMatrix {d r : ℕ} (hr : r ≤ d) (hr1 : 1 ≤ r)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖haarProjectionMatrix d r hr Q‖ = Real.sqrt ((d : ℝ) / (r : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
  have hsq : ‖haarProjectionMatrix d r hr Q‖ * ‖haarProjectionMatrix d r hr Q‖ =
      (d : ℝ) / (r : ℝ) := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      haarProjectionMatrix_transpose_mul_self hr hr1 Q, Matrix.l2_opNorm_smul_one,
      Real.norm_of_nonneg (by positivity)]
  rw [← Real.sqrt_mul_self (norm_nonneg (haarProjectionMatrix d r hr Q)), hsq]

/-- Operator-norm bound for `Pᵀ` acting on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_haarProjectionMatrix_transpose_mulVec_le {d r : ℕ} (hr : r ≤ d) (hr1 : 1 ≤ r)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ≤
      Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hle := norm_toEuclideanLin_le (haarProjectionMatrix d r hr Q)ᵀ v
  have hnorm : ‖(haarProjectionMatrix d r hr Q)ᵀ‖ = Real.sqrt ((d : ℝ) / (r : ℝ)) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      l2_opNorm_haarProjectionMatrix hr hr1 Q]
  rwa [hnorm] at hle

private lemma norm_haarProjectionMatrix_mulVec_le {d r : ℕ} (hr : r ≤ d) (hr1 : 1 ≤ r)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    ‖(haarProjectionMatrix d r hr Q).toEuclideanLin y‖ ≤
      Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖y‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hle := norm_toEuclideanLin_le (haarProjectionMatrix d r hr Q) y
  rwa [l2_opNorm_haarProjectionMatrix hr hr1 Q] at hle

private lemma l2_opNorm_haarProjectionMatrix_mul_transpose {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ‖ ≤ (d : ℝ) / (r : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ‖
      ≤ ‖haarProjectionMatrix d r hr Q‖ * ‖(haarProjectionMatrix d r hr Q)ᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ = Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
          l2_opNorm_haarProjectionMatrix hr hr1 Q]
    _ = (d : ℝ) / (r : ℝ) := Real.mul_self_sqrt (by positivity)

private lemma integrable_matrix_mul_transpose_entry {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (i j : Fin d) :
    Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j)
      (ProbabilityTheory.haarOrthogonalMeasure d) := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ :=
    (continuous_haarProjectionMatrix d r hr).matrix_mul
      (continuous_haarProjectionMatrix d r hr).matrix_transpose
  refine Integrable.of_bound
    ((continuous_apply_apply i j).comp hcont).measurable.aestronglyMeasurable
    ((d : ℝ) / (r : ℝ)) (ae_of_all _ fun Q ↦ ?_)
  exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    (l2_opNorm_haarProjectionMatrix_mul_transpose hr1 hr Q)

private lemma integral_haarProjectionMatrix_mul_transpose_apply {d r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ d) (i j : Fin d) :
    ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j
      ∂ProbabilityTheory.haarOrthogonalMeasure d =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  let M : Fin d → Fin d → ℝ := fun a b ↦
    ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) a b
      ∂ProbabilityTheory.haarOrthogonalMeasure d
  have hleft_conj (U Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      haarProjectionMatrix d r hr (U * Q) * (haarProjectionMatrix d r hr (U * Q))ᵀ =
        (U : Matrix (Fin d) (Fin d) ℝ) *
          (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) *
          (U : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [haarProjectionMatrix_mul_left, Matrix.transpose_mul,
      ← Matrix.mul_assoc _ _ (U : Matrix (Fin d) (Fin d) ℝ)ᵀ,
      ← Matrix.mul_assoc (U : Matrix (Fin d) (Fin d) ℝ)]
  have hdiag_eq (a b : Fin d) : M a a = M b b := by
    change ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) a a
        ∂ProbabilityTheory.haarOrthogonalMeasure d =
      ∫ Q, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) b b
        ∂ProbabilityTheory.haarOrthogonalMeasure d
    rw [← integral_mul_left_eq_self
      (fun Q ↦ (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) a a)
      (orthogonalSwap a b)]
    simp_rw [hleft_conj, orthogonalSwap_conj_diag]
  rcases eq_or_ne i j with rfl | hij
  · have hsum_trace : ∑ a : Fin d, M a a = (d : ℝ) := by
      rw [← integral_finsetSum Finset.univ fun a _ ↦
        integrable_matrix_mul_transpose_entry hr1 hr a a]
      have htr (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
          ∑ a : Fin d, (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) a a =
            (d : ℝ) := by
        change (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ).trace = (d : ℝ)
        rw [Matrix.trace_mul_comm, haarProjectionMatrix_transpose_mul_self hr hr1 Q,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hr_ne]
      simp_rw [htr]; simp
    have hsum_const : ∑ a : Fin d, M a a = (d : ℝ) * M i i := by
      calc ∑ a : Fin d, M a a = ∑ _a : Fin d, M i i :=
            Finset.sum_congr rfl fun a _ ↦ hdiag_eq a i
        _ = (d : ℝ) * M i i := by simp
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Matrix.one_apply_eq]
    exact mul_left_cancel₀ hd_ne (by linarith)
  · rw [Matrix.one_apply_ne hij]
    let R := TauCeti.orthogonalDiagonalReflection ℝ i
    have h1 := integral_mul_left_eq_self (μ := ProbabilityTheory.haarOrthogonalMeasure d)
      (fun Q ↦ (haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j) R
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        (haarProjectionMatrix d r hr (R * Q) * (haarProjectionMatrix d r hr (R * Q))ᵀ) i j =
          -(haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ) i j := by
      rw [hleft_conj, orthogonalDiagonalReflection_conj_offDiag _ hij]
    simp_rw [hpt, integral_neg] at h1
    linarith

/-- Haar property (ii): `𝔼[P Pᵀ] = I_d` (`arxiv.tex:293`). -/
theorem integral_haarProjectionMatrix_mul_transpose {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    open scoped Matrix.Norms.L2Operator in
    ∫ Q, haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ
      ∂ProbabilityTheory.haarOrthogonalMeasure d = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ :=
    (continuous_haarProjectionMatrix d r hr).matrix_mul
      (continuous_haarProjectionMatrix d r hr).matrix_transpose
  have hint : Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ)
      (ProbabilityTheory.haarOrthogonalMeasure d) :=
    Integrable.of_bound hcont.aestronglyMeasurable ((d : ℝ) / (r : ℝ))
      (ae_of_all _ fun Q ↦ l2_opNorm_haarProjectionMatrix_mul_transpose hr1 hr Q)
  ext i j
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j
  have heq := L.integral_comp_comm hint
  change L (∫ Q, haarProjectionMatrix d r hr Q * (haarProjectionMatrix d r hr Q)ᵀ
    ∂ProbabilityTheory.haarOrthogonalMeasure d) = (1 : Matrix (Fin d) (Fin d) ℝ) i j
  rw [← heq]
  exact integral_haarProjectionMatrix_mul_transpose_apply hr1 hr i j

end HaarProperties

/-! ### 3. Beta Law, `prop:tau`, and `μ` Bounds -/

section BetaAndTau

private lemma hasLaw_orthogonalGroupLastColumn_haarOrthogonalMeasure (n : ℕ) :
    ProbabilityTheory.HasLaw (TauCeti.orthogonalGroupLastColumn n)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))
      (ProbabilityTheory.haarOrthogonalMeasure (n + 1)) := by
  refine ⟨(TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable, ?_⟩
  rw [ProbabilityTheory.haarOrthogonalMeasure_def,
    Measure.map_smul _ (TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure,
    TauCeti.orthogonalGroupMeasure_univ_succ, smul_smul,
    TauCeti.Probability.uniformSphereMeasure_def]
  congr 1
  have hO_ne0 : TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 := by
    intro h0
    have hpos := TauCeti.orthogonalGroupVolume_pos n
    rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hO_netop : TauCeti.orthogonalGroupMeasure n Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.mul_inv (Or.inr hO_netop) (Or.inr hO_ne0), mul_assoc,
    ENNReal.inv_mul_cancel hO_ne0 hO_netop, mul_one]

/-- Beta distribution of the scaled squared projection norm
`Y = (r / d) * ‖Pᵀ (x / ‖x‖)‖ ^ 2 ~ Beta(r / 2, (d - r) / 2)` for `1 ≤ r < d` and `x ≠ 0`
(`arxiv.tex:1931-1935`). -/
theorem hasLaw_scaled_norm_sq_haarProjection {d r : ℕ} (hr1 : 1 ≤ r) (hr : r < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ProbabilityTheory.HasLaw
      (fun Q ↦ ((r : ℝ) / (d : ℝ)) *
        ‖(haarProjectionMatrix d r hr.le Q)ᵀ.toEuclideanLin (‖x‖⁻¹ • x)‖ ^ 2)
      (ProbabilityTheory.betaMeasure ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2))
      (ProbabilityTheory.haarOrthogonalMeasure d) := by
  have hd0 : d ≠ 0 := by omega
  revert hr x hx
  rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨n, rfl⟩
  intro hr x hx
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hx
  have he_norm : ‖eLast‖ = 1 := by simp [eLast]
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_apply_eq_of_norm_eq (he_norm.trans hu_norm.symm)
  let s : Finset (Fin (n + 1)) := Finset.univ.image (Fin.castLE hr.le)
  have hs_ne : s.Nonempty := by
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
    exact Finset.univ_nonempty.image _
  have hsc_card : sᶜ.card = n + 1 - r := by
    rw [Finset.card_compl, Fintype.card_fin,
      Finset.card_image_of_injective _ (Fin.castLE_injective hr.le), Finset.card_fin]
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hs_card : s.card = r := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr.le), Finset.card_fin]
  have hsphere_law :=
    (hasLaw_orthogonalGroupLastColumn_haarOrthogonalMeasure n).sum_sq_uniformSphereMeasure
      hs_ne hsc_ne
  rw [hs_card, hsc_card, Nat.cast_sub hr.le] at hsphere_law
  let g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ → ℝ := fun Q ↦
    ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      ‖(haarProjectionMatrix (n + 1) r hr.le Q)ᵀ.toEuclideanLin u‖ ^ 2
  change ProbabilityTheory.HasLaw g
    (ProbabilityTheory.betaMeasure ((r : ℝ) / 2) (((n + 1 : ℕ) - (r : ℝ)) / 2))
    (ProbabilityTheory.haarOrthogonalMeasure (n + 1))
  have hg_meas : Measurable g :=
    measurable_const.mul
      ((measurable_matrix_toEuclideanLin
        (continuous_haarProjectionMatrix (n + 1) r hr.le).matrix_transpose.measurable
        measurable_const).norm.pow_const 2)
  have hg_comp (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
      g (U * Q⁻¹) = ∑ i ∈ s, ((TauCeti.orthogonalGroupLastColumn n Q).val i) ^ 2 := by
    have hmul_u : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *ᵥ u.ofLp = eLast.ofLp := by
      have hU_eq : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ eLast.ofLp = u.ofLp := by
        simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using congrArg WithLp.ofLp hU
      rw [← hU_eq, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp U.2, Matrix.one_mulVec]
    have hUQ_vec :
        ((U * Q⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *ᵥ u.ofLp =
          (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ eLast.ofLp := by
      rw [Submonoid.coe_mul, Matrix.transpose_mul, coe_orthogonalGroup_transpose, inv_inv,
        ← Matrix.mulVec_mulVec, hmul_u]
    have hnorm_sq :
        ‖(haarProjectionMatrix (n + 1) r hr.le (U * Q⁻¹))ᵀ.toEuclideanLin u‖ ^ 2 =
          (((n + 1 : ℕ) : ℝ) / (r : ℝ)) *
            ∑ k : Fin r,
              ((TauCeti.orthogonalGroupLastColumn n Q).val (Fin.castLE hr.le k)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (k : Fin r) :
          ‖((haarProjectionMatrix (n + 1) r hr.le (U * Q⁻¹))ᵀ.toEuclideanLin u) k‖ ^ 2 =
            (((n + 1 : ℕ) : ℝ) / (r : ℝ)) *
              ((TauCeti.orthogonalGroupLastColumn n Q).val (Fin.castLE hr.le k)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        have hcol :
            ((haarProjectionMatrix (n + 1) r hr.le (U * Q⁻¹))ᵀ *ᵥ u.ofLp) k =
              Real.sqrt (((n + 1 : ℕ) : ℝ) / (r : ℝ)) *
                (TauCeti.orthogonalGroupLastColumn n Q).val (Fin.castLE hr.le k) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            haarProjectionMatrix_apply, mul_assoc, ← Finset.mul_sum]
          congr 1
          have hrow := congrFun hUQ_vec (Fin.castLE hr.le k)
          dsimp only [u] at hrow
          rw [TauCeti.coe_orthogonalGroupLastColumn,
            Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
          simpa [eLast, Matrix.mulVec, dotProduct] using hrow
        rw [hcol, mul_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hcoord, ← Finset.mul_sum]
    have hsum_s :
        ∑ i ∈ s, ((TauCeti.orthogonalGroupLastColumn n Q).val i) ^ 2 =
          ∑ k : Fin r,
            ((TauCeti.orthogonalGroupLastColumn n Q).val (Fin.castLE hr.le k)) ^ 2 :=
      Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hr.le hab
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [g, hnorm_sq, hsum_s]
    field_simp [hr_ne, hn_ne]
  have hmeas_UQ : Measurable (fun Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ U * Q⁻¹) :=
    (measurable_const_mul U).comp measurable_inv
  have hmp :
      (ProbabilityTheory.haarOrthogonalMeasure (n + 1)).map
          (fun Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ U * Q⁻¹) =
        ProbabilityTheory.haarOrthogonalMeasure (n + 1) := by
    have hcomp :
        (fun Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ U * Q⁻¹) =
          (fun Q ↦ U * Q) ∘ Inv.inv := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul U) measurable_inv,
      Measure.map_inv_eq_self, map_mul_left_eq_self]
  refine ⟨hg_meas.aemeasurable, ?_⟩
  rw [← hmp, Measure.map_map hg_meas hmeas_UQ]
  have hfun : g ∘ (fun Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ U * Q⁻¹) =
      fun Q ↦ ∑ i ∈ s, ((TauCeti.orthogonalGroupLastColumn n Q).val i) ^ 2 :=
    funext hg_comp
  rw [hfun, hsphere_law.map_eq]

/-- Haar property (iv): for any `x ≠ 0`, `Pᵀ x ≠ 0` almost surely (`arxiv.tex:295`). -/
theorem ae_haarProjection_transpose_mulVec_ne_zero {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∀ᵐ Q ∂ProbabilityTheory.haarOrthogonalMeasure d,
      (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x ≠ 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · refine ae_of_all _ fun Q hzero ↦ hx ?_
    have hsq : ‖(haarProjectionMatrix r r le_rfl Q)ᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [haarProjectionMatrix_self_eq hr1 Q, coe_orthogonalGroup_transpose,
        coe_orthogonalGroup_toEuclideanLin, LinearIsometryEquiv.norm_map]
    rw [hzero, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  · have hlaw := hasLaw_scaled_norm_sq_haarProjection hr1 hr_lt hx
    have hbeta := TauCeti.Probability.ae_mem_Ioo_betaMeasure ((r : ℝ) / 2)
      (((d : ℝ) - (r : ℝ)) / 2)
    have hY_pos : ∀ᵐ Q ∂ProbabilityTheory.haarOrthogonalMeasure d,
        0 < ((r : ℝ) / (d : ℝ)) *
          ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖x‖⁻¹ • x)‖ ^ 2 := by
      have h_ae : ∀ᵐ y ∂(ProbabilityTheory.haarOrthogonalMeasure d).map
          (fun Q ↦ ((r : ℝ) / (d : ℝ)) *
            ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖x‖⁻¹ • x)‖ ^ 2),
          y ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hlaw.map_eq]; exact hbeta
      exact (ae_of_ae_map hlaw.aemeasurable h_ae).mono fun Q hQ ↦ hQ.1
    refine hY_pos.mono fun Q hQ hzero ↦ ?_
    have hunit_zero : (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖x‖⁻¹ • x) = 0 := by
      rw [map_smul, hzero, smul_zero]
    rw [hunit_zero, norm_zero, zero_pow two_ne_zero, mul_zero] at hQ
    exact lt_irrefl 0 hQ

private def haarNormalizedUnit {d r : ℕ} (hr : r ≤ d) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖⁻¹ •
    ((haarProjectionMatrix d r hr Q).toEuclideanLin
      ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x))

private lemma haarNormalizedUnit_smul_pos {d r : ℕ} (hr : r ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    haarNormalizedUnit hr Q (c • x) = haarNormalizedUnit hr Q x := by
  simp only [haarNormalizedUnit, map_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul]
  congr 1; field_simp [hc.ne']

private lemma haarNormalizedUnit_mul_left {d r : ℕ} (hr : r ≤ d)
    (U Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    haarNormalizedUnit hr (U * Q) (Matrix.UnitaryGroup.toLinearIsometryEquiv U x) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U (haarNormalizedUnit hr Q x) := by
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
  dsimp only [haarNormalizedUnit]
  rw [hT, haarProjectionMatrix_mul_left, toEuclideanLin_matrix_mul,
    coe_orthogonalGroup_toEuclideanLin, map_smul]

private lemma norm_haarNormalizedUnit_le {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖haarNormalizedUnit hr Q x‖ ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) := by
  by_cases h0 : (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x = 0
  · simp only [haarNormalizedUnit, h0, norm_zero, inv_zero, zero_smul]
    positivity
  · have hnorm_pos : 0 < ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖ :=
      norm_pos_iff.mpr h0
    rw [haarNormalizedUnit, norm_smul, norm_inv, norm_norm]
    have hle := norm_haarProjectionMatrix_mulVec_le hr hr1 Q
      ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x)
    calc ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖⁻¹ *
          ‖(haarProjectionMatrix d r hr Q).toEuclideanLin
            ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x)‖
        ≤ ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖⁻¹ *
            (Real.sqrt ((d : ℝ) / (r : ℝ)) *
              ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnorm_pos.le)
      _ = Real.sqrt ((d : ℝ) / (r : ℝ)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hnorm_pos.ne', mul_one]

private lemma measurable_haarNormalizedUnit {d r : ℕ} (hr : r ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ haarNormalizedUnit hr Q x := by
  have hT := measurable_matrix_toEuclideanLin
    (continuous_haarProjectionMatrix d r hr).matrix_transpose.measurable
    (measurable_const : Measurable fun _ : Matrix.orthogonalGroup (Fin d) ℝ ↦ x)
  have hP := measurable_matrix_toEuclideanLin (measurable_haarProjectionMatrix d r hr) hT
  exact (Measurable.norm hT).inv.smul hP

private lemma integrable_haarNormalizedUnit {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun Q ↦ haarNormalizedUnit hr Q x)
      (ProbabilityTheory.haarOrthogonalMeasure d) :=
  Integrable.of_bound (measurable_haarNormalizedUnit hr x).aestronglyMeasurable
    (Real.sqrt ((d : ℝ) / (r : ℝ))) (ae_of_all _ fun Q ↦ norm_haarNormalizedUnit_le hr1 hr Q x)

private lemma inner_self_haarNormalizedUnit {d r : ℕ} (hr : r ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, haarNormalizedUnit hr Q x⟫_ℝ = ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖ := by
  by_cases h0 : (haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x = 0
  · simp [haarNormalizedUnit, h0]
  · rw [haarNormalizedUnit, inner_smul_right, toEuclideanLin_transpose_mulVec_inner_eq,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),
      one_mul]

private lemma integral_haarNormalizedUnit_apply_orthogonalGroup {d r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ d) (V : Matrix.orthogonalGroup (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ Q, haarNormalizedUnit hr Q (Matrix.UnitaryGroup.toLinearIsometryEquiv V y)
      ∂ProbabilityTheory.haarOrthogonalMeasure d =
      Matrix.UnitaryGroup.toLinearIsometryEquiv V
        (∫ Q, haarNormalizedUnit hr Q y ∂ProbabilityTheory.haarOrthogonalMeasure d) := by
  rw [← integral_mul_left_eq_self
    (fun Q ↦ haarNormalizedUnit hr Q (Matrix.UnitaryGroup.toLinearIsometryEquiv V y)) V]
  simp_rw [haarNormalizedUnit_mul_left]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      (Matrix.UnitaryGroup.toLinearIsometryEquiv V :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hL := L.integral_comp_comm (integrable_haarNormalizedUnit hr1 hr y)
  change ∫ Q, L (haarNormalizedUnit hr Q y) ∂ProbabilityTheory.haarOrthogonalMeasure d =
    L (∫ Q, haarNormalizedUnit hr Q y ∂ProbabilityTheory.haarOrthogonalMeasure d)
  exact hL

private lemma integral_sqrt_betaMeasure_eq_tauConst {d r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r < d) :
    Real.sqrt ((d : ℝ) / (r : ℝ)) *
      ∫ y, Real.sqrt y ∂ProbabilityTheory.betaMeasure ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2) =
      tauConst d r := by
  have hr2 : 0 < (r : ℝ) / 2 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdr2 : 0 < ((d : ℝ) - (r : ℝ)) / 2 := by
    have : (r : ℝ) < (d : ℝ) := by exact_mod_cast hr_lt
    linarith
  have hsqrt_beta :
      ∫ y, Real.sqrt y ∂ProbabilityTheory.betaMeasure ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2) =
        ∫ y, y ^ (1 / 2 : ℝ) * (1 - y) ^ (0 : ℝ)
          ∂ProbabilityTheory.betaMeasure ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure ((r : ℝ) / 2)
      (((d : ℝ) - (r : ℝ)) / 2)] with y _
    rw [Real.sqrt_eq_rpow, Real.rpow_zero, mul_one]
  rw [hsqrt_beta, TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hr2 hdr2
    (by positivity) (by positivity), ProbabilityTheory.beta, ProbabilityTheory.beta, tauConst_def,
    add_zero, show (r : ℝ) / 2 + 1 / 2 = ((r : ℝ) + 1) / 2 by ring,
    show (r : ℝ) / 2 + ((d : ℝ) - (r : ℝ)) / 2 = (d : ℝ) / 2 by ring,
    show ((r : ℝ) + 1) / 2 + ((d : ℝ) - (r : ℝ)) / 2 = ((d : ℝ) + 1) / 2 by ring]
  have hg1 : Real.Gamma (((r : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3 : Real.Gamma ((r : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hr2).ne'
  have hg4 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg5 : Real.Gamma (((d : ℝ) - (r : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hdr2).ne'
  field_simp [hg1, hg2, hg3, hg4, hg5]

private lemma integral_norm_haarProjection_unit {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∫ Q, ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin u‖
      ∂ProbabilityTheory.haarOrthogonalMeasure d = tauConst d r := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have hnorm (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
        ‖(haarProjectionMatrix r r le_rfl Q)ᵀ.toEuclideanLin u‖ = 1 := by
      rw [haarProjectionMatrix_self_eq hr1 Q, coe_orthogonalGroup_transpose,
        coe_orthogonalGroup_toEuclideanLin, LinearIsometryEquiv.norm_map, hu]
    simp_rw [hnorm]; simp [tauConst_self hr1]
  · have hu_eq : ‖u‖⁻¹ • u = u := by rw [hu, inv_one, one_smul]
    have hlaw := hasLaw_scaled_norm_sq_haarProjection hr1 hr_lt hu0
    rw [hu_eq] at hlaw
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin u‖ =
          Real.sqrt ((d : ℝ) / (r : ℝ)) *
            Real.sqrt (((r : ℝ) / (d : ℝ)) *
              ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin u‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
        ← Real.sqrt_mul (by positivity)]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hprod : ((d : ℝ) / (r : ℝ)) * ((r : ℝ) / (d : ℝ)) = 1 := by
        field_simp [hr_ne, hd_ne]
      rw [hprod, Real.sqrt_one, one_mul]
    conv_lhs =>
      arg 2
      ext Q
      rw [hpt Q]
    rw [integral_const_mul]
    have hcomp := hlaw.integral_comp Real.continuous_sqrt.aestronglyMeasurable
    dsimp [Function.comp] at hcomp
    rw [hcomp]
    exact integral_sqrt_betaMeasure_eq_tauConst hr1 hr_lt

/-- Alignment and bounds for `τ` (`prop:tau`, `arxiv.tex:564-588, 1875-2046`). -/
theorem prop_tau {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (∀ᵐ Q ∂ProbabilityTheory.haarOrthogonalMeasure d,
      ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖ ≠ 0) ∧
    0 < tauConst d r ∧ 1 / Real.sqrt 2 ≤ tauConst d r ∧ tauConst d r ≤ 1 ∧
    ∫ Q, (‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖⁻¹ •
      ((haarProjectionMatrix d r hr Q).toEuclideanLin
        ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x)))
      ∂ProbabilityTheory.haarOrthogonalMeasure d = tauConst d r • (‖x‖⁻¹ • x) := by
  have hae : ∀ᵐ Q ∂ProbabilityTheory.haarOrthogonalMeasure d,
      ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖ ≠ 0 :=
    (ae_haarProjection_transpose_mulVec_ne_zero hr1 hr hx).mono fun _ h ↦ norm_ne_zero_iff.mpr h
  have htau_lo : 1 / Real.sqrt 2 ≤ tauConst d r := inv_sqrt_two_le_tauConst hr1 hr
  have htau_pos : 0 < tauConst d r := lt_of_lt_of_le (by positivity) htau_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htau_hi : tauConst d r ≤ 1 := by
    rcases eq_or_lt_of_le hr with rfl | hr_lt
    · simp [tauConst_self hr1]
    · let α : ℝ := (r : ℝ) / 2
      let β : ℝ := ((d : ℝ) - (r : ℝ)) / 2
      have hα : 0 < α := by positivity
      have hβ : 0 < β := by
        have : (r : ℝ) < (d : ℝ) := by exact_mod_cast hr_lt
        dsimp [β]; linarith
      let μ := ProbabilityTheory.betaMeasure α β
      have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasureBeta hα hβ
      have hsqrt_int : Integrable Real.sqrt μ := by
        refine Integrable.of_bound Real.continuous_sqrt.aestronglyMeasurable 1 ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with y hy
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg y)]; exact Real.sqrt_le_one.mpr hy.2.le
      have hid_int : Integrable (fun y : ℝ ↦ y) μ := by
        simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
      set m : ℝ := ∫ y, Real.sqrt y ∂μ
      have hvar_nn : 0 ≤ ∫ y, (Real.sqrt y - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_sq :
          (fun y : ℝ ↦ (Real.sqrt y - m) ^ 2) =ᵐ[μ]
            fun y : ℝ ↦ y - 2 * m * Real.sqrt y + m ^ 2 := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with y hy
        have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.1.le
        linarith [show (Real.sqrt y - m) ^ 2 = Real.sqrt y ^ 2 - 2 * m * Real.sqrt y + m ^ 2
          by ring]
      have h1 := integral_add (f := fun y : ℝ ↦ y - 2 * m * Real.sqrt y)
        (g := fun _ : ℝ ↦ m ^ 2) (hid_int.sub (hsqrt_int.const_mul (2 * m)))
        (integrable_const (m ^ 2))
      have h2 := integral_sub (f := fun y : ℝ ↦ y) (g := fun y : ℝ ↦ 2 * m * Real.sqrt y)
        hid_int (hsqrt_int.const_mul (2 * m))
      rw [integral_congr_ae hexp_sq, h1, h2,
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
        TauCeti.Probability.integral_id_betaMeasure hα hβ] at hvar_nn
      have hm_sq : m ^ 2 ≤ (r : ℝ) / (d : ℝ) := by
        have hrd : α / (α + β) = (r : ℝ) / (d : ℝ) := by dsimp [α, β]; field_simp [hd_pos.ne']; ring
        linarith
      have hm_le : m ≤ Real.sqrt ((r : ℝ) / (d : ℝ)) := Real.le_sqrt_of_sq_le hm_sq
      rw [← integral_sqrt_betaMeasure_eq_tauConst hr1 hr_lt]
      calc Real.sqrt ((d : ℝ) / (r : ℝ)) * m
          ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((r : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le (Real.sqrt_nonneg _)
        _ = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [div_mul_div_cancel₀ hr_ne, div_self hd_pos.ne', Real.sqrt_one]
  refine ⟨hae, htau_pos, htau_lo, htau_hi, ?_⟩
  have hd1 : 1 ≤ d := hr1.trans hr
  let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_apply_eq_of_norm_eq (he0.trans hu.symm)
  let w : EuclideanSpace ℝ (Fin d) :=
    ∫ Q, haarNormalizedUnit hr Q e0 ∂ProbabilityTheory.haarOrthogonalMeasure d
  have hw_coord (i : Fin d) (hi : i ≠ ⟨0, hd1⟩) : w i = 0 := by
    let R := TauCeti.orthogonalDiagonalReflection ℝ i
    have hR_e0 : Matrix.UnitaryGroup.toLinearIsometryEquiv R e0 = e0 := by
      ext j
      rw [orthogonalDiagonalReflection_toLinearIsometryEquiv_apply]
      by_cases hji : j = i
      · subst hji; simp [e0, hi]
      · simp [hji]
    have hRw : Matrix.UnitaryGroup.toLinearIsometryEquiv R w = w := by
      have h := integral_haarNormalizedUnit_apply_orthogonalGroup hr1 hr R e0
      rw [hR_e0] at h; exact h.symm
    have hcoord := congrFun (congrArg WithLp.ofLp hRw) i
    change Matrix.UnitaryGroup.toLinearIsometryEquiv R w i = w i at hcoord
    rw [orthogonalDiagonalReflection_toLinearIsometryEquiv_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoord
    linarith
  have hw_zero : w ⟨0, hd1⟩ = tauConst d r := by
    rw [← show ⟪e0, w⟫_ℝ = w ⟨0, hd1⟩ by simp [e0, EuclideanSpace.inner_single_left]]
    have hcomm := (innerSL ℝ e0).integral_comp_comm (integrable_haarNormalizedUnit hr1 hr e0)
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]; simp_rw [inner_self_haarNormalizedUnit]
    exact integral_norm_haarProjection_unit hr1 hr he0
  have hw_eq : w = tauConst d r • e0 := by
    ext j
    by_cases hj : j = ⟨0, hd1⟩
    · subst hj; simp [e0, hw_zero]
    · simp [e0, hw_coord j hj, hj]
  have hx_eq : x = ‖x‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hfn_eq (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖⁻¹ •
          ((haarProjectionMatrix d r hr Q).toEuclideanLin
            ((haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x)) =
        haarNormalizedUnit hr Q (Matrix.UnitaryGroup.toLinearIsometryEquiv U e0) := by
    rw [hU]
    change haarNormalizedUnit hr Q x = haarNormalizedUnit hr Q u
    conv_lhs => rw [hx_eq]
    exact haarNormalizedUnit_smul_pos hr Q (norm_pos_iff.mpr hx) u
  have hgoal : Matrix.UnitaryGroup.toLinearIsometryEquiv U w = tauConst d r • (‖x‖⁻¹ • x) := by
    rw [hw_eq, map_smul, hU]
  rw [← integral_haarNormalizedUnit_apply_orthogonalGroup hr1 hr U e0] at hgoal
  simpa only [hfn_eq] using hgoal

/-- Expected projection norm `𝔼[‖Pᵀ x‖] = τ * ‖x‖` (`arxiv.tex:1968`). -/
theorem integral_norm_haarProjection_transpose_mulVec {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ Q, ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖
      ∂ProbabilityTheory.haarOrthogonalMeasure d = tauConst d r * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    have hpt (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
        ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin x‖ =
          ‖x‖ * ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin u‖ := by
      have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      conv_lhs => rw [hx_eq, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
    simp_rw [hpt, integral_const_mul, integral_norm_haarProjection_unit hr1 hr hu, mul_comm]

/-- Lower bound `1 / 12 ≤ μ` (`arxiv.tex:529-537`). -/
theorem one_twelfth_le_muConst {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    (1 / 12 : ℝ) ≤ muConst d r := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [muConst_self]; norm_num
  · rw [muConst_of_lt hr_lt]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    let α : ℝ := (r : ℝ) / 2
    let β : ℝ := ((d : ℝ) - (r : ℝ)) / 2
    have hα : 0 < α := by positivity
    have hβ : 0 < β := by
      have : (r : ℝ) < (d : ℝ) := by exact_mod_cast hr_lt
      dsimp [β]; linarith
    let P := ProbabilityTheory.betaMeasure α β
    have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasureBeta hα hβ
    have hZ_memLp : MemLp (fun y : ℝ ↦ y) 2 P := by
      refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with y hy
      rw [Real.norm_of_nonneg hy.1.le]; exact hy.2.le
    have hZ_nn : 0 ≤ᵐ[P] (fun y : ℝ ↦ y) :=
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure α β).mono fun _ hy ↦ hy.1.le
    have hE1 : ∫ y : ℝ, y ∂P = (r : ℝ) / (d : ℝ) := by
      rw [TauCeti.Probability.integral_id_betaMeasure hα hβ]
      dsimp [α, β]; field_simp [hd_ne]; ring
    have hE1_pos : 0 < ∫ y : ℝ, y ∂P := by rw [hE1]; positivity
    have hpz := ProbabilityTheory.paley_zygmund_gt hZ_memLp hZ_nn hE1_pos
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hset : {ω : ℝ | (1 / 2 : ℝ) * (∫ x : ℝ, x ∂P) < ω} =
        Set.Ioi ((r : ℝ) / (2 * (d : ℝ))) := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_Ioi, hE1]; ring_nf
    rw [hset, TauCeti.Probability.measureReal_Ioi_betaMeasure hα hβ] at hpz
    have hE2 : ∫ y : ℝ, y ^ 2 ∂P =
        ((r : ℝ) * ((r : ℝ) + 2)) / ((d : ℝ) * ((d : ℝ) + 2)) := by
      rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 2,
        Finset.prod_range_succ, Finset.prod_range_one]
      dsimp [α, β]; field_simp [hd_ne, hd2_ne]; ring
    rw [hE1, hE2] at hpz
    have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hr2_ne : (r : ℝ) + 2 ≠ 0 := by positivity
    have hnum_den :
        (1 - 1 / 2 : ℝ) ^ 2 * ((r : ℝ) / (d : ℝ)) ^ 2 /
          (((r : ℝ) * ((r : ℝ) + 2)) / ((d : ℝ) * ((d : ℝ) + 2))) =
          ((r : ℝ) * ((d : ℝ) + 2)) / (4 * (d : ℝ) * ((r : ℝ) + 2)) := by
      field_simp [hr_ne, hd_ne, hr2_ne, hd2_ne]; ring
    have hratio : (1 / 12 : ℝ) ≤
        (1 - 1 / 2 : ℝ) ^ 2 * ((r : ℝ) / (d : ℝ)) ^ 2 /
          (((r : ℝ) * ((r : ℝ) + 2)) / ((d : ℝ) * ((d : ℝ) + 2))) := by
      rw [hnum_den, le_div_iff₀ (by positivity)]; nlinarith
    exact hratio.trans hpz

/-- Upper bound `μ ≤ 1` (`arxiv.tex:537`). -/
theorem muConst_le_one {d r : ℕ} (_hr1 : 1 ≤ r) (hr : r ≤ d) : muConst d r ≤ 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [muConst_self]
  · rw [muConst_of_lt hr_lt]
    linarith [TauCeti.regularizedIncompleteBeta_nonneg ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2)
      ((r : ℝ) / (2 * (d : ℝ)))]

/-- Directional projection energy exceeds `(1 / 2) ‖v‖ ^ 2` with probability at least `μ`
(`arxiv.tex:490-498, 530-532`). -/
theorem haarOrthogonal_real_half_norm_sq_ge {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    muConst d r ≤ (ProbabilityTheory.haarOrthogonalMeasure d).real
      {Q | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2} := by
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, le_refl, Set.ofPred_true, probReal_univ]
    exact muConst_le_one hr1 hr
  · rcases eq_or_lt_of_le hr with rfl | hr_lt
    · have hset : {Q : Matrix.orthogonalGroup (Fin r) ℝ |
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
            ‖(haarProjectionMatrix r r le_rfl Q)ᵀ.toEuclideanLin v‖ ^ 2} = Set.univ := by
        ext Q
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [haarProjectionMatrix_self_eq hr1 Q, coe_orthogonalGroup_transpose,
          coe_orthogonalGroup_toEuclideanLin, LinearIsometryEquiv.norm_map]
        nlinarith [sq_nonneg ‖v‖]
      rw [hset, probReal_univ, muConst_self]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let Y : Matrix.orthogonalGroup (Fin d) ℝ → ℝ := fun Q ↦
        ((r : ℝ) / (d : ℝ)) *
          ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2
      have hlaw := hasLaw_scaled_norm_sq_haarProjection hr1 hr_lt hv
      have hα : 0 < (r : ℝ) / 2 := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hβ : 0 < ((d : ℝ) - (r : ℝ)) / 2 := by
        have : (r : ℝ) < (d : ℝ) := by exact_mod_cast hr_lt
        linarith
      have hcdf := TauCeti.Probability.measureReal_le_of_hasLaw_betaMeasure hα hβ hlaw
        ((r : ℝ) / (2 * (d : ℝ)))
      have hY_meas : Measurable Y :=
        measurable_const.mul
          ((measurable_matrix_toEuclideanLin
            (continuous_haarProjectionMatrix d r hr).matrix_transpose.measurable
            measurable_const).norm.pow_const 2)
      have hcompl_meas : MeasurableSet {Q | Y Q ≤ (r : ℝ) / (2 * (d : ℝ))} :=
        hY_meas measurableSet_Iic
      have hsub : {Q | Y Q ≤ (r : ℝ) / (2 * (d : ℝ))}ᶜ ⊆
          {Q | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
            ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2} := by
        intro Q hQ
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Y] at hQ ⊢
        have hscale : ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin v‖ ^ 2 =
            ‖v‖ ^ 2 * ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2 := by
          rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow,
            ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv_pos.ne'), one_mul]
        rw [hscale]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hY_ge : (1 / 2 : ℝ) ≤
            ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2 := by
          calc (1 / 2 : ℝ) = ((d : ℝ) / (r : ℝ)) * ((r : ℝ) / (2 * (d : ℝ))) := by
                field_simp [hr_pos.ne', hd_pos.ne']
            _ ≤ ((d : ℝ) / (r : ℝ)) * (((r : ℝ) / (d : ℝ)) *
                ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hQ.le (by positivity)
            _ = ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2 := by
                field_simp [hr_pos.ne', hd_pos.ne']
        calc (1 / 2 : ℝ) * ‖v‖ ^ 2
            ≤ ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2 * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hY_ge (sq_nonneg _)
          _ = ‖v‖ ^ 2 * ‖(haarProjectionMatrix d r hr Q)ᵀ.toEuclideanLin (‖v‖⁻¹ • v)‖ ^ 2 :=
              mul_comm _ _
      have hreal_compl :
          (ProbabilityTheory.haarOrthogonalMeasure d).real
              {Q | Y Q ≤ (r : ℝ) / (2 * (d : ℝ))}ᶜ =
            muConst d r := by
        rw [measureReal_compl hcompl_meas, probReal_univ, muConst_of_lt hr_lt]
        have hcdf' : (ProbabilityTheory.haarOrthogonalMeasure d).real
            {Q | Y Q ≤ (r : ℝ) / (2 * (d : ℝ))} =
            TauCeti.regularizedIncompleteBeta ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2)
              ((r : ℝ) / (2 * (d : ℝ))) := hcdf
        linarith
      rw [← hreal_compl]
      exact measureReal_mono hsub

end BetaAndTau

end Papers.arxiv_2601_20399

end
