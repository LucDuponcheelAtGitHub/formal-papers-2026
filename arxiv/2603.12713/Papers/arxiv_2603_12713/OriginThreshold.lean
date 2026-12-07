module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2603_12713.Feedback

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar Dynamics: Reflection Extension and Origin Extinction--Growth Threshold

Formalization of Section 5.1 (extinction--growth threshold at the origin) of `arXiv:2603.12713v1`,
together with `C^1` reflection extensions and Hill-map derivative lemmas, inside
`namespace Papers.arxiv_2603_12713`.

## Main declarations

* `reflNonnegExtend`, `hasDerivAt_reflNonnegExtend_zero`, `contDiff_reflNonnegExtend`:
  `C^1` odd-plus-constant reflection extension from `[0, ∞)` to `ℝ`.
* `deriv_hillMap`, `deriv_hillMap_neg`, `tendsto_deriv_hillMap_zero`,
  `contDiffOn_Ioi_toFeedback_*`, `hasDerivWithinAt_toFeedback_*_zero`,
  `deriv_toFeedback_λP_neg`, `deriv_toFeedback_λR_neg`: `C^1` regularity and derivative limits for
  admissible Hill feedback families.
* `originJacobian`, `originJacobian_trace`, `originJacobian_det`, `dpCrit`,
  `reducedFieldOriginExt`, `hasFDerivAt_reducedFieldOriginExt_zero`,
  `contDiff_reducedFieldOriginExt`, `origin_extinction_regime`, `origin_threshold_regime`,
  `origin_growth_regime`, `origin_growth_regime_quadrant`: open-loop Jacobian at `(0, 0)`, critical
  threshold `Δp_crit = -λ_R(0) / δ`, local asymptotic stability (`Δp < Δp_crit`) both on
  `reducedFieldOriginExt` and directly for `reducedField` on `[0, ∞)²`, zero-eigenvalue threshold
  (`Δp = Δp_crit`), hyperbolic saddle manifolds (`Δp > Δp_crit`), direct quadrant instability and
  nonnegative-quadrant unstable-manifold trajectory, and concrete Hill witnesses.

## Source correspondence

* `subsec:threshold_origin` (`eq:Jac_origin`, `eq:tr_det_origin`, `eq:dpcrit`,
  `thm:extinction_growth`): `originJacobian`, `originJacobian_trace`, `originJacobian_det`,
  `dpCrit`, `reducedFieldOriginExt`, `origin_extinction_regime`, `origin_threshold_regime`,
  `origin_growth_regime`, `origin_growth_regime_quadrant`.

## Formalization notes

* Because `thm:extinction_growth` linearizes `reducedField` at the boundary point `(0, 0)` of
  `[0, ∞)²`, we construct the global `C^1` odd-plus-constant reflection extension
  `reducedFieldOriginExt` (which agrees identically with `reducedField` on `[0, ∞)²`), apply the
  planar indirect Lyapunov and hyperbolic-saddle theorems on `ℝ × ℝ`, and transfer both the
  extinction-regime asymptotic stability and the growth-regime instability / unstable-manifold
  trajectory directly back to `reducedField` on `[0, ∞)²`.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### Reflection Extension and Hill Derivative Helpers -/

section ReflectionAndHill

/-- `C^1` odd-plus-constant reflection extension of `f : ℝ → ℝ` from `[0, ∞)` to `ℝ`:
`f x` for `0 ≤ x` and `2 * f 0 - f (-x)` for `x < 0`. -/
@[expose]
noncomputable def reflNonnegExtend (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else 2 * f 0 - f (-x)

/-- Definitional unfolding of `reflNonnegExtend`. -/
theorem reflNonnegExtend_def (f : ℝ → ℝ) (x : ℝ) :
    reflNonnegExtend f x = if 0 ≤ x then f x else 2 * f 0 - f (-x) := rfl

/-- Agreement of `reflNonnegExtend f` with `f` on `[0, ∞)`. -/
@[simp, grind =] theorem reflNonnegExtend_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    reflNonnegExtend f x = f x := ite_eq_left hx

/-- Value of `reflNonnegExtend f` at `0`. -/
theorem reflNonnegExtend_zero (f : ℝ → ℝ) : reflNonnegExtend f 0 = f 0 := ite_eq_left le_rfl

/-- Formula for `reflNonnegExtend f` on `(-∞, 0)`. -/
theorem reflNonnegExtend_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    reflNonnegExtend f x = 2 * f 0 - f (-x) := ite_eq_right (not_le.mpr hx)

/-- If `f` has right-hand derivative `f'` on `[0, ∞)` at `0`, then `reflNonnegExtend f` has
two-sided derivative `f'` at `0`. -/
theorem hasDerivAt_reflNonnegExtend_zero {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) 0) : HasDerivAt (reflNonnegExtend f) f' 0 := by
  have hpos := hf.congr (fun _ hx ↦ reflNonnegExtend_of_nonneg f hx) (reflNonnegExtend_zero f)
  have hf0 : HasDerivWithinAt f f' (Ici 0) (-0) := by simpa only [neg_zero] using hf
  have hcomp := hf0.comp 0 (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
    fun _ hx ↦ neg_nonneg.mpr (mem_Iic.mp hx)
  have hneg : HasDerivWithinAt (reflNonnegExtend f) f' (Iic 0) 0 := by
    refine ((hcomp.const_sub (2 * f 0)).congr_deriv (by ring)).congr (fun x hx ↦ ?_)
      (by simp; ring)
    rcases hx.eq_or_lt with rfl | hx_lt
    · simp; ring
    · exact reflNonnegExtend_of_neg f hx_lt
  rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Ici 0 ∪ Iic 0 by ext x; simp]
  exact hpos.union hneg
/-- If `f` is `C^1` on `(0, ∞)`, has right derivative `f'` on `[0, ∞)` at `0`, and its derivative
approaches `f'` from the right at `0`, then `reflNonnegExtend f` is globally `C^1` on `ℝ`. -/
theorem contDiff_reflNonnegExtend {f : ℝ → ℝ} {f' : ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi 0)) (hf_zero : HasDerivWithinAt f f' (Ici 0) 0)
    (hf_lim : Tendsto (deriv f) (𝓝[>] 0) (𝓝 f')) : ContDiff ℝ 1 (reflNonnegExtend f) := by
  let g := reflNonnegExtend f
  let g' : ℝ → ℝ := fun x ↦ if x = 0 then f' else if 0 < x then deriv f x else deriv f (-x)
  have hf_diff := hf_c1.differentiableOn one_ne_zero
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hf_at := ((hf_diff (-x) (neg_pos.mpr hx)).differentiableAt
        (Ioi_mem_nhds (neg_pos.mpr hx))).hasDerivAt
      have hrefl : HasDerivAt (fun y : ℝ ↦ 2 * f 0 - f (-y)) (deriv f (-x)) x := by
        simpa using ((hf_at.comp x (hasDerivAt_id x).neg).const_sub (2 * f 0)).congr_deriv (by ring)
      rw [show g' x = deriv f (-x) by simp [g', hx.ne, not_lt.mpr hx.le]]
      exact hrefl.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ reflNonnegExtend_of_neg f hy)
    · rw [show g' 0 = f' by simp [g']]; exact hasDerivAt_reflNonnegExtend_zero hf_zero
    · rw [show g' x = deriv f x by simp [g', hx.ne', hx]]
      exact ((hf_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ reflNonnegExtend_of_nonneg f hy.le)
  have hg'_cont : Continuous g' := by
    have hf'_cont := hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (((hf'_cont (-x) (neg_pos.mpr hx)).continuousAt
          (Ioi_mem_nhds (neg_pos.mpr hx))).comp (continuousAt_neg (x := x))).congr ?_
      exact eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        have hy0 : y < 0 := hy; simp [g', hy0.ne, not_lt.mpr hy0.le]
    · have hgt : ContinuousWithinAt g' (Ioi 0) 0 := by
        rw [ContinuousWithinAt, show g' 0 = f' by simp [g']]
        exact hf_lim.congr' <| eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          have hy0 : 0 < y := hy; simp [g', hy0.ne', hy0]
      have hneg_t : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using
            (continuous_neg.continuousWithinAt (s := Iio (0 : ℝ)) (x := 0)).tendsto,
          eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx⟩
      have hlt : ContinuousWithinAt g' (Iio 0) 0 := by
        rw [ContinuousWithinAt, show g' 0 = f' by simp [g']]
        exact (hf_lim.comp hneg_t).congr' <| eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          have hy0 : y < 0 := hy; simp [g', hy0.ne, not_lt.mpr hy0.le]
      exact continuousAt_iff_continuous_left'_right'.mpr ⟨hlt, hgt⟩
    · refine ((hf'_cont x hx).continuousAt (Ioi_mem_nhds hx)).congr ?_
      exact eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        have hy0 : 0 < y := hy; simp [g', hy0.ne', hy0]
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hg_deriv x).differentiableAt,
    (funext fun x ↦ (hg_deriv x).deriv) ▸ hg'_cont⟩

/-- Exact derivative of `hillMap a k m` at `x > 0` for `k > 0`. -/
theorem deriv_hillMap {a k m x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    deriv (hillMap a k m) x = -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 :=
  (hasDerivAt_hillMap hk hx).deriv

/-- Strict negativity of `deriv (hillMap a k m) x` at `x > 0` for `0 < a`, `0 < k`, `0 < m`. -/
theorem deriv_hillMap_neg {a k m x : ℝ} (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) :
    deriv (hillMap a k m) x < 0 := by
  rw [deriv_hillMap hk hx]; have := Real.rpow_pos_of_pos hk m
  have := Real.rpow_pos_of_pos hx (m - 1); have := Real.rpow_nonneg (mul_nonneg hk.le hx.le) m
  rw [show -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 =
      -(a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2) by ring]
  exact neg_neg_of_pos (by positivity)

/-- Right-hand limit of `deriv (hillMap a k m)` at `0` matches the right derivative
`if m = 1 then -a * k else 0` for `0 < k` and `1 ≤ m`. -/
theorem tendsto_deriv_hillMap_zero {a k m : ℝ} (hk : 0 < k) (hm : 1 ≤ m) :
    Tendsto (deriv (hillMap a k m)) (𝓝[>] 0) (𝓝 (if m = 1 then -a * k else 0)) := by
  refine Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
    (deriv_hillMap hk hx).symm) ?_
  have hden_lim : Tendsto (fun x : ℝ ↦ (1 + (k * x) ^ m) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hkx : Tendsto (fun x : ℝ ↦ k * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := k)).mul
        (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    have hrpow :=
      (Real.continuousAt_rpow_const 0 m (Or.inr (zero_le_one.trans hm))).tendsto.comp hkx
    rw [Real.zero_rpow (by linarith)] at hrpow
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hrpow).pow 2
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    have hdiv : Tendsto (fun x : ℝ ↦ -a * k / (1 + (k * x) ^ (1 : ℝ)) ^ 2)
        (𝓝[>] 0) (𝓝 (-a * k / 1)) := (tendsto_const_nhds (x := -a * k)).div hden_lim one_ne_zero
    rw [div_one] at hdiv; exact hdiv.congr fun x ↦ by simp [Real.rpow_one]
  · simp only [hm1, ↓reduceIte]
    have hm_sub_pos : 0 < m - 1 := sub_pos.mpr (lt_of_le_of_ne hm (Ne.symm hm1))
    have hx_pow := (Real.continuousAt_rpow_const 0 (m - 1) (Or.inr hm_sub_pos.le)).tendsto.comp
      (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    rw [Real.zero_rpow hm_sub_pos.ne'] at hx_pow
    have hnum_lim : Tendsto (fun x : ℝ ↦ (-a * m * k ^ m) * x ^ (m - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -a * m * k ^ m)).mul hx_pow
    have hdiv : Tendsto (fun x : ℝ ↦ (-a * m * k ^ m) * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2)
        (𝓝[>] 0) (𝓝 (0 / 1)) := hnum_lim.div hden_lim one_ne_zero
    rw [zero_div] at hdiv; exact hdiv.congr fun x ↦ by ring

section HillFeedbackHelpers
variable (c : HillCoeffs) [hc : IsAdmissibleHill c]
/-- `C^1` regularity of `c.toFeedback.p₁` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_toFeedback_p₁ : ContDiffOn ℝ 1 c.toFeedback.p₁ (Ioi 0) := by
  rw [HillCoeffs.toFeedback_p₁]; exact (contDiffOn_Ioi_hillMap hc.k₁_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.p₂` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_toFeedback_p₂ : ContDiffOn ℝ 1 c.toFeedback.p₂ (Ioi 0) := by
  rw [HillCoeffs.toFeedback_p₂]; exact (contDiffOn_Ioi_hillMap hc.k₂_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.λP` on `(0, ∞)`. -/
theorem «contDiffOn_Ioi_toFeedback_λP» : ContDiffOn ℝ 1 c.toFeedback.«λP» (Ioi 0) := by
  rw [HillCoeffs.«toFeedback_λP»]; exact (contDiffOn_Ioi_hillMap hc.k₃_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.λR` on `(0, ∞)`. -/
theorem «contDiffOn_Ioi_toFeedback_λR» : ContDiffOn ℝ 1 c.toFeedback.«λR» (Ioi 0) := by
  rw [HillCoeffs.«toFeedback_λR»]; exact (contDiffOn_Ioi_hillMap hc.k₄_pos.le).of_le le_top
/-- Right-hand derivative of `c.toFeedback.p₁` at `0` on `[0, ∞)`. -/
theorem hasDerivWithinAt_toFeedback_p₁_zero :
    HasDerivWithinAt c.toFeedback.p₁ (if c.m₁ = 1 then -c.pHat₁ * c.k₁ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.toFeedback_p₁]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₁
/-- Right-hand derivative of `c.toFeedback.p₂` at `0` on `[0, ∞)`. -/
theorem hasDerivWithinAt_toFeedback_p₂_zero :
    HasDerivWithinAt c.toFeedback.p₂ (if c.m₂ = 1 then -c.pHat₂ * c.k₂ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.toFeedback_p₂]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₂
/-- Right-hand derivative of `c.toFeedback.λP` at `0` on `[0, ∞)`. -/
theorem «hasDerivWithinAt_toFeedback_λP_zero» : HasDerivWithinAt c.toFeedback.«λP»
    (if c.m₃ = 1 then -c.«λHatP» * c.k₃ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.«toFeedback_λP»]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₃
/-- Right-hand derivative of `c.toFeedback.λR` at `0` on `[0, ∞)`. -/
theorem «hasDerivWithinAt_toFeedback_λR_zero» : HasDerivWithinAt c.toFeedback.«λR»
    (if c.m₄ = 1 then -c.«λHatR» * c.k₄ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.«toFeedback_λR»]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₄
/-- Strict negativity of `deriv c.toFeedback.λP` on `(0, ∞)` when `0 < c.λHatP`. -/
theorem «deriv_toFeedback_λP_neg» (hpos : 0 < c.«λHatP») :
    ∀ w ∈ Ioi (0 : ℝ), deriv c.toFeedback.«λP» w < 0 := fun w hw ↦ by
  rw [HillCoeffs.«toFeedback_λP»]
  exact deriv_hillMap_neg hpos hc.k₃_pos (by linarith [hc.one_le_m₃]) hw
/-- Strict negativity of `deriv c.toFeedback.λR` on `(0, ∞)` when `0 < c.λHatR`. -/
theorem «deriv_toFeedback_λR_neg» (hpos : 0 < c.«λHatR») :
    ∀ p ∈ Ioi (0 : ℝ), deriv c.toFeedback.«λR» p < 0 := fun p hp ↦ by
  rw [HillCoeffs.«toFeedback_λR»]
  exact deriv_hillMap_neg hpos hc.k₄_pos (by linarith [hc.one_le_m₄]) hp
end HillFeedbackHelpers

end ReflectionAndHill

/-! ### Section 5.1: Extinction--Growth Threshold at the Origin -/

section OriginThreshold

/-- Open-loop Jacobian `A(Δp)` of the reduced two-compartment ODE system at `(0, 0)`. -/
@[expose]
noncomputable def originJacobian (F : LineageFeedback) (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
    else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0))

/-- Definitional unfolding of `originJacobian`. -/
theorem originJacobian_def (F : LineageFeedback) (δ : ℝ) : originJacobian F δ =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
      else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0)) := rfl
/-- Entry evaluation lemma for `originJacobian`. -/
@[simp, grind =] theorem originJacobian_apply (F : LineageFeedback) (δ : ℝ) (i j : Fin 2) :
    originJacobian F δ i j = if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
      else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0)) := rfl
/-- Trace formula `tr A(Δp) = Δp * λ_P(0) - (δ + λ_R(0))` for the origin Jacobian. -/
theorem originJacobian_trace (F : LineageFeedback) (δ : ℝ) :
    (originJacobian F δ).trace = F.renewalBias * F.«λP» 0 - (δ + F.«λR» 0) := by
  simp [Matrix.trace_fin_two]; ring
/-- Polynomial determinant formula `det A(Δp) = -λ_P(0) * (δ * Δp + λ_R(0))` for the origin
Jacobian (valid for all `δ : ℝ`). -/
theorem originJacobian_det_eq (F : LineageFeedback) (δ : ℝ) :
    (originJacobian F δ).det = -F.«λP» 0 * (δ * F.renewalBias + F.«λR» 0) := by
  simp [Matrix.det_fin_two]; ring
/-- Guarded determinant formula `det A(Δp) = -δ * λ_P(0) * (Δp + λ_R(0) / δ)` when `δ ≠ 0`. -/
theorem originJacobian_det (F : LineageFeedback) {δ : ℝ} (hδ : δ ≠ 0) :
    (originJacobian F δ).det = -δ * F.«λP» 0 * (F.renewalBias + F.«λR» 0 / δ) := by
  rw [originJacobian_det_eq]; field_simp [hδ]
/-- Critical open-loop renewal-bias threshold `Δp_crit = -λ_R(0) / δ`. -/
@[expose]
noncomputable def dpCrit (F : LineageFeedback) (δ : ℝ) : ℝ := -F.«λR» 0 / δ
/-- Definitional unfolding of `dpCrit`. -/
theorem dpCrit_def (F : LineageFeedback) (δ : ℝ) : dpCrit F δ = -F.«λR» 0 / δ := rfl
/-- Evaluation lemma for `dpCrit`. -/
@[simp, grind =] theorem dpCrit_apply (F : LineageFeedback) (δ : ℝ) :
    dpCrit F δ = -F.«λR» 0 / δ := rfl
/-- Reflection-extended reduced planar vector field on `ℝ × ℝ`, agreeing identically with
`reducedField F δ` on `[0, ∞) × [0, ∞)` and inheriting two-sided derivatives at `(0, 0)`. -/
@[expose]
noncomputable def reducedFieldOriginExt (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
      reflNonnegExtend F.«λR» z.1 * z.2,
    (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
        reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2)
/-- Definitional unfolding of `reducedFieldOriginExt`. -/
theorem reducedFieldOriginExt_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldOriginExt F δ z =
      ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
          reflNonnegExtend F.«λR» z.1 * z.2,
        (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
            reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2) := rfl
/-- Evaluation lemma for `reducedFieldOriginExt`. -/
@[simp, grind =] theorem reducedFieldOriginExt_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldOriginExt F δ z =
      ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
          reflNonnegExtend F.«λR» z.1 * z.2,
        (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
            reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2) := rfl
/-- The origin `(0, 0)` is an equilibrium of `reducedFieldOriginExt F δ`. -/
theorem reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ) :
    reducedFieldOriginExt F δ (0, 0) = 0 := by simp [reducedFieldOriginExt_apply]
/-- Agreement of `reducedFieldOriginExt F δ` with `reducedField F δ` on `[0, ∞) × [0, ∞)`. -/
theorem reducedFieldOriginExt_eq_reducedField (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ}
    (hz₁ : 0 ≤ z.1) (hz₂ : 0 ≤ z.2) : reducedFieldOriginExt F δ z = reducedField F δ z := by
  rw [reducedFieldOriginExt_apply, reducedField_apply, reflNonnegExtend_of_nonneg F.p₁ hz₂,
    reflNonnegExtend_of_nonneg F.p₂ hz₂, reflNonnegExtend_of_nonneg F.«λP» hz₂,
    reflNonnegExtend_of_nonneg F.«λR» hz₁]
/-- Fréchet derivative of `reducedFieldOriginExt F δ` at `(0, 0)` equals
`ODE.prodMatrixCLM (originJacobian F δ)` whenever `F.p₁, F.p₂, F.λP, F.λR` have right-hand
derivatives at `0` on `[0, ∞)`. -/
theorem hasFDerivAt_reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ)
    {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁ : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0) (hp₂ : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hlamP : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamR : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0) :
    HasFDerivAt (reducedFieldOriginExt F δ) (ODE.prodMatrixCLM (originJacobian F δ)) (0, 0) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hp₁_z := (hasDerivAt_reflNonnegExtend_zero hp₁).comp_hasFDerivAt (0, 0) hsnd
  have hp₂_z := (hasDerivAt_reflNonnegExtend_zero hp₂).comp_hasFDerivAt (0, 0) hsnd
  have hlamP_z := (hasDerivAt_reflNonnegExtend_zero hlamP).comp_hasFDerivAt (0, 0) hsnd
  have hlamR_z := (hasDerivAt_reflNonnegExtend_zero hlamR).comp_hasFDerivAt (0, 0) hfst
  have hd₁ := (((hp₁_z.sub hp₂_z).mul hlamP_z).mul hfst).add (hlamR_z.mul hsnd)
  have hd₂ := ((((hasFDerivAt_const (1 : ℝ) (0, 0)).sub hp₁_z).add hp₂_z).mul hlamP_z |>.mul
    hfst).sub (((hasFDerivAt_const δ (0, 0)).add hlamR_z).mul hsnd)
  refine (hd₁.prodMk hd₂).congr_fderiv ?_; apply ContinuousLinearMap.ext; intro p; ext
  · simp [ODE.prodMatrixCLM_apply, originJacobian_apply, LineageFeedback.renewalBias_def]
  · simp [ODE.prodMatrixCLM_apply, originJacobian_apply, LineageFeedback.renewalBias_def]; ring
/-- Global `C^1` regularity of `reducedFieldOriginExt F δ` on `ℝ × ℝ` when `F.p₁, F.p₂, F.λP, F.λR`
are `C^1` on `(0, ∞)` with right-continuous derivatives at `0`. -/
theorem contDiff_reducedFieldOriginExt (F : LineageFeedback) (δ : ℝ) {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    ContDiff ℝ 1 (reducedFieldOriginExt F δ) := by
  have hfst : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
  have hsnd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2) := contDiff_snd
  have hp₁_e := (contDiff_reflNonnegExtend hp₁_c1 hp₁_zero hp₁_lim).comp hsnd
  have hp₂_e := (contDiff_reflNonnegExtend hp₂_c1 hp₂_zero hp₂_lim).comp hsnd
  have hlamP_e := (contDiff_reflNonnegExtend hlamP_c1 hlamP_zero hlamP_lim).comp hsnd
  have hlamR_e := (contDiff_reflNonnegExtend hlamR_c1 hlamR_zero hlamR_lim).comp hfst
  have hc₁ := (((hp₁_e.sub hp₂_e).mul hlamP_e).mul hfst).add (hlamR_e.mul hsnd)
  have hc₂ := ((((contDiff_const (c := (1 : ℝ)).sub hp₁_e).add hp₂_e).mul hlamP_e).mul hfst).sub
    ((contDiff_const (c := δ).add hlamR_e).mul hsnd)
  exact contDiffOn_univ.mp ((hc₁.prodMk hc₂).contDiffOn.congr fun x _ ↦ by simp)
/-- Local `C^1` regularity of `reducedFieldOriginExt F δ` at `(0, 0)`. -/
theorem contDiffAt_reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ)
    {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    ContDiffAt ℝ 1 (reducedFieldOriginExt F δ) (0, 0) :=
  (contDiff_reducedFieldOriginExt F δ hp₁_c1 hp₁_zero hp₁_lim hp₂_c1 hp₂_zero hp₂_lim
    hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim).contDiffAt
/-- Every admissible Hill coefficient set gives `HasFDerivAt` for `reducedFieldOriginExt` at
`(0, 0)`. -/
theorem hasFDerivAt_reducedFieldOriginExt_hill_zero (c : HillCoeffs) [IsAdmissibleHill c]
    (δ : ℝ) : HasFDerivAt (reducedFieldOriginExt c.toFeedback δ)
      (ODE.prodMatrixCLM (originJacobian c.toFeedback δ)) (0, 0) :=
  hasFDerivAt_reducedFieldOriginExt_zero c.toFeedback δ
    (hasDerivWithinAt_toFeedback_p₁_zero c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    («hasDerivWithinAt_toFeedback_λP_zero» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
/-- Every admissible Hill coefficient set gives `ContDiffAt ℝ 1` for `reducedFieldOriginExt` at
`(0, 0)`. -/
theorem contDiffAt_reducedFieldOriginExt_hill_zero (c : HillCoeffs) [hc : IsAdmissibleHill c]
    (δ : ℝ) : ContDiffAt ℝ 1 (reducedFieldOriginExt c.toFeedback δ) (0, 0) :=
  contDiffAt_reducedFieldOriginExt_zero c.toFeedback δ
    (contDiffOn_Ioi_toFeedback_p₁ c) (hasDerivWithinAt_toFeedback_p₁_zero c)
    (by rw [HillCoeffs.toFeedback_p₁]; exact tendsto_deriv_hillMap_zero hc.k₁_pos hc.one_le_m₁)
    (contDiffOn_Ioi_toFeedback_p₂ c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    (by rw [HillCoeffs.toFeedback_p₂]; exact tendsto_deriv_hillMap_zero hc.k₂_pos hc.one_le_m₂)
    («contDiffOn_Ioi_toFeedback_λP» c) («hasDerivWithinAt_toFeedback_λP_zero» c)
    (by rw [HillCoeffs.«toFeedback_λP»]; exact tendsto_deriv_hillMap_zero hc.k₃_pos hc.one_le_m₃)
    («contDiffOn_Ioi_toFeedback_λR» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
    (by rw [HillCoeffs.«toFeedback_λR»]; exact tendsto_deriv_hillMap_zero hc.k₄_pos hc.one_le_m₄)
private lemma isLocalForwardODESol_reducedFieldOriginExt_of_quadrant {F : LineageFeedback} {δ : ℝ}
    {z₀ : ℝ × ℝ} {T : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) z₀ T z) :
    ODE.IsLocalForwardODESol (reducedFieldOriginExt F δ) univ z₀ T z := by
  refine ⟨hz.nonneg, hz.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hmem := hz.mem_domain ht
  rw [reducedFieldOriginExt_eq_reducedField F δ hmem.1 hmem.2]
  exact hz.hasDerivWithinAt ht

private lemma isGlobalForwardODESol_reducedFieldOriginExt_of_quadrant {F : LineageFeedback} {δ : ℝ}
    {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) z₀ z) :
    ODE.IsGlobalForwardODESol (reducedFieldOriginExt F δ) univ z₀ z := by
  refine ⟨hz.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hmem := hz.mem_domain ht
  rw [reducedFieldOriginExt_eq_reducedField F δ hmem.1 hmem.2]
  exact hz.hasDerivWithinAt ht

/-- **Extinction regime (`thm:extinction_growth` (i))**: when `0 < δ`, `0 < λ_P(0)`, `0 ≤ λ_R(0)`,
`Δp < Δp_crit`, and all four feedback maps are right-differentiable at `0` on `[0, ∞)`, the origin
Jacobian has negative trace and positive determinant, `(0, 0)` is locally asymptotically stable
for `reducedFieldOriginExt F δ`, and directly for `reducedField F δ` restricted to `[0, ∞)²`
(both Lyapunov stability for local forward solutions and local attractivity for global forward
solutions). -/
theorem origin_extinction_regime {F : LineageFeedback} {δ p₁' p₂' lamP' lamR' : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» 0) (hlamR : 0 ≤ F.«λR» 0)
    (hcrit : F.renewalBias < dpCrit F δ) (hp₁ : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₂ : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0) (hlamP_d : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamR_d : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0) :
    (originJacobian F δ).trace < 0 ∧ 0 < (originJacobian F δ).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt F δ) (0, 0) ∧
    (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) (z 0) T z →
      ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ η > 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) (z 0) z →
      ‖z 0‖ < η → Tendsto z atTop (𝓝 (0, 0))) := by
  have hneg_crit : F.renewalBias < 0 := by
    rw [dpCrit_apply] at hcrit
    have : -F.«λR» 0 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamR) hδ.le
    linarith
  have htr : (originJacobian F δ).trace < 0 := by
    rw [originJacobian_trace]; have := mul_neg_of_neg_of_pos hneg_crit hlamP; linarith
  have hdet : 0 < (originJacobian F δ).det := by
    rw [originJacobian_det F hδ.ne', dpCrit_apply] at *
    have hsum : F.renewalBias + F.«λR» 0 / δ < 0 := by rw [neg_div] at hcrit; linarith
    exact mul_pos_of_neg_of_neg (by nlinarith) hsum
  have hlas : ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt F δ) (0, 0) :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (reducedFieldOriginExt_zero F δ)
      (hasFDerivAt_reducedFieldOriginExt_zero F δ hp₁ hp₂ hlamP_d hlamR_d) htr hdet
  refine ⟨htr, hdet, hlas, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨η, hη, hstab⟩ := hlas.1.2 ε hε
    refine ⟨η, hη, fun T hT z hz h0 t ht ↦ ?_⟩
    rw [← show z t - (0, 0) = z t from Prod.ext (sub_zero _) (sub_zero _)]
    exact hstab T hT z (isLocalForwardODESol_reducedFieldOriginExt_of_quadrant hz)
      (by rwa [show z 0 - (0, 0) = z 0 from Prod.ext (sub_zero _) (sub_zero _)]) t ht
  · obtain ⟨η, hη, hattr⟩ := hlas.2
    exact ⟨η, hη, fun z hz h0 ↦ hattr z
      (isGlobalForwardODESol_reducedFieldOriginExt_of_quadrant hz)
      (by rwa [show z 0 - (0, 0) = z 0 from Prod.ext (sub_zero _) (sub_zero _)])⟩

/-- **Threshold regime (`thm:extinction_growth` (ii))**: when `δ ≠ 0` and `Δp = Δp_crit`, the
origin Jacobian has zero determinant and admits `0` as an explicit characteristic root. -/
theorem origin_threshold_regime {F : LineageFeedback} {δ : ℝ}
    (hδ : δ ≠ 0) (hcrit : F.renewalBias = dpCrit F δ) : (originJacobian F δ).det = 0 ∧
    ((originJacobian F δ).map Complex.ofReal).charpoly.eval 0 = 0 := by
  have hdet : (originJacobian F δ).det = 0 := by
    rw [originJacobian_det F hδ, hcrit, dpCrit_apply]; simp [neg_div]
  refine ⟨hdet, ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.det_fin_two]
  simp [hdet]

/-- **Growth regime (`thm:extinction_growth` (iii))**: when `0 < δ`, `0 < λ_P(0)`, `Δp_crit < Δp`,
and the feedback maps are `C^1` on `(0, ∞)` with right-continuous derivatives at `0`, the origin
Jacobian has strictly negative determinant, a strictly positive real eigenvalue, fails Lyapunov
stability, and admits full hyperbolic saddle local stable and unstable manifold graphs with
non-equilibrium converging forward and backward integral curves. -/
theorem origin_growth_regime {F : LineageFeedback} {δ p₁' p₂' lamP' lamR' : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» 0) (hcrit : dpCrit F δ < F.renewalBias)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    let V := reducedFieldOriginExt F δ; let A := ODE.prodMatrixCLM (originJacobian F δ)
    (originJacobian F δ).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian F δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable V (0, 0) ∧
    (∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (range P ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0)))) := by
  have hdet : (originJacobian F δ).det < 0 := by
    rw [originJacobian_det F hδ.ne', dpCrit_apply] at *
    have hsum : 0 < F.renewalBias + F.«λR» 0 / δ := by rw [neg_div] at hcrit; linarith
    exact mul_neg_of_neg_of_pos (by nlinarith) hsum
  have heig : ∃ μ : ℝ, 0 < μ ∧
      ((originJacobian F δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0 := by
    have hdet_entries : (originJacobian F δ) 0 0 * (originJacobian F δ) 1 1 -
        (originJacobian F δ) 0 1 * (originJacobian F δ) 1 0 < 0 := by rwa [← Matrix.det_fin_two]
    obtain ⟨μ, hμ_pos, hμ_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries
    exact ⟨μ, hμ_pos, (ODE.isPlanarCharRoot_iff_charpoly (originJacobian F δ) μ).mpr hμ_root⟩
  have hf_c1 := contDiffAt_reducedFieldOriginExt_zero F δ hp₁_c1 hp₁_zero hp₁_lim
    hp₂_c1 hp₂_zero hp₂_lim hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim
  have hf_fderiv := hasFDerivAt_reducedFieldOriginExt_zero F δ hp₁_zero hp₂_zero hlamP_zero
    hlamR_zero
  have hdet_clm : (ODE.prodMatrixCLM (originJacobian F δ) (1, 0)).1 *
      (ODE.prodMatrixCLM (originJacobian F δ) (0, 1)).2 -
      (ODE.prodMatrixCLM (originJacobian F δ) (0, 1)).1 *
      (ODE.prodMatrixCLM (originJacobian F δ) (1, 0)).2 < 0 := by
    simpa [ODE.prodMatrixCLM_apply, Matrix.det_fin_two] using hdet
  exact ⟨hdet, heig, ODE.not_isLyapunovStable_of_contDiffAt_det_neg
      (reducedFieldOriginExt_zero F δ) hf_c1 hf_fderiv hdet,
    ODE.exists_planar_saddle_localManifolds_of_det_neg (n := 1) le_rfl hf_c1
      (reducedFieldOriginExt_zero F δ) hf_fderiv hdet_clm⟩

private noncomputable def prodToEuclOrigin : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z.1 else z.2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma norm_prodToEuclOrigin_le (z : ℝ × ℝ) : ‖prodToEuclOrigin z‖ ≤ 2 * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h1 : |z.1| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h2 : |z.2| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hsq1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.1]
  have hsq2 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.2]
  change z.1 ^ 2 + z.2 ^ 2 ≤ (2 * ‖z‖) ^ 2
  nlinarith [sq_nonneg ‖z‖]

private noncomputable def clampOriginBox {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((Set.projIcc (-R) R (by linarith) z.1 : ℝ),
   (Set.projIcc (-R) R (by linarith) z.2 : ℝ))

private lemma clampOriginBox_mem {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) :
    clampOriginBox hR z ∈ Icc (-R) R ×ˢ Icc (-R) R :=
  ⟨(Set.projIcc (-R) R (by linarith) z.1).2, (Set.projIcc (-R) R (by linarith) z.2).2⟩

private lemma clampOriginBox_eq_self {R : ℝ} (hR : 0 ≤ R) {z : ℝ × ℝ}
    (hz : z ∈ Icc (-R) R ×ˢ Icc (-R) R) : clampOriginBox hR z = z := by
  simp [clampOriginBox, Set.projIcc_of_mem (by linarith) hz.1,
    Set.projIcc_of_mem (by linarith) hz.2]

private lemma lipschitzWith_one_clampOriginBox {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clampOriginBox hR) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, clampOriginBox]
  have h1 : dist (Set.projIcc (-R) R (by linarith) u.1 : ℝ)
      (Set.projIcc (-R) R (by linarith) v.1 : ℝ) ≤ dist u.1 v.1 := by
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (a := -R) (b := R) (by linarith)).dist_le_mul u.1 v.1
  have h2 : dist (Set.projIcc (-R) R (by linarith) u.2 : ℝ)
      (Set.projIcc (-R) R (by linarith) v.2 : ℝ) ≤ dist u.2 v.2 := by
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (a := -R) (b := R) (by linarith)).dist_le_mul u.2 v.2
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

private lemma quadrant_nonneg_of_inward_contDiff {V : (ℝ × ℝ) → (ℝ × ℝ)} {R T : ℝ}
    (hR : 0 ≤ R) (_hT : 0 ≤ T) (hV : ContDiff ℝ 1 V)
    (hV_inward : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
      (q.1 = 0 → 0 ≤ (V q).1) ∧ (q.2 = 0 → 0 ≤ (V q).2))
    {w : ℝ → ℝ × ℝ} (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt w (V (w t)) t)
    (hw_mem : ∀ t ∈ Icc 0 T, w t ∈ Icc (-R) R ×ˢ Icc (-R) R)
    (hw0 : 0 ≤ (w 0).1 ∧ 0 ≤ (w 0).2) :
    ∀ t ∈ Icc 0 T, 0 ≤ (w t).1 ∧ 0 ≤ (w t).2 := by
  have hloc : LocallyLipschitzOn (Icc (-R) R ×ˢ Icc (-R) R) V := fun x _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := hV.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod isCompact_Icc)
  let vC : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ q ↦ V (clampOriginBox hR q)
  have hvC_eq : ∀ t ∈ Ioo 0 T, vC t (w t) = V (w t) := fun t ht ↦ by
    simp [vC, clampOriginBox_eq_self hR (hw_mem t (Ioo_subset_Icc_self ht))]
  have hvC_lip : ∀ u v : ℝ × ℝ, ‖vC 0 u - vC 0 v‖ ≤ (L : ℝ) * ‖u - v‖ := fun u v ↦ by
    have h1 := hL.dist_le_mul (clampOriginBox hR u) (clampOriginBox_mem hR u)
      (clampOriginBox hR v) (clampOriginBox_mem hR v)
    have h2 := (lipschitzWith_one_clampOriginBox hR).dist_le_mul u v
    simp only [NNReal.coe_one, one_mul] at h2
    simpa only [vC, dist_eq_norm] using h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ prodToEuclOrigin (w t)
  let vE : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y ↦ prodToEuclOrigin (vC t (y 0, y 1))
  have hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 2) := by
    refine ODE.mem_nonnegOrthant_of_inward (v := vE) (L := 2 * (L : ℝ))
      (prodToEuclOrigin.continuous.comp_continuousOn hw_cont) (fun t ht ↦ ?_) (fun i ↦ ?_)
      (fun t _ y z ↦ ?_) (fun t _ y hy i hi ↦ ?_)
    · change HasDerivAt (prodToEuclOrigin ∘ w) (prodToEuclOrigin (vC t (w t))) t
      rw [hvC_eq t ht]; exact prodToEuclOrigin.hasFDerivAt.comp_hasDerivAt t (hw_deriv t ht)
    · fin_cases i <;> [exact hw0.1; exact hw0.2]
    · rw [show vE t y - vE t z = prodToEuclOrigin (vC t (y 0, y 1) - vC t (z 0, z 1)) by
        simp [vE, map_sub]]
      have hpr : ‖((y 0, y 1) : ℝ × ℝ) - (z 0, z 1)‖ ≤ ‖y - z‖ := by
        rw [Prod.norm_def]
        exact max_le (PiLp.norm_apply_le (y - z) 0) (PiLp.norm_apply_le (y - z) 1)
      calc ‖prodToEuclOrigin (vC t (y 0, y 1) - vC t (z 0, z 1))‖
        _ ≤ 2 * ‖vC t (y 0, y 1) - vC t (z 0, z 1)‖ := norm_prodToEuclOrigin_le _
        _ ≤ 2 * ((L : ℝ) * ‖((y 0, y 1) : ℝ × ℝ) - (z 0, z 1)‖) :=
            mul_le_mul_of_nonneg_left (hvC_lip _ _) zero_le_two
        _ ≤ (2 * (L : ℝ)) * ‖y - z‖ := by nlinarith [L.coe_nonneg, hpr]
    · have hc0 : 0 ≤ (clampOriginBox hR (y 0, y 1)).1 ∧
          0 ≤ (clampOriginBox hR (y 0, y 1)).2 := by
        have hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ (Set.projIcc (-R) R (by linarith) r : ℝ) := fun r hr ↦ by
          by_cases hle : r ≤ R
          · rw [Set.projIcc_of_mem (by linarith) ⟨by linarith, hle⟩]; exact hr
          · rw [Set.projIcc_of_right_le (by linarith) (le_of_not_ge hle)]; exact hR
        exact ⟨hp (y 0) (hy 0), hp (y 1) (hy 1)⟩
      have hin := hV_inward (clampOriginBox hR (y 0, y 1)) hc0.1 hc0.2
      fin_cases i
      · have hy0 : y 0 = 0 := by simpa using hi
        exact hin.1 (by simp [clampOriginBox, hy0, Set.projIcc_of_mem (by linarith)
          (⟨neg_nonpos.mpr hR, hR⟩ : (0 : ℝ) ∈ Icc (-R) R)])
      · have hy1 : y 1 = 0 := by simpa using hi
        exact hin.2 (by simp [clampOriginBox, hy1, Set.projIcc_of_mem (by linarith)
          (⟨neg_nonpos.mpr hR, hR⟩ : (0 : ℝ) ∈ Icc (-R) R)])
  exact fun t ht ↦ ⟨hx_nn t ht 0, hx_nn t ht 1⟩

private lemma exp_smul_apply_of_eig
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {v : E} {μ : ℝ} (hv : A v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (t * μ) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = ((t * μ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show ((t • A) * (t • A) ^ k) v = (t • A) (((t • A) ^ k) v) from rfl,
        ih, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']; ring_nf
  have hsum_real : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t * μ) ^ k)) (Real.exp (t * μ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  have hsum_ev := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.apply ℝ E v) (ContinuousLinearMap.apply ℝ E v).continuous
  refine hsum_ev.unique ?_
  convert hsum_real.smul_const v using 1
  ext k; simp [hpow k, smul_smul]

private lemma not_quadrantLyapunovStable_of_backward_curve {F : LineageFeedback} {δ : ℝ}
    (hbwd : ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField F δ w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) :
    ¬ (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) (z 0) T z →
      ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) := by
  intro hstab
  obtain ⟨y, hy_curve, hy_mem, hy0, hytend⟩ := hbwd
  obtain ⟨η, hη, hctrl⟩ := hstab ‖y 0‖ (norm_pos_iff.mpr hy0)
  obtain ⟨M, hM⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp hytend η hη)
  let t₀ : ℝ := min M (-1)
  have ht₀_M : t₀ ≤ M := min_le_left M (-1)
  let T : ℝ := -t₀
  let z : ℝ → ℝ × ℝ := fun s ↦ y (t₀ + s)
  have hT_nn : 0 ≤ T := by
    have : t₀ ≤ -1 := min_le_right M (-1)
    dsimp [T]; linarith
  have hz_sol : ODE.IsLocalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) (z 0) T z := by
    refine ⟨hT_nn, rfl, fun s hs ↦ hy_mem (t₀ + s) ?_, ?_⟩
    · exact mem_Iic.mpr (by dsimp [T] at hs; linarith [hs.2])
    · intro s hs
      have hts : t₀ + s ∈ Iic (0 : ℝ) := mem_Iic.mpr (by dsimp [T] at hs; linarith [hs.2])
      have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₀
      have hcomp := (hy_curve (t₀ + s) hts).scomp s (hlin.hasDerivWithinAt (s := Icc 0 T))
        (fun u hu ↦ mem_Iic.mpr (by dsimp [T] at hu; linarith [mem_Icc.mp hu |>.2]))
      simpa [z, Function.comp_def] using hcomp
  have hz0 : ‖z 0‖ < η := by
    dsimp [z]; rw [add_zero, ← dist_zero_right]; exact hM t₀ ht₀_M
  have hT_mem : T ∈ Icc 0 T := ⟨hT_nn, le_rfl⟩
  have hlt := hctrl T hT_nn z hz_sol hz0 T hT_mem
  have hzT : z T = y 0 := by simp [z, T]
  rw [hzT] at hlt
  exact lt_irrefl ‖y 0‖ hlt

/-- **Quadrant growth regime (`thm:extinction_growth` (iii))**: under the hypotheses of
`origin_growth_regime` together with the standing boundary signs `0 ≤ λ_R(0)` and `Δp ≤ 1`,
`(0, 0)` fails Lyapunov stability directly for `reducedField F δ` on `[0, ∞)²`, and
`reducedField F δ` admits a genuine non-equilibrium backward integral curve on `(-∞, 0]` remaining
inside `[0, ∞)²` and converging to `(0, 0)` as `t → -∞`. -/
theorem origin_growth_regime_quadrant {F : LineageFeedback} {δ p₁' p₂' lamP' lamR' : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» 0) (hlamR_nn : 0 ≤ F.«λR» 0)
    (hbias : F.renewalBias ≤ 1) (hcrit : dpCrit F δ < F.renewalBias)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    ¬ (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol (reducedField F δ) (Ici 0 ×ˢ Ici 0) (z 0) T z →
        ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField F δ w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  suffices hbwd : ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField F δ w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0)) from
    ⟨not_quadrantLyapunovStable_of_backward_curve hbwd, hbwd⟩
  rcases hbias.eq_or_lt with hbias_eq | hbias_lt
  · let y : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (F.«λP» 0 * t), 0)
    have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp (F.«λP» 0 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlamP)
    refine ⟨y, fun t _ ↦ ?_, fun t _ ↦ ⟨(Real.exp_pos _).le, le_rfl⟩,
      by simp [y], hlim1.prodMk_nhds tendsto_const_nhds⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (F.«λP» 0 * s))
        (F.«λP» 0 * Real.exp (F.«λP» 0 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (F.«λP» 0)).exp
    have hval : (fun _ : ℝ ↦ fun w : ℝ × ℝ ↦ reducedField F δ w) t (y t) =
        (F.«λP» 0 * Real.exp (F.«λP» 0 * t), 0) := by
      have hrb : F.p₁ 0 - F.p₂ 0 = 1 := by
        rw [← LineageFeedback.renewalBias_def]; exact hbias_eq
      have hrb2 : 1 - F.p₁ 0 + F.p₂ 0 = 0 := by linarith
      simp [y, reducedField_apply, hrb, hrb2]
    rw [hval]
    exact hd1.hasDerivWithinAt.prodMk (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · let V := reducedFieldOriginExt F δ
    let M := originJacobian F δ
    let A := ODE.prodMatrixCLM M
    have hV_cd : ContDiff ℝ 1 V := contDiff_reducedFieldOriginExt F δ
      hp₁_c1 hp₁_zero hp₁_lim hp₂_c1 hp₂_zero hp₂_lim
      hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim
    have hf_c1 : ContDiffAt ℝ 1 V (0, 0) := hV_cd.contDiffAt
    have hf_fderiv : HasFDerivAt V A (0, 0) :=
      hasFDerivAt_reducedFieldOriginExt_zero F δ hp₁_zero hp₂_zero hlamP_zero hlamR_zero
    obtain ⟨_, ⟨μ, hμ_pos, hμ_char⟩, _, P, hP, hAP, hP_ne, _,
        ⟨K, α, hK, hα, hs, hu⟩, _⟩ :=
      origin_growth_regime hδ hlamP hcrit hp₁_c1 hp₁_zero hp₁_lim hp₂_c1 hp₂_zero hp₂_lim
        hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim
    have hμ_root : ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) (μ : ℂ) :=
      (ODE.isPlanarCharRoot_iff_charpoly M μ).mp hμ_char
    have hμ_eq : μ ^ 2 - (M 0 0 + M 1 1) * μ + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
      have hc := hμ_root
      rw [ODE.isPlanarCharRoot_iff] at hc
      exact Complex.ofReal_injective (by simpa using hc)
    let v : ℝ × ℝ := (μ + δ + F.«λR» 0, (1 - F.renewalBias) * F.«λP» 0)
    have hv1 : 0 < v.1 := by dsimp [v]; linarith
    have hv2 : 0 < v.2 := mul_pos (sub_pos.mpr hbias_lt) hlamP
    have hv_ne : v ≠ 0 := fun h ↦ hv1.ne' (by rw [h]; rfl)
    have hv_eig : A v = μ • v := by
      ext
      · change M 0 0 * v.1 + M 0 1 * v.2 = μ * v.1
        have hμ_exp : μ ^ 2 - (M 0 0 + M 1 1) * μ + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := hμ_eq
        simp only [M, originJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hμ_exp
        simp only [M, originJacobian_apply, v, Fin.isValue, ↓reduceIte, one_ne_zero]
        linear_combination -hμ_exp
      · change M 1 0 * v.1 + M 1 1 * v.2 = μ * v.2
        simp [M, originJacobian_apply, v]; ring
    have hPv : P v = 0 := by
      by_contra hPv_ne
      have hPv_eig : A (P v) = μ • P v := by
        have hcomm := DFunLike.congr_fun hAP.eq v
        change A (P v) = P (A v) at hcomm
        rw [hcomm, hv_eig, map_smul]
      have hnorm_pos : 0 < ‖P v‖ := norm_pos_iff.mpr hPv_ne
      let B : ℝ := (K : ℝ) * ‖v‖ / ‖P v‖ + 1
      have hB_pos : 0 < B := by positivity
      let T : ℝ := max 0 (Real.log B / μ)
      have hT_nn : 0 ≤ T := le_max_left 0 _
      have hbd := hs T hT_nn v
      rw [exp_smul_apply_of_eig A hPv_eig T, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] at hbd
      have hexp_le1 : Real.exp (-(α : ℝ) * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr α.coe_nonneg) hT_nn)
      have hbd1 : Real.exp (μ * T) * ‖P v‖ ≤ (K : ℝ) * ‖v‖ := by
        have hmul : (K : ℝ) * Real.exp (-(α : ℝ) * T) * ‖v‖ ≤ (K : ℝ) * ‖v‖ := by
          have := mul_le_mul_of_nonneg_left hexp_le1 K.coe_nonneg
          nlinarith [norm_nonneg v]
        simpa [mul_comm] using hbd.trans hmul
      have hbd2 : Real.exp (μ * T) ≤ (K : ℝ) * ‖v‖ / ‖P v‖ := (le_div_iff₀ hnorm_pos).mpr hbd1
      have hlog_le : Real.log B ≤ μ * T := by
        have h1 : Real.log B / μ ≤ T := le_max_right 0 _
        have h2 := (div_le_iff₀ hμ_pos).mp h1
        linarith
      have hB_le : B ≤ Real.exp (μ * T) := by
        calc B = Real.exp (Real.log B) := (Real.exp_log hB_pos).symm
          _ ≤ Real.exp (μ * T) := Real.exp_le_exp.mpr hlog_le
      dsimp [B] at hB_le
      linarith
    have hrange_span : ∀ z ∈ range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P), ∃ c : ℝ, z = c • v := by
      intro z ⟨w₀, hw₀⟩
      have hPz : P z = 0 := by
        rw [← hw₀, sub_apply, ContinuousLinearMap.id_apply, map_sub]
        have hPP : P (P w₀) = P w₀ := by
          change (P * P) w₀ = P w₀; rw [hP.eq]
        rw [hPP, sub_self]
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : ℝ × ℝ, P w₁ ≠ 0 := by
        by_contra h; push Not at h
        exact hP_ne (ContinuousLinearMap.ext fun w ↦ by simpa using h w)
      let u := P w₁
      have hPu : P u = u := by
        change (P * P) w₁ = P w₁; rw [hP.eq]
      let d : ℝ := u.1 * v.2 - u.2 * v.1
      have hd_ne : d ≠ 0 := by
        intro hd0
        have heq0 : u.1 • v - v.1 • u = 0 := by
          ext
          · simp [smul_eq_mul]; ring
          · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
            dsimp [d] at hd0; linear_combination hd0
        have hP0 := congrArg P heq0
        simp only [map_sub, map_smul, hPv, smul_zero, hPu, zero_sub, neg_eq_zero, map_zero] at hP0
        have hv1_ne : v.1 ≠ 0 := hv1.ne'
        exact hw₁ ((smul_eq_zero.mp hP0).resolve_left hv1_ne)
      let c₁ : ℝ := (z.1 * v.2 - z.2 * v.1) / d
      let c₂ : ℝ := (u.1 * z.2 - u.2 * z.1) / d
      have hcomb : z = c₁ • u + c₂ • v := by
        ext <;> dsimp [c₁, c₂] <;> field_simp [hd_ne] <;> dsimp [d] <;> ring
      have hPc : P z = c₁ • u := by
        rw [hcomb, map_add, map_smul, map_smul, hPu, hPv, smul_zero, add_zero]
      rw [hPz] at hPc
      have hc₁ : c₁ = 0 := (smul_eq_zero.mp hPc.symm).resolve_right hw₁
      exact ⟨c₂, by rw [hcomb, hc₁, zero_smul, zero_add]⟩
    obtain ⟨rᵤ, hrᵤ, ρᵤ, hρᵤ, gᵤ, _, _, hgᵤ_zero, hgᵤ_fderiv, _, hQgᵤ, _, hsetᵤ, htendᵤ⟩ :=
      ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt A P hs hu hα hP hAP le_rfl
        hf_c1 (reducedFieldOriginExt_zero F δ) hf_fderiv
    let m : ℝ := min v.1 v.2
    have hm_pos : 0 < m := lt_min hv1 hv2
    let ε₁ : ℝ := m / (2 * (‖v‖ + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨η₁, hη₁_pos, hη₁_bd⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hgᵤ_fderiv.isLittleO) hε₁_pos)
    have hsign_cone : ∀ c : ℝ, ‖c • v‖ < η₁ →
        (0 < c → 0 < (c • v + gᵤ (c • v)).1 ∧ 0 < (c • v + gᵤ (c • v)).2) ∧
        (c < 0 → (c • v + gᵤ (c • v)).1 < 0 ∧ (c • v + gᵤ (c • v)).2 < 0) := by
      intro c hc
      have hgb : ‖gᵤ (c • v)‖ ≤ (m / 2) * |c| := by
        have h1 := hη₁_bd (y := c • v) (by simpa [dist_zero_right] using hc)
        simp only [hgᵤ_zero, sub_zero, zero_apply] at h1
        have h2 : ‖c • v‖ = |c| * ‖v‖ := by simp [norm_smul]
        rw [h2] at h1
        have h3 : ε₁ * (|c| * ‖v‖) ≤ (m / 2) * |c| := by
          have hv_le : ‖v‖ ≤ ‖v‖ + 1 := by linarith
          calc ε₁ * (|c| * ‖v‖) = (m / (2 * (‖v‖ + 1)) * ‖v‖) * |c| := by dsimp [ε₁]; ring
            _ ≤ (m / 2) * |c| := mul_le_mul_of_nonneg_right
              (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith)
              (abs_nonneg c)
        exact h1.trans h3
      have hg1 : |(gᵤ (c • v)).1| ≤ (m / 2) * |c| :=
        (by simp [Prod.norm_def] : |(gᵤ (c • v)).1| ≤ ‖gᵤ (c • v)‖).trans hgb
      have hg2 : |(gᵤ (c • v)).2| ≤ (m / 2) * |c| :=
        (by simp [Prod.norm_def] : |(gᵤ (c • v)).2| ≤ ‖gᵤ (c • v)‖).trans hgb
      refine ⟨fun hc_pos ↦ ?_, fun hc_neg ↦ ?_⟩
      · rw [abs_of_pos hc_pos] at hg1 hg2
        have h1 := (abs_le.mp hg1).1; have h2 := (abs_le.mp hg2).1
        have hm1 : m ≤ v.1 := min_le_left _ _; have hm2 : m ≤ v.2 := min_le_right _ _
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [abs_of_neg hc_neg] at hg1 hg2
        have h1 := (abs_le.mp hg1).2; have h2 := (abs_le.mp hg2).2
        have hm1 : m ≤ v.1 := min_le_left _ _; have hm2 : m ≤ v.2 := min_le_right _ _
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith⟩
    let ρ' : ℝ := min (ρᵤ / 2) (η₁ / 2)
    have hρ'_pos : 0 < ρ' := lt_min (half_pos hρᵤ) (half_pos hη₁_pos)
    let s : ℝ := ρ' / ‖v‖
    have hs_pos : 0 < s := div_pos hρ'_pos (norm_pos_iff.mpr hv_ne)
    have hsv_norm : ‖s • v‖ = ρ' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      dsimp [s]; field_simp [(norm_pos_iff.mpr hv_ne).ne']
    have hsv_mem_ball : s • v ∈ closedBall 0 ρᵤ := by
      rw [mem_closedBall, dist_zero_right, hsv_norm]
      exact (min_le_left _ _).trans (half_le_self hρᵤ.le)
    have hsv_mem_range : s • v ∈ range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) :=
      ⟨s • v, by simp only [sub_apply, ContinuousLinearMap.id_apply, map_smul, hPv, sub_zero]⟩
    have hmem_graph : s • v + gᵤ (s • v) ∈
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 rᵤ)) ∧ ‖z - P z‖ ≤ ρᵤ} := by
      rw [hsetᵤ]; exact ⟨s • v, ⟨hsv_mem_range, hsv_mem_ball⟩, rfl⟩
    obtain ⟨⟨y_s, hy_s_curve, hy_s_zero, hy_s_maps⟩, _⟩ := hmem_graph
    have hy_s_curve' : IsIntegralCurveOn y_s (fun _ w ↦ V w) (Iic 0) := by
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl] using hy_s_curve
    have hy_s_tend : Tendsto y_s atBot (𝓝 (0, 0)) := htendᵤ y_s hy_s_curve hy_s_maps
    have hnorm_s_lt : ‖s • v‖ < η₁ := by
      rw [hsv_norm]
      exact (min_le_right (ρᵤ / 2) (η₁ / 2)).trans_lt (half_lt_self hη₁_pos)
    have hy_s_pos0 : 0 < (y_s 0).1 ∧ 0 < (y_s 0).2 := by
      rw [hy_s_zero]
      exact (hsign_cone s hnorm_s_lt).1 hs_pos
    have hproj_tend : Tendsto (fun t ↦ y_s t - P (y_s t)) atBot (𝓝 (0, 0)) := by
      have hcont : Continuous (fun w : ℝ × ℝ ↦ w - P w) := continuous_id.sub P.continuous
      have hcomp : Tendsto (fun t ↦ y_s t - P (y_s t)) atBot (𝓝 ((0, 0) - P (0, 0))) :=
        (hcont.tendsto (0, 0)).comp hy_s_tend
      rwa [show ((0, 0) : ℝ × ℝ) - P (0, 0) = (0, 0) by
        rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero, sub_zero]] at hcomp
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hproj_tend ρ' hρ'_pos)
    let T₀ : ℝ := min M₀ 0
    have hT₀_le : T₀ ≤ 0 := min_le_right M₀ 0
    have hgraph_le : ∀ t ≤ T₀, ∃ c : ℝ, y_s t - P (y_s t) = c • v ∧ y_s t = c • v + gᵤ (c • v) := by
      intro t ht
      have ht_le0 : t ≤ 0 := ht.trans hT₀_le
      have ht_M₀ : t ≤ M₀ := ht.trans (min_le_left M₀ 0)
      have hbd_proj : ‖y_s t - P (y_s t)‖ < ρ' := by
        rw [← dist_zero_right]; exact hM₀ t ht_M₀
      have hbd_rho : ‖y_s t - P (y_s t)‖ ≤ ρᵤ :=
        hbd_proj.le.trans ((min_le_left _ _).trans (half_le_self hρᵤ.le))
      have hshift_in : y_s t ∈ {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 rᵤ)) ∧ ‖z - P z‖ ≤ ρᵤ} := by
        refine ⟨⟨fun u ↦ y_s (u + t), fun u hu ↦ ?_, by simp, fun u hu ↦ hy_s_maps (by
          exact mem_Iic.mpr (by linarith [mem_Iic.mp hu]))⟩, hbd_rho⟩
        have hut : u + t ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith [mem_Iic.mp hu])
        have hlin : HasDerivAt (fun r : ℝ ↦ r + t) 1 u := by
          simpa using (hasDerivAt_id u).add_const t
        have hcomp := (hy_s_curve (u + t) hut).scomp u (hlin.hasDerivWithinAt (s := Iic 0))
          (fun r hr ↦ mem_Iic.mpr (by linarith [mem_Iic.mp hr]))
        simpa [Function.comp_def] using hcomp
      rw [hsetᵤ] at hshift_in
      obtain ⟨z_t, ⟨hz_t_range, _⟩, hz_t_eq⟩ := hshift_in
      have hz_t_id : z_t = y_s t - P (y_s t) := by
        have hQ_zt : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z_t = z_t := by
          obtain ⟨w, hw⟩ := hz_t_range; rw [← hw]
          simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
          have hPP : P (P w) = P w := by change (P * P) w = P w; rw [hP.eq]
          rw [hPP]; abel
        have hQ_ys := congrArg (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) hz_t_eq
        simp only [map_add, hQgᵤ, add_zero, hQ_zt, sub_apply,
          ContinuousLinearMap.id_apply] at hQ_ys
        exact hQ_ys
      obtain ⟨c, hc⟩ := hrange_span z_t hz_t_range
      refine ⟨c, ?_, ?_⟩
      · rw [← hz_t_id, hc]
      · rw [← hz_t_eq, hc]
    have hy_s_ne_zero : ∀ t ≤ 0, y_s t ≠ (0, 0) := by
      intro t ht hzero
      have hloc_V : LocallyLipschitzOn univ V := fun x _ ↦
        let ⟨K, U, hU, hK⟩ := hV_cd.contDiffAt.exists_lipschitzOnWith
        ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
      let x₁ : ℝ → ℝ × ℝ := fun u ↦ y_s (t + u)
      let x₂ : ℝ → ℝ × ℝ := fun _ ↦ (0, 0)
      have hx₁ : ODE.IsLocalForwardODESol V univ (0, 0) (-t) x₁ := by
        refine ⟨by linarith, by simp [x₁, hzero], fun _ _ ↦ mem_univ _, fun u hu ↦ ?_⟩
        have htu : t + u ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith [mem_Icc.mp hu |>.2])
        have hlin : HasDerivAt (fun r : ℝ ↦ t + r) 1 u := by
          simpa using (hasDerivAt_id u).const_add t
        have hcomp := (hy_s_curve' (t + u) htu).scomp u (hlin.hasDerivWithinAt (s := Icc 0 (-t)))
          (fun r hr ↦ mem_Iic.mpr (by linarith [mem_Icc.mp hr |>.2]))
        simpa [x₁, Function.comp_def] using hcomp
      have hx₂ : ODE.IsLocalForwardODESol V univ (0, 0) (-t) x₂ :=
        ⟨by linarith, rfl, fun _ _ ↦ mem_univ _, fun u _ ↦ by
          change HasDerivWithinAt x₂ (reducedFieldOriginExt F δ (0, 0)) (Icc 0 (-t)) u
          rw [reducedFieldOriginExt_zero]
          exact (hasDerivAt_const u ((0 : ℝ × ℝ))).hasDerivWithinAt⟩
      have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hloc_V hx₁ hx₂
      have h0 := heq ⟨by linarith, le_rfl⟩
      simp only [x₁, x₂, add_neg_cancel] at h0
      exact hy_s_pos0.1.ne' (by rw [h0])
    have hnot_neg_T₀ : ¬ ((y_s T₀).1 ≤ 0 ∧ (y_s T₀).2 ≤ 0) := by
      intro ⟨hT1, hT2⟩
      let w : ℝ → ℝ × ℝ := fun u ↦ -y_s (T₀ + u)
      let Vneg : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ -V (-q)
      have hVneg_cd : ContDiff ℝ 1 Vneg := (hV_cd.comp contDiff_neg).neg
      have hVneg_inward : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
          (q.1 = 0 → 0 ≤ (Vneg q).1) ∧ (q.2 = 0 → 0 ≤ (Vneg q).2) := by
        intro q hq1 hq2
        refine ⟨fun hq1_0 ↦ ?_, fun hq2_0 ↦ ?_⟩
        · have hV1 : (V (-q)).1 = -F.«λR» 0 * q.2 := by
            simp [V, reducedFieldOriginExt_apply, hq1_0]
          dsimp [Vneg]; simp only [hV1, neg_mul, neg_neg]
          exact mul_nonneg hlamR_nn hq2
        · have hV2 : (V (-q)).2 = -(1 - F.renewalBias) * F.«λP» 0 * q.1 := by
            simp [V, reducedFieldOriginExt_apply, hq2_0, LineageFeedback.renewalBias_def]; ring
          dsimp [Vneg]; simp only [hV2]
          have h0 : 0 ≤ (1 - F.renewalBias) * F.«λP» 0 * q.1 :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hbias) hlamP.le) hq1
          linarith
      have hw_cont : ContinuousOn w (Icc 0 (-T₀)) := by
        have hyc : ContinuousOn y_s (Iic 0) := fun t ht ↦ (hy_s_curve' t ht).continuousWithinAt
        have hadd : Continuous (fun s : ℝ ↦ T₀ + s) := continuous_const.add continuous_id
        exact (hyc.comp hadd.continuousOn fun u hu ↦
          mem_Iic.mpr (by change T₀ + u ≤ 0; linarith [mem_Icc.mp hu |>.2])).neg
      have hw_deriv : ∀ u ∈ Ioo 0 (-T₀), HasDerivAt w (Vneg (w u)) u := by
        intro u hu
        have hTu_lt : T₀ + u < 0 := by linarith [mem_Ioo.mp hu |>.2]
        have hd_y : HasDerivAt y_s (V (y_s (T₀ + u))) (T₀ + u) :=
          (hy_s_curve' (T₀ + u) hTu_lt.le).hasDerivAt (Iic_mem_nhds hTu_lt)
        have hlin : HasDerivAt (fun s : ℝ ↦ T₀ + s) 1 u := by
          simpa using (hasDerivAt_id u).const_add T₀
        have hcomp : HasDerivAt (fun s ↦ y_s (T₀ + s)) (V (y_s (T₀ + u))) u := by
          simpa [Function.comp_def] using hd_y.scomp u hlin
        have hneg := (-ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u hcomp
        simpa [w, Vneg, Function.comp_def, neg_neg] using hneg
      have hw_mem : ∀ u ∈ Icc 0 (-T₀), w u ∈ Icc (-rᵤ) rᵤ ×ˢ Icc (-rᵤ) rᵤ := by
        intro u hu
        have hnorm : ‖w u‖ ≤ rᵤ := by
          have htu : T₀ + u ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith [mem_Icc.mp hu |>.2])
          have hmem := hy_s_maps htu
          simpa [w, mem_closedBall, dist_zero_right, norm_neg] using hmem
        rw [Prod.norm_def] at hnorm
        have ha1 : |(w u).1| ≤ rᵤ := (le_max_left _ _).trans hnorm
        have ha2 : |(w u).2| ≤ rᵤ := (le_max_right _ _).trans hnorm
        exact ⟨abs_le.mp ha1, abs_le.mp ha2⟩
      have hres := quadrant_nonneg_of_inward_contDiff hrᵤ.le (by linarith) hVneg_cd hVneg_inward
        hw_cont hw_deriv hw_mem ⟨by simp [w, hT1], by simp [w, hT2]⟩ (-T₀)
        ⟨by linarith, le_rfl⟩
      have hy0_le : (y_s 0).1 ≤ 0 ∧ (y_s 0).2 ≤ 0 := by simpa [w] using hres
      linarith [hy_s_pos0.1]
    have hpos_le : ∀ t ≤ T₀, 0 < (y_s t).1 ∧ 0 < (y_s t).2 := by
      let φ : ℝ → ℝ := fun t ↦ (y_s t - P (y_s t)).1 / v.1
      have hφ_pos : ∀ t ≤ T₀, φ t = 0 → False := fun t ht hφ0 ↦ by
        obtain ⟨c, hc_proj, hc_eq⟩ := hgraph_le t ht
        have hc0 : c = 0 := by
          have h1 : (y_s t).1 - (P (y_s t)).1 = c * v.1 := by
            simpa [Prod.fst_sub, smul_eq_mul] using congrArg Prod.fst hc_proj
          dsimp [φ] at hφ0; rw [h1, mul_div_cancel_right₀ c hv1.ne'] at hφ0; exact hφ0
        have hy_zero : y_s t = (0, 0) := by rw [hc_eq, hc0, zero_smul, zero_add, hgᵤ_zero]; rfl
        exact hy_s_ne_zero t (ht.trans hT₀_le) hy_zero
      have hφ_T₀_pos : 0 < φ T₀ := by
        obtain ⟨c, hc_proj, hc_eq⟩ := hgraph_le T₀ le_rfl
        have hφ_eq : φ T₀ = c := by
          have h1 : (y_s T₀).1 - (P (y_s T₀)).1 = c * v.1 := by
            simpa [Prod.fst_sub, smul_eq_mul] using congrArg Prod.fst hc_proj
          dsimp [φ]; rw [h1, mul_div_cancel_right₀ c hv1.ne']
        have hc_norm : ‖c • v‖ < η₁ := by
          rw [← hc_proj]
          have hlt0 : ‖y_s T₀ - P (y_s T₀)‖ < ρ' := by
            rw [← dist_zero_right]; exact hM₀ T₀ (min_le_left M₀ 0)
          exact hlt0.trans_le ((min_le_right _ _).trans (half_lt_self hη₁_pos).le)
        rw [hφ_eq]
        rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
        · exfalso; apply hnot_neg_T₀
          rw [hc_eq]
          have hlt := (hsign_cone c hc_norm).2 hc_neg
          exact ⟨hlt.1.le, hlt.2.le⟩
        · exfalso; exact hφ_pos T₀ le_rfl (by simpa using hφ_eq)
        · exact hc_pos
      intro t ht
      have hc_pos : 0 < φ t := by
        by_contra hle; push Not at hle
        have hφ_cont : ContinuousOn φ (Icc t T₀) := by
          have hyc : ContinuousOn y_s (Iic 0) := fun s hs ↦ (hy_s_curve' s hs).continuousWithinAt
          have hsub : ContinuousOn (fun s ↦ y_s s - P (y_s s)) (Icc t T₀) :=
            (hyc.mono fun s hs ↦ (mem_Icc.mp hs).2.trans hT₀_le).sub
              (P.continuous.comp_continuousOn (hyc.mono fun s hs ↦ (mem_Icc.mp hs).2.trans hT₀_le))
          exact ((continuous_fst.comp_continuousOn hsub).div_const v.1)
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht hφ_cont ⟨hle, hφ_T₀_pos.le⟩
        exact hφ_pos u hu.2 hu0
      obtain ⟨c, hc_proj, hc_eq⟩ := hgraph_le t ht
      have hc_eq' : φ t = c := by
        have h1 : (y_s t).1 - (P (y_s t)).1 = c * v.1 := by
          simpa [Prod.fst_sub, smul_eq_mul] using congrArg Prod.fst hc_proj
        dsimp [φ]; rw [h1, mul_div_cancel_right₀ c hv1.ne']
      have hc_norm : ‖c • v‖ < η₁ := by
        rw [← hc_proj]
        have hlt0 : ‖y_s t - P (y_s t)‖ < ρ' := by
          rw [← dist_zero_right]; exact hM₀ t (ht.trans (min_le_left M₀ 0))
        exact hlt0.trans_le ((min_le_right _ _).trans (half_lt_self hη₁_pos).le)
      rw [hc_eq]; exact (hsign_cone c hc_norm).1 (by rwa [← hc_eq'])
    let ybwd : ℝ → ℝ × ℝ := fun t ↦ y_s (t + T₀)
    refine ⟨ybwd, fun t ht ↦ ?_, fun t ht ↦ ⟨(hpos_le (t + T₀) (by linarith [mem_Iic.mp ht])).1.le,
        (hpos_le (t + T₀) (by linarith [mem_Iic.mp ht])).2.le⟩,
      by simpa [ybwd] using hy_s_ne_zero T₀ hT₀_le, ?_⟩
    · have ht' : t + T₀ ≤ T₀ := by linarith [mem_Iic.mp ht]
      have hpos := hpos_le (t + T₀) ht'
      have heq_field : V (ybwd t) = reducedField F δ (ybwd t) :=
        reducedFieldOriginExt_eq_reducedField F δ hpos.1.le hpos.2.le
      have hlin : HasDerivAt (fun r : ℝ ↦ r + T₀) 1 t := by
        simpa using (hasDerivAt_id t).add_const T₀
      have hcomp := (hy_s_curve' (t + T₀) (ht'.trans hT₀_le)).scomp t
        (hlin.hasDerivWithinAt (s := Iic 0))
        (fun r hr ↦ mem_Iic.mpr (by linarith [mem_Iic.mp hr]))
      change HasDerivWithinAt ybwd (reducedField F δ (ybwd t)) (Iic 0) t
      rw [← heq_field]
      simpa [ybwd, Function.comp_def] using hcomp
    · exact hy_s_tend.comp (tendsto_id.atBot_add tendsto_const_nhds)

/-- Extinction-regime instantiation for any admissible `HillCoeffs` with `Δp < Δp_crit`. -/
theorem origin_extinction_regime_hill (c : HillCoeffs) [hc : IsAdmissibleHill c] {δ : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < c.«λHatP»)
    (hcrit : c.toFeedback.renewalBias < dpCrit c.toFeedback δ) :
    (originJacobian c.toFeedback δ).trace < 0 ∧ 0 < (originJacobian c.toFeedback δ).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt c.toFeedback δ) (0, 0) ∧
    (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (reducedField c.toFeedback δ) (Ici 0 ×ˢ Ici 0) (z 0) T z →
      ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ η > 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedField c.toFeedback δ) (Ici 0 ×ˢ Ici 0) (z 0) z →
      ‖z 0‖ < η → Tendsto z atTop (𝓝 (0, 0))) :=
  origin_extinction_regime hδ (by rwa [HillCoeffs.«toFeedback_λP_zero»])
    (by rw [HillCoeffs.«toFeedback_λR_zero»]; exact hc.«λHatR_nonneg»)
    hcrit (hasDerivWithinAt_toFeedback_p₁_zero c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    («hasDerivWithinAt_toFeedback_λP_zero» c) («hasDerivWithinAt_toFeedback_λR_zero» c)

/-- Growth-regime instantiation for any admissible `HillCoeffs` with `Δp_crit < Δp`, including both
saddle manifolds for `reducedFieldOriginExt` and direct quadrant instability and backward unstable
curve for `reducedField`. -/
theorem origin_growth_regime_hill (c : HillCoeffs) [hc : IsAdmissibleHill c] {δ : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < c.«λHatP»)
    (hcrit : dpCrit c.toFeedback δ < c.toFeedback.renewalBias) :
    (originJacobian c.toFeedback δ).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧
      ((originJacobian c.toFeedback δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt c.toFeedback δ) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt c.toFeedback δ w)
        (Ici 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt c.toFeedback δ w)
        (Iic 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) ∧
    ¬ (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol (reducedField c.toFeedback δ) (Ici 0 ×ˢ Ici 0) (z 0) T z →
        ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField c.toFeedback δ w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  obtain ⟨hdet, heig, hns, _, _, _, _, _, _, _, hfwd, _, hbwd⟩ :=
    origin_growth_regime hδ (by rwa [HillCoeffs.«toFeedback_λP_zero»]) hcrit
      (contDiffOn_Ioi_toFeedback_p₁ c) (hasDerivWithinAt_toFeedback_p₁_zero c)
      (by rw [HillCoeffs.toFeedback_p₁]; exact tendsto_deriv_hillMap_zero hc.k₁_pos hc.one_le_m₁)
      (contDiffOn_Ioi_toFeedback_p₂ c) (hasDerivWithinAt_toFeedback_p₂_zero c)
      (by rw [HillCoeffs.toFeedback_p₂]; exact tendsto_deriv_hillMap_zero hc.k₂_pos hc.one_le_m₂)
      («contDiffOn_Ioi_toFeedback_λP» c) («hasDerivWithinAt_toFeedback_λP_zero» c)
      (by rw [HillCoeffs.«toFeedback_λP»]; exact tendsto_deriv_hillMap_zero hc.k₃_pos hc.one_le_m₃)
      («contDiffOn_Ioi_toFeedback_λR» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
      (by rw [HillCoeffs.«toFeedback_λR»]; exact tendsto_deriv_hillMap_zero hc.k₄_pos hc.one_le_m₄)
  have hbias : c.toFeedback.renewalBias ≤ 1 := by
    rw [LineageFeedback.renewalBias_def, HillCoeffs.toFeedback_p₁_zero,
      HillCoeffs.toFeedback_p₂_zero]
    linarith [hc.pHat₁_add_pHat₂_le_one, hc.pHat₂_nonneg]
  obtain ⟨hns_q, hbwd_q⟩ := origin_growth_regime_quadrant hδ
    (by rwa [HillCoeffs.«toFeedback_λP_zero»])
    (by rw [HillCoeffs.«toFeedback_λR_zero»]; exact hc.«λHatR_nonneg») hbias hcrit
    (contDiffOn_Ioi_toFeedback_p₁ c) (hasDerivWithinAt_toFeedback_p₁_zero c)
    (by rw [HillCoeffs.toFeedback_p₁]; exact tendsto_deriv_hillMap_zero hc.k₁_pos hc.one_le_m₁)
    (contDiffOn_Ioi_toFeedback_p₂ c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    (by rw [HillCoeffs.toFeedback_p₂]; exact tendsto_deriv_hillMap_zero hc.k₂_pos hc.one_le_m₂)
    («contDiffOn_Ioi_toFeedback_λP» c) («hasDerivWithinAt_toFeedback_λP_zero» c)
    (by rw [HillCoeffs.«toFeedback_λP»]; exact tendsto_deriv_hillMap_zero hc.k₃_pos hc.one_le_m₃)
    («contDiffOn_Ioi_toFeedback_λR» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
    (by rw [HillCoeffs.«toFeedback_λR»]; exact tendsto_deriv_hillMap_zero hc.k₄_pos hc.one_le_m₄)
  exact ⟨hdet, heig, hns, hfwd, hbwd, hns_q, hbwd_q⟩

/-! #### Origin-Threshold Concrete Witnesses (`HillCoeffs`) -/

/-- Explicit extinction-regime Hill coefficients: `p̂₁ = 1/10`, `p̂₂ = 4/5`, `λ̂_P = 1`,
`λ̂_R = 1/5`, `kᵢ = 1`, `mᵢ = 2`. Under `δ = 1/2`, `Δp = -7/10 < -2/5 = Δp_crit`. -/
@[expose]
noncomputable def extinctionHillCoeffs : HillCoeffs :=
  ⟨1 / 10, 4 / 5, 1, 1 / 5, 1, 1, 1, 1, 2, 2, 2, 2⟩
/-- Admissibility proof for `extinctionHillCoeffs`. -/
instance instIsAdmissibleHillExtinctionHillCoeffs : IsAdmissibleHill extinctionHillCoeffs :=
  ⟨by change (0 : ℝ) ≤ 1 / 10; norm_num, by change (0 : ℝ) ≤ 4 / 5; norm_num,
   by change (1 / 10 + 4 / 5 : ℝ) ≤ 1; norm_num,
   by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1 / 5; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
/-- Explicit threshold-regime Hill coefficients: `p̂₁ = 1/5`, `p̂₂ = 3/5`, `λ̂_P = 1`, `λ̂_R = 1/5`,
`kᵢ = 1`, `mᵢ = 2`. Under `δ = 1/2`, `Δp = -2/5 = Δp_crit`. -/
@[expose]
noncomputable def thresholdHillCoeffs : HillCoeffs :=
  ⟨1 / 5, 3 / 5, 1, 1 / 5, 1, 1, 1, 1, 2, 2, 2, 2⟩
/-- Admissibility proof for `thresholdHillCoeffs`. -/
instance instIsAdmissibleHillThresholdHillCoeffs : IsAdmissibleHill thresholdHillCoeffs :=
  ⟨by change (0 : ℝ) ≤ 1 / 5; norm_num, by change (0 : ℝ) ≤ 3 / 5; norm_num,
   by change (1 / 5 + 3 / 5 : ℝ) ≤ 1; norm_num,
   by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1 / 5; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
private lemma refDelta_eq : refDelta = 1 / 2 := rfl
private lemma refHillCoeffs_lamP_eq : refHillCoeffs.«λHatP» = 1 := rfl
private lemma refHillCoeffs_lamR_eq : refHillCoeffs.«λHatR» = 3 / 10 := rfl
private lemma cryptDelta_eq : cryptDelta = 1 / 4 := rfl
private lemma cryptHillCoeffs_lamP_eq : cryptHillCoeffs.«λHatP» = 5884502 / 1000000 := rfl
private lemma cryptHillCoeffs_lamR_eq : cryptHillCoeffs.«λHatR» = 39233 / 1000000 := rfl
/-- Witness: `extinctionHillCoeffs` at `δ = 1/2` lies strictly in the extinction regime
(`Δp < Δp_crit`), so `(0, 0)` is locally asymptotically stable. -/
theorem extinctionHillCoeffs_origin_extinction_regime :
    (originJacobian extinctionHillCoeffs.toFeedback (1 / 2)).trace < 0 ∧
    0 < (originJacobian extinctionHillCoeffs.toFeedback (1 / 2)).det ∧
    ODE.IsLocallyAsymptoticallyStable
      (reducedFieldOriginExt extinctionHillCoeffs.toFeedback (1 / 2)) (0, 0) ∧
    (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol
        (reducedField extinctionHillCoeffs.toFeedback (1 / 2)) (Ici 0 ×ˢ Ici 0) (z 0) T z →
      ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ η > 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol
        (reducedField extinctionHillCoeffs.toFeedback (1 / 2)) (Ici 0 ×ˢ Ici 0) (z 0) z →
      ‖z 0‖ < η → Tendsto z atTop (𝓝 (0, 0))) := by
  refine origin_extinction_regime_hill extinctionHillCoeffs (by norm_num)
    (by change (0 : ℝ) < 1; norm_num) ?_
  rw [HillCoeffs.toFeedback_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»]
  change 1 / 10 - 4 / 5 < -(1 / 5) / (1 / 2); norm_num
/-- Witness: `thresholdHillCoeffs` at `δ = 1/2` lies exactly on the threshold `Δp = Δp_crit`,
so `det A = 0` and `0` is an eigenvalue. -/
theorem thresholdHillCoeffs_origin_threshold_regime :
    (originJacobian thresholdHillCoeffs.toFeedback (1 / 2)).det = 0 ∧
    ((originJacobian thresholdHillCoeffs.toFeedback (1 / 2)).map Complex.ofReal).charpoly.eval 0 =
      0 := by
  refine origin_threshold_regime (by norm_num) ?_
  rw [HillCoeffs.toFeedback_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»]
  change 1 / 5 - 3 / 5 = -(1 / 5) / (1 / 2); norm_num
/-- Witness: `(refHillCoeffs, refDelta)` lies in the growth regime (`Δp_crit = -3/5 < -1/5 = Δp`),
so `(0, 0)` is a hyperbolic saddle with converging stable and unstable manifolds. -/
theorem refHillCoeffs_origin_growth_regime :
    (originJacobian refHillCoeffs.toFeedback refDelta).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian refHillCoeffs.toFeedback refDelta).map
        Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt refHillCoeffs.toFeedback refDelta) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        refHillCoeffs.toFeedback refDelta w) (Ici 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        refHillCoeffs.toFeedback refDelta w) (Iic 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) ∧
    ¬ (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol
          (reducedField refHillCoeffs.toFeedback refDelta) (Ici 0 ×ˢ Ici 0) (z 0) T z →
        ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField
        refHillCoeffs.toFeedback refDelta w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  refine origin_growth_regime_hill refHillCoeffs refDelta_pos
    (by rw [refHillCoeffs_lamP_eq]; norm_num) ?_
  rw [refHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»,
    refHillCoeffs_lamR_eq, refDelta_eq]; norm_num
/-- Witness: `(cryptHillCoeffs, cryptDelta)` lies in the growth regime
(`Δp_crit = -0.156932 < -0.146049 = Δp`), so `(0, 0)` is a hyperbolic saddle with converging
stable and unstable manifolds. -/
theorem cryptHillCoeffs_origin_growth_regime :
    (originJacobian cryptHillCoeffs.toFeedback cryptDelta).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian cryptHillCoeffs.toFeedback cryptDelta).map
        Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt cryptHillCoeffs.toFeedback cryptDelta) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        cryptHillCoeffs.toFeedback cryptDelta w) (Ici 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        cryptHillCoeffs.toFeedback cryptDelta w) (Iic 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) ∧
    ¬ (∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
        ODE.IsLocalForwardODESol
          (reducedField cryptHillCoeffs.toFeedback cryptDelta) (Ici 0 ×ˢ Ici 0) (z 0) T z →
        ‖z 0‖ < η → ∀ t ∈ Icc 0 T, ‖z t‖ < ε) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedField
        cryptHillCoeffs.toFeedback cryptDelta w) (Iic 0) ∧
      (∀ t ∈ Iic (0 : ℝ), y t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  refine origin_growth_regime_hill cryptHillCoeffs cryptDelta_pos
    (by rw [cryptHillCoeffs_lamP_eq]; norm_num) ?_
  rw [cryptHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»,
    cryptHillCoeffs_lamR_eq, cryptDelta_eq]; norm_num

end OriginThreshold

attribute [nolint defsWithUnderscore]
  reflNonnegExtend originJacobian dpCrit reducedFieldOriginExt
  extinctionHillCoeffs thresholdHillCoeffs

end Papers.arxiv_2603_12713
end
