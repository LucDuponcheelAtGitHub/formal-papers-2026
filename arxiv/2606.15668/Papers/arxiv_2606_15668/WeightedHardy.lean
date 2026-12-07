module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Majdoub, "An extension of a
   critical Hardy--Rellich inequality: explicit constants and the sharp weight range",
   arXiv:2606.15668, https://arxiv.org/abs/2606.15668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Sobolev.WeightedHardy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-Dimensional Weighted Hardy Inequalities and Emden–Fowler Sharpness

This module formalizes the one-dimensional weighted Hardy inequality on `C_c^∞(0, ∞)`, its
Emden–Fowler logarithmic reformulation on `C_c^∞(ℝ)`, and the sharpness of the optimal constant
both on `C_c^∞(0, ∞)` and on the first-order differential subspace `{v' - v : v ∈ C_c^∞(ℝ)}`
arising from radial test functions, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_15668.posHalfLine`: the open half-line `(0, ∞)` as an `Opens ℝ`.
* `Papers.arxiv_2606_15668.testFunctionPosHalfLineEquivTop`: the `ℝ`-linear equivalence
  `𝓓((0, ∞), ℝ) ≃ₗ[ℝ] 𝓓(ℝ, ℝ)` induced by the Emden–Fowler substitution `r = e^t`.
* `Papers.arxiv_2606_15668.integrableOn_rpow_mul_abs_pow`,
  `Papers.arxiv_2606_15668.integrableOn_rpow_mul_abs_deriv_pow`,
  `Papers.arxiv_2606_15668.integrable_abs_pow_mul_exp`,
  `Papers.arxiv_2606_15668.integrable_abs_deriv_pow_mul_exp`: integrability guards for all
  power-weighted and exponentially weighted Bochner integrals appearing in the inequalities.
* `Papers.arxiv_2606_15668.weighted_hardy_Ioi`: one-dimensional power-weighted Hardy inequality
  on `𝓓((0, ∞), ℝ)` for `N ≥ 1` and `β ≠ -1` with constant `(N / |β + 1|) ^ N`.
* `Papers.arxiv_2606_15668.exists_gt_mul_weighted_hardy_Ioi`,
  `Papers.arxiv_2606_15668.sSup_weighted_hardy_Ioi_ratio_eq`: sharpness and Rayleigh-quotient
  supremum of `(N / |β + 1|) ^ N` on `𝓓((0, ∞), ℝ)`.
* `Papers.arxiv_2606_15668.emdenFowler_weighted_hardy`,
  `Papers.arxiv_2606_15668.exists_gt_mul_emdenFowler_weighted_hardy`: Emden–Fowler weighted Hardy
  inequality on `𝓓(ℝ, ℝ)` for `μ ≠ 0` with sharp constant `(N / |μ|) ^ N`.
* `Papers.arxiv_2606_15668.integral_deriv_sub_self_mul_exp_neg_eq_zero`,
  `Papers.arxiv_2606_15668.exists_gt_mul_emdenFowler_deriv_sub_self`: vanishing of
  `∫ (v' - v) e^{-t} dt` and sharpness of `(N / |μ|) ^ N` restricted to radial Emden–Fowler
  profiles `w = v' - v` (including the resonant case `μ = -N`).

## Source correspondence

* `Final12062026.tex`:
  * Section 2, Lemma 2.1:
    `weighted_hardy_Ioi`, `exists_gt_mul_weighted_hardy_Ioi`, `sSup_weighted_hardy_Ioi_ratio_eq`.
  * Section 2, Remark 2.2 (lines 290–302):
    `testFunctionPosHalfLineEquivTop`, `emdenFowler_weighted_hardy`,
    `exists_gt_mul_emdenFowler_weighted_hardy`.
  * Section 3.5, Remark 3.3 (lines 487–506):
    `integral_deriv_sub_self_mul_exp_neg_eq_zero`, `exists_gt_mul_emdenFowler_deriv_sub_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15668

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

/-! ### Positive half-line and Emden–Fowler test-function equivalence -/

/-- The open positive half-line `(0, ∞)` viewed as an open subset of `ℝ`. -/
def posHalfLine : Opens ℝ :=
  ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- Unfolding identity for `posHalfLine`. -/
theorem posHalfLine_def : posHalfLine = ⟨Set.Ioi 0, isOpen_Ioi⟩ := by
  rfl

@[simp, grind =]
theorem mem_posHalfLine_iff {r : ℝ} : r ∈ posHalfLine ↔ 0 < r :=
  Iff.rfl

@[simp]
theorem coe_posHalfLine : (posHalfLine : Set ℝ) = Set.Ioi 0 := by
  rfl

private noncomputable def toEmdenFowler (φ : 𝓓(posHalfLine, ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := φ (Real.exp t)
  contDiff' := φ.contDiff.comp Real.contDiff_exp
  hasCompactSupport' := by
    have hK : IsCompact (Real.log '' tsupport φ) :=
      φ.hasCompactSupport.image_of_continuousOn
        (Real.continuousOn_log.mono fun r hr ↦ (φ.tsupport_subset hr).ne')
    refine HasCompactSupport.of_support_subset_isCompact hK fun t ht ↦ ?_
    exact ⟨Real.exp t, subset_tsupport φ ht, Real.log_exp t⟩
  tsupport_subset' := subset_univ _

private noncomputable def ofEmdenFowler (f : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓(posHalfLine, ℝ) :=
  let g : ℝ → ℝ := fun r ↦ if 0 < r then f (Real.log r) else 0
  have hK : IsCompact (Real.exp '' tsupport f) :=
    f.hasCompactSupport.image Real.continuous_exp
  have hsupp : Function.support g ⊆ Real.exp '' tsupport f := by
    intro r hr
    simp only [Function.mem_support, g] at hr
    split_ifs at hr with hr_pos
    · exact ⟨Real.log r, subset_tsupport f hr, Real.exp_log hr_pos⟩
    · exact absurd rfl hr
  { toFun := g
    contDiff' := by
      rw [contDiff_iff_contDiffAt]
      intro r₀
      by_cases hr₀ : 0 < r₀
      · refine (f.contDiff.contDiffAt.comp r₀
          (Real.contDiffAt_log.mpr hr₀.ne')).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
        simp [g, hr]
      · have hr₀K : r₀ ∉ Real.exp '' tsupport f := by
          rintro ⟨t, -, rfl⟩
          exact hr₀ (Real.exp_pos t)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.compl_mem_nhds hr₀K] with r hr
        exact Function.notMem_support.mp fun hs ↦ hr (hsupp hs)
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK hsupp
    tsupport_subset' :=
      (closure_minimal hsupp hK.isClosed).trans (by rintro _ ⟨t, -, rfl⟩; exact Real.exp_pos t) }

/-- The Emden–Fowler `ℝ`-linear equivalence `𝓓((0, ∞), ℝ) ≃ₗ[ℝ] 𝓓(ℝ, ℝ)` sending a smooth test
function `φ` compactly supported in `(0, ∞)` to `t ↦ φ(e^t)`, with inverse extending
`r ↦ f(log r)` by `0` on `(-∞, 0]`. -/
noncomputable def testFunctionPosHalfLineEquivTop :
    𝓓(posHalfLine, ℝ) ≃ₗ[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun := toEmdenFowler
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  invFun := ofEmdenFowler
  left_inv φ := by
    ext r
    change (if 0 < r then φ (Real.exp (Real.log r)) else 0) = φ r
    split_ifs with hr
    · exact congrArg φ (Real.exp_log hr)
    · exact (φ.zero_on_compl hr).symm
  right_inv f := by
    ext t
    change (if 0 < Real.exp t then f (Real.log (Real.exp t)) else 0) = f t
    split_ifs with h
    · exact congrArg f (Real.log_exp t)
    · exact absurd (Real.exp_pos t) h

@[simp, grind =]
theorem testFunctionPosHalfLineEquivTop_apply (φ : 𝓓(posHalfLine, ℝ)) (t : ℝ) :
    testFunctionPosHalfLineEquivTop φ t = φ (Real.exp t) := by
  rfl

/-- Unfolding formula for the inverse Emden–Fowler equivalence at an arbitrary real point. -/
theorem testFunctionPosHalfLineEquivTop_symm_apply (f : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ) :
    testFunctionPosHalfLineEquivTop.symm f r = if 0 < r then f (Real.log r) else 0 := by
  rfl

@[simp]
theorem testFunctionPosHalfLineEquivTop_symm_apply_of_pos (f : 𝓓((⊤ : Opens ℝ), ℝ)) {r : ℝ}
    (hr : 0 < r) :
    testFunctionPosHalfLineEquivTop.symm f r = f (Real.log r) := by
  rw [testFunctionPosHalfLineEquivTop_symm_apply]
  split_ifs
  rfl

@[simp]
theorem testFunctionPosHalfLineEquivTop_symm_apply_of_nonpos (f : 𝓓((⊤ : Opens ℝ), ℝ)) {r : ℝ}
    (hr : r ≤ 0) :
    testFunctionPosHalfLineEquivTop.symm f r = 0 := by
  rw [testFunctionPosHalfLineEquivTop_symm_apply]
  split_ifs with h
  · linarith
  · rfl

private noncomputable def derivTestFunction {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun := deriv φ
  contDiff' := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  hasCompactSupport' := φ.hasCompactSupport.deriv
  tsupport_subset' := tsupport_deriv_subset.trans φ.tsupport_subset

@[simp]
private theorem derivTestFunction_apply {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) (x : ℝ) :
    derivTestFunction φ x = deriv φ x :=
  rfl

private theorem differentiable_testFunction {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) :
    Differentiable ℝ φ :=
  (contDiff_infty_iff_deriv.mp φ.contDiff).1

private theorem deriv_testFunctionPosHalfLineEquivTop (φ : 𝓓(posHalfLine, ℝ)) (t : ℝ) :
    deriv (testFunctionPosHalfLineEquivTop φ) t = Real.exp t * deriv φ (Real.exp t) := by
  have h : HasDerivAt (φ ∘ Real.exp) (deriv φ (Real.exp t) * Real.exp t) t :=
    ((differentiable_testFunction φ (Real.exp t)).hasDerivAt).comp t (Real.hasDerivAt_exp t)
  rw [show (testFunctionPosHalfLineEquivTop φ : ℝ → ℝ) = φ ∘ Real.exp from rfl, h.deriv, mul_comm]

/-! ### Integrability guards and Emden–Fowler change of variables -/

/-- For `N ≥ 1` and any exponent `γ : ℝ`, `r ↦ r ^ γ * |φ r| ^ N` is Bochner-integrable on
`(0, ∞)` for every test function `φ ∈ 𝓓((0, ∞), ℝ)`. -/
theorem integrableOn_rpow_mul_abs_pow {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) (φ : 𝓓(posHalfLine, ℝ)) :
    IntegrableOn (fun r : ℝ ↦ r ^ γ * |φ r| ^ N) (Set.Ioi 0) volume := by
  have hN0 : N ≠ 0 := by omega
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ γ * |φ r| ^ N) (tsupport φ) :=
    (continuousOn_id.rpow_const fun r hr ↦ Or.inl (φ.tsupport_subset hr).ne').mul
      (φ.continuous.abs.pow N).continuousOn
  have hint_supp : IntegrableOn (fun r : ℝ ↦ r ^ γ * |φ r| ^ N) (tsupport φ) volume :=
    hcont.integrableOn_compact φ.hasCompactSupport
  have hsupp_sub : Function.support (fun r : ℝ ↦ r ^ γ * |φ r| ^ N) ⊆ tsupport φ := by
    intro r hr
    by_contra hr_not
    have h0 : φ r = 0 := image_eq_zero_of_notMem_tsupport hr_not
    exact hr (by simp [h0, zero_pow hN0])
  exact ((integrableOn_iff_integrable_of_support_subset hsupp_sub).mp hint_supp).integrableOn

/-- For `N ≥ 1` and any exponent `γ : ℝ`, `r ↦ r ^ γ * |deriv φ r| ^ N` is Bochner-integrable on
`(0, ∞)` for every test function `φ ∈ 𝓓((0, ∞), ℝ)`. -/
theorem integrableOn_rpow_mul_abs_deriv_pow {N : ℕ} (hN : 1 ≤ N) (γ : ℝ)
    (φ : 𝓓(posHalfLine, ℝ)) :
    IntegrableOn (fun r : ℝ ↦ r ^ γ * |deriv φ r| ^ N) (Set.Ioi 0) volume :=
  integrableOn_rpow_mul_abs_pow hN γ (derivTestFunction φ)

/-- For `N ≥ 1` and any exponent `μ : ℝ`, `t ↦ |f t| ^ N * Real.exp (μ * t)` is Bochner-integrable
on `ℝ` for every test function `f ∈ 𝓓(ℝ, ℝ)`. -/
theorem integrable_abs_pow_mul_exp {N : ℕ} (hN : 1 ≤ N) (μ : ℝ) (f : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun t : ℝ ↦ |f t| ^ N * Real.exp (μ * t)) volume := by
  have hN0 : N ≠ 0 := by omega
  have hcont : Continuous (fun t : ℝ ↦ |f t| ^ N * Real.exp (μ * t)) :=
    (f.continuous.abs.pow N).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine hcont.integrable_of_hasCompactSupport (f.hasCompactSupport.mono fun t ht ↦ ?_)
  rw [Function.mem_support] at ht ⊢
  intro hf0
  exact ht (by simp [hf0, zero_pow hN0])

/-- For `N ≥ 1` and any exponent `μ : ℝ`, `t ↦ |deriv f t| ^ N * Real.exp (μ * t)` is
Bochner-integrable on `ℝ` for every test function `f ∈ 𝓓(ℝ, ℝ)`. -/
theorem integrable_abs_deriv_pow_mul_exp {N : ℕ} (hN : 1 ≤ N) (μ : ℝ)
    (f : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun t : ℝ ↦ |deriv f t| ^ N * Real.exp (μ * t)) volume :=
  integrable_abs_pow_mul_exp hN μ (derivTestFunction f)

private theorem integral_rpow_mul_abs_pow_eq_emdenFowler (N : ℕ) (β : ℝ)
    (φ : 𝓓(posHalfLine, ℝ)) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N =
      ∫ t : ℝ, |testFunctionPosHalfLineEquivTop φ t| ^ N * Real.exp ((β + 1) * t) := by
  rw [← MeasureTheory.integral_comp_exp (fun r : ℝ ↦ r ^ β * |φ r| ^ N)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, testFunctionPosHalfLineEquivTop_apply, ← Real.exp_mul]
  calc
    Real.exp t * (Real.exp (t * β) * |φ (Real.exp t)| ^ N)
        = |φ (Real.exp t)| ^ N * (Real.exp t * Real.exp (t * β)) := by ring
    _ = |φ (Real.exp t)| ^ N * Real.exp ((β + 1) * t) := by
          rw [← Real.exp_add]
          congr 2
          ring

private theorem integral_rpow_mul_abs_deriv_pow_eq_emdenFowler (N : ℕ) (β : ℝ)
    (φ : 𝓓(posHalfLine, ℝ)) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N =
      ∫ t : ℝ, |deriv (testFunctionPosHalfLineEquivTop φ) t| ^ N * Real.exp ((β + 1) * t) := by
  rw [← MeasureTheory.integral_comp_exp (fun r : ℝ ↦ r ^ (β + (N : ℝ)) * |deriv φ r| ^ N)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, deriv_testFunctionPosHalfLineEquivTop, abs_mul,
    abs_of_pos (Real.exp_pos t), mul_pow, ← Real.exp_mul, ← Real.exp_nat_mul]
  calc
    Real.exp t * (Real.exp (t * (β + ↑N)) * |deriv φ (Real.exp t)| ^ N)
        = |deriv φ (Real.exp t)| ^ N * (Real.exp t * Real.exp (t * (β + ↑N))) := by ring
    _ = |deriv φ (Real.exp t)| ^ N * (Real.exp (↑N * t) * Real.exp ((β + 1) * t)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    _ = Real.exp (↑N * t) * |deriv φ (Real.exp t)| ^ N * Real.exp ((β + 1) * t) := by ring

/-! ### One-dimensional weighted Hardy inequality on `(0, ∞)` and Emden–Fowler form -/

private theorem ofReal_abs_le_lintegral_Ioo_deriv (φ : 𝓓(posHalfLine, ℝ)) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal |φ r| ≤ ∫⁻ s in Set.Ioo 0 r, ENNReal.ofReal |deriv φ s| := by
  have h0 : φ 0 = 0 := φ.zero_on_compl (by simp)
  have hftc : ∫ s in (0 : ℝ)..r, deriv φ s = φ r - φ 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ differentiable_testFunction φ x)
      ((derivTestFunction φ).continuous.intervalIntegrable 0 r)
  rw [h0, sub_zero, intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo] at hftc
  calc
    ENNReal.ofReal |φ r| = ‖φ r‖ₑ := (Real.eNorm_eq_ofReal_abs (φ r)).symm
    _ = ‖∫ s in Set.Ioo 0 r, deriv φ s‖ₑ := by rw [hftc]
    _ ≤ ∫⁻ s in Set.Ioo 0 r, ‖deriv φ s‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s in Set.Ioo 0 r, ENNReal.ofReal |deriv φ s| := by
          simp_rw [Real.eNorm_eq_ofReal_abs]

private theorem ofReal_abs_le_lintegral_Ioi_deriv (φ : 𝓓(posHalfLine, ℝ)) (r : ℝ) :
    ENNReal.ofReal |φ r| ≤ ∫⁻ s in Set.Ioi r, ENNReal.ofReal |deriv φ s| := by
  have hftc : ∫ s in Set.Ioi r, deriv φ s = -φ r :=
    φ.hasCompactSupport.integral_Ioi_deriv_eq (φ.contDiff.of_le (mod_cast le_top)) r
  calc
    ENNReal.ofReal |φ r| = ‖-φ r‖ₑ := by rw [eNorm_neg, Real.eNorm_eq_ofReal_abs]
    _ = ‖∫ s in Set.Ioi r, deriv φ s‖ₑ := by rw [hftc]
    _ ≤ ∫⁻ s in Set.Ioi r, ‖deriv φ s‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s in Set.Ioi r, ENNReal.ofReal |deriv φ s| := by
          simp_rw [Real.eNorm_eq_ofReal_abs]

private theorem lintegral_ofReal_rpow_mul_abs_pow_eq (N : ℕ) {γ : ℝ} {g : ℝ → ℝ}
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ γ * |g r| ^ N) (Set.Ioi 0) volume) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r ^ γ * ENNReal.ofReal |g r| ^ (N : ℝ) =
      ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), r ^ γ * |g r| ^ N) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg (abs_nonneg _) _))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ENNReal.ofReal_rpow_of_pos hr,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]

/-- **One-dimensional power-weighted Hardy inequality on `(0, ∞)`.**
For every integer `N ≥ 1`, real exponent `β ≠ -1`, and smooth compactly supported test function
`φ ∈ 𝓓((0, ∞), ℝ)`,
$$\int_0^\infty r^\beta |\varphi(r)|^N\,dr
  \le \left(\frac{N}{|\beta + 1|}\right)^N \int_0^\infty r^{\beta + N} |\varphi'(r)|^N\,dr.$$ -/
theorem weighted_hardy_Ioi {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ -1)
    (φ : 𝓓(posHalfLine, ℝ)) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N ≤
      ((N : ℝ) / |β + 1|) ^ N *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N := by
  have hp : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hp0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set h : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal |deriv φ s|
  have hm : Measurable h := (derivTestFunction φ).continuous.abs.measurable.ennreal_ofReal
  have hβ1_ne : β + 1 ≠ 0 := fun h0 ↦ hβ (by linarith)
  have hβ1_pos : 0 < |β + 1| := abs_pos.mpr hβ1_ne
  have h_lin :
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r ^ β * ENNReal.ofReal |φ r| ^ (N : ℝ) ≤
        ENNReal.ofReal ((N : ℝ) / |β + 1|) ^ (N : ℝ) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r ^ (β + (N : ℝ)) * h r ^ (N : ℝ) := by
    rcases lt_or_gt_of_ne hβ with hβ_lt | hβ_gt
    · set s : ℝ := -(β + 1)
      have hs : 0 < s := by dsimp [s]; linarith
      have habs : |β + 1| = s := abs_of_neg (by linarith)
      have he1 : -s - 1 = β := by dsimp [s]; ring
      have he2 : (N : ℝ) - s - 1 = β + (N : ℝ) := by dsimp [s]; ring
      rw [habs, ← he2, ← he1]
      refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_).trans
        (MeasureTheory.lintegral_rpow_mul_lintegral_Ioo_rpow_le hp hs hm)
      gcongr
      exact ofReal_abs_le_lintegral_Ioo_deriv φ hr
    · set s : ℝ := β + 1
      have hs : 0 < s := by dsimp [s]; linarith
      have habs : |β + 1| = s := abs_of_pos hs
      have he1 : s - 1 = β := by dsimp [s]; ring
      have he2 : (N : ℝ) + s - 1 = β + (N : ℝ) := by dsimp [s]; ring
      rw [habs, ← he2, ← he1]
      refine (setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_).trans
        (MeasureTheory.lintegral_rpow_mul_lintegral_Ioi_rpow_le hp hs hm)
      gcongr
      exact ofReal_abs_le_lintegral_Ioi_deriv φ r
  have hI_int := integrableOn_rpow_mul_abs_pow hN β φ
  have hJ_int := integrableOn_rpow_mul_abs_deriv_pow hN (β + (N : ℝ)) φ
  have hJ_nonneg : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N :=
    setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg (abs_nonneg _) _)
  rw [lintegral_ofReal_rpow_mul_abs_pow_eq N hI_int,
    lintegral_ofReal_rpow_mul_abs_pow_eq N hJ_int, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h_lin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hJ_nonneg)).mp h_lin

/-- **Emden–Fowler weighted Hardy inequality on `ℝ`.**
For every integer `N ≥ 1`, real exponent `μ ≠ 0`, and smooth compactly supported test function
`f ∈ 𝓓(ℝ, ℝ)`,
$$\int_{\mathbb{R}} |f(t)|^N e^{\mu t}\,dt
  \le \left(\frac{N}{|\mu|}\right)^N \int_{\mathbb{R}} |f'(t)|^N e^{\mu t}\,dt.$$ -/
theorem emdenFowler_weighted_hardy {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ ≠ 0)
    (f : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t : ℝ, |f t| ^ N * Real.exp (μ * t) ≤
      ((N : ℝ) / |μ|) ^ N * ∫ t : ℝ, |deriv f t| ^ N * Real.exp (μ * t) := by
  let φ : 𝓓(posHalfLine, ℝ) := testFunctionPosHalfLineEquivTop.symm f
  have hβ : μ - 1 ≠ -1 := fun h ↦ hμ (by linarith)
  have h := weighted_hardy_Ioi hN hβ φ
  rw [integral_rpow_mul_abs_pow_eq_emdenFowler,
    integral_rpow_mul_abs_deriv_pow_eq_emdenFowler,
    testFunctionPosHalfLineEquivTop.apply_symm_apply, sub_add_cancel] at h
  exact h

/-! ### Sharpness on the differential subspace `v' - v` and consequences -/

/-- For every smooth compactly supported test function `v ∈ 𝓓(ℝ, ℝ)`, the differential image
`v' - v` is orthogonal to `e^{-t}` on `ℝ`:
$$\int_{\mathbb{R}} (v'(t) - v(t)) e^{-t}\,dt = 0.$$ -/
theorem integral_deriv_sub_self_mul_exp_neg_eq_zero (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t : ℝ, (deriv v t - v t) * Real.exp (-t) = 0 := by
  let w : 𝓓((⊤ : Opens ℝ), ℝ) := derivTestFunction v - v
  let F : ℝ → ℝ := fun t ↦ v t * Real.exp (-t)
  let F' : ℝ → ℝ := fun t ↦ w t * Real.exp (-t)
  have hderiv (t : ℝ) : HasDerivAt F (F' t) t := by
    have hv : HasDerivAt v (deriv v t) t := (differentiable_testFunction v t).hasDerivAt
    have hexp : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert hv.mul hexp using 1
    · ext s; rfl
    · change (deriv v t - v t) * Real.exp (-t) =
        deriv v t * (Real.exp ∘ Neg.neg) t + v t * (Real.exp (-t) * -1)
      dsimp
      ring
  have hF_int : Integrable F volume := by
    refine
      (v.continuous.mul (Real.continuous_exp.comp continuous_neg)).integrable_of_hasCompactSupport
        (v.hasCompactSupport.mono fun t ht ↦ ?_)
    rw [Function.mem_support] at ht ⊢
    intro hv0
    exact ht (by dsimp [F]; rw [hv0, zero_mul])
  have hF'_int : Integrable F' volume := by
    refine
      (w.continuous.mul (Real.continuous_exp.comp continuous_neg)).integrable_of_hasCompactSupport
        (w.hasCompactSupport.mono fun t ht ↦ ?_)
    rw [Function.mem_support] at ht ⊢
    intro hw0
    exact ht (by dsimp [F']; rw [hw0, zero_mul])
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int

private noncomputable def expMulTestFunction (α : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hF_supp : HasCompactSupport F) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := Real.exp (α * t) * F t
  contDiff' := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hF
  hasCompactSupport' := hF_supp.mono fun t ht ↦ by
    rw [Function.mem_support] at ht ⊢
    intro h0
    exact ht (by rw [h0, mul_zero])
  tsupport_subset' := subset_univ _

private theorem hasDerivAt_exp_mul (α : ℝ) {G : ℝ → ℝ} (hG : Differentiable ℝ G) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * G s)
      (Real.exp (α * t) * (α * G t + deriv G t)) t := by
  have hexp : HasDerivAt (Real.exp ∘ fun s ↦ α * id s) (Real.exp (α * t) * (α * 1)) t :=
    (Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)
  convert hexp.mul (hG t).hasDerivAt using 1
  · ext s; rfl
  · dsimp; ring

private theorem hasDerivAt_comp_div_const {h : ℝ → ℝ} (hh : Differentiable ℝ h) (M t : ℝ) :
    HasDerivAt (fun s ↦ h (s / M)) (M⁻¹ * deriv h (t / M)) t := by
  have hc : HasDerivAt (h ∘ fun s ↦ id s / M) (deriv h (t / M) * (1 / M)) t :=
    ((hh (t / M)).hasDerivAt).comp t ((hasDerivAt_id t).div_const M)
  convert hc using 1
  · ext s; rfl
  · ring

private theorem exp_mul_abs_pow_mul_exp {N : ℕ} (hN : 1 ≤ N) (μ X t : ℝ) :
    |Real.exp (-μ / (N : ℝ) * t) * X| ^ N * Real.exp (μ * t) = |X| ^ N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
  calc
    Real.exp (↑N * (-μ / ↑N * t)) * |X| ^ N * Real.exp (μ * t)
        = |X| ^ N * (Real.exp (↑N * (-μ / ↑N * t)) * Real.exp (μ * t)) := by ring
    _ = |X| ^ N * Real.exp (↑N * (-μ / ↑N * t) + μ * t) := by rw [← Real.exp_add]
    _ = |X| ^ N := by
          have hz : (N : ℝ) * (-μ / (N : ℝ) * t) + μ * t = 0 := by field_simp; ring
          rw [hz, Real.exp_zero, mul_one]

private theorem integral_abs_pow_pos_of_eq_one_on_Ioo {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (h1 : ∀ s ∈ Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, ψ s = 1) :
    0 < ∫ s : ℝ, |ψ s| ^ N := by
  have hN0 : N ≠ 0 := by omega
  have hint : Integrable (fun s : ℝ ↦ |ψ s| ^ N) volume := by
    refine (hψ.abs.pow N).integrable_of_hasCompactSupport (hψ_supp.mono fun s hs ↦ ?_)
    rw [Function.mem_support] at hs ⊢
    intro h0
    exact hs (by dsimp; rw [h0, abs_zero, zero_pow hN0])
  have hsub : ∫ s in Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, |ψ s| ^ N ≤ ∫ s : ℝ, |ψ s| ^ N :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)
  have heq : ∫ s in Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, |ψ s| ^ N = 1 := by
    have hcongr : ∫ s in Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, |ψ s| ^ N =
        ∫ _ in Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [h1 s hs]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    norm_num
  linarith

private theorem tendsto_integral_abs_inv_pow {N : ℕ} (hN : 1 ≤ N) {a₀ a₁ a₂ : ℝ → ℝ}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (ha₀_s : HasCompactSupport a₀) (ha₁_s : HasCompactSupport a₁) (ha₂_s : HasCompactSupport a₂) :
    Tendsto (fun M : ℝ ↦ ∫ s : ℝ, |a₀ s + M⁻¹ * a₁ s + (M⁻¹) ^ 2 * a₂ s| ^ N) atTop
      (𝓝 (∫ s : ℝ, |a₀ s| ^ N)) := by
  have hN0 : N ≠ 0 := by omega
  let K : Set ℝ := tsupport a₀ ∪ tsupport a₁ ∪ tsupport a₂
  have hK : IsCompact K := (ha₀_s.union ha₁_s).union ha₂_s
  obtain ⟨B₀, hB₀⟩ := ha₀.bounded_above_of_compact_support ha₀_s
  obtain ⟨B₁, hB₁⟩ := ha₁.bounded_above_of_compact_support ha₁_s
  obtain ⟨B₂, hB₂⟩ := ha₂.bounded_above_of_compact_support ha₂_s
  set C₀ : ℝ := max B₀ 0
  set C₁ : ℝ := max B₁ 0
  set C₂ : ℝ := max B₂ 0
  set D : ℝ := (C₀ + C₁ + C₂) ^ N
  let bound : ℝ → ℝ := K.indicator (fun _ ↦ D)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  have hmeas : ∀ᶠ M : ℝ in atTop,
      AEStronglyMeasurable (fun s ↦ |a₀ s + M⁻¹ * a₁ s + (M⁻¹) ^ 2 * a₂ s| ^ N) volume :=
    Eventually.of_forall fun M ↦
      (((ha₀.add (continuous_const.mul ha₁)).add (continuous_const.mul ha₂)).abs.pow
        N).aestronglyMeasurable
  have hdom : ∀ᶠ M : ℝ in atTop, ∀ᵐ s : ℝ ∂volume,
      ‖|a₀ s + M⁻¹ * a₁ s + (M⁻¹) ^ 2 * a₂ s| ^ N‖ ≤ bound s := by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with M (hM : 1 ≤ M)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hMinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    have hMinv_sq_le : (M⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hMinv_le
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    dsimp only [bound]
    by_cases hsK : s ∈ K
    · rw [indicator_of_mem hsK]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
      have h0 : |a₀ s| ≤ C₀ := (Real.norm_eq_abs _ ▸ hB₀ s).trans (le_max_left _ _)
      have h1 : |a₁ s| ≤ C₁ := (Real.norm_eq_abs _ ▸ hB₁ s).trans (le_max_left _ _)
      have h2 : |a₂ s| ≤ C₂ := (Real.norm_eq_abs _ ▸ hB₂ s).trans (le_max_left _ _)
      have htri1 := abs_add_le (a₀ s + M⁻¹ * a₁ s) ((M⁻¹) ^ 2 * a₂ s)
      have htri2 := abs_add_le (a₀ s) (M⁻¹ * a₁ s)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M⁻¹) ^ 2)] at htri1
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ M⁻¹)] at htri2
      have hm1 : M⁻¹ * |a₁ s| ≤ 1 * C₁ :=
        mul_le_mul hMinv_le h1 (abs_nonneg _) zero_le_one
      have hm2 : (M⁻¹) ^ 2 * |a₂ s| ≤ 1 * C₂ :=
        mul_le_mul hMinv_sq_le h2 (abs_nonneg _) zero_le_one
      linarith
    · rw [indicator_of_notMem hsK]
      have hs0 : s ∉ tsupport a₀ := fun h ↦ hsK (Or.inl (Or.inl h))
      have hs1 : s ∉ tsupport a₁ := fun h ↦ hsK (Or.inl (Or.inr h))
      have hs2 : s ∉ tsupport a₂ := fun h ↦ hsK (Or.inr h)
      simp [image_eq_zero_of_notMem_tsupport hs0, image_eq_zero_of_notMem_tsupport hs1,
        image_eq_zero_of_notMem_tsupport hs2, zero_pow hN0]
  have hlim : ∀ᵐ s : ℝ ∂volume,
      Tendsto (fun M : ℝ ↦ |a₀ s + M⁻¹ * a₁ s + (M⁻¹) ^ 2 * a₂ s| ^ N) atTop
        (𝓝 (|a₀ s| ^ N)) := by
    refine Eventually.of_forall fun s ↦ ?_
    let H : ℝ → ℝ := fun x ↦ |a₀ s + x * a₁ s + x ^ 2 * a₂ s| ^ N
    have hH : Continuous H := by dsimp only [H]; fun_prop
    have hH0 : H 0 = |a₀ s| ^ N := by simp [H]
    rw [← hH0]
    exact (hH.tendsto 0).comp tendsto_inv_atTop_zero
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

private theorem hasCompactSupport_linear_comb (c : ℝ) {f g : ℝ → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun s ↦ c * f s + g s) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.union hg) fun s hs ↦ ?_
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  have hf0 : f s = 0 := image_eq_zero_of_notMem_tsupport hnot.1
  have hg0 : g s = 0 := image_eq_zero_of_notMem_tsupport hnot.2
  exact hs (by dsimp; rw [hf0, hg0, mul_zero, add_zero])

private theorem exists_exp_mul_profile_gt {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ ≠ 0)
    {C : ℝ} (hC : C < ((N : ℝ) / |μ|) ^ N) {ψ p : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hp : ContDiff ℝ ∞ p)
    (hψ_s : HasCompactSupport ψ) (hp_s : HasCompactSupport p)
    (hψ_pos : 0 < ∫ s : ℝ, |ψ s| ^ N) (F : ℝ → ℝ → ℝ)
    (hF_smooth : ∀ M : ℝ, 0 < M → ContDiff ℝ ∞ (F M))
    (hF_supp : ∀ M : ℝ, 0 < M → HasCompactSupport (F M))
    (hF_ode : ∀ M : ℝ, 0 < M → ∀ t : ℝ,
      (-μ / (N : ℝ) - 1) * F M t + deriv (F M) t = ψ (t / M) + M⁻¹ * p (t / M)) :
    ∃ v : 𝓓((⊤ : Opens ℝ), ℝ),
      0 < ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t) ∧
      C * ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t) <
        ∫ t : ℝ, |deriv v t - v t| ^ N * Real.exp (μ * t) := by
  set α : ℝ := -μ / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hα_ne : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hμ) hN_pos.ne'
  have hα_abs_pos : 0 < |α| := abs_pos.mpr hα_ne
  let q₁ : ℝ → ℝ := fun s ↦ α * p s + deriv ψ s
  let q₂ : ℝ → ℝ := deriv p
  have hψ_deriv : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hp_deriv : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  have hq₁_cont : Continuous q₁ := (continuous_const.mul hp.continuous).add hψ_deriv.continuous
  have hq₂_cont : Continuous q₂ := hp_deriv.continuous
  have hq₁_s : HasCompactSupport q₁ := hasCompactSupport_linear_comb α hp_s hψ_s.deriv
  have hαψ_s : HasCompactSupport (fun s ↦ α * ψ s) :=
    hψ_s.mono fun s hs ↦ by
      rw [Function.mem_support] at hs ⊢
      intro h0
      exact hs (by rw [h0, mul_zero])
  set I₀ : ℝ := ∫ s : ℝ, |ψ s| ^ N
  have hA_lim : Tendsto (fun M : ℝ ↦ ∫ s : ℝ, |ψ s + M⁻¹ * p s| ^ N) atTop (𝓝 I₀) := by
    have hlim := tendsto_integral_abs_inv_pow hN hψ.continuous hp.continuous continuous_zero
      hψ_s hp_s HasCompactSupport.zero
    simpa only [Pi.zero_apply, mul_zero, add_zero] using hlim
  have hB_lim : Tendsto
      (fun M : ℝ ↦ ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) atTop
      (𝓝 (|α| ^ N * I₀)) := by
    have hαψ_cont : Continuous (fun s ↦ α * ψ s) := continuous_const.mul hψ.continuous
    have hlim := tendsto_integral_abs_inv_pow hN hαψ_cont hq₁_cont hq₂_cont hαψ_s hq₁_s hp_s.deriv
    have hconst : ∫ s : ℝ, |α * ψ s| ^ N = |α| ^ N * I₀ := by
      simp_rw [abs_mul, mul_pow]
      exact integral_const_mul (|α| ^ N) _
    rwa [hconst] at hlim
  have hαN_pos : 0 < |α| ^ N := pow_pos hα_abs_pos N
  have hB_lim_pos : 0 < |α| ^ N * I₀ := mul_pos hαN_pos hψ_pos
  have hC_mul_lt : C * (|α| ^ N * I₀) < I₀ := by
    have hα_inv : ((N : ℝ) / |μ|) ^ N = (|α| ^ N)⁻¹ := by
      rw [← inv_pow]
      congr 1
      dsimp [α]
      rw [abs_div, abs_neg, abs_of_pos hN_pos, inv_div]
    rw [hα_inv] at hC
    have hCα : C * |α| ^ N < 1 := by
      simpa [inv_mul_cancel₀ hαN_pos.ne'] using mul_lt_mul_of_pos_right hC hαN_pos
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hCα hψ_pos
  have hev_B_pos : ∀ᶠ M : ℝ in atTop,
      0 < ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N :=
    hB_lim.eventually (Ioi_mem_nhds hB_lim_pos)
  have hev_lt : ∀ᶠ M : ℝ in atTop,
      C * (∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) <
        ∫ s : ℝ, |ψ s + M⁻¹ * p s| ^ N :=
    Tendsto.eventually_lt (hB_lim.const_mul C) hA_lim hC_mul_lt
  have hev_all : ∀ᶠ M : ℝ in atTop, 0 < M ∧
      (0 < ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) ∧
      C * (∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) <
        ∫ s : ℝ, |ψ s + M⁻¹ * p s| ^ N :=
    (eventually_gt_atTop 0).and (hev_B_pos.and hev_lt)
  obtain ⟨M, hM_pos, hBM_pos, hM_lt⟩ := hev_all.exists
  let v : 𝓓((⊤ : Opens ℝ), ℝ) := expMulTestFunction α (F M) (hF_smooth M hM_pos) (hF_supp M hM_pos)
  let G : ℝ → ℝ := fun t ↦ ψ (t / M) + M⁻¹ * p (t / M)
  have hψ_diff : Differentiable ℝ ψ := (contDiff_infty_iff_deriv.mp hψ).1
  have hp_diff : Differentiable ℝ p := (contDiff_infty_iff_deriv.mp hp).1
  have hG_diff : Differentiable ℝ G :=
    (hψ_diff.comp (differentiable_id.div_const M)).add
      ((hp_diff.comp (differentiable_id.div_const M)).const_mul M⁻¹)
  have hw_eq (t : ℝ) : deriv v t - v t = Real.exp (α * t) * G t := by
    have hv_d :=
      (hasDerivAt_exp_mul α (contDiff_infty_iff_deriv.mp (hF_smooth M hM_pos)).1 t).deriv
    change deriv (fun s ↦ Real.exp (α * s) * F M s) t - Real.exp (α * t) * F M t =
      Real.exp (α * t) * G t
    rw [hv_d]
    calc
      Real.exp (α * t) * (α * F M t + deriv (F M) t) - Real.exp (α * t) * F M t
          = Real.exp (α * t) * ((α - 1) * F M t + deriv (F M) t) := by ring
      _ = Real.exp (α * t) * G t := by rw [hF_ode M hM_pos t]
  have hG_deriv (t : ℝ) :
      deriv G t = M⁻¹ * deriv ψ (t / M) + (M⁻¹) ^ 2 * deriv p (t / M) := by
    have hd1 := hasDerivAt_comp_div_const hψ_diff M t
    have hd2 := (hasDerivAt_comp_div_const hp_diff M t).const_mul M⁻¹
    have hG_eq : G = ((fun s ↦ ψ (s / M)) + fun y ↦ M⁻¹ * p (y / M)) := by ext s; rfl
    rw [hG_eq, (hd1.add hd2).deriv]
    ring
  have hdw_eq (t : ℝ) :
      iteratedDeriv 2 v t - deriv v t =
        Real.exp (α * t) *
          (α * ψ (t / M) + M⁻¹ * q₁ (t / M) + (M⁻¹) ^ 2 * q₂ (t / M)) := by
    have hsub_d :
        deriv (fun s ↦ deriv v s - v s) t = deriv (deriv v) t - deriv v t :=
      (((differentiable_testFunction (derivTestFunction v) t).hasDerivAt).sub
        ((differentiable_testFunction v t).hasDerivAt)).deriv
    have hiter : iteratedDeriv 2 v t - deriv v t = deriv (fun s ↦ deriv v s - v s) t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hsub_d]
    rw [hiter, funext hw_eq, (hasDerivAt_exp_mul α hG_diff t).deriv, hG_deriv t]
    dsimp [G, q₁, q₂]
    ring
  have hint_w :
      ∫ t : ℝ, |deriv v t - v t| ^ N * Real.exp (μ * t) =
        M * ∫ s : ℝ, |ψ s + M⁻¹ * p s| ^ N := by
    have hc : (fun t : ℝ ↦ |deriv v t - v t| ^ N * Real.exp (μ * t)) =
        fun t : ℝ ↦ |ψ (t / M) + M⁻¹ * p (t / M)| ^ N := by
      ext t
      rw [hw_eq t]
      exact exp_mul_abs_pow_mul_exp hN μ (G t) t
    rw [hc, Measure.integral_comp_div (fun s ↦ |ψ s + M⁻¹ * p s| ^ N) M, abs_of_pos hM_pos,
      smul_eq_mul]
  have hint_dw :
      ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t) =
        M * ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N := by
    have hc : (fun t : ℝ ↦ |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t)) =
        fun t : ℝ ↦ |α * ψ (t / M) + M⁻¹ * q₁ (t / M) + (M⁻¹) ^ 2 * q₂ (t / M)| ^ N := by
      ext t
      rw [hdw_eq t]
      exact exp_mul_abs_pow_mul_exp hN μ _ t
    rw [hc,
      Measure.integral_comp_div (fun s ↦ |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) M,
      abs_of_pos hM_pos, smul_eq_mul]
  refine ⟨v, ?_, ?_⟩
  · rw [hint_dw]
    exact mul_pos hM_pos hBM_pos
  · rw [hint_dw, hint_w]
    calc
      C * (M * ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N)
          = M * (C * ∫ s : ℝ, |α * ψ s + M⁻¹ * q₁ s + (M⁻¹) ^ 2 * q₂ s| ^ N) := by ring
      _ < M * ∫ s : ℝ, |ψ s + M⁻¹ * p s| ^ N := mul_lt_mul_of_pos_left hM_lt hM_pos

/-- **Sharpness of `(N / |μ|) ^ N` on the differential subspace `v' - v`.**
For every integer `N ≥ 1`, real exponent `μ ≠ 0`, and constant `C < (N / |μ|) ^ N`, there exists a
smooth compactly supported test function `v ∈ 𝓓(ℝ, ℝ)` with strictly positive weighted norm of
`v'' - v'` such that
$$C \int_{\mathbb{R}} |v''(t) - v'(t)|^N e^{\mu t}\,dt
  < \int_{\mathbb{R}} |v'(t) - v(t)|^N e^{\mu t}\,dt.$$ -/
theorem exists_gt_mul_emdenFowler_deriv_sub_self {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ ≠ 0)
    {C : ℝ} (hC : C < ((N : ℝ) / |μ|) ^ N) :
    ∃ v : 𝓓((⊤ : Opens ℝ), ℝ),
      0 < ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t) ∧
      C * ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp (μ * t) <
        ∫ t : ℝ, |deriv v t - v t| ^ N * Real.exp (μ * t) := by
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hη_smooth : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  have hη_supp : HasCompactSupport (η : ℝ → ℝ) := η.hasCompactSupport
  have hη_diff : Differentiable ℝ (η : ℝ → ℝ) := (contDiff_infty_iff_deriv.mp hη_smooth).1
  have hη_ball {s : ℝ} (hs : s ∈ Set.Ioo (-2⁻¹ : ℝ) 2⁻¹) : s ∈ ball (0 : ℝ) η.rIn := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by dsimp [η]; linarith [hs.1], by dsimp [η]; linarith [hs.2]⟩
  set α : ℝ := -μ / (N : ℝ)
  by_cases hα1 : α = 1
  · let g : ℝ → ℝ := fun s ↦ η s + s * deriv η s
    have hg_smooth : ContDiff ℝ ∞ g :=
      hη_smooth.add (contDiff_id.mul (contDiff_infty_iff_deriv.mp hη_smooth).2)
    have hg_supp : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact (hη_supp.union hη_supp.deriv)
        fun s hs ↦ ?_
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      have h0 : η s = 0 := image_eq_zero_of_notMem_tsupport hnot.1
      have hd0 : deriv η s = 0 := image_eq_zero_of_notMem_tsupport hnot.2
      exact hs (by dsimp [g]; rw [h0, hd0, mul_zero, add_zero])
    have hg_one : ∀ s ∈ Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, g s = 1 := by
      intro s hs
      have hev := η.eventuallyEq_one_of_mem_ball (hη_ball hs)
      have h1 : η s = 1 := η.one_of_mem_closedBall (ball_subset_closedBall (hη_ball hs))
      have hd0 : deriv η s = 0 := by
        rw [hev.deriv_eq]
        exact deriv_const s (1 : ℝ)
      simp [g, h1, hd0]
    have hg_pos : 0 < ∫ s : ℝ, |g s| ^ N :=
      integral_abs_pow_pos_of_eq_one_on_Ioo hN hg_smooth.continuous hg_supp hg_one
    refine exists_exp_mul_profile_gt hN hμ hC hg_smooth contDiff_const hg_supp
      HasCompactSupport.zero hg_pos (fun M t ↦ t * η (t / M)) ?_ ?_ ?_
    · intro M _
      exact contDiff_id.mul (hη_smooth.comp (contDiff_id.div_const M))
    · intro M hM
      have hcomp_supp : HasCompactSupport (fun t : ℝ ↦ η (t / M)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hη_supp.image (f := fun s : ℝ ↦ s * M) (by fun_prop)) fun t ht ↦ ?_
        exact ⟨t / M, subset_tsupport _ ht, div_mul_cancel₀ t hM.ne'⟩
      refine hcomp_supp.mono fun t ht ↦ ?_
      rw [Function.mem_support] at ht ⊢
      intro h0
      exact ht (by rw [h0, mul_zero])
    · intro M hM t
      have hd_prod :=
        (hasDerivAt_id t).mul (hasDerivAt_comp_div_const hη_diff M t)
      have hprod_eq : (fun s : ℝ ↦ s * η (s / M)) = id * (fun s : ℝ ↦ η (s / M)) := by
        ext s; rfl
      change (α - 1) * (t * η (t / M)) + deriv (fun s ↦ s * η (s / M)) t =
        g (t / M) + M⁻¹ * 0
      rw [hα1, sub_self, zero_mul, zero_add, hprod_eq, hd_prod.deriv]
      dsimp [g]
      field_simp [hM.ne']
      ring
  · have hα_sub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    let p : ℝ → ℝ := fun s ↦ (α - 1)⁻¹ * deriv η s
    have hp_smooth : ContDiff ℝ ∞ p :=
      contDiff_const.mul (contDiff_infty_iff_deriv.mp hη_smooth).2
    have hp_supp : HasCompactSupport p :=
      hη_supp.deriv.mono fun s hs ↦ by
        rw [Function.mem_support] at hs ⊢
        intro h0
        exact hs (by dsimp [p]; rw [h0, mul_zero])
    have hη_one : ∀ s ∈ Set.Ioo (-2⁻¹ : ℝ) 2⁻¹, η s = 1 := fun s hs ↦
      η.one_of_mem_closedBall (ball_subset_closedBall (hη_ball hs))
    have hη_pos : 0 < ∫ s : ℝ, |η s| ^ N :=
      integral_abs_pow_pos_of_eq_one_on_Ioo hN hη_smooth.continuous hη_supp hη_one
    refine exists_exp_mul_profile_gt hN hμ hC hη_smooth hp_smooth hη_supp hp_supp hη_pos
      (fun M t ↦ (α - 1)⁻¹ * η (t / M)) ?_ ?_ ?_
    · intro M _
      exact contDiff_const.mul (hη_smooth.comp (contDiff_id.div_const M))
    · intro M hM
      have hcomp_supp : HasCompactSupport (fun t : ℝ ↦ η (t / M)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hη_supp.image (f := fun s : ℝ ↦ s * M) (by fun_prop)) fun t ht ↦ ?_
        exact ⟨t / M, subset_tsupport _ ht, div_mul_cancel₀ t hM.ne'⟩
      refine hcomp_supp.mono fun t ht ↦ ?_
      rw [Function.mem_support] at ht ⊢
      intro h0
      exact ht (by rw [h0, mul_zero])
    · intro M _ t
      have hd : deriv (fun s : ℝ ↦ (α - 1)⁻¹ * η (s / M)) t =
          (α - 1)⁻¹ * (M⁻¹ * deriv η (t / M)) :=
        ((hasDerivAt_comp_div_const hη_diff M t).const_mul (α - 1)⁻¹).deriv
      change (α - 1) * ((α - 1)⁻¹ * η (t / M)) +
          deriv (fun s : ℝ ↦ (α - 1)⁻¹ * η (s / M)) t = η (t / M) + M⁻¹ * p (t / M)
      rw [hd]
      dsimp [p]
      rw [← mul_assoc (α - 1), mul_inv_cancel₀ hα_sub_ne, one_mul]
      ring

/-- **Sharpness of `(N / |μ|) ^ N` in the Emden–Fowler weighted Hardy inequality.**
For every integer `N ≥ 1`, real exponent `μ ≠ 0`, and constant `C < (N / |μ|) ^ N`, there exists a
smooth compactly supported test function `f ∈ 𝓓(ℝ, ℝ)` with strictly positive weighted derivative
integral such that
$$C \int_{\mathbb{R}} |f'(t)|^N e^{\mu t}\,dt < \int_{\mathbb{R}} |f(t)|^N e^{\mu t}\,dt.$$ -/
theorem exists_gt_mul_emdenFowler_weighted_hardy {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ ≠ 0)
    {C : ℝ} (hC : C < ((N : ℝ) / |μ|) ^ N) :
    ∃ f : 𝓓((⊤ : Opens ℝ), ℝ),
      0 < ∫ t : ℝ, |deriv f t| ^ N * Real.exp (μ * t) ∧
      C * ∫ t : ℝ, |deriv f t| ^ N * Real.exp (μ * t) <
        ∫ t : ℝ, |f t| ^ N * Real.exp (μ * t) := by
  obtain ⟨v, hv_pos, hv_lt⟩ := exists_gt_mul_emdenFowler_deriv_sub_self hN hμ hC
  let f : 𝓓((⊤ : Opens ℝ), ℝ) := derivTestFunction v - v
  have hf_eq (t : ℝ) : f t = deriv v t - v t := rfl
  have hdf_eq (t : ℝ) : deriv f t = iteratedDeriv 2 v t - deriv v t := by
    have hsub_d :
        deriv (fun s ↦ deriv v s - v s) t = deriv (deriv v) t - deriv v t :=
      (((differentiable_testFunction (derivTestFunction v) t).hasDerivAt).sub
        ((differentiable_testFunction v t).hasDerivAt)).deriv
    change deriv (fun s ↦ deriv v s - v s) t = iteratedDeriv 2 v t - deriv v t
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hsub_d]
  refine ⟨f, ?_, ?_⟩
  · simpa only [hdf_eq] using hv_pos
  · simpa only [hf_eq, hdf_eq] using hv_lt

/-- **Sharpness of `(N / |β + 1|) ^ N` in the weighted Hardy inequality on `(0, ∞)`.**
For every integer `N ≥ 1`, real exponent `β ≠ -1`, and constant `C < (N / |β + 1|) ^ N`, there
exists a smooth compactly supported test function `φ ∈ 𝓓((0, ∞), ℝ)` with strictly positive
weighted derivative integral such that
$$C \int_0^\infty r^{\beta + N} |\varphi'(r)|^N\,dr < \int_0^\infty r^\beta |\varphi(r)|^N\,dr.$$ -/
theorem exists_gt_mul_weighted_hardy_Ioi {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ -1)
    {C : ℝ} (hC : C < ((N : ℝ) / |β + 1|) ^ N) :
    ∃ φ : 𝓓(posHalfLine, ℝ),
      0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N ∧
      C * ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N <
        ∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N := by
  have hμ : β + 1 ≠ 0 := fun h ↦ hβ (by linarith)
  obtain ⟨f, hf_pos, hf_lt⟩ := exists_gt_mul_emdenFowler_weighted_hardy hN hμ hC
  let φ : 𝓓(posHalfLine, ℝ) := testFunctionPosHalfLineEquivTop.symm f
  refine ⟨φ, ?_, ?_⟩
  · rw [integral_rpow_mul_abs_deriv_pow_eq_emdenFowler,
      testFunctionPosHalfLineEquivTop.apply_symm_apply]
    exact hf_pos
  · rw [integral_rpow_mul_abs_deriv_pow_eq_emdenFowler,
      integral_rpow_mul_abs_pow_eq_emdenFowler,
      testFunctionPosHalfLineEquivTop.apply_symm_apply]
    exact hf_lt

/-- **Rayleigh-quotient characterization of the sharp weighted Hardy constant on `(0, ∞)`.**
For every integer `N ≥ 1` and real exponent `β ≠ -1`, the supremum of the weighted Hardy quotients
over `φ ∈ 𝓓((0, ∞), ℝ)` with positive weighted derivative integral equals `(N / |β + 1|) ^ N`. -/
theorem sSup_weighted_hardy_Ioi_ratio_eq {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ -1) :
    sSup { (∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N) /
      (∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) |
      (φ : 𝓓(posHalfLine, ℝ))
      (_ : 0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) } =
      ((N : ℝ) / |β + 1|) ^ N := by
  set K : ℝ := ((N : ℝ) / |β + 1|) ^ N
  set S : Set ℝ := { (∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N) /
    (∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) |
    (φ : 𝓓(posHalfLine, ℝ))
    (_ : 0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) }
  have hβ1_pos : 0 < |β + 1| := abs_pos.mpr fun h ↦ hβ (by linarith)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h_upper : ∀ x ∈ S, x ≤ K := by
    rintro _ ⟨φ, hJ, rfl⟩
    exact (div_le_iff₀ hJ).mpr (weighted_hardy_Ioi hN hβ φ)
  have h_nonempty : S.Nonempty := by
    obtain ⟨φ₀, hJ₀, _⟩ := exists_gt_mul_weighted_hardy_Ioi hN hβ hK_pos
    exact ⟨_, φ₀, hJ₀, rfl⟩
  refine le_antisymm (csSup_le h_nonempty h_upper) (le_of_not_gt fun h_lt ↦ ?_)
  obtain ⟨φ, hJ, h_gt⟩ := exists_gt_mul_weighted_hardy_Ioi hN hβ h_lt
  have h_mem : (∫ r in Set.Ioi (0 : ℝ), r ^ β * |φ r| ^ N) /
      (∫ r in Set.Ioi (0 : ℝ), r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) ∈ S :=
    ⟨φ, hJ, rfl⟩
  have h_le_sup := le_csSup ⟨K, h_upper⟩ h_mem
  exact ((lt_div_iff₀ hJ).mpr h_gt).not_ge h_le_sup

end Papers.arxiv_2606_15668
