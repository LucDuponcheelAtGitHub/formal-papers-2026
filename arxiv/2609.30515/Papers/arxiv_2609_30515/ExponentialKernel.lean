module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponential Cross-Immunity Kernel Reductions (`arXiv:2609.30515v1`)

Formalizes the three analytical simplifications obtained for the exponential cross-immunity kernel
`expKernel z = if 0 < z then 1 - exp (-z) else 0` under standard Lean axioms:

1. **Localization PDEs and far-field limits** for `expG1` and `expG2`:
   `∂ₓ² G₁ + ∂ₓ G₁ = R₀ r` and `∂ₓ² G₂ - ∂ₓ G₂ = R₀ i`, together with `x → ±∞` limits.
2. **Moment functionals `Q_n` and `J_n`**: closed-form `erfcU` evaluation of `J_n`, equivalence
   of the asymptotic closure system with the reduced system in `Q_0` and `Q_1`, the `r_asy` ODE
   for `expKernel`, the linear three-term recursion for `Q_n`, and its convergent series.
3. **Lower incomplete gamma representations** of `K(ζ)` and `H(ζ)` via
   `TauCeti.lowerIncompleteGamma`.

## Main declarations

* `Papers.arxiv_2609_30515.expG1`, `Papers.arxiv_2609_30515.expG2`:
  Non-dimensional coupling functions specialized to `expKernel`.
* `Papers.arxiv_2609_30515.hasDerivAt_expG1`, `Papers.arxiv_2609_30515.expG1_pde`,
  `Papers.arxiv_2609_30515.hasDerivAt_expG2`, `Papers.arxiv_2609_30515.expG2_pde`:
  First/second spatial derivatives and localization PDEs.
* `Papers.arxiv_2609_30515.tendsto_expG1_atBot`, `Papers.arxiv_2609_30515.tendsto_expG1_atTop`,
  `Papers.arxiv_2609_30515.tendsto_expG2_atBot`, `Papers.arxiv_2609_30515.tendsto_expG2_atTop`:
  Spatial far-field limits as `x → ±∞`.
* `Papers.arxiv_2609_30515.momentQ`, `Papers.arxiv_2609_30515.momentJ`,
  `Papers.arxiv_2609_30515.qSeriesTerm`:
  Exponential moments of `recoveredAsy` and `infectedAsy`, and series terms for `Q_n`.
* `Papers.arxiv_2609_30515.solvesAsyClosureSystem_expKernel_iff`,
  `Papers.arxiv_2609_30515.momentJ_eq`, `Papers.arxiv_2609_30515.momentQ_rec`,
  `Papers.arxiv_2609_30515.hasSum_qSeriesTerm_momentQ`:
  Reduced nonlinear system, closed form for `J_n`, recursion, and convergent series for `Q_n`.
* `Papers.arxiv_2609_30515.smallMFuncK_expKernel_eq_lowerIncompleteGamma`,
  `Papers.arxiv_2609_30515.smallMFuncH_expKernel_eq_lowerIncompleteGamma`:
  Lower incomplete gamma formulas for `K(ζ)` and `H(ζ)`.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§2.5, Eqs. (29a)–(29c) lines 460–480, and
Appendix C, Eq. (38) and Eqs. (39a)–(39b), lines 825–870, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Localization PDEs and Far-Field Limits for `expKernel` -/

/-- Non-dimensional infected growth coupling `G₁(x, t)` for `expKernel`. -/
noncomputable def expG1 (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  nondimG1 R₀ m w b expKernel N S i r x t

/-- Unfolding formula for `expG1`. -/
theorem expG1_def :
    expG1 = fun R₀ m w b N S i r x t ↦ nondimG1 R₀ m w b expKernel N S i r x t := by
  rfl

/-- Pointwise evaluation formula for `expG1`. -/
@[simp]
theorem expG1_apply (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) (x t : ℝ) :
    expG1 R₀ m w b N S i r x t = nondimG1 R₀ m w b expKernel N S i r x t := by
  rfl

/-- Non-dimensional recovered decay coupling `G₂(x, t)` for `expKernel`. -/
noncomputable def expG2 (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  nondimG2 R₀ w b expKernel N i x t

/-- Unfolding formula for `expG2`. -/
theorem expG2_def :
    expG2 = fun R₀ w b N i x t ↦ nondimG2 R₀ w b expKernel N i x t := by
  rfl

/-- Pointwise evaluation formula for `expG2`. -/
@[simp]
theorem expG2_apply (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) (x t : ℝ) :
    expG2 R₀ w b N i x t = nondimG2 R₀ w b expKernel N i x t := by
  rfl

/-- Continuity of `expKernel` on `ℝ`, via `expKernel z = 1 - exp (-max z 0)`. -/
theorem continuous_expKernel : Continuous expKernel := by
  have heq : expKernel = fun z : ℝ ↦ 1 - Real.exp (-max z 0) := by
    ext z; rw [expKernel_apply]
    split_ifs with hz
    · rw [max_eq_left hz.le]
    · rw [max_eq_right (not_lt.mp hz), neg_zero, Real.exp_zero, sub_self]
  rw [heq]
  exact continuous_const.sub (Real.continuous_exp.comp (continuous_id.max continuous_const).neg)

/-- Integrability of `y ↦ exp y * f y` on `Set.Iic x` when `f` is integrable on `ℝ`. -/
theorem integrableOn_exp_mul_Iic {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    IntegrableOn (fun y ↦ Real.exp y * f y) (Set.Iic x) := by
  refine (hf.norm.const_mul (Real.exp x)).integrableOn.mono'
    (Real.continuous_exp.aestronglyMeasurable.mul hf.aestronglyMeasurable).restrict ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Filter.Eventually.of_forall fun y (hy : y ≤ x) ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos y).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (norm_nonneg _)

/-- Integrability of `y ↦ exp (-y) * f y` on `Set.Ici x` when `f` is integrable on `ℝ`. -/
theorem integrableOn_exp_neg_mul_Ici {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    IntegrableOn (fun y ↦ Real.exp (-y) * f y) (Set.Ici x) := by
  refine (hf.norm.const_mul (Real.exp (-x))).integrableOn.mono'
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).restrict ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Filter.Eventually.of_forall fun y (hy : x ≤ y) ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hy)) (norm_nonneg _)

/-- Splitting the left-tail `expKernel` convolution into `∫_{Iic x} f` and an exponentially
weighted tail integral. -/
theorem integral_Iic_expKernel_mul {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    (∫ y in Set.Iic x, expKernel (x - y) * f y) =
      (∫ y in Set.Iic x, f y) - Real.exp (-x) * ∫ y in Set.Iic x, Real.exp y * f y := by
  have heq : Set.EqOn (fun y ↦ expKernel (x - y) * f y)
      (fun y ↦ f y - Real.exp (-x) * (Real.exp y * f y)) (Set.Iic x) := by
    intro y (hy : y ≤ x); dsimp only
    rcases eq_or_lt_of_le hy with rfl | hlt
    · rw [sub_self, expKernel_of_nonpos le_rfl, zero_mul, ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul, sub_self]
    · rw [expKernel_of_pos (sub_pos.mpr hlt),
        show Real.exp (-(x - y)) = Real.exp (-x) * Real.exp y by
          rw [← Real.exp_add, show -(x - y) = -x + y by ring]]
      ring
  rw [setIntegral_congr_fun measurableSet_Iic heq,
    integral_sub hf.integrableOn ((integrableOn_exp_mul_Iic hf x).const_mul _),
    integral_const_mul]

/-- Splitting the right-tail `expKernel` convolution into `∫_{Ici x} f` and an exponentially
weighted tail integral. -/
theorem integral_Ici_expKernel_mul {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    (∫ y in Set.Ici x, expKernel (y - x) * f y) =
      (∫ y in Set.Ici x, f y) - Real.exp x * ∫ y in Set.Ici x, Real.exp (-y) * f y := by
  have heq : Set.EqOn (fun y ↦ expKernel (y - x) * f y)
      (fun y ↦ f y - Real.exp x * (Real.exp (-y) * f y)) (Set.Ici x) := by
    intro y (hy : x ≤ y); dsimp only
    rcases eq_or_lt_of_le hy with rfl | hlt
    · rw [sub_self, expKernel_of_nonpos le_rfl, zero_mul, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul, sub_self]
    · rw [expKernel_of_pos (sub_pos.mpr hlt),
        show Real.exp (-(y - x)) = Real.exp x * Real.exp (-y) by
          rw [← Real.exp_add, show -(y - x) = x + -y by ring]]
      ring
  rw [setIntegral_congr_fun measurableSet_Ici heq,
    integral_sub hf.integrableOn ((integrableOn_exp_neg_mul_Ici hf x).const_mul _),
    integral_const_mul]

private lemma hasDerivAt_integral_Iic_of_continuous {f : ℝ → ℝ}
    (hf_int : ∀ u, IntegrableOn f (Set.Iic u)) (hf_cont : Continuous f) (x : ℝ) :
    HasDerivAt (fun u ↦ ∫ y in Set.Iic u, f y) (f x) x := by
  have hfn : (fun u ↦ ∫ y in Set.Iic u, f y) =
      fun u ↦ (∫ y in Set.Iic x, f y) + ∫ y in x..u, f y := by
    ext u
    linarith [intervalIntegral.integral_Iic_sub_Iic (a := x) (b := u) (hf_int x) (hf_int u)]
  rw [hfn]
  exact (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable x x)
    hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_add _

private lemma hasDerivAt_integral_Ici_of_continuous {f : ℝ → ℝ}
    (hf_int : ∀ u, IntegrableOn f (Set.Ici u)) (hf_cont : Continuous f) (x : ℝ) :
    HasDerivAt (fun u ↦ ∫ y in Set.Ici u, f y) (-f x) x := by
  have hfn : (fun u ↦ ∫ y in Set.Ici u, f y) =
      fun u ↦ (∫ y in Set.Ici x, f y) - ∫ y in x..u, f y := by
    ext u
    linarith [intervalIntegral.integral_Ici_sub_Ici' (a := x) (b := u) (hf_int x) (hf_int u)]
  rw [hfn]
  exact (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable x x)
    hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_sub _

private lemma exp_neg_mul_integral_Iic_eq {f : ℝ → ℝ} (x : ℝ) :
    Real.exp (-x) * (∫ y in Set.Iic x, Real.exp y * f y) =
      ∫ y in Set.Iic x, Real.exp (-(x - y)) * f y := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add, show -x + y = -(x - y) by ring]

private lemma exp_mul_integral_Ici_eq {f : ℝ → ℝ} (x : ℝ) :
    Real.exp x * (∫ y in Set.Ici x, Real.exp (-y) * f y) =
      ∫ y in Set.Ici x, Real.exp (-(y - x)) * f y := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add, show x + -y = -(y - x) by ring]

/-- First spatial derivative of `expG1` with respect to `x`:
`∂ₓ G₁(x, t) = R₀ ∫_{-∞}^x exp(-(x - y)) r(y, t) dy`. -/
theorem hasDerivAt_expG1 (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) {t : ℝ} (hr_int : Integrable (fun y ↦ r y t))
    (hr_cont : Continuous (fun y ↦ r y t)) (x : ℝ) :
    HasDerivAt (fun u ↦ expG1 R₀ m w b N S i r u t)
      (R₀ * ∫ y in Set.Iic x, Real.exp (-(x - y)) * r y t) x := by
  have hfn : (fun u ↦ expG1 R₀ m w b N S i r u t) = fun u ↦
      R₀ * (((∫ y in Set.Iic u, r y t) -
        Real.exp (-u) * ∫ y in Set.Iic u, Real.exp y * r y t) + S t) +
      m + w * dimTotalInfected i t - b (N t) - 1 := by
    ext u; rw [expG1_apply, nondimG1_apply, integral_Iic_expKernel_mul hr_int u]
  rw [hfn]
  have hdA := hasDerivAt_integral_Iic_of_continuous (fun _ ↦ hr_int.integrableOn) hr_cont x
  have hdB := hasDerivAt_integral_Iic_of_continuous (integrableOn_exp_mul_Iic hr_int)
    (Real.continuous_exp.mul hr_cont) x
  have hdExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hdProd := hdExp.fun_mul hdB
  have hval : r x t - (-Real.exp (-x) * (∫ y in Set.Iic x, Real.exp y * r y t) +
      Real.exp (-x) * (Real.exp x * r x t)) =
      ∫ y in Set.Iic x, Real.exp (-(x - y)) * r y t := by
    have hcancel : Real.exp (-x) * (Real.exp x * r x t) = r x t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel, ← exp_neg_mul_integral_Iic_eq x]; ring
  have hdInner := (hdA.fun_sub hdProd).add_const (S t)
  rw [hval] at hdInner
  exact (((hdInner.const_mul R₀).add_const m).add_const _).sub_const _ |>.sub_const _

/-- Derivative of `∂ₓ G₁(x, t)` with respect to `x`:
`∂ₓ² G₁(x, t) = R₀ r(x, t) - ∂ₓ G₁(x, t)`. -/
theorem hasDerivAt_expG1_deriv (R₀ : ℝ) (r : ℝ → ℝ → ℝ) {t : ℝ}
    (hr_int : Integrable (fun y ↦ r y t)) (hr_cont : Continuous (fun y ↦ r y t)) (x : ℝ) :
    HasDerivAt (fun u ↦ R₀ * ∫ y in Set.Iic u, Real.exp (-(u - y)) * r y t)
      (R₀ * r x t - R₀ * ∫ y in Set.Iic x, Real.exp (-(x - y)) * r y t) x := by
  have hfn : (fun u ↦ R₀ * ∫ y in Set.Iic u, Real.exp (-(u - y)) * r y t) =
      fun u ↦ R₀ * (Real.exp (-u) * ∫ y in Set.Iic u, Real.exp y * r y t) := by
    ext u; rw [exp_neg_mul_integral_Iic_eq]
  rw [hfn]
  have hdExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hdB := hasDerivAt_integral_Iic_of_continuous (integrableOn_exp_mul_Iic hr_int)
    (Real.continuous_exp.mul hr_cont) x
  have hd := (hdExp.fun_mul hdB).const_mul R₀
  have hval : R₀ * (-Real.exp (-x) * (∫ y in Set.Iic x, Real.exp y * r y t) +
      Real.exp (-x) * (Real.exp x * r x t)) =
      R₀ * r x t - R₀ * ∫ y in Set.Iic x, Real.exp (-(x - y)) * r y t := by
    have hcancel : Real.exp (-x) * (Real.exp x * r x t) = r x t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel, ← exp_neg_mul_integral_Iic_eq x]; ring
  rwa [hval] at hd

/-- Localization PDE for `expG1`: `∂ₓ² G₁(x, t) + ∂ₓ G₁(x, t) = R₀ r(x, t)`. -/
theorem expG1_pde (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) {t : ℝ} (hr_int : Integrable (fun y ↦ r y t))
    (hr_cont : Continuous (fun y ↦ r y t)) (x : ℝ) :
    deriv^[2] (fun u ↦ expG1 R₀ m w b N S i r u t) x +
      deriv (fun u ↦ expG1 R₀ m w b N S i r u t) x = R₀ * r x t := by
  have hd1 : deriv (fun u ↦ expG1 R₀ m w b N S i r u t) =
      fun u ↦ R₀ * ∫ y in Set.Iic u, Real.exp (-(u - y)) * r y t :=
    funext fun u ↦ (hasDerivAt_expG1 R₀ m w b N S i r hr_int hr_cont u).deriv
  have hd2 : deriv (deriv (fun u ↦ expG1 R₀ m w b N S i r u t)) x =
      R₀ * r x t - R₀ * ∫ y in Set.Iic x, Real.exp (-(x - y)) * r y t := by
    rw [hd1]; exact (hasDerivAt_expG1_deriv R₀ r hr_int hr_cont x).deriv
  change deriv (deriv (fun u ↦ expG1 R₀ m w b N S i r u t)) x +
    deriv (fun u ↦ expG1 R₀ m w b N S i r u t) x = R₀ * r x t
  rw [hd2, hd1]; ring

/-- First spatial derivative of `expG2` with respect to `x`:
`∂ₓ G₂(x, t) = -R₀ ∫_x^∞ exp(-(y - x)) i(y, t) dy`. -/
theorem hasDerivAt_expG2 (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) {t : ℝ} (hi_int : Integrable (fun y ↦ i y t))
    (hi_cont : Continuous (fun y ↦ i y t)) (x : ℝ) :
    HasDerivAt (fun u ↦ expG2 R₀ w b N i u t)
      (-R₀ * ∫ y in Set.Ici x, Real.exp (-(y - x)) * i y t) x := by
  have hfn : (fun u ↦ expG2 R₀ w b N i u t) = fun u ↦
      R₀ * ((∫ y in Set.Ici u, i y t) -
        Real.exp u * ∫ y in Set.Ici u, Real.exp (-y) * i y t) +
      b (N t) - w * dimTotalInfected i t := by
    ext u; rw [expG2_apply, nondimG2_apply, integral_Ici_expKernel_mul hi_int u]
  rw [hfn]
  have hdC := hasDerivAt_integral_Ici_of_continuous (fun _ ↦ hi_int.integrableOn) hi_cont x
  have hdD := hasDerivAt_integral_Ici_of_continuous (integrableOn_exp_neg_mul_Ici hi_int)
    ((Real.continuous_exp.comp continuous_neg).mul hi_cont) x
  have hdProd := (Real.hasDerivAt_exp x).fun_mul hdD
  have hval : R₀ * (-i x t - (Real.exp x * (∫ y in Set.Ici x, Real.exp (-y) * i y t) +
      Real.exp x * -(Real.exp (-x) * i x t))) =
      -R₀ * ∫ y in Set.Ici x, Real.exp (-(y - x)) * i y t := by
    have hcancel : Real.exp x * -(Real.exp (-x) * i x t) = -i x t := by
      calc Real.exp x * -(Real.exp (-x) * i x t)
          = -(Real.exp x * Real.exp (-x)) * i x t := by ring
        _ = -i x t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, neg_one_mul]
    rw [hcancel, ← exp_mul_integral_Ici_eq x]; ring
  have hd := (((hdC.fun_sub hdProd).const_mul R₀).add_const (b (N t))).sub_const
    (w * dimTotalInfected i t)
  rwa [hval] at hd

/-- Derivative of `∂ₓ G₂(x, t)` with respect to `x`:
`∂ₓ² G₂(x, t) = R₀ i(x, t) + ∂ₓ G₂(x, t)`. -/
theorem hasDerivAt_expG2_deriv (R₀ : ℝ) (i : ℝ → ℝ → ℝ) {t : ℝ}
    (hi_int : Integrable (fun y ↦ i y t)) (hi_cont : Continuous (fun y ↦ i y t)) (x : ℝ) :
    HasDerivAt (fun u ↦ -R₀ * ∫ y in Set.Ici u, Real.exp (-(y - u)) * i y t)
      (R₀ * i x t + (-R₀ * ∫ y in Set.Ici x, Real.exp (-(y - x)) * i y t)) x := by
  have hfn : (fun u ↦ -R₀ * ∫ y in Set.Ici u, Real.exp (-(y - u)) * i y t) =
      fun u ↦ -R₀ * (Real.exp u * ∫ y in Set.Ici u, Real.exp (-y) * i y t) := by
    ext u; rw [exp_mul_integral_Ici_eq]
  rw [hfn]
  have hdD := hasDerivAt_integral_Ici_of_continuous (integrableOn_exp_neg_mul_Ici hi_int)
    ((Real.continuous_exp.comp continuous_neg).mul hi_cont) x
  have hd := ((Real.hasDerivAt_exp x).fun_mul hdD).const_mul (-R₀)
  have hval : -R₀ * (Real.exp x * (∫ y in Set.Ici x, Real.exp (-y) * i y t) +
      Real.exp x * -(Real.exp (-x) * i x t)) =
      R₀ * i x t + (-R₀ * ∫ y in Set.Ici x, Real.exp (-(y - x)) * i y t) := by
    have hcancel : Real.exp x * -(Real.exp (-x) * i x t) = -i x t := by
      calc Real.exp x * -(Real.exp (-x) * i x t)
          = -(Real.exp x * Real.exp (-x)) * i x t := by ring
        _ = -i x t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, neg_one_mul]
    rw [hcancel, ← exp_mul_integral_Ici_eq x]; ring
  rwa [hval] at hd

/-- Localization PDE for `expG2`: `∂ₓ² G₂(x, t) - ∂ₓ G₂(x, t) = R₀ i(x, t)`. -/
theorem expG2_pde (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) {t : ℝ} (hi_int : Integrable (fun y ↦ i y t))
    (hi_cont : Continuous (fun y ↦ i y t)) (x : ℝ) :
    deriv^[2] (fun u ↦ expG2 R₀ w b N i u t) x -
      deriv (fun u ↦ expG2 R₀ w b N i u t) x = R₀ * i x t := by
  have hd1 : deriv (fun u ↦ expG2 R₀ w b N i u t) =
      fun u ↦ -R₀ * ∫ y in Set.Ici u, Real.exp (-(y - u)) * i y t :=
    funext fun u ↦ (hasDerivAt_expG2 R₀ w b N i hi_int hi_cont u).deriv
  have hd2 : deriv (deriv (fun u ↦ expG2 R₀ w b N i u t)) x =
      R₀ * i x t + (-R₀ * ∫ y in Set.Ici x, Real.exp (-(y - x)) * i y t) := by
    rw [hd1]; exact (hasDerivAt_expG2_deriv R₀ i hi_int hi_cont x).deriv
  change deriv (deriv (fun u ↦ expG2 R₀ w b N i u t)) x -
    deriv (fun u ↦ expG2 R₀ w b N i u t) x = R₀ * i x t
  rw [hd2, hd1]; ring

private lemma tendsto_integral_Iic_expKernel_atBot {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun x ↦ ∫ y in Set.Iic x, expKernel (x - y) * f y) atBot (𝓝 0) := by
  have hnorm_tend := MeasureTheory.tendsto_integral_Iic_zero (μ := volume)
    (f := fun y ↦ ‖f y‖) tendsto_id
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hnorm_tend (fun _ ↦ norm_nonneg _) fun x ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hf.norm.integrableOn
    measurableSet_Iic fun y _ ↦ ?_)
  · refine hf.norm.integrableOn.mono'
      (((continuous_expKernel.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).norm).restrict ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_norm, norm_mul, Real.norm_of_nonneg (expKernel_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)
  · rw [norm_mul, Real.norm_of_nonneg (expKernel_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)

private lemma tendsto_integral_Iic_expKernel_atTop {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun x ↦ ∫ y in Set.Iic x, expKernel (x - y) * f y) atTop (𝓝 (∫ y, f y)) := by
  have hrew : (fun x ↦ ∫ y in Set.Iic x, expKernel (x - y) * f y) =
      fun x ↦ ∫ y, (Set.Iic x).indicator (fun y ↦ expKernel (x - y) * f y) y := by
    ext x; exact (integral_indicator measurableSet_Iic).symm
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((continuous_expKernel.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).indicator measurableSet_Iic
  · refine Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy), norm_mul,
        Real.norm_of_nonneg (expKernel_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)
    · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hy), norm_zero]
      exact norm_nonneg _
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hK : Tendsto (fun x ↦ expKernel (x - y)) atTop (𝓝 1) :=
      tendsto_expKernel_atTop.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
    have hmul : Tendsto (fun x ↦ expKernel (x - y) * f y) atTop (𝓝 (f y)) := by
      simpa only [one_mul] using hK.mul_const (f y)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop y] with x hx
    exact (Set.indicator_of_mem (Set.mem_Iic.mpr hx) (fun y ↦ expKernel (x - y) * f y)).symm

private lemma tendsto_integral_Ici_expKernel_atTop {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun x ↦ ∫ y in Set.Ici x, expKernel (y - x) * f y) atTop (𝓝 0) := by
  have hnorm_tend := MeasureTheory.tendsto_integral_Ici_zero (μ := volume)
    (f := fun y ↦ ‖f y‖) tendsto_id
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hnorm_tend (fun _ ↦ norm_nonneg _) fun x ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hf.norm.integrableOn
    measurableSet_Ici fun y _ ↦ ?_)
  · refine hf.norm.integrableOn.mono'
      (((continuous_expKernel.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).norm).restrict ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_norm, norm_mul, Real.norm_of_nonneg (expKernel_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)
  · rw [norm_mul, Real.norm_of_nonneg (expKernel_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)

private lemma tendsto_integral_Ici_expKernel_atBot {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun x ↦ ∫ y in Set.Ici x, expKernel (y - x) * f y) atBot (𝓝 (∫ y, f y)) := by
  have hrew : (fun x ↦ ∫ y in Set.Ici x, expKernel (y - x) * f y) =
      fun x ↦ ∫ y, (Set.Ici x).indicator (fun y ↦ expKernel (y - x) * f y) y := by
    ext x; exact (integral_indicator measurableSet_Ici).symm
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((continuous_expKernel.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).indicator measurableSet_Ici
  · refine Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hy : x ≤ y
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hy), norm_mul,
        Real.norm_of_nonneg (expKernel_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (expKernel_le_one _)
    · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hy), norm_zero]
      exact norm_nonneg _
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hsub : Tendsto (fun x : ℝ ↦ y - x) atBot atTop := by
      simpa only [sub_eq_add_neg, add_comm] using
        tendsto_atTop_add_const_right atBot y tendsto_neg_atBot_atTop
    have hK : Tendsto (fun x ↦ expKernel (y - x)) atBot (𝓝 1) :=
      tendsto_expKernel_atTop.comp hsub
    have hmul : Tendsto (fun x ↦ expKernel (y - x) * f y) atBot (𝓝 (f y)) := by
      simpa only [one_mul] using hK.mul_const (f y)
    refine hmul.congr' ?_
    filter_upwards [eventually_le_atBot y] with x hx
    exact (Set.indicator_of_mem (Set.mem_Ici.mpr hx) (fun y ↦ expKernel (y - x) * f y)).symm

/-- Far-field limit of `expG1(x, t)` as `x → -∞`. -/
theorem tendsto_expG1_atBot (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) {t : ℝ} (hr_int : Integrable (fun y ↦ r y t)) :
    Tendsto (fun x ↦ expG1 R₀ m w b N S i r x t) atBot
      (𝓝 (R₀ * S t + m + w * dimTotalInfected i t - b (N t) - 1)) := by
  simp_rw [expG1_apply, nondimG1_apply]
  have h1 := ((tendsto_integral_Iic_expKernel_atBot hr_int).add_const (S t)).const_mul R₀
  simpa only [zero_add] using (((h1.add_const m).add_const
    (w * dimTotalInfected i t)).sub_const (b (N t))).sub_const 1

/-- Far-field limit of `expG1(x, t)` as `x → +∞`. -/
theorem tendsto_expG1_atTop (R₀ m w : ℝ) (b : ℝ → ℝ) (N S : ℝ → ℝ)
    (i r : ℝ → ℝ → ℝ) {t : ℝ} (hr_int : Integrable (fun y ↦ r y t)) :
    Tendsto (fun x ↦ expG1 R₀ m w b N S i r x t) atTop
      (𝓝 (R₀ * (dimTotalRecovered r t + S t) + m + w * dimTotalInfected i t - b (N t) - 1)) := by
  simp_rw [expG1_apply, nondimG1_apply]
  have h1 := ((tendsto_integral_Iic_expKernel_atTop hr_int).add_const (S t)).const_mul R₀
  simpa only [dimTotalRecovered_apply] using (((h1.add_const m).add_const
    (w * dimTotalInfected i t)).sub_const (b (N t))).sub_const 1

/-- Far-field limit of `expG2(x, t)` as `x → -∞`. -/
theorem tendsto_expG2_atBot (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) {t : ℝ} (hi_int : Integrable (fun y ↦ i y t)) :
    Tendsto (fun x ↦ expG2 R₀ w b N i x t) atBot
      (𝓝 (R₀ * dimTotalInfected i t + b (N t) - w * dimTotalInfected i t)) := by
  simp_rw [expG2_apply, nondimG2_apply]
  have h1 := (tendsto_integral_Ici_expKernel_atBot hi_int).const_mul R₀
  simpa only [dimTotalInfected_apply] using
    (h1.add_const (b (N t))).sub_const (w * dimTotalInfected i t)

/-- Far-field limit of `expG2(x, t)` as `x → +∞`. -/
theorem tendsto_expG2_atTop (R₀ w : ℝ) (b : ℝ → ℝ) (N : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) {t : ℝ} (hi_int : Integrable (fun y ↦ i y t)) :
    Tendsto (fun x ↦ expG2 R₀ w b N i x t) atTop
      (𝓝 (b (N t) - w * dimTotalInfected i t)) := by
  simp_rw [expG2_apply, nondimG2_apply]
  have h1 := (tendsto_integral_Ici_expKernel_atTop hi_int).const_mul R₀
  simpa only [mul_zero, zero_add] using
    (h1.add_const (b (N t))).sub_const (w * dimTotalInfected i t)

/-! ### Moment Functionals `Q_n` and `J_n` and Reduced Nonlinear System -/

/-- Exponential moment `Q_n` of the asymptotic recovered distribution on `(-∞, 0]`. -/
noncomputable def momentQ (R₀ m w c_asy I_asy σ_asy : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Iic (0 : ℝ),
    Real.exp ((n : ℝ) * u) * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u

/-- Unfolding formula for `momentQ`. -/
theorem momentQ_def :
    momentQ = fun R₀ m w c_asy I_asy σ_asy (n : ℕ) ↦
      ∫ u in Set.Iic (0 : ℝ),
        Real.exp ((n : ℝ) * u) * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u := by
  rfl

/-- Pointwise evaluation formula for `momentQ`. -/
@[simp]
theorem momentQ_apply (R₀ m w c_asy I_asy σ_asy : ℝ) (n : ℕ) :
    momentQ R₀ m w c_asy I_asy σ_asy n =
      ∫ u in Set.Iic (0 : ℝ),
        Real.exp ((n : ℝ) * u) * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u := by
  rfl

/-- Exponential moment `J_n` of the asymptotic Gaussian infected distribution on `(-∞, 0]`. -/
noncomputable def momentJ (I_asy σ_asy : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Iic (0 : ℝ), Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u

/-- Unfolding formula for `momentJ`. -/
theorem momentJ_def :
    momentJ = fun I_asy σ_asy (n : ℕ) ↦
      ∫ u in Set.Iic (0 : ℝ), Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u := by
  rfl

/-- Pointwise evaluation formula for `momentJ`. -/
@[simp]
theorem momentJ_apply (I_asy σ_asy : ℝ) (n : ℕ) :
    momentJ I_asy σ_asy n =
      ∫ u in Set.Iic (0 : ℝ), Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u := by
  rfl

/-- `l`-th term in the convergent series expansion for `Q_n`. -/
noncomputable def qSeriesTerm (R₀ m w c_asy I_asy σ_asy : ℝ) (n l : ℕ) : ℝ :=
  ((1 - m - w) * momentJ I_asy σ_asy l +
      c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0) /
    (∏ k ∈ Finset.Icc n l, (c_asy * (k : ℝ) + m + R₀ * I_asy)) *
    (R₀ * I_asy) ^ (l - n)

/-- Unfolding formula for `qSeriesTerm`. -/
theorem qSeriesTerm_def :
    qSeriesTerm = fun R₀ m w c_asy I_asy σ_asy (n l : ℕ) ↦
      ((1 - m - w) * momentJ I_asy σ_asy l +
          c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0) /
        (∏ k ∈ Finset.Icc n l, (c_asy * (k : ℝ) + m + R₀ * I_asy)) *
        (R₀ * I_asy) ^ (l - n) := by
  rfl

/-- Pointwise evaluation formula for `qSeriesTerm`. -/
@[simp]
theorem qSeriesTerm_apply (R₀ m w c_asy I_asy σ_asy : ℝ) (n l : ℕ) :
    qSeriesTerm R₀ m w c_asy I_asy σ_asy n l =
      ((1 - m - w) * momentJ I_asy σ_asy l +
          c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0) /
        (∏ k ∈ Finset.Icc n l, (c_asy * (k : ℝ) + m + R₀ * I_asy)) *
        (R₀ * I_asy) ^ (l - n) := by
  rfl

private lemma setIntegral_Ioi_comp_add_right (f : ℝ → ℝ) (a d : ℝ) :
    (∫ x in Set.Ioi a, f (x + d)) = ∫ x in Set.Ioi (a + d), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind : (fun x ↦ (Set.Ioi a).indicator (fun y ↦ f (y + d)) x) =
      fun x ↦ (Set.Ioi (a + d)).indicator f (x + d) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs <;> first | rfl | linarith
  rw [hind, integral_add_right_eq_self]

/-- Closed-form evaluation of `momentJ` in terms of `erfcU`:
`J_n = I_asy / (2 √π) * U(n² σ_asy² / 2)`. -/
theorem momentJ_eq (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) (n : ℕ) :
    momentJ I_asy σ_asy n =
      I_asy / (2 * Real.sqrt Real.pi) * erfcU ((n : ℝ) ^ 2 * σ_asy ^ 2 / 2) := by
  have hσ2 : Real.sqrt 2 * σ_asy > 0 := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  let c : ℝ := (n : ℝ) * σ_asy / Real.sqrt 2
  let K0 : ℝ := I_asy / (σ_asy * Real.sqrt (2 * Real.pi)) *
    Real.exp ((n : ℝ) ^ 2 * σ_asy ^ 2 / 2)
  have hfn : (fun u : ℝ ↦ Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u) =
      fun u ↦ K0 * Real.exp (-(-u / (Real.sqrt 2 * σ_asy) + c) ^ 2) := by
    ext u; rw [infectedAsy_eq hσ]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hexp : (n : ℝ) * u + -u ^ 2 / (2 * σ_asy ^ 2) =
        (n : ℝ) ^ 2 * σ_asy ^ 2 / 2 - (-u / (Real.sqrt 2 * σ_asy) + c) ^ 2 := by
      dsimp only [c]; field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [hsq2]; ring
    calc Real.exp ((n : ℝ) * u) *
          (I_asy / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)))
        = (I_asy / (σ_asy * Real.sqrt (2 * Real.pi))) *
            Real.exp ((n : ℝ) * u + -u ^ 2 / (2 * σ_asy ^ 2)) := by rw [Real.exp_add]; ring
      _ = K0 * Real.exp (-(-u / (Real.sqrt 2 * σ_asy) + c) ^ 2) := by
            rw [hexp, sub_eq_add_neg, Real.exp_add]; dsimp only [K0]; ring
  rw [momentJ_apply, hfn, integral_const_mul]
  have hneg : (∫ u in Set.Iic (0 : ℝ), Real.exp (-(-u / (Real.sqrt 2 * σ_asy) + c) ^ 2)) =
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v / (Real.sqrt 2 * σ_asy) + c) ^ 2) := by
    simpa only [neg_zero, neg_neg] using integral_comp_neg_Iic (0 : ℝ)
      (fun v ↦ Real.exp (-(v / (Real.sqrt 2 * σ_asy) + c) ^ 2))
  have hscale : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v / (Real.sqrt 2 * σ_asy) + c) ^ 2)) =
      (Real.sqrt 2 * σ_asy) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + c) ^ 2) := by
    have hrew : (fun v : ℝ ↦ Real.exp (-(v / (Real.sqrt 2 * σ_asy) + c) ^ 2)) =
        fun v ↦ Real.exp (-((Real.sqrt 2 * σ_asy)⁻¹ * v + c) ^ 2) := by
      ext v; rw [div_eq_inv_mul]
    rw [hrew, MeasureTheory.integral_comp_mul_left_Ioi
      (fun s ↦ Real.exp (-(s + c) ^ 2)) 0 (inv_pos.mpr hσ2), mul_zero, inv_inv, smul_eq_mul]
  have hshift : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + c) ^ 2)) =
      ∫ t in Set.Ioi c, Real.exp (-t ^ 2) := by
    simpa only [zero_add] using setIntegral_Ioi_comp_add_right (fun t ↦ Real.exp (-t ^ 2)) 0 c
  rw [hneg, hscale, hshift, TauCeti.Real.integral_Ioi_exp_neg_sq c]
  have hc_eq : Real.sqrt ((n : ℝ) ^ 2 * σ_asy ^ 2 / 2) = c := by
    dsimp only [c]; rw [Real.sqrt_div (by positivity), ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [erfcU_apply, hc_eq]
  dsimp only [K0]
  rw [Real.sqrt_mul zero_le_two Real.pi]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma integral_Ioi_recoveredIntegrand_bound
    {R₀ c_asy m I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) {u : ℝ} (hu : u ≤ 0) :
    0 ≤ (∫ v in Set.Ioi u,
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, expKernel (-z))) ∧
    (∫ v in Set.Ioi u,
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, expKernel (-z))) ≤
      (∫ v : ℝ, Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))) * Real.exp (-u ^ 2 / (16 * σ_asy ^ 2)) +
      (∫ v : ℝ, Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))) * Real.exp (m / (2 * c_asy) * u) := by
  let f : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
    R₀ * I_asy / c_asy * ∫ z in u..v, expKernel (-z))
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u))
  have hg_cont : Continuous g := Real.continuous_exp.comp
    (((continuous_pow 2).neg.div_const _).sub
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hg_dom1 : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))) := by
    have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))) =
        fun v ↦ Real.exp (-(4 * σ_asy ^ 2)⁻¹ * v ^ 2) := by ext v; congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
  have hg_dom2 : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))) := by
    have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))) =
        fun v ↦ Real.exp (-(2 * σ_asy ^ 2)⁻¹ * v ^ 2) := by ext v; congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
  have hg_int_Ioi : IntegrableOn g (Set.Ioi u) := by
    refine hg_dom2.integrableOn.mono' hg_cont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun v (hv : u < v) ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [mul_nonneg (div_pos hm hc).le (sub_pos.mpr hv).le])
  have hf_cont : Continuous f := Real.continuous_exp.comp
    ((((continuous_pow 2).neg.div_const _).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (intervalIntegral.continuous_primitive (fun a b ↦
        (continuous_expKernel.comp continuous_neg).intervalIntegrable a b) u)))
  have hf_le_g : ∀ v ∈ Set.Ioi u, f v ≤ g v := fun v (hv : u < v) ↦ Real.exp_le_exp.mpr <| by
    have hK :=
      intervalIntegral.integral_nonneg (μ := volume) hv.le fun z _ ↦ expKernel_nonneg (-z)
    exact sub_le_self _ (mul_nonneg (by positivity) hK)
  have hf_int_Ioi : IntegrableOn f (Set.Ioi u) := by
    refine hg_int_Ioi.mono' hf_cont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun v hv ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf_le_g v hv
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun v _ ↦ (Real.exp_pos _).le, ?_⟩
  have hf_le_split := setIntegral_mono_on hf_int_Ioi hg_int_Ioi measurableSet_Ioi hf_le_g
  have hg_split : (∫ v in Set.Ioi u, g v) =
      (∫ v in Set.Ioc u (u / 2), g v) + ∫ v in Set.Ioi (u / 2), g v := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int_Ioi.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hpart1 : (∫ v in Set.Ioc u (u / 2), g v) ≤
      (∫ v : ℝ, Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))) * Real.exp (-u ^ 2 / (16 * σ_asy ^ 2)) := by
    have hint1 : IntegrableOn (fun v ↦ Real.exp (-u ^ 2 / (16 * σ_asy ^ 2)) *
        Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))) (Set.Ioc u (u / 2)) :=
      (hg_dom1.const_mul _).integrableOn
    refine (setIntegral_mono_on (hg_int_Ioi.mono_set Set.Ioc_subset_Ioi_self) hint1
      measurableSet_Ioc fun v hv ↦ ?_).trans ?_
    · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hvu : 0 ≤ m / c_asy * (v - u) := mul_nonneg (div_pos hm hc).le (sub_pos.mpr hv.1).le
      have hsq : u ^ 2 / 4 ≤ v ^ 2 := by
        have h1 : (-u) / 2 ≤ -v := by linarith [hv.2]
        nlinarith [sq_le_sq' (by linarith) h1]
      have hv_sq : u ^ 2 / (16 * σ_asy ^ 2) ≤ v ^ 2 / (4 * σ_asy ^ 2) :=
        calc u ^ 2 / (16 * σ_asy ^ 2) = (u ^ 2 / 4) / (4 * σ_asy ^ 2) := by ring
          _ ≤ v ^ 2 / (4 * σ_asy ^ 2) := div_le_div_of_nonneg_right hsq (by positivity)
      have hsum_le : v ^ 2 / (4 * σ_asy ^ 2) + u ^ 2 / (16 * σ_asy ^ 2) ≤
          v ^ 2 / (2 * σ_asy ^ 2) + m / c_asy * (v - u) := by
        have hhalf : v ^ 2 / (2 * σ_asy ^ 2) =
            v ^ 2 / (4 * σ_asy ^ 2) + v ^ 2 / (4 * σ_asy ^ 2) := by ring
        linarith
      linarith [show -u ^ 2 / (16 * σ_asy ^ 2) + -v ^ 2 / (4 * σ_asy ^ 2) =
          -(v ^ 2 / (4 * σ_asy ^ 2) + u ^ 2 / (16 * σ_asy ^ 2)) by ring,
        show -v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) =
          -(v ^ 2 / (2 * σ_asy ^ 2) + m / c_asy * (v - u)) by ring]
    · rw [integral_const_mul, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right
        (setIntegral_le_integral hg_dom1 (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
        (Real.exp_pos _).le
  have hpart2 : (∫ v in Set.Ioi (u / 2), g v) ≤
      (∫ v : ℝ, Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))) * Real.exp (m / (2 * c_asy) * u) := by
    have hint2 : IntegrableOn (fun v ↦ Real.exp (m / (2 * c_asy) * u) *
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))) (Set.Ioi (u / 2)) :=
      (hg_dom2.const_mul _).integrableOn
    refine (setIntegral_mono_on (hg_int_Ioi.mono_set (Set.Ioi_subset_Ioi (by linarith))) hint2
      measurableSet_Ioi fun v (hv : u / 2 < v) ↦ ?_).trans ?_
    · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : m / c_asy * (-u / 2) ≤ m / c_asy * (v - u) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos hm hc).le
      linarith [show m / c_asy * (-u / 2) = -(m / (2 * c_asy) * u) by ring]
    · rw [integral_const_mul, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right
        (setIntegral_le_integral hg_dom2 (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
        (Real.exp_pos _).le
  linarith

private lemma integrableOn_exp_const_mul_Iic {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u ↦ Real.exp (a * u)) (Set.Iic (0 : ℝ)) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (1 / a) 0 (a := id)
    (fun M ↦ ((show Continuous (fun u : ℝ ↦ Real.exp (a * u)) by fun_prop).intervalIntegrable
      (id M) 0).1)
    tendsto_id ?_
  have heq : (fun M : ℝ ↦ ∫ u in id M..0, ‖Real.exp (a * u)‖) =
      fun M ↦ (1 - Real.exp (a * M)) / a := by
    ext M; dsimp only [id]
    rw [show (fun u ↦ ‖Real.exp (a * u)‖) = fun u ↦ Real.exp (a * u) from
      funext fun u ↦ Real.norm_of_nonneg (Real.exp_pos _).le]
    have hd : ∀ u ∈ Set.uIcc M 0, HasDerivAt (fun x ↦ Real.exp (a * x) / a) (Real.exp (a * u)) u :=
      fun u _ ↦ by
        have h1 := ((hasDerivAt_id' u).const_mul a).exp
        rw [mul_one] at h1
        simpa only [mul_comm _ a, mul_div_cancel_left₀ _ ha.ne'] using h1.div_const a
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (a * u)) volume M 0 :=
      (show Continuous (fun u : ℝ ↦ Real.exp (a * u)) by fun_prop).intervalIntegrable M 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.exp_zero, sub_div]
  rw [heq]
  have hexp : Tendsto (fun M : ℝ ↦ Real.exp (a * M)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot ha tendsto_id)
  simpa only [sub_zero] using (tendsto_const_nhds.sub hexp).div_const a

private lemma recoveredAsy_factorization (K : ℝ → ℝ) (hK_cont : Continuous K)
    (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    let Φ : ℝ → ℝ := fun x ↦ m / c_asy * x + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..x, K (-z)
    let g : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - Φ v)
    let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
    recoveredAsy K R₀ m w c_asy I_asy σ_asy u = C * (Real.exp (Φ u) * ∫ v in Set.Ioi u, g v) := by
  intro Φ g C
  rw [recoveredAsy_apply]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  dsimp only [g, Φ]
  rw [← Real.exp_add]
  congr 1
  have hsplit : (∫ z in u..v, K (-z)) =
      (∫ z in (0 : ℝ)..v, K (-z)) - ∫ z in (0 : ℝ)..u, K (-z) := by
    have hk : Continuous (fun z : ℝ ↦ K (-z)) := hK_cont.comp continuous_neg
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable 0 u) (hk.intervalIntegrable u v))
  rw [hsplit]; ring

private lemma integrable_recoveredAsy_aux_g (K : ℝ → ℝ) (hK_cont : Continuous K)
    (hK_bdd : ∀ z, |K z| ≤ 1) (R₀ m c_asy I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    let Φ : ℝ → ℝ := fun x ↦ m / c_asy * x + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..x, K (-z)
    Integrable (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - Φ v)) := by
  intro Φ
  let B : ℝ := |m / c_asy| + |R₀ * I_asy / c_asy|
  have hg_cont : Continuous (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - Φ v)) :=
    Real.continuous_exp.comp (((continuous_pow 2).neg.div_const _).sub
      ((continuous_const.mul continuous_id).add (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦
          (hK_cont.comp continuous_neg).intervalIntegrable a b) 0))))
  have hsq : ∀ b : ℝ, Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) + b * v)) := by
    intro b
    let a : ℝ := (2 * σ_asy ^ 2)⁻¹
    have ha : 0 < a := inv_pos.mpr (by positivity)
    have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) + b * v)) =
        fun v ↦ Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (v - b / (2 * a)) ^ 2) := by
      ext v; rw [← Real.exp_add]; congr 1
      dsimp only [a]; field_simp [ha.ne', hσ.ne']; ring
    rw [heq]; exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _
  have hdom_int : Integrable (fun v : ℝ ↦
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) + B * v) +
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - B * v)) :=
    (hsq B).fun_add ((hsq (-B)).congr (Filter.Eventually.of_forall fun v ↦ by ring_nf))
  refine hdom_int.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint_le : |∫ z in (0 : ℝ)..v, K (-z)| ≤ |v| := by
    have hk := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
      (C := 1) fun z _ ↦ by rw [Real.norm_eq_abs]; exact hK_bdd (-z)
    simpa only [Real.norm_eq_abs, sub_zero, one_mul] using hk
  have hΦ : |Φ v| ≤ B * |v| := by
    dsimp only [Φ, B]
    calc |m / c_asy * v + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..v, K (-z)|
        ≤ |m / c_asy * v| + |R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..v, K (-z)| := abs_add_le _ _
      _ = |m / c_asy| * |v| + |R₀ * I_asy / c_asy| * |∫ z in (0 : ℝ)..v, K (-z)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |m / c_asy| * |v| + |R₀ * I_asy / c_asy| * |v| :=
          add_le_add_right (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)) _
      _ = (|m / c_asy| + |R₀ * I_asy / c_asy|) * |v| := by ring
  have hnegΦ : -Φ v ≤ B * |v| := (neg_le_abs (Φ v)).trans hΦ
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at hnegΦ
    exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos hv] at hnegΦ
    exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- First-order ODE satisfied by `recoveredAsy expKernel` on `ℝ`. -/
theorem hasDerivAt_recoveredAsy_expKernel (R₀ m w : ℝ) {c_asy : ℝ} (hc : c_asy ≠ 0)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) (u : ℝ) :
    HasDerivAt (recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy)
      (((R₀ * I_asy * expKernel (-u) + m) / c_asy) *
          recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u -
        ((1 - m - w) / c_asy) * infectedAsy I_asy σ_asy u) u := by
  let Φ : ℝ → ℝ := fun x ↦
    m / c_asy * x + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..x, expKernel (-z)
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - Φ v)
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  have hk_cont : Continuous (fun z : ℝ ↦ expKernel (-z)) :=
    continuous_expKernel.comp continuous_neg
  have hΦ_deriv : HasDerivAt Φ ((R₀ * I_asy * expKernel (-u) + m) / c_asy) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ m / c_asy * x) (m / c_asy) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (m / c_asy)
    have h2 : HasDerivAt (fun x ↦ ∫ z in (0 : ℝ)..x, expKernel (-z)) (expKernel (-u)) u :=
      intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 u)
        hk_cont.stronglyMeasurable.stronglyMeasurableAtFilter hk_cont.continuousAt
    have hsum := h1.fun_add (h2.const_mul (R₀ * I_asy / c_asy))
    rwa [show m / c_asy + R₀ * I_asy / c_asy * expKernel (-u) =
      (R₀ * I_asy * expKernel (-u) + m) / c_asy by ring] at hsum
  have hg_cont : Continuous g := Real.continuous_exp.comp
    (((continuous_pow 2).neg.div_const _).sub ((continuous_const.mul continuous_id).add
      (continuous_const.mul (intervalIntegral.continuous_primitive (fun a b ↦
        hk_cont.intervalIntegrable a b) 0))))
  have hg_int : Integrable g := integrable_recoveredAsy_aux_g expKernel continuous_expKernel
    (fun z ↦ abs_le.mpr ⟨by linarith [expKernel_nonneg z], expKernel_le_one z⟩)
    R₀ m c_asy I_asy hσ
  have hG_eq : (fun x ↦ ∫ v in Set.Ioi x, g v) =
      fun x ↦ (∫ v in Set.Ioi (0 : ℝ), g v) - ∫ v in (0 : ℝ)..x, g v := by
    ext x
    linarith [intervalIntegral.integral_Ioi_sub_Ioi' (a := (0 : ℝ)) (b := x)
      hg_int.integrableOn hg_int.integrableOn]
  have hG_deriv : HasDerivAt (fun x ↦ ∫ v in Set.Ioi x, g v) (-g u) u := by
    rw [hG_eq]
    exact (intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_sub _
  have hfac : recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy =
      fun x ↦ C * (Real.exp (Φ x) * ∫ v in Set.Ioi x, g v) :=
    funext fun x ↦
      recoveredAsy_factorization expKernel continuous_expKernel R₀ m w c_asy I_asy σ_asy x
  rw [hfac]
  have hd := (hΦ_deriv.exp.fun_mul hG_deriv).const_mul C
  have hcancel : C * (Real.exp (Φ u) * g u) =
      ((1 - m - w) / c_asy) * infectedAsy I_asy σ_asy u := by
    dsimp only [C, g]
    rw [← Real.exp_add, show Φ u + (-u ^ 2 / (2 * σ_asy ^ 2) - Φ u) =
      -u ^ 2 / (2 * σ_asy ^ 2) by ring, infectedAsy_eq hσ]
    have hne1 : c_asy * σ_asy * Real.sqrt (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc hσ.ne') (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hc, hne1]
  have hval : C * (Real.exp (Φ u) * ((R₀ * I_asy * expKernel (-u) + m) / c_asy) *
      (∫ v in Set.Ioi u, g v) + Real.exp (Φ u) * -g u) =
      ((R₀ * I_asy * expKernel (-u) + m) / c_asy) *
        (C * (Real.exp (Φ u) * ∫ v in Set.Ioi u, g v)) -
      ((1 - m - w) / c_asy) * infectedAsy I_asy σ_asy u := by
    rw [← hcancel]; ring
  rwa [hval] at hd

/-- Continuity of `recoveredAsy expKernel` on `ℝ` for `0 < σ_asy` and `c_asy ≠ 0`. -/
theorem continuous_recoveredAsy_expKernel (R₀ m w : ℝ) {c_asy : ℝ} (hc : c_asy ≠ 0)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    Continuous (recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_recoveredAsy_expKernel R₀ m w hc I_asy hσ u).continuousAt

/-- Explicit ODE for `recoveredAsy expKernel` on `u ≤ 0`. -/
theorem hasDerivAt_recoveredAsy_expKernel_nonpos (R₀ m w : ℝ) {c_asy : ℝ} (hc : c_asy ≠ 0)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) {u : ℝ} (hu : u ≤ 0) :
    HasDerivAt (recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy)
      (((R₀ * I_asy * (1 - Real.exp u) + m) / c_asy) *
          recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u -
        ((1 - m - w) / c_asy) * infectedAsy I_asy σ_asy u) u := by
  have hk : expKernel (-u) = 1 - Real.exp u := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [neg_zero, expKernel_of_nonpos le_rfl, Real.exp_zero, sub_self]
    · rw [expKernel_of_pos (neg_pos.mpr hlt), neg_neg]
  simpa only [hk] using hasDerivAt_recoveredAsy_expKernel R₀ m w hc I_asy hσ u

/-- Decay `r_asy(u) → 0` as `u → -∞`. -/
theorem tendsto_recoveredAsy_expKernel_atBot (R₀ m w : ℝ) {c_asy : ℝ} (hc : 0 < c_asy)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    Tendsto (recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy) atBot (𝓝 0) := by
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  let A₁ : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))
  let A₂ : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))
  let B : ℝ → ℝ := fun u ↦ |C| * (A₁ * Real.exp (-u ^ 2 / (16 * σ_asy ^ 2)) +
    A₂ * Real.exp (m / (2 * c_asy) * u))
  have hB1 : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / (16 * σ_asy ^ 2))) atBot (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
      simpa only [Function.comp_def, neg_sq] using
        (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    have hrew : (fun u : ℝ ↦ Real.exp (-u ^ 2 / (16 * σ_asy ^ 2))) =
        fun u ↦ Real.exp (-((16 * σ_asy ^ 2)⁻¹ * u ^ 2)) := by ext u; congr 1; ring
    rw [hrew]
    have hmul : Tendsto (fun u : ℝ ↦ -((16 * σ_asy ^ 2)⁻¹ * u ^ 2)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (inv_pos.mpr (by positivity)) hsq)
    exact Real.tendsto_exp_atBot.comp hmul
  have hB2 : Tendsto (fun u : ℝ ↦ Real.exp (m / (2 * c_asy) * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (div_pos hm (by positivity)) tendsto_id)
  have hB : Tendsto B atBot (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hB1.const_mul A₁).add (hB2.const_mul A₂)).const_mul |C|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hB (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
  have hbd := integral_Ioi_recoveredIntegrand_bound hc hσ hm hR₀ hI hu
  rw [recoveredAsy_apply, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hbd.1]
  exact mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _)

/-- Integrability of `u ↦ exp (n * u) * r_asy u` on `(-∞, 0]`. -/
theorem integrableOn_exp_mul_recoveredAsy_Iic (R₀ m w : ℝ) {c_asy : ℝ} (hc : 0 < c_asy)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy)
    (n : ℕ) :
    IntegrableOn (fun u ↦ Real.exp ((n : ℝ) * u) *
      recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u) (Set.Iic (0 : ℝ)) := by
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  let A₁ : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (4 * σ_asy ^ 2))
  let A₂ : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * σ_asy ^ 2))
  let B : ℝ → ℝ := fun u ↦ |C| * (A₁ * Real.exp (-u ^ 2 / (16 * σ_asy ^ 2)) +
    A₂ * Real.exp (m / (2 * c_asy) * u))
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / (16 * σ_asy ^ 2))) (Set.Iic 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-u ^ 2 / (16 * σ_asy ^ 2))) =
      fun u ↦ Real.exp (-(16 * σ_asy ^ 2)⁻¹ * u ^ 2) from funext fun u ↦ by congr 1; ring]
    exact (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).integrableOn
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (m / (2 * c_asy) * u)) (Set.Iic 0) :=
    integrableOn_exp_const_mul_Iic (div_pos hm (by positivity))
  have hB_int : IntegrableOn B (Set.Iic 0) :=
    ((h1.const_mul A₁).fun_add (h2.const_mul A₂)).const_mul |C|
  have hcont : Continuous (fun u ↦ Real.exp ((n : ℝ) * u) *
      recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_recoveredAsy_expKernel R₀ m w hc.ne' I_asy hσ)
  refine hB_int.mono' hcont.aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Filter.Eventually.of_forall fun u (hu : u ≤ 0) ↦ ?_
  have hbd := integral_Ioi_recoveredIntegrand_bound hc hσ hm hR₀ hI hu
  have hexp_le : Real.exp ((n : ℝ) * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, recoveredAsy_apply, norm_mul,
    Real.norm_eq_abs, Real.norm_of_nonneg hbd.1]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) hbd.1) hexp_le).trans
    (mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _))

/-- Reduction of the first closure integral to `Q_0 - Q_1`. -/
theorem integral_Ioi_expKernel_mul_recoveredAsy (R₀ m w : ℝ) {c_asy : ℝ} (hc : 0 < c_asy)
    (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    (∫ u in Set.Ioi (0 : ℝ), expKernel u *
        recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u)) =
      momentQ R₀ m w c_asy I_asy σ_asy 0 - momentQ R₀ m w c_asy I_asy σ_asy 1 := by
  have heq : Set.EqOn
      (fun u ↦ expKernel u * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u))
      (fun u ↦ recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u) -
        Real.exp (-u) * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u)) (Set.Ioi 0) := by
    intro u (hu : 0 < u); dsimp only; rw [expKernel_of_pos hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hneg : (∫ u in Set.Ioi (0 : ℝ),
      recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u) -
        Real.exp (-u) * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u)) =
      ∫ v in Set.Iic (0 : ℝ),
        recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v -
          Real.exp v * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v := by
    simpa only [neg_zero, neg_neg] using integral_comp_neg_Ioi (0 : ℝ) (fun v ↦
      recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v -
        Real.exp v * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v)
  have h0 : IntegrableOn (fun v ↦ recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v)
      (Set.Iic 0) := by
    simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using
      integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI 0
  have h1 : IntegrableOn (fun v ↦ Real.exp v *
      recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v) (Set.Iic 0) := by
    simpa only [Nat.cast_one, one_mul] using
      integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI 1
  rw [hneg, integral_sub h0 h1]
  simp only [momentQ_apply, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Nat.cast_one]

/-- Reduction of the second closure integral to `Q_1`. -/
theorem integral_Ioi_exp_neg_mul_recoveredAsy (R₀ m w c_asy I_asy σ_asy : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
        recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy (-u)) =
      momentQ R₀ m w c_asy I_asy σ_asy 1 := by
  simpa only [neg_zero, neg_neg, momentQ_apply, Nat.cast_one, one_mul] using
    integral_comp_neg_Ioi (0 : ℝ) (fun v ↦
      Real.exp v * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy v)

/-- Equivalence of the asymptotic closure system for `expKernel` with the reduced nonlinear
system in `Q_0` and `Q_1`. -/
theorem solvesAsyClosureSystem_expKernel_iff (ε R₀ m w I_asy σ_asy : ℝ)
    (hc : 0 < asySpeed ε R₀ I_asy) (hσ : 0 < σ_asy) (hm : 0 < m)
    (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    SolvesAsyClosureSystem expKernel (fun u ↦ Real.exp (-u)) ε R₀ m w I_asy σ_asy ↔
      (momentQ R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy 0 -
          momentQ R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy 1 +
          endemicS R₀ m w I_asy - 1 / R₀ = 0 ∧
        σ_asy ^ 2 * R₀ * momentQ R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy 1 -
          asySpeed ε R₀ I_asy = 0) := by
  rw [solvesAsyClosureSystem_iff]
  dsimp only
  rw [integral_Ioi_expKernel_mul_recoveredAsy R₀ m w hc I_asy hσ hm hR₀ hI,
    integral_Ioi_exp_neg_mul_recoveredAsy]

private lemma integrableOn_exp_mul_infectedAsy_Iic (I_asy σ_asy : ℝ) (n : ℕ) :
    IntegrableOn (fun u ↦ Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u)
      (Set.Iic (0 : ℝ)) := by
  have hi_int : Integrable (infectedAsy I_asy σ_asy) := by
    rw [infectedAsy_def]
    exact (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2))).const_mul _
  have hcont : Continuous (fun u ↦ Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u) := by
    rw [infectedAsy_def]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (by fun_prop))
  refine hi_int.norm.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Filter.Eventually.of_forall fun u (hu : u ≤ 0) ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu))

/-- Three-term linear recursion for `Q_n` obtained from the `r_asy` ODE via integration by parts
on `(-∞, 0]`. -/
theorem momentQ_rec (R₀ m w : ℝ) {c_asy : ℝ} (hc : 0 < c_asy) (I_asy : ℝ)
    {σ_asy : ℝ} (hσ : 0 < σ_asy) (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (n : ℕ) :
    momentQ R₀ m w c_asy I_asy σ_asy n =
      ((1 - m - w) * momentJ I_asy σ_asy n +
          c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0) /
        (c_asy * (n : ℝ) + m + R₀ * I_asy) +
      (R₀ * I_asy) / (c_asy * (n : ℝ) + m + R₀ * I_asy) *
        momentQ R₀ m w c_asy I_asy σ_asy (n + 1) := by
  let r := recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy
  let r' : ℝ → ℝ := fun u ↦ ((R₀ * I_asy * (1 - Real.exp u) + m) / c_asy) * r u -
    ((1 - m - w) / c_asy) * infectedAsy I_asy σ_asy u
  have hr_deriv : ∀ u ∈ Set.Iio (0 : ℝ), HasDerivAt r (r' u) u := fun u hu ↦
    hasDerivAt_recoveredAsy_expKernel_nonpos R₀ m w hc.ne' I_asy hσ hu.le
  have hexp_deriv : ∀ u ∈ Set.Iio (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp ((n : ℝ) * x)) ((n : ℝ) * Real.exp ((n : ℝ) * u)) u :=
    fun u _ ↦ by
      simpa only [mul_comm _ (n : ℝ), mul_one] using ((hasDerivAt_id' u).const_mul (n : ℝ)).exp
  have hQ_n := integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI n
  have hQ_n1 := integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI (n + 1)
  have hJ_n := integrableOn_exp_mul_infectedAsy_Iic I_asy σ_asy n
  have hterm1 : IntegrableOn (fun u ↦ ((m + R₀ * I_asy) / c_asy) *
      (Real.exp ((n : ℝ) * u) * r u) - (R₀ * I_asy / c_asy) *
      (Real.exp (((n + 1 : ℕ) : ℝ) * u) * r u)) (Set.Iic 0) :=
    (hQ_n.const_mul _).sub' (hQ_n1.const_mul _)
  have hr'_eq : (fun u ↦ Real.exp ((n : ℝ) * u) * r' u) = fun u ↦
      (((m + R₀ * I_asy) / c_asy) * (Real.exp ((n : ℝ) * u) * r u) -
        (R₀ * I_asy / c_asy) * (Real.exp (((n + 1 : ℕ) : ℝ) * u) * r u)) -
      ((1 - m - w) / c_asy) * (Real.exp ((n : ℝ) * u) * infectedAsy I_asy σ_asy u) := by
    ext u; dsimp only [r']; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]; ring
  have huv' : IntegrableOn (fun u ↦ Real.exp ((n : ℝ) * u) * r' u) (Set.Iic 0) := by
    rw [hr'_eq]; exact hterm1.sub' (hJ_n.const_mul _)
  have hu'v : IntegrableOn (fun u ↦ ((n : ℝ) * Real.exp ((n : ℝ) * u)) * r u) (Set.Iic 0) :=
    (hQ_n.const_mul (n : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_Iic fun u _ ↦ by ring)
  have h_zero : Tendsto (fun u ↦ Real.exp ((n : ℝ) * u) * r u) (𝓝[<] 0) (𝓝 (r 0)) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp ((n : ℝ) * x) * r x) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_recoveredAsy_expKernel R₀ m w hc.ne' I_asy hσ)
    have h2 : Tendsto (fun x ↦ Real.exp ((n : ℝ) * x) * r x) (𝓝 0) (𝓝 (r 0)) := by
      simpa only [mul_zero, Real.exp_zero, one_mul] using (hcont.continuousAt (x := 0)).tendsto
    exact h2.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (fun u ↦ Real.exp ((n : ℝ) * u) * r u) atBot (𝓝 0) := by
    have hr_bot : Tendsto (fun u ↦ ‖r u‖) atBot (𝓝 0) := by
      simpa only [norm_zero] using
        (tendsto_recoveredAsy_expKernel_atBot R₀ m w hc I_asy hσ hm hR₀ hI).norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hr_bot (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu))
  have hibp := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul
    (u := fun x ↦ Real.exp ((n : ℝ) * x)) (u' := fun x ↦ (n : ℝ) * Real.exp ((n : ℝ) * x))
    (v := r) (v' := r') (a := 0) (a' := r 0) (b' := 0)
    hexp_deriv hr_deriv huv' hu'v h_zero h_infty
  have hr'_int : (∫ u in Set.Iic (0 : ℝ), Real.exp ((n : ℝ) * u) * r' u) =
      ((m + R₀ * I_asy) / c_asy) * momentQ R₀ m w c_asy I_asy σ_asy n -
      (R₀ * I_asy / c_asy) * momentQ R₀ m w c_asy I_asy σ_asy (n + 1) -
      ((1 - m - w) / c_asy) * momentJ I_asy σ_asy n := by
    rw [hr'_eq, integral_sub hterm1 (hJ_n.const_mul _),
      integral_sub (hQ_n.const_mul _) (hQ_n1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  have hQ_rhs : (∫ u in Set.Iic (0 : ℝ), ((n : ℝ) * Real.exp ((n : ℝ) * u)) * r u) =
      (n : ℝ) * momentQ R₀ m w c_asy I_asy σ_asy n := by
    rw [show (fun u ↦ ((n : ℝ) * Real.exp ((n : ℝ) * u)) * r u) =
      fun u ↦ (n : ℝ) * (Real.exp ((n : ℝ) * u) * r u) from funext fun u ↦ by ring,
      integral_const_mul]
    rfl
  rw [hr'_int, hQ_rhs, sub_zero] at hibp
  have hden : 0 < c_asy * (n : ℝ) + m + R₀ * I_asy := by positivity
  have hlin : (c_asy * (n : ℝ) + m + R₀ * I_asy) * momentQ R₀ m w c_asy I_asy σ_asy n =
      ((1 - m - w) * momentJ I_asy σ_asy n + c_asy * r 0) +
        (R₀ * I_asy) * momentQ R₀ m w c_asy I_asy σ_asy (n + 1) := by
    have hibp' := congrArg (fun x ↦ c_asy * x) hibp
    have hc1 : c_asy * (((m + R₀ * I_asy) / c_asy) * momentQ R₀ m w c_asy I_asy σ_asy n -
        (R₀ * I_asy / c_asy) * momentQ R₀ m w c_asy I_asy σ_asy (n + 1) -
        ((1 - m - w) / c_asy) * momentJ I_asy σ_asy n) =
        (m + R₀ * I_asy) * momentQ R₀ m w c_asy I_asy σ_asy n -
        (R₀ * I_asy) * momentQ R₀ m w c_asy I_asy σ_asy (n + 1) -
        (1 - m - w) * momentJ I_asy σ_asy n := by field_simp [hc.ne']
    rw [hc1] at hibp'; linarith
  have hdiv := congrArg (fun x ↦ x / (c_asy * (n : ℝ) + m + R₀ * I_asy)) hlin
  rw [mul_div_cancel_left₀ _ hden.ne'] at hdiv
  dsimp only [r] at hdiv
  rw [hdiv]
  field_simp [hden.ne']

private lemma prod_Icc_eq_prod_range (f : ℕ → ℝ) (n k : ℕ) :
    (∏ j ∈ Finset.Icc n (n + k), f j) = (∏ j ∈ Finset.range k, f (n + j)) * f (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ,
      Nat.add_assoc]

/-- Convergent series expansion for `Q_n` under `0 < c_asy`, `0 < σ_asy`, `0 < m`, `0 ≤ R₀`,
`0 ≤ I_asy`. -/
theorem hasSum_qSeriesTerm_momentQ (R₀ m w : ℝ) {c_asy : ℝ} (hc : 0 < c_asy) (I_asy : ℝ)
    {σ_asy : ℝ} (hσ : 0 < σ_asy) (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (n : ℕ) :
    HasSum (fun k : ℕ ↦ qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k))
      (momentQ R₀ m w c_asy I_asy σ_asy n) := by
  let α : ℝ := R₀ * I_asy
  let d : ℕ → ℝ := fun k ↦ c_asy * (k : ℝ) + m + α
  let a : ℕ → ℝ := fun l ↦ (1 - m - w) * momentJ I_asy σ_asy l +
    c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0
  let W : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (α / d (n + j))
  have hd_ge : ∀ k : ℕ, m + α ≤ d k := fun k ↦ by
    dsimp only [d]; linarith [mul_nonneg hc.le (Nat.cast_nonneg k)]
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦ lt_of_lt_of_le (by positivity) (hd_ge k)
  let q : ℝ := α / (m + α)
  have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg hR₀ hI) (by positivity)
  have hq_lt_one : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hW_nonneg : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    Finset.prod_nonneg fun j _ ↦ div_nonneg (mul_nonneg hR₀ hI) (hd_pos (n + j)).le
  have hW_le : ∀ k : ℕ, W k ≤ q ^ k := by
    intro k; induction k with
    | zero => simp [W]
    | succ k ih =>
      rw [show W (k + 1) = W k * (α / d (n + k)) from Finset.prod_range_succ _ k, pow_succ]
      exact mul_le_mul ih (div_le_div_of_nonneg_left (mul_nonneg hR₀ hI) (by positivity)
        (hd_ge (n + k))) (div_nonneg (mul_nonneg hR₀ hI) (hd_pos (n + k)).le)
        (pow_nonneg hq_nonneg k)
  have hterm_eq : ∀ k : ℕ, qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k) =
      W k * (a (n + k) / d (n + k)) := by
    intro k
    rw [qSeriesTerm_apply, Nat.add_sub_cancel_left, prod_Icc_eq_prod_range d n k]
    have hprod_ne : (∏ j ∈ Finset.range k, d (n + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd_pos (n + j)).ne'
    have hW_eq : W k = α ^ k / ∏ j ∈ Finset.range k, d (n + j) := by
      dsimp only [W]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [hW_eq]
    dsimp only [a, α]
    field_simp [hprod_ne, (hd_pos (n + k)).ne']
  let M₀ : ℝ := ∫ u in Set.Iic (0 : ℝ), ‖recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u‖
  have hr_int0 : IntegrableOn (fun u ↦ recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy u)
      (Set.Iic 0) := by
    simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using
      integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI 0
  have hQ_bound : ∀ k : ℕ, ‖momentQ R₀ m w c_asy I_asy σ_asy k‖ ≤ M₀ := fun k ↦ by
    rw [momentQ_apply]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_exp_mul_recoveredAsy_Iic R₀ m w hc I_asy hσ hm hR₀ hI k).norm
      hr_int0.norm measurableSet_Iic fun u (hu : u ≤ 0) ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hu))
  let J₀ : ℝ := ∫ u in Set.Iic (0 : ℝ), ‖infectedAsy I_asy σ_asy u‖
  have hJ_bound : ∀ l : ℕ, ‖momentJ I_asy σ_asy l‖ ≤ J₀ := fun l ↦ by
    rw [momentJ_apply]
    have hi0 : IntegrableOn (infectedAsy I_asy σ_asy) (Set.Iic 0) := by
      simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using
        integrableOn_exp_mul_infectedAsy_Iic I_asy σ_asy 0
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_exp_mul_infectedAsy_Iic I_asy σ_asy l).norm hi0.norm
      measurableSet_Iic fun u (hu : u ≤ 0) ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) hu))
  let B : ℝ := |1 - m - w| * J₀ + |c_asy * recoveredAsy expKernel R₀ m w c_asy I_asy σ_asy 0|
  have ha_bound : ∀ l : ℕ, ‖a l‖ ≤ B := fun l ↦ by
    dsimp only [a, B]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (hJ_bound l) (abs_nonneg _)) le_rfl
  have hsumm : Summable (fun k : ℕ ↦ qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_right
      (B / (m + α))) fun k ↦ ?_
    rw [hterm_eq k, norm_mul, norm_div, Real.norm_of_nonneg (hW_nonneg k),
      Real.norm_of_nonneg (hd_pos (n + k)).le]
    exact mul_le_mul (hW_le k) (div_le_div₀ ((norm_nonneg _).trans (ha_bound (n + k)))
      (ha_bound (n + k)) (by positivity) (hd_ge (n + k)))
      (div_nonneg (norm_nonneg _) (hd_pos (n + k)).le) (pow_nonneg hq_nonneg k)
  have hteles : ∀ N : ℕ, momentQ R₀ m w c_asy I_asy σ_asy n =
      (∑ k ∈ Finset.range N, qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k)) +
        W N * momentQ R₀ m w c_asy I_asy σ_asy (n + N) := by
    intro N; induction N with
    | zero => simp [W]
    | succ N ih =>
      have hrec := momentQ_rec R₀ m w hc I_asy hσ hm hR₀ hI (n + N)
      rw [Finset.sum_range_succ, hterm_eq N]
      have hW_succ : W (N + 1) = W N * (α / d (n + N)) := Finset.prod_range_succ _ N
      rw [ih, hrec, hW_succ, ← Nat.add_assoc]
      dsimp only [a, d, α]
      rw [Nat.cast_add]; ring
  have hrem : Tendsto (fun N : ℕ ↦ W N * momentQ R₀ m w c_asy I_asy σ_asy (n + N))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const M₀)
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hW_nonneg N)]
    exact mul_le_mul (hW_le N) (hQ_bound (n + N)) (norm_nonneg _) (pow_nonneg hq_nonneg N)
  have hsum_lim : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k))
      atTop (𝓝 (momentQ R₀ m w c_asy I_asy σ_asy n)) := by
    have hdiff : (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, qSeriesTerm R₀ m w c_asy I_asy σ_asy n (n + k)) =
        fun N ↦ momentQ R₀ m w c_asy I_asy σ_asy n -
          W N * momentQ R₀ m w c_asy I_asy σ_asy (n + N) := by
      ext N; linarith [hteles N]
    rw [hdiff]
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hsum_lim ▸ hsumm.hasSum

/-! ### Lower Incomplete Gamma Representations of `K(ζ)` and `H(ζ)` -/

/-- Exact antiderivative of `expKernel` on `[0, u]` for `0 ≤ u`:
`∫₀^u expKernel z dz = u + exp(-u) - 1`. -/
theorem integral_zero_expKernel {u : ℝ} (hu : 0 ≤ u) :
    ∫ z in (0 : ℝ)..u, expKernel z = u + Real.exp (-u) - 1 := by
  have heq : Set.EqOn expKernel (fun z ↦ 1 - Real.exp (-z)) (Set.uIcc 0 u) := by
    intro z hz; dsimp only; rw [Set.uIcc_of_le hu] at hz
    rcases eq_or_lt_of_le hz.1 with rfl | hpos
    · rw [expKernel_of_nonpos le_rfl, neg_zero, Real.exp_zero, sub_self]
    · exact expKernel_of_pos hpos
  have hd : ∀ z ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ x + Real.exp (-x)) (1 - Real.exp (-z)) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_neg z).exp
    simpa only [sub_eq_add_neg] using (hasDerivAt_id' z).fun_add h1
  have hint : IntervalIntegrable (fun z : ℝ ↦ 1 - Real.exp (-z)) volume 0 u :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 u
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
    neg_zero, Real.exp_zero, zero_add]

/-- Exponential integral form of `K(ζ)` for `expKernel`. -/
theorem smallMFuncK_expKernel_eq_integral (ζ : ℝ) :
    smallMFuncK expKernel ζ =
      Real.exp ζ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ζ * (u + Real.exp (-u))) := by
  rw [smallMFuncK_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [integral_zero_expKernel hu.le, ← Real.exp_add]; congr 1; ring

/-- Exponential integral form of `H(ζ)` for `expKernel`. -/
theorem smallMFuncH_expKernel_eq_integral (ζ : ℝ) :
    smallMFuncH (fun u ↦ Real.exp (-u)) expKernel ζ =
      Real.exp ζ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - ζ * (u + Real.exp (-u))) := by
  rw [smallMFuncH_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [integral_zero_expKernel hu.le, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma change_var_exp_Ioo {ζ : ℝ} (hζ : 0 < ζ) (g : ℝ → ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), g u) =
      ∫ t in Set.Ioo (0 : ℝ) ζ, t⁻¹ * g (-Real.log (t / ζ)) := by
  let f : ℝ → ℝ := fun t ↦ -Real.log (t / ζ)
  have hf_img : f '' Set.Ioo 0 ζ = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]; constructor
    · rintro ⟨t, ⟨ht0, htζ⟩, rfl⟩
      exact neg_pos.mpr (Real.log_neg (div_pos ht0 hζ) ((div_lt_one hζ).mpr htζ))
    · intro hu
      refine ⟨ζ * Real.exp (-u), ⟨mul_pos hζ (Real.exp_pos _), ?_⟩, ?_⟩
      · simpa only [mul_one] using mul_lt_mul_of_pos_left
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)) hζ
      · dsimp only [f]; rw [mul_div_cancel_left₀ _ hζ.ne', Real.log_exp, neg_neg]
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) ζ,
      HasDerivWithinAt f (-t⁻¹) (Set.Ioo 0 ζ) t := fun t ht ↦ by
    have hlog : HasDerivAt (fun x ↦ Real.log (x / ζ)) ((1 / ζ) / (t / ζ)) t :=
      ((hasDerivAt_id' t).div_const ζ).log (div_pos ht.1 hζ).ne'
    have hneg : HasDerivAt f (-t⁻¹) t := by
      have h1 := hlog.neg
      rwa [show -((1 / ζ) / (t / ζ)) = -t⁻¹ by field_simp [ht.1.ne', hζ.ne']] at h1
    exact hneg.hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioo 0 ζ) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    dsimp only [f] at h
    exact (div_left_inj₀ hζ.ne').mp
      (Real.log_injOn_pos (div_pos ht₁.1 hζ) (div_pos ht₂.1 hζ) (neg_inj.mp h))
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hf_deriv hf_inj g
  rw [hf_img] at himg
  rw [himg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr ht.1), smul_eq_mul]

/-- Lower incomplete gamma formula for `K(ζ)` with `expKernel`:
`K(ζ) = (exp ζ / ζ ^ ζ) * γ(ζ, ζ)`. -/
theorem smallMFuncK_expKernel_eq_lowerIncompleteGamma {ζ : ℝ} (hζ : 0 < ζ) :
    smallMFuncK expKernel ζ =
      Real.exp ζ / ζ ^ ζ * TauCeti.lowerIncompleteGamma ζ ζ := by
  rw [smallMFuncK_expKernel_eq_integral,
    change_var_exp_Ioo hζ (fun u ↦ Real.exp (-ζ * (u + Real.exp (-u))))]
  have heq : Set.EqOn
      (fun t ↦ t⁻¹ * Real.exp (-ζ * (-Real.log (t / ζ) + Real.exp (-(-Real.log (t / ζ))))))
      (fun t ↦ ζ ^ (-ζ) * (t ^ (ζ - 1) * Real.exp (-t))) (Set.Ioo 0 ζ) := by
    intro t ht; dsimp only
    have ht_pos : 0 < t := ht.1
    have hdiv_pos : 0 < t / ζ := div_pos ht_pos hζ
    rw [neg_neg, Real.exp_log hdiv_pos,
      show -ζ * (-Real.log (t / ζ) + t / ζ) = ζ * Real.log (t / ζ) + (-t) by
        field_simp [hζ.ne']; ring,
      Real.exp_add, show ζ * Real.log (t / ζ) = Real.log (t / ζ) * ζ by ring,
      ← Real.rpow_def_of_pos hdiv_pos, Real.div_rpow ht_pos.le hζ.le,
      div_eq_mul_inv (t ^ ζ), ← Real.rpow_neg_one t, ← Real.rpow_neg hζ.le,
      show t ^ (-1 : ℝ) * (t ^ ζ * ζ ^ (-ζ) * Real.exp (-t)) =
        ζ ^ (-ζ) * ((t ^ (-1 : ℝ) * t ^ ζ) * Real.exp (-t)) by ring,
      ← Real.rpow_add ht_pos, show (-1 : ℝ) + ζ = ζ - 1 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hζ.le, intervalIntegral.integral_const_mul,
    ← TauCeti.lowerIncompleteGamma_eq_integral hζ.le, Real.rpow_neg hζ.le]
  ring

/-- Lower incomplete gamma formula for `H(ζ)` with `expKernel`:
`H(ζ) = (exp ζ / ζ ^ ζ) * γ(ζ, ζ) - 1 / ζ`. -/
theorem smallMFuncH_expKernel_eq_lowerIncompleteGamma {ζ : ℝ} (hζ : 0 < ζ) :
    smallMFuncH (fun u ↦ Real.exp (-u)) expKernel ζ =
      Real.exp ζ / ζ ^ ζ * TauCeti.lowerIncompleteGamma ζ ζ - 1 / ζ := by
  rw [smallMFuncH_expKernel_eq_integral,
    change_var_exp_Ioo hζ (fun u ↦ Real.exp (-u - ζ * (u + Real.exp (-u))))]
  have heq : Set.EqOn
      (fun t ↦ t⁻¹ *
        Real.exp (-(-Real.log (t / ζ)) - ζ * (-Real.log (t / ζ) + Real.exp (-(-Real.log (t / ζ))))))
      (fun t ↦ ζ ^ (-(ζ + 1)) * (t ^ ((ζ + 1) - 1) * Real.exp (-t))) (Set.Ioo 0 ζ) := by
    intro t ht; dsimp only
    have ht_pos : 0 < t := ht.1
    have hdiv_pos : 0 < t / ζ := div_pos ht_pos hζ
    rw [neg_neg,
      show Real.log (t / ζ) - ζ * (-Real.log (t / ζ) + Real.exp (Real.log (t / ζ))) =
        Real.log (t / ζ) + (ζ * Real.log (t / ζ) + (-t)) by
          rw [Real.exp_log hdiv_pos]; field_simp [hζ.ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_log hdiv_pos,
      show ζ * Real.log (t / ζ) = Real.log (t / ζ) * ζ by ring,
      ← Real.rpow_def_of_pos hdiv_pos, Real.div_rpow ht_pos.le hζ.le,
      add_sub_cancel_right, Real.rpow_neg (by positivity : 0 ≤ ζ),
      Real.rpow_add_one hζ.ne' ζ]
    field_simp [ht_pos.ne', hζ.ne', (Real.rpow_pos_of_pos hζ ζ).ne']
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hζ.le, intervalIntegral.integral_const_mul,
    ← TauCeti.lowerIncompleteGamma_eq_integral hζ.le,
    TauCeti.lowerIncompleteGamma_add_one hζ hζ.le,
    Real.rpow_neg hζ.le, Real.rpow_add_one hζ.ne' ζ]
  have hζp : ζ ^ ζ ≠ 0 := (Real.rpow_pos_of_pos hζ ζ).ne'
  have hexp_cancel : Real.exp ζ * Real.exp (-ζ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp ζ * ((ζ ^ ζ * ζ)⁻¹ *
        (ζ * TauCeti.lowerIncompleteGamma ζ ζ - ζ ^ ζ * Real.exp (-ζ)))
      = Real.exp ζ / ζ ^ ζ * TauCeti.lowerIncompleteGamma ζ ζ -
          (Real.exp ζ * Real.exp (-ζ)) / ζ := by field_simp [hζ.ne', hζp]
    _ = Real.exp ζ / ζ ^ ζ * TauCeti.lowerIncompleteGamma ζ ζ - 1 / ζ := by rw [hexp_cancel]

/-- Relation `H(ζ) = K(ζ) - 1 / ζ` for `expKernel` and `0 < ζ`. -/
theorem smallMFuncH_expKernel_eq_smallMFuncK_sub {ζ : ℝ} (hζ : 0 < ζ) :
    smallMFuncH (fun u ↦ Real.exp (-u)) expKernel ζ = smallMFuncK expKernel ζ - 1 / ζ := by
  rw [smallMFuncH_expKernel_eq_lowerIncompleteGamma hζ,
    smallMFuncK_expKernel_eq_lowerIncompleteGamma hζ]

end

end Papers.arxiv_2609_30515
