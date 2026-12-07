module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complex
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gutzwiller Trace Formula, Smooth Filter Ramp, and Hannay--Ozorio de Almeida Kernels

Formalization of Section 2 (`arXiv:2608.02743v2`, `erratic_draft_revised.tex`):
- Section 2.1: Gutzwiller resolvent/DOS/integrated resolvent and Weyl
  relations.
- Section 2.2: Bohr oscillatory-phase filter pairing (non-degenerate,
  time-reversal Remark 4, arithmetic-chaos Remark 5), exact HOA ramp integral with `1/ε` boundary
  cancellation, and time-domain SFF Lorentzian delta-limit ramp.
- Section 2.3: exact HOA logarithmic kernel via `Complex.expIntegralE1`,
  conjugate symmetry, complex/real derivatives, and small-`ε` asymptotics.
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Section 2.1: Gutzwiller Resolvent, Weyl Relations, and Density of States -/

section GutzwillerDecomposition

/-- Erratic periodic-orbit contribution to the upper-half-plane Gutzwiller resolvent. -/
noncomputable def gutzwillerResolventErr {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (F : ι → ℂ) (ħ : ℝ) : ℂ :=
  -(Complex.I * (ħ : ℂ)⁻¹) *
    ∑ a ∈ s, (T a : ℂ) * F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹)

lemma gutzwillerResolventErr_def {ι : Type*} :
    gutzwillerResolventErr (ι := ι) =
      fun (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) ↦
        -(Complex.I * (ħ : ℂ)⁻¹) *
          ∑ a ∈ s, (T a : ℂ) * F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹) := by rfl

@[simp] lemma gutzwillerResolventErr_apply {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (F : ι → ℂ) (ħ : ℝ) :
    gutzwillerResolventErr s T S F ħ = -(Complex.I * (ħ : ℂ)⁻¹) *
      ∑ a ∈ s, (T a : ℂ) * F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹) := by rfl

/-- Upper-half-plane Gutzwiller resolvent `R_+ = R̄ + R_+^{(err)}`. -/
noncomputable def gutzwillerResolventPlus {ι : Type*} (Rbar : ℂ) (s : Finset ι)
    (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) : ℂ :=
  Rbar + gutzwillerResolventErr s T S F ħ

lemma gutzwillerResolventPlus_def {ι : Type*} :
    gutzwillerResolventPlus (ι := ι) =
      fun (Rbar : ℂ) (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) ↦
        Rbar + gutzwillerResolventErr s T S F ħ := by rfl

@[simp] lemma gutzwillerResolventPlus_apply {ι : Type*} (Rbar : ℂ) (s : Finset ι)
    (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) :
    gutzwillerResolventPlus Rbar s T S F ħ = Rbar + gutzwillerResolventErr s T S F ħ := by rfl

/-- Lower-half-plane Gutzwiller resolvent `R_- = (R_+)^*`. -/
noncomputable def gutzwillerResolventMinus {ι : Type*} (Rbar : ℂ) (s : Finset ι)
    (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) : ℂ :=
  starRingEnd ℂ (gutzwillerResolventPlus Rbar s T S F ħ)

lemma gutzwillerResolventMinus_def {ι : Type*} :
    gutzwillerResolventMinus (ι := ι) =
      fun (Rbar : ℂ) (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) ↦
        starRingEnd ℂ (gutzwillerResolventPlus Rbar s T S F ħ) := by rfl

@[simp] lemma gutzwillerResolventMinus_apply {ι : Type*} (Rbar : ℂ) (s : Finset ι)
    (T S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) :
    gutzwillerResolventMinus Rbar s T S F ħ =
      starRingEnd ℂ (gutzwillerResolventPlus Rbar s T S F ħ) := by rfl

/-- Erratic periodic-orbit contribution to the Gutzwiller density of states. -/
noncomputable def gutzwillerDOSErr {ι : Type*} (s : Finset ι) (T S absF μ : ι → ℝ)
    (ħ : ℝ) : ℝ :=
  (Real.pi * ħ)⁻¹ *
    ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a)

lemma gutzwillerDOSErr_def {ι : Type*} :
    gutzwillerDOSErr (ι := ι) =
      fun (s : Finset ι) (T S absF μ : ι → ℝ) (ħ : ℝ) ↦ (Real.pi * ħ)⁻¹ *
        ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a) := by rfl

@[simp] lemma gutzwillerDOSErr_apply {ι : Type*} (s : Finset ι) (T S absF μ : ι → ℝ) (ħ : ℝ) :
    gutzwillerDOSErr s T S absF μ ħ = (Real.pi * ħ)⁻¹ *
      ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a) := by rfl

/-- Erratic periodic-orbit part of the integrated resolvent `Y = - ∑_a F_a exp (i S_a / ħ)`. -/
noncomputable def gutzwillerIntErr {ι : Type*} (s : Finset ι) (S : ι → ℝ) (F : ι → ℂ)
    (ħ : ℝ) : ℂ :=
  -∑ a ∈ s, F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹)

lemma gutzwillerIntErr_def {ι : Type*} :
    gutzwillerIntErr (ι := ι) =
      fun (s : Finset ι) (S : ι → ℝ) (F : ι → ℂ) (ħ : ℝ) ↦
        -∑ a ∈ s, F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹) := by rfl

@[simp] lemma gutzwillerIntErr_apply {ι : Type*} (s : Finset ι) (S : ι → ℝ) (F : ι → ℂ)
    (ħ : ℝ) :
    gutzwillerIntErr s S F ħ =
      -∑ a ∈ s, F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹) := by rfl

/-- Weyl resolvent imaginary-part relation `Im R̄_±(E) = ∓ π ρ̄(E)`. -/
theorem weyl_resolvent_im {Rbar : ℝ → ℂ} {ρbar : ℝ → ℝ}
    (hweyl : ∀ E, (Rbar E).im = -Real.pi * ρbar E) (E : ℝ) :
    (Rbar E).im = -Real.pi * ρbar E ∧ (starRingEnd ℂ (Rbar E)).im = Real.pi * ρbar E :=
  ⟨hweyl E, by rw [Complex.conj_im, hweyl E, neg_mul_eq_neg_mul, neg_neg]⟩

/-- Integrated Weyl resolvent imaginary-part relation `Im Q̄_±(E) = ∓ π N̄(E)`. -/
theorem weyl_integrated_im {Rbar : ℝ → ℂ} {ρbar : ℝ → ℝ} {E₀ E : ℝ}
    (hweyl : ∀ E', (Rbar E').im = -Real.pi * ρbar E')
    (hint : IntervalIntegrable Rbar volume E₀ E) :
    (∫ E' in E₀..E, Rbar E').im = -Real.pi * (∫ E' in E₀..E, ρbar E') ∧
      (starRingEnd ℂ (∫ E' in E₀..E, Rbar E')).im = Real.pi * (∫ E' in E₀..E, ρbar E') := by
  have him : (∫ E' in E₀..E, Rbar E').im = ∫ E' in E₀..E, (Rbar E').im := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  have hval : (∫ E' in E₀..E, Rbar E').im = -Real.pi * (∫ E' in E₀..E, ρbar E') := by
    rw [him, intervalIntegral.integral_congr fun E' _ ↦ hweyl E',
      intervalIntegral.integral_const_mul]
  exact ⟨hval, by rw [Complex.conj_im, hval, neg_mul_eq_neg_mul, neg_neg]⟩

/-- Density-of-states decomposition `ρ = π⁻¹ Im R_- = (2πi)⁻¹ (R_- - R_+) = ρ̄ + ρ^{(err)}`. -/
theorem gutzwillerDOS_eq_add_err {ι : Type*} {Rbar : ℂ} {ρbar : ℝ}
    (hweyl : Rbar.im = -Real.pi * ρbar) (s : Finset ι) (T S absF μ : ι → ℝ) (F : ι → ℂ)
    {ħ : ℝ} (hħ : ħ ≠ 0)
    (hF : ∀ a ∈ s, F a = (absF a : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 2 * μ a : ℝ) : ℂ))) :
    (gutzwillerResolventMinus Rbar s T S F ħ).im / Real.pi =
        ρbar + gutzwillerDOSErr s T S absF μ ħ ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (gutzwillerResolventMinus Rbar s T S F ħ - gutzwillerResolventPlus Rbar s T S F ħ) =
        ((ρbar + gutzwillerDOSErr s T S absF μ ħ : ℝ) : ℂ) := by
  have hterm : ∀ a ∈ s, (T a : ℂ) * F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹) =
      ((T a * absF a : ℝ) : ℂ) *
        Complex.exp (((S a * ħ⁻¹ - Real.pi / 2 * μ a : ℝ) : ℂ) * Complex.I) := fun a ha ↦ by
    calc (T a : ℂ) * F a * Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹)
        = ((T a * absF a : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((Real.pi / 2 * μ a : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (S a : ℂ) * (ħ : ℂ)⁻¹)) := by
          rw [hF a ha]; push_cast; ring
      _ = ((T a * absF a : ℝ) : ℂ) *
            Complex.exp (((S a * ħ⁻¹ - Real.pi / 2 * μ a : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; push_cast; congr 2; ring
  have herr_im : (gutzwillerResolventErr s T S F ħ).im =
      -(ħ⁻¹ * ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a)) := by
    rw [gutzwillerResolventErr_apply, Finset.sum_congr rfl hterm, ← Complex.ofReal_inv,
      show -(Complex.I * ((ħ⁻¹ : ℝ) : ℂ)) = ((ħ⁻¹ : ℝ) : ℂ) * (-Complex.I) by ring, mul_assoc,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im]
    have hre : (∑ a ∈ s, ((T a * absF a : ℝ) : ℂ) *
        Complex.exp (((S a * ħ⁻¹ - Real.pi / 2 * μ a : ℝ) : ℂ) * Complex.I)).re =
        ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, hre]; ring
  have hplus_im : (gutzwillerResolventPlus Rbar s T S F ħ).im =
      -Real.pi * (ρbar + gutzwillerDOSErr s T S absF μ ħ) := by
    rw [gutzwillerResolventPlus_apply, Complex.add_im, hweyl, herr_im, gutzwillerDOSErr_apply]
    set σ := ∑ a ∈ s, T a * absF a * Real.cos (S a * ħ⁻¹ - Real.pi / 2 * μ a)
    field_simp [Real.pi_ne_zero, hħ]; ring
  have hminus_im : (gutzwillerResolventMinus Rbar s T S F ħ).im / Real.pi =
      ρbar + gutzwillerDOSErr s T S absF μ ħ := by
    rw [gutzwillerResolventMinus_apply, Complex.conj_im, hplus_im]
    field_simp [Real.pi_ne_zero]
  refine ⟨hminus_im, ?_⟩
  rw [gutzwillerResolventMinus_apply]
  set z := gutzwillerResolventPlus Rbar s T S F ħ
  have hsub : starRingEnd ℂ z - z = -(2 * (z.im : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp; ring
  rw [hsub, hplus_im]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

/-- Differentiating `Y(E) = -∑_a F_a exp (i S_a(E) / ħ)` gives `R_+^{(err)}(E)`. -/
theorem hasDerivAt_gutzwillerIntErr {ι : Type*} (s : Finset ι) (S : ι → ℝ → ℝ) (T : ι → ℝ)
    (F : ι → ℂ) {ħ E : ℝ} (hS : ∀ a ∈ s, HasDerivAt (S a) (T a) E) :
    HasDerivAt (fun E' ↦ gutzwillerIntErr s (fun a ↦ S a E') F ħ)
      (gutzwillerResolventErr s T (fun a ↦ S a E) F ħ) E := by
  have hterm : ∀ a ∈ s,
      HasDerivAt (fun E' ↦ F a * Complex.exp (Complex.I * (S a E' : ℂ) * (ħ : ℂ)⁻¹))
        ((Complex.I * (ħ : ℂ)⁻¹) *
          ((T a : ℂ) * F a * Complex.exp (Complex.I * (S a E : ℂ) * (ħ : ℂ)⁻¹))) E :=
    fun a ha ↦ by
      have hlin : HasDerivAt (fun E' ↦ Complex.I * (S a E' : ℂ) * (ħ : ℂ)⁻¹)
          ((Complex.I * (ħ : ℂ)⁻¹) * (T a : ℂ)) E :=
        (((hS a ha).ofReal_comp).const_mul (Complex.I * (ħ : ℂ)⁻¹)).congr_of_eventuallyEq
          (.of_forall fun E' ↦ by dsimp only; ring)
      exact (hlin.cexp.const_mul (F a)).congr_deriv (by ring)
  refine ((HasDerivAt.fun_sum hterm).neg).congr_of_eventuallyEq (.of_forall fun _ ↦ ?_)
    |>.congr_deriv ?_
  · simp [gutzwillerIntErr_apply]
  · rw [gutzwillerResolventErr_apply, ← Finset.mul_sum, neg_mul]

end GutzwillerDecomposition

/-! ### Section 2.2: Bohr Oscillatory-Phase Filter and Periodic-Orbit Pairing -/

section BohrFilter

/-- Bohr mean `L⁻¹ ∫_{0..L} f(u) du` over `u = 1 / ħ`. -/
noncomputable def bohrMean (f : ℝ → ℂ) (L : ℝ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ u in (0 : ℝ)..L, f u

lemma bohrMean_def :
    bohrMean = fun (f : ℝ → ℂ) (L : ℝ) ↦ (L : ℂ)⁻¹ * ∫ u in (0 : ℝ)..L, f u := by rfl

@[simp] lemma bohrMean_apply (f : ℝ → ℂ) (L : ℝ) :
    bohrMean f L = (L : ℂ)⁻¹ * ∫ u in (0 : ℝ)..L, f u := by rfl

/-- Oscillatory Bohr mean filter: `L⁻¹ ∫_{0..L} exp (i α u) du → 1` if `α = 0` else `0`. -/
theorem tendsto_bohrMean_exp_mul (α : ℝ) :
    Tendsto (bohrMean (fun u : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)))) atTop
      (𝓝 (if α = 0 then (1 : ℂ) else 0)) := by
  by_cases hα : α = 0
  · subst hα; simp only [ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [bohrMean_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, mul_one, Complex.real_smul]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne')).symm
  · simp only [hα, ite_false]
    have hαc : Complex.I * (α : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
    have hint (L : ℝ) :
        bohrMean (fun u : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))) L =
          (L : ℂ)⁻¹ *
            ((Complex.exp (Complex.I * (α : ℂ) * (L : ℂ)) - 1) / (Complex.I * (α : ℂ))) := by
      rw [bohrMean_apply, show (fun u : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ Complex.exp ((Complex.I * (α : ℂ)) * (u : ℂ)) from funext fun u ↦ by ring,
        integral_exp_mul_complex hαc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 / |α|))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hint L, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le, norm_div,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm L⁻¹]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (abs_nonneg α))
      (inv_nonneg.mpr hL.le)
    have hnorm : ‖Complex.exp (Complex.I * (α : ℂ) * (L : ℂ))‖ = 1 := by
      rw [show Complex.I * (α : ℂ) * (L : ℂ) = ((α * L : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact (norm_sub_le _ _).trans_eq (by rw [hnorm, norm_one]; norm_num)

private lemma tendsto_bohrMean_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α : ι → ℝ) :
    Tendsto (bohrMean (fun u : ℝ ↦ ∑ a ∈ s, c a * Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))))
      atTop (𝓝 (∑ a ∈ s, if α a = 0 then c a else 0)) := by
  classical
  have hsum : Tendsto (fun L : ℝ ↦ ∑ a ∈ s,
      c a * bohrMean (fun u : ℝ ↦ Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))) L)
      atTop (𝓝 (∑ a ∈ s, if α a = 0 then c a else 0)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_lim : Tendsto (fun L : ℝ ↦
          c a * bohrMean (fun u : ℝ ↦ Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))) L)
          atTop (𝓝 (if α a = 0 then c a else 0)) := by
        simpa only [mul_ite, mul_one, mul_zero] using
          (tendsto_bohrMean_exp_mul (α a)).const_mul (c a)
      exact ha_lim.add ih
  have heq (L : ℝ) :
      bohrMean (fun u : ℝ ↦ ∑ a ∈ s, c a * Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))) L =
        ∑ a ∈ s, c a * bohrMean (fun u : ℝ ↦ Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))) L := by
    rw [bohrMean_apply, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, bohrMean_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    · exact fun a _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
        c a * Complex.exp (Complex.I * (α a : ℂ) * (u : ℂ))).intervalIntegrable 0 L
  exact hsum.congr fun L ↦ (heq L).symm

/-- Orbit branch weight `A_{±a} exp (±i T_a δ_± / 2)` for `b = true (+)` / `false (-)`. -/
noncomputable def erraticDOSWeight (T : ℝ) (F δp δm : ℂ) (b : Bool) : ℂ :=
  if b then (T : ℂ) * F * Complex.exp (Complex.I * (T : ℂ) * δp / 2)
  else (T : ℂ) * starRingEnd ℂ F * Complex.exp (-Complex.I * (T : ℂ) * δm / 2)

lemma erraticDOSWeight_def :
    erraticDOSWeight = fun (T : ℝ) (F δp δm : ℂ) (b : Bool) ↦
      if b then (T : ℂ) * F * Complex.exp (Complex.I * (T : ℂ) * δp / 2)
      else (T : ℂ) * starRingEnd ℂ F * Complex.exp (-Complex.I * (T : ℂ) * δm / 2) := by rfl

@[simp] lemma erraticDOSWeight_apply (T : ℝ) (F δp δm : ℂ) (b : Bool) :
    erraticDOSWeight T F δp δm b =
      if b then (T : ℂ) * F * Complex.exp (Complex.I * (T : ℂ) * δp / 2)
      else (T : ℂ) * starRingEnd ℂ F * Complex.exp (-Complex.I * (T : ℂ) * δm / 2) := by rfl

/-- Oscillatory periodic-orbit sum `(2πħ) ρ^{(err)}` as a function of `u = 1 / ħ`. -/
noncomputable def erraticDOSOscSum {ι : Type*} (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ)
    (δp δm : ℂ) (u : ℝ) : ℂ :=
  ∑ a ∈ s, ∑ b : Bool, erraticDOSWeight (T a) (F a) δp δm b *
    Complex.exp (Complex.I * (if b then (1 : ℂ) else -1) * (S a : ℂ) * (u : ℂ))

lemma erraticDOSOscSum_def {ι : Type*} :
    erraticDOSOscSum (ι := ι) =
      fun (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ) (δp δm : ℂ) (u : ℝ) ↦
        ∑ a ∈ s, ∑ b : Bool, erraticDOSWeight (T a) (F a) δp δm b *
          Complex.exp (Complex.I * (if b then (1 : ℂ) else -1) * (S a : ℂ) * (u : ℂ)) := by rfl

@[simp] lemma erraticDOSOscSum_apply {ι : Type*} (s : Finset ι) (T S : ι → ℝ) (F : ι → ℂ)
    (δp δm : ℂ) (u : ℝ) :
    erraticDOSOscSum s T S F δp δm u =
      ∑ a ∈ s, ∑ b : Bool, erraticDOSWeight (T a) (F a) δp δm b *
        Complex.exp (Complex.I * (if b then (1 : ℂ) else -1) * (S a : ℂ) * (u : ℂ)) := by rfl

/-- Surviving paired orbit contribution when `S_{a₁} = S_{a₂}` and `n₁ = -n₂`. -/
noncomputable def erraticDOSPairTerm (T₁ T₂ : ℝ) (F₁ F₂ δp δm : ℂ) : ℂ :=
  (T₁ : ℂ) * (T₂ : ℂ) *
    (F₁ * starRingEnd ℂ F₂ * Complex.exp (Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δp / 2) +
      starRingEnd ℂ F₁ * F₂ * Complex.exp (-Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δm / 2))

lemma erraticDOSPairTerm_def :
    erraticDOSPairTerm = fun (T₁ T₂ : ℝ) (F₁ F₂ δp δm : ℂ) ↦ (T₁ : ℂ) * (T₂ : ℂ) *
      (F₁ * starRingEnd ℂ F₂ * Complex.exp (Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δp / 2) +
        starRingEnd ℂ F₁ * F₂ * Complex.exp (-Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δm / 2)) := by rfl

@[simp] lemma erraticDOSPairTerm_apply (T₁ T₂ : ℝ) (F₁ F₂ δp δm : ℂ) :
    erraticDOSPairTerm T₁ T₂ F₁ F₂ δp δm = (T₁ : ℂ) * (T₂ : ℂ) *
      (F₁ * starRingEnd ℂ F₂ * Complex.exp (Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δp / 2) +
        starRingEnd ℂ F₁ * F₂ * Complex.exp (-Complex.I * ((T₁ : ℂ) + (T₂ : ℂ)) * δm / 2)) := by rfl

private lemma erraticDOSPairTerm_self (T : ℝ) (F δp δm : ℂ) :
    erraticDOSPairTerm T T F F δp δm = ((T ^ 2 * ‖F‖ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (T : ℂ) * δp) + Complex.exp (-Complex.I * (T : ℂ) * δm)) := by
  have hn : F * starRingEnd ℂ F = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [erraticDOSPairTerm_apply, hn, mul_comm (starRingEnd ℂ F), hn]
  have h1 : Complex.I * ((T : ℂ) + (T : ℂ)) * δp / 2 = Complex.I * (T : ℂ) * δp := by ring
  have h2 : -Complex.I * ((T : ℂ) + (T : ℂ)) * δm / 2 = -Complex.I * (T : ℂ) * δm := by ring
  rw [h1, h2]; push_cast; ring

/-- General Bohr oscillatory-phase pairing: for `S_a > 0`, only `(a₁, a₂)` with `S_{a₁} = S_{a₂}`
and opposite phases `n₁ = -n₂` survive as `L → +∞`. -/
theorem tendsto_bohrMean_erraticDOSPair_general {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (F : ι → ℂ) (δp δm : ℂ) (hS : ∀ a ∈ s, 0 < S a) :
    Tendsto
      (bohrMean (fun u ↦ erraticDOSOscSum s T S F δp δm u *
        erraticDOSOscSum s T S F (-δm) (-δp) u))
      atTop
      (𝓝 (∑ a₁ ∈ s, ∑ a₂ ∈ s,
        if S a₁ = S a₂ then erraticDOSPairTerm (T a₁) (T a₂) (F a₁) (F a₂) δp δm else 0)) := by
  let P := s ×ˢ (Finset.univ : Finset Bool)
  let Q := P ×ˢ P
  let sg : Bool → ℝ := fun b ↦ if b then 1 else -1
  let w₁ : ι × Bool → ℂ := fun p ↦ erraticDOSWeight (T p.1) (F p.1) δp δm p.2
  let w₂ : ι × Bool → ℂ := fun p ↦ erraticDOSWeight (T p.1) (F p.1) (-δm) (-δp) p.2
  let α : (ι × Bool) × (ι × Bool) → ℝ := fun q ↦ sg q.1.2 * S q.1.1 + sg q.2.2 * S q.2.1
  have hrew (u : ℝ) :
      erraticDOSOscSum s T S F δp δm u * erraticDOSOscSum s T S F (-δm) (-δp) u =
        ∑ q ∈ Q, (w₁ q.1 * w₂ q.2) * Complex.exp (Complex.I * (α q : ℂ) * (u : ℂ)) := by
    simp only [erraticDOSOscSum_apply, P, Q]
    rw [← Finset.sum_product', ← Finset.sum_product', Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (if q.1.2 then (1 : ℂ) else -1) * (S q.1.1 : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (if q.2.2 then (1 : ℂ) else -1) * (S q.2.1 : ℂ) * (u : ℂ)) =
          Complex.exp (Complex.I * (α q : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      rcases q with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      cases b₁ <;> cases b₂ <;> simp [α, sg] <;> ring
    dsimp only [w₁, w₂]; rw [mul_mul_mul_comm, hexp]
  have hlim := tendsto_bohrMean_sum Q (fun q ↦ w₁ q.1 * w₂ q.2) α
  have hbm : (bohrMean fun u ↦ erraticDOSOscSum s T S F δp δm u *
      erraticDOSOscSum s T S F (-δm) (-δp) u) =
      bohrMean (fun u ↦ ∑ q ∈ Q, (w₁ q.1 * w₂ q.2) *
        Complex.exp (Complex.I * (α q : ℂ) * (u : ℂ))) := funext fun L ↦ by
    simp only [bohrMean_apply, hrew]
  rw [hbm]
  convert hlim using 2
  dsimp only [Q, P]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  have h1 := hS a₁ ha₁; have h2 := hS a₂ ha₂
  simp only [Fintype.sum_bool, α, sg, w₁, w₂, erraticDOSWeight_apply, Bool.false_eq_true,
    ite_true, ite_false]
  have hp : (1 : ℝ) * S a₁ + 1 * S a₂ ≠ 0 := by linarith
  have hm : (-1 : ℝ) * S a₁ + (-1) * S a₂ ≠ 0 := by linarith
  have htf : ((1 : ℝ) * S a₁ + (-1) * S a₂ = 0) ↔ S a₁ = S a₂ :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hft : ((-1 : ℝ) * S a₁ + 1 * S a₂ = 0) ↔ S a₁ = S a₂ :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
    if_congr htf rfl rfl, if_congr hft rfl rfl]
  by_cases hEq : S a₁ = S a₂
  · simp only [hEq, ite_true, erraticDOSPairTerm_apply]
    simp only [neg_neg, mul_neg, neg_mul]; ring_nf
    simp only [Complex.exp_add]; ring
  · simp [hEq]

/-- Non-degenerate Bohr pairing (eq 2.30): injective `S` isolates `a₁ = a₂, n₁ = -n₂`. -/
theorem tendsto_bohrMean_erraticDOSPair_nondeg {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (F : ι → ℂ) {ħ ε η : ℝ} (hS_pos : ∀ a ∈ s, 0 < S a) (hS_inj : Set.InjOn S s) :
    Tendsto
      (fun L : ℝ ↦ ((2 * Real.pi * ħ) ^ 2 : ℂ)⁻¹ *
        bohrMean (fun u ↦ erraticDOSOscSum s T S F
            (((ε : ℂ) + Complex.I * (η : ℂ)) / (ħ : ℂ))
            (((ε : ℂ) - Complex.I * (η : ℂ)) / (ħ : ℂ)) u *
          erraticDOSOscSum s T S F
            (-(((ε : ℂ) - Complex.I * (η : ℂ)) / (ħ : ℂ)))
            (-(((ε : ℂ) + Complex.I * (η : ℂ)) / (ħ : ℂ))) u) L)
      atTop
      (𝓝 (((2 * Real.pi * ħ) ^ 2 : ℂ)⁻¹ *
        ∑ a ∈ s, ((T a ^ 2 * ‖F a‖ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T a : ℂ) / (ħ : ℂ)) +
            Complex.exp
              (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T a : ℂ) / (ħ : ℂ))))) := by
  have h := (tendsto_bohrMean_erraticDOSPair_general s T S F
    (((ε : ℂ) + Complex.I * (η : ℂ)) / (ħ : ℂ))
    (((ε : ℂ) - Complex.I * (η : ℂ)) / (ħ : ℂ)) hS_pos).const_mul ((2 * Real.pi * ħ) ^ 2 : ℂ)⁻¹
  convert h using 2
  congr 1; refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  rw [Finset.sum_eq_single_of_mem a₁ ha₁]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, erraticDOSPairTerm_self]
    congr 1
    refine congrArg₂ (· + ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_) <;> ring
  · exact fun a₂ ha₂ hne ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (hS_inj ha₁ ha₂ hEq).symm hne

/-- Time-reversal degeneracy (Remark 4): fixed-point-free involution `τ` yields a factor of `2`. -/
theorem tendsto_bohrMean_erraticDOSPair_timeReversal {ι : Type*} (s : Finset ι) (τ : ι → ι)
    (T S : ι → ℝ) (F : ι → ℂ) (δp δm : ℂ) (hS_pos : ∀ a ∈ s, 0 < S a)
    (hτ : ∀ a ∈ s, τ a ∈ s ∧ τ a ≠ a ∧ τ (τ a) = a ∧ S (τ a) = S a ∧ T (τ a) = T a ∧ F (τ a) = F a)
    (hmod : ∀ a₁ ∈ s, ∀ a₂ ∈ s, S a₁ = S a₂ → a₂ = a₁ ∨ a₂ = τ a₁) :
    Tendsto
      (bohrMean (fun u ↦ erraticDOSOscSum s T S F δp δm u *
        erraticDOSOscSum s T S F (-δm) (-δp) u))
      atTop
      (𝓝 (2 * ∑ a ∈ s, ((T a ^ 2 * ‖F a‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (T a : ℂ) * δp) +
          Complex.exp (-Complex.I * (T a : ℂ) * δm)))) := by
  classical
  have h := tendsto_bohrMean_erraticDOSPair_general s T S F δp δm hS_pos
  convert h using 2
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  obtain ⟨hτ_mem, hτ_ne, _, hτS, hτT, hτF⟩ := hτ a₁ ha₁
  have hfilt : s.filter (fun a₂ ↦ S a₁ = S a₂) = {a₁, τ a₁} := by
    ext a₂; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨ha₂, hEq⟩ ↦ hmod a₁ ha₁ a₂ ha₂ hEq, by
      rintro (rfl | rfl)
      · exact ⟨ha₁, rfl⟩
      · exact ⟨hτ_mem, hτS.symm⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair hτ_ne.symm, hτT, hτF, erraticDOSPairTerm_self]
  ring

/-- Arithmetic-chaos decomposition (Remark 5): retains diagonal and off-diagonal `S a₁ = S a₂`
degenerate pairs. -/
theorem tendsto_bohrMean_erraticDOSPair_degenerate {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (T S : ι → ℝ) (F : ι → ℂ) (δp δm : ℂ) (hS_pos : ∀ a ∈ s, 0 < S a) :
    Tendsto
      (bohrMean (fun u ↦ erraticDOSOscSum s T S F δp δm u *
        erraticDOSOscSum s T S F (-δm) (-δp) u))
      atTop
      (𝓝 ((∑ a ∈ s, ((T a ^ 2 * ‖F a‖ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (T a : ℂ) * δp) +
              Complex.exp (-Complex.I * (T a : ℂ) * δm))) +
          ∑ a₁ ∈ s, ∑ a₂ ∈ s,
            if a₁ ≠ a₂ ∧ S a₁ = S a₂ then erraticDOSPairTerm (T a₁) (T a₂) (F a₁) (F a₂) δp δm
            else 0)) := by
  have h := tendsto_bohrMean_erraticDOSPair_general s T S F δp δm hS_pos
  convert h using 2
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  nth_rw 2 [← Finset.add_sum_erase s _ ha₁]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, erraticDOSPairTerm_self]
  rw [← Finset.add_sum_erase s _ ha₁, ite_eq_right_iff.mpr fun h ↦ absurd rfl h.1, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  have hne : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂).1.symm
  exact if_congr (by simp only [hne, ne_eq, not_false_eq_true, true_and]) rfl rfl

/-- Degenerate action cluster enhancement (Remark 5): `k` degenerate orbits yield `k²` times
the single-orbit diagonal term. -/
theorem tendsto_bohrMean_erraticDOSPair_cluster {ι : Type*} (D : Finset ι)
    {S₀ T₀ : ℝ} (hS₀ : 0 < S₀) (F₀ : ℂ) (S T : ι → ℝ) (F : ι → ℂ) (δp δm : ℂ)
    (hD : ∀ a ∈ D, S a = S₀ ∧ T a = T₀ ∧ F a = F₀) :
    Tendsto
      (bohrMean (fun u ↦ erraticDOSOscSum D T S F δp δm u *
        erraticDOSOscSum D T S F (-δm) (-δp) u))
      atTop
      (𝓝 ((D.card : ℂ) ^ 2 * (((T₀ ^ 2 * ‖F₀‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (T₀ : ℂ) * δp) +
          Complex.exp (-Complex.I * (T₀ : ℂ) * δm))))) := by
  have h := tendsto_bohrMean_erraticDOSPair_general D T S F δp δm fun a ha ↦ (hD a ha).1 ▸ hS₀
  convert h using 2
  have hsum :
      (∑ a₁ ∈ D, ∑ a₂ ∈ D,
          if S a₁ = S a₂ then erraticDOSPairTerm (T a₁) (T a₂) (F a₁) (F a₂) δp δm else 0) =
        ∑ _a₁ ∈ D, ∑ _a₂ ∈ D, erraticDOSPairTerm T₀ T₀ F₀ F₀ δp δm := by
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    obtain ⟨hS₁, hT₁, hF₁⟩ := hD a₁ ha₁; obtain ⟨hS₂, hT₂, hF₂⟩ := hD a₂ ha₂
    rw [hS₁, hS₂, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hT₁, hT₂, hF₁, hF₂]
  rw [hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    erraticDOSPairTerm_self]; ring

end BohrFilter

/-! ### Section 2.2: Exact HOA Ramp Integral and Boundary Cancellation -/

section HOARampIntegral

/-- Regularized Hannay--Ozorio de Almeida (HOA) ramp integral. -/
noncomputable def hoaRampKernel (T₀ ħ ε η : ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ) * (ħ : ℂ)) ^ 2)⁻¹ *
    ∫ T in Ioi T₀, (T : ℂ) *
      (Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹) +
        Complex.exp (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹))

lemma hoaRampKernel_def :
    hoaRampKernel = fun (T₀ ħ ε η : ℝ) ↦
      ((2 * (Real.pi : ℂ) * (ħ : ℂ)) ^ 2)⁻¹ *
        ∫ T in Ioi T₀, (T : ℂ) *
          (Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹) +
            Complex.exp (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹)) := by
  rfl

@[simp] lemma hoaRampKernel_apply (T₀ ħ ε η : ℝ) : hoaRampKernel T₀ ħ ε η =
    ((2 * (Real.pi : ℂ) * (ħ : ℂ)) ^ 2)⁻¹ *
      ∫ T in Ioi T₀, (T : ℂ) *
        (Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹) +
          Complex.exp (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹)) := by
  rfl

/-- Exact `η → 0⁺` limit of the HOA ramp integral at `ε ≠ 0`. -/
noncomputable def hoaRampLimit (T₀ ħ ε : ℝ) : ℝ :=
  -(Real.cos (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ε ^ 2) +
    T₀ * Real.sin (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ħ * ε))

lemma hoaRampLimit_def :
    hoaRampLimit = fun (T₀ ħ ε : ℝ) ↦
      -(Real.cos (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ε ^ 2) +
        T₀ * Real.sin (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ħ * ε)) := by rfl

@[simp] lemma hoaRampLimit_apply (T₀ ħ ε : ℝ) : hoaRampLimit T₀ ħ ε =
    -(Real.cos (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ε ^ 2) +
      T₀ * Real.sin (ε * T₀ / ħ) / (2 * Real.pi ^ 2 * ħ * ε)) := by rfl

private lemma integrableOn_mul_cexp_Ioi {α : ℂ} (hα : α.re < 0) (T₀ : ℝ) :
    IntegrableOn (fun T : ℝ ↦ (T : ℂ) * Complex.exp (α * (T : ℂ))) (Ioi T₀) := by
  have hmeas : Continuous fun T : ℝ ↦ (T : ℂ) * Complex.exp (α * (T : ℂ)) := by fun_prop
  have hIoi0 : IntegrableOn (fun T : ℝ ↦ (T : ℂ) * Complex.exp (α * (T : ℂ))) (Ioi 0) := by
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (neg_pos.mpr hα)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T (hT : 0 < T)
    simp [Complex.norm_real, Real.norm_of_nonneg hT.le, Complex.norm_exp, neg_mul]
  rcases le_or_gt 0 T₀ with hT₀ | hT₀
  · exact hIoi0.mono_set (Ioi_subset_Ioi hT₀)
  · rw [← Ioc_union_Ioi_eq_Ioi hT₀.le]
    exact (hmeas.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hIoi0

private lemma integral_Ioi_mul_cexp {α : ℂ} (hα : α.re < 0) (T₀ : ℝ) :
    ∫ T in Ioi T₀, (T : ℂ) * Complex.exp (α * (T : ℂ)) =
      (α⁻¹ ^ 2 - (T₀ : ℂ) * α⁻¹) * Complex.exp (α * (T₀ : ℂ)) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  let G : ℝ → ℂ := fun T ↦ ((T : ℂ) * α⁻¹ - α⁻¹ ^ 2) * Complex.exp (α * (T : ℂ))
  have hderiv : ∀ T ∈ Ici T₀, HasDerivAt G ((T : ℂ) * Complex.exp (α * (T : ℂ))) T := fun T _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * α⁻¹ - α⁻¹ ^ 2) α⁻¹ T := by
      simpa using (((hasDerivAt_id T).ofReal_comp).mul_const α⁻¹).sub_const (α⁻¹ ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (α * (x : ℂ)))
        (Complex.exp (α * (T : ℂ)) * α) T := by
      simpa using (((hasDerivAt_id T).ofReal_comp).const_mul α).cexp
    exact (h1.mul h2).congr_deriv (by field_simp [hα0]; ring)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hb : 0 < -α.re := neg_pos.mpr hα
    have ht1 : Tendsto (fun T : ℝ ↦ T * Real.exp (α.re * T)) atTop (𝓝 0) := by
      simpa [pow_one, neg_mul, neg_neg] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-α.re) hb
    have ht2 : Tendsto (fun T : ℝ ↦ Real.exp (α.re * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := α.re)).neg_mul_atTop hα tendsto_id)
    have h0 : Tendsto (fun T : ℝ ↦ ‖α⁻¹‖ * (T * Real.exp (α.re * T)) +
        ‖α⁻¹ ^ 2‖ * Real.exp (α.re * T)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (ht1.const_mul ‖α⁻¹‖).add (ht2.const_mul ‖α⁻¹ ^ 2‖)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, show (α * (T : ℂ)).re = α.re * T by simp]
    calc ‖(T : ℂ) * α⁻¹ - α⁻¹ ^ 2‖ * Real.exp (α.re * T)
        ≤ (T * ‖α⁻¹‖ + ‖α⁻¹ ^ 2‖) * Real.exp (α.re * T) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          calc ‖(T : ℂ) * α⁻¹ - α⁻¹ ^ 2‖ ≤ ‖(T : ℂ) * α⁻¹‖ + ‖α⁻¹ ^ 2‖ := norm_sub_le _ _
            _ = T * ‖α⁻¹‖ + ‖α⁻¹ ^ 2‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT]
      _ = ‖α⁻¹‖ * (T * Real.exp (α.re * T)) + ‖α⁻¹ ^ 2‖ * Real.exp (α.re * T) := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_cexp_Ioi hα T₀) hlim]
  dsimp only [G]; ring

/-- Exact closed-form evaluation of the regularized HOA ramp integral (eq 2.31). -/
theorem hoaRampKernel_eq (T₀ : ℝ) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (ε : ℝ) :
    hoaRampKernel T₀ ħ ε η =
      -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        (((1 - Complex.I * (((ε : ℂ) + Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) /
            ((ε : ℂ) + Complex.I * (η : ℂ)) ^ 2) *
            Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
          ((1 + Complex.I * (((ε : ℂ) - Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) /
            ((ε : ℂ) - Complex.I * (η : ℂ)) ^ 2) *
            Complex.exp (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) := by
  let zp : ℂ := (ε : ℂ) + Complex.I * (η : ℂ)
  let zm : ℂ := (ε : ℂ) - Complex.I * (η : ℂ)
  let αp : ℂ := Complex.I * zp * (ħ : ℂ)⁻¹
  let αm : ℂ := -Complex.I * zm * (ħ : ℂ)⁻¹
  have hαp : αp.re < 0 := by
    have : αp.re = -(η * ħ⁻¹) := by simp [αp, zp]
    rw [this]; exact neg_lt_zero.mpr (mul_pos hη (inv_pos.mpr hħ))
  have hαm : αm.re < 0 := by
    have : αm.re = -(η * ħ⁻¹) := by simp [αm, zm]
    rw [this]; exact neg_lt_zero.mpr (mul_pos hη (inv_pos.mpr hħ))
  have hzp : zp ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp [zp] at this; linarith
  have hzm : zm ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp [zm] at this; linarith
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  rw [hoaRampKernel_apply]
  have heq : (∫ T in Ioi T₀, (T : ℂ) *
      (Complex.exp (Complex.I * zp * (T : ℂ) * (ħ : ℂ)⁻¹) +
        Complex.exp (-Complex.I * zm * (T : ℂ) * (ħ : ℂ)⁻¹))) =
      (∫ T in Ioi T₀, (T : ℂ) * Complex.exp (αp * (T : ℂ))) +
        ∫ T in Ioi T₀, (T : ℂ) * Complex.exp (αm * (T : ℂ)) := by
    rw [← integral_add (integrableOn_mul_cexp_Ioi hαp T₀) (integrableOn_mul_cexp_Ioi hαm T₀)]
    exact setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ by
      dsimp only [αp, αm]; rw [mul_add]
      refine congrArg₂ (· + ·) ?_ ?_ <;> congr 2 <;> ring
  rw [heq, integral_Ioi_mul_cexp hαp T₀, integral_Ioi_mul_cexp hαm T₀]
  have hαp_eq : (αp⁻¹ ^ 2 - (T₀ : ℂ) * αp⁻¹) =
      -((ħ : ℂ) ^ 2 * ((1 - Complex.I * (zp * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / zp ^ 2)) := by
    have hinvp : αp⁻¹ = -Complex.I * (ħ : ℂ) / zp := by
      dsimp only [αp]; field_simp [hzp, hħc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hinvp]; field_simp [hzp, hħc]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
  have hαm_eq : (αm⁻¹ ^ 2 - (T₀ : ℂ) * αm⁻¹) =
      -((ħ : ℂ) ^ 2 * ((1 + Complex.I * (zm * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / zm ^ 2)) := by
    have hinvm : αm⁻¹ = Complex.I * (ħ : ℂ) / zm := by
      dsimp only [αm]; field_simp [hzm, hħc, Complex.I_ne_zero]; rw [Complex.I_sq]
    rw [hinvm]; field_simp [hzm, hħc]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
  have hexp_p : αp * (T₀ : ℂ) = Complex.I * zp * (T₀ : ℂ) * (ħ : ℂ)⁻¹ := by dsimp only [αp]; ring
  have hexp_m : αm * (T₀ : ℂ) = -Complex.I * zm * (T₀ : ℂ) * (ħ : ℂ)⁻¹ := by dsimp only [αm]; ring
  rw [hαp_eq, hαm_eq, hexp_p, hexp_m]
  change ((2 * (Real.pi : ℂ) * (ħ : ℂ)) ^ 2)⁻¹ * _ =
    -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      (((1 - Complex.I * (zp * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / zp ^ 2) *
          Complex.exp (Complex.I * zp * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
        ((1 + Complex.I * (zm * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / zm ^ 2) *
          Complex.exp (-Complex.I * zm * (T₀ : ℂ) * (ħ : ℂ)⁻¹))
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hħc, hzp, hzm]; ring

/-- Exact specialization of the HOA ramp integral at `T₀ = 0`. -/
theorem hoaRampKernel_zero {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (ε : ℝ) :
    hoaRampKernel 0 ħ ε η = -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ((((ε : ℂ) + Complex.I * (η : ℂ)) ^ 2)⁻¹ + (((ε : ℂ) - Complex.I * (η : ℂ)) ^ 2)⁻¹) := by
  rw [hoaRampKernel_eq 0 hħ hη ε]; simp [one_div]

/-- At `T₀ = 0`, sending `η → 0⁺` for `ε ≠ 0` gives the universal ramp `-1 / (2 π² ε²)`. -/
theorem tendsto_hoaRampKernel_zero_nhdsGT_zero {ħ ε : ℝ} (hħ : 0 < ħ) (hε : ε ≠ 0) :
    Tendsto (hoaRampKernel 0 ħ ε) (𝓝[>] 0) (𝓝 (((-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ) : ℂ))) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hcont : ContinuousAt (fun η : ℝ ↦ -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ((((ε : ℂ) + Complex.I * (η : ℂ)) ^ 2)⁻¹ + (((ε : ℂ) - Complex.I * (η : ℂ)) ^ 2)⁻¹)) 0 :=
    ContinuousAt.const_mul (ContinuousAt.add
      (ContinuousAt.inv₀ (by fun_prop) (by simpa [pow_two] using hεc))
      (ContinuousAt.inv₀ (by fun_prop) (by simpa [pow_two] using hεc))) _
  have hlim : Tendsto (fun η : ℝ ↦ -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ((((ε : ℂ) + Complex.I * (η : ℂ)) ^ 2)⁻¹ + (((ε : ℂ) - Complex.I * (η : ℂ)) ^ 2)⁻¹))
      (𝓝[>] 0) (𝓝 (((-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ) : ℂ))) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h0 using 2
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hεc]; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη; exact (hoaRampKernel_zero hħ hη ε).symm

/-- For general `T₀ : ℝ` and `ε ≠ 0`, `η → 0⁺` evaluates the HOA ramp integral to `hoaRampLimit`. -/
theorem tendsto_hoaRampKernel_nhdsGT_zero (T₀ : ℝ) {ħ ε : ℝ} (hħ : 0 < ħ) (hε : ε ≠ 0) :
    Tendsto (hoaRampKernel T₀ ħ ε) (𝓝[>] 0) (𝓝 ((hoaRampLimit T₀ ħ ε : ℝ) : ℂ)) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  let g : ℝ → ℂ := fun η ↦ -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
    (((1 - Complex.I * (((ε : ℂ) + Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) /
        ((ε : ℂ) + Complex.I * (η : ℂ)) ^ 2) *
        Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
      ((1 + Complex.I * (((ε : ℂ) - Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) /
        ((ε : ℂ) - Complex.I * (η : ℂ)) ^ 2) *
        Complex.exp (-Complex.I * ((ε : ℂ) - Complex.I * (η : ℂ)) * (T₀ : ℂ) * (ħ : ℂ)⁻¹))
  have hcont : ContinuousAt g 0 := ContinuousAt.const_mul (ContinuousAt.add
    (ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa [pow_two] using hεc))
      (by fun_prop))
    (ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa [pow_two] using hεc))
      (by fun_prop))) _
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 ((hoaRampLimit T₀ ħ ε : ℝ) : ℂ)) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h0 using 2
    dsimp only [g]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, hoaRampLimit_apply]
    have harg : (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹ = ((ε * T₀ / ħ : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    have harg_neg : -Complex.I * ((ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) =
        ((-(ε * T₀ / ħ) : ℝ) : ℂ) * Complex.I := by
      rw [harg]; push_cast; ring
    have hcos : Complex.exp (Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
        Complex.exp (-Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) =
        2 * (Real.cos (ε * T₀ / ħ) : ℂ) := by
      rw [mul_assoc Complex.I, mul_assoc Complex.I, harg, mul_comm Complex.I,
        mul_assoc (-Complex.I), mul_assoc (-Complex.I), harg_neg,
        Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    have hsin : Complex.exp (Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) -
        Complex.exp (-Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) =
        2 * Complex.I * (Real.sin (ε * T₀ / ħ) : ℂ) := by
      rw [mul_assoc Complex.I, mul_assoc Complex.I, harg, mul_comm Complex.I,
        mul_assoc (-Complex.I), mul_assoc (-Complex.I), harg_neg,
        Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    have hcomb :
        (1 - Complex.I * ((ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / (ε : ℂ) ^ 2 *
              Complex.exp (Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
            (1 + Complex.I * ((ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / (ε : ℂ) ^ 2 *
              Complex.exp (-Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) =
          (Complex.exp (Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) +
              Complex.exp (-Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) / (ε : ℂ) ^ 2 -
            Complex.I * ((T₀ : ℂ) * (ħ : ℂ)⁻¹) / (ε : ℂ) *
              (Complex.exp (Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹) -
                Complex.exp (-Complex.I * (ε : ℂ) * (T₀ : ℂ) * (ħ : ℂ)⁻¹)) := by
      field_simp [hεc]; ring
    rw [hcomb, hcos, hsin]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hεc,
      Complex.ofReal_ne_zero.mpr hħ.ne']
    rw [Complex.I_sq]; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη; exact (hoaRampKernel_eq T₀ hħ hη ε).symm

/-- Exact small-`ε` error bound with `1 / ε` boundary cancellation for the HOA ramp limit. -/
theorem hoaRampLimit_sub_universal_bound (T₀ : ℝ) {ħ ε : ℝ} (hħ : 0 < ħ) (hε : ε ≠ 0) :
    |hoaRampLimit T₀ ħ ε - (-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ - T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2))| ≤
      T₀ ^ 4 / (16 * Real.pi ^ 2 * ħ ^ 4) * ε ^ 2 := by
  let g : ℝ → ℝ := fun θ ↦ 1 - Real.cos θ - θ * Real.sin θ + θ ^ 2 / 2
  have hg_nn {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ g θ ∧ g θ ≤ θ ^ 4 / 8 := by
    have hcont : Continuous fun s : ℝ ↦ s * (1 - Real.cos s) := by fun_prop
    have hint : g θ = ∫ s in (0 : ℝ)..θ, s * (1 - Real.cos s) := by
      have hd : ∀ s : ℝ, HasDerivAt g (s * (1 - Real.cos s)) s := fun s ↦
        ((((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).sub
          ((hasDerivAt_id s).mul (Real.hasDerivAt_sin s))).add
          ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by simp; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hcont.intervalIntegrable 0 θ)
      have hg0 : g 0 = 0 := by simp [g]
      linarith
    have hbd (s : ℝ) (hs : 0 ≤ s) :
        0 ≤ s * (1 - Real.cos s) ∧ s * (1 - Real.cos s) ≤ s ^ 3 / 2 := by
      have hcos : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (s / 2)
        have hsq := Real.sin_sq_add_cos_sq (s / 2)
        rw [show 2 * (s / 2) = s by ring] at h2; linarith
      have hle : 1 - Real.cos s ≤ s ^ 2 / 2 := by
        have hsin : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        rw [hcos]; linarith
      exact ⟨mul_nonneg hs (by rw [hcos]; positivity), by
        calc s * (1 - Real.cos s) ≤ s * (s ^ 2 / 2) := mul_le_mul_of_nonneg_left hle hs
          _ = s ^ 3 / 2 := by ring⟩
    refine ⟨hint ▸ intervalIntegral.integral_nonneg hθ fun s hs ↦ (hbd s hs.1).1, ?_⟩
    rw [hint]
    calc ∫ s in (0 : ℝ)..θ, s * (1 - Real.cos s)
        ≤ ∫ s in (0 : ℝ)..θ, s ^ 3 / 2 := intervalIntegral.integral_mono_on hθ
          (hcont.intervalIntegrable 0 θ)
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 3 / 2).intervalIntegrable 0 θ)
          fun s hs ↦ (hbd s hs.1).2
      _ = θ ^ 4 / 8 := by rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring
  have hg_all (θ : ℝ) : 0 ≤ g θ ∧ g θ ≤ θ ^ 4 / 8 := by
    rcases le_total 0 θ with hθ | hθ
    · exact hg_nn hθ
    · have hev : g (-θ) = g θ := by dsimp only [g]; rw [Real.cos_neg, Real.sin_neg]; ring
      have hpow : (-θ) ^ 4 = θ ^ 4 := by ring
      simpa [hev, hpow] using hg_nn (neg_nonneg.mpr hθ)
  let θ := ε * T₀ / ħ
  have hdiff :
      hoaRampLimit T₀ ħ ε - (-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ - T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2)) =
        g θ / (2 * Real.pi ^ 2 * ε ^ 2) := by
    rw [hoaRampLimit_apply]; dsimp only [g, θ]; field_simp [Real.pi_ne_zero, hħ.ne', hε]; ring
  rw [hdiff, abs_div, abs_of_nonneg (hg_all θ).1,
    abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ε ^ 2)]
  calc g θ / (2 * Real.pi ^ 2 * ε ^ 2)
      ≤ (θ ^ 4 / 8) / (2 * Real.pi ^ 2 * ε ^ 2) :=
        div_le_div_of_nonneg_right (hg_all θ).2 (by positivity)
    _ = T₀ ^ 4 / (16 * Real.pi ^ 2 * ħ ^ 4) * ε ^ 2 := by
        dsimp only [θ]; field_simp [Real.pi_ne_zero, hħ.ne', hε]; ring

/-- Asymptotic form `hoaRampLimit T₀ ħ ε = -(2π² ε²)⁻¹ - T₀² / (4π² ħ²) + O(ε²)`. -/
theorem isBigO_hoaRampLimit_sub (T₀ : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    (fun ε : ℝ ↦ hoaRampLimit T₀ ħ ε -
        (-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ - T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2)))
      =O[𝓝[≠] 0] fun ε : ℝ ↦ ε ^ 2 := by
  refine IsBigO.of_bound (T₀ ^ 4 / (16 * Real.pi ^ 2 * ħ ^ 4)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  exact hoaRampLimit_sub_universal_bound T₀ hħ hε

/-- Cancellation of `1 / ε` boundary divergences leaves `-T₀² / (4 π² ħ²)` as `ε → 0`. -/
theorem tendsto_hoaRampLimit_add_universal (T₀ : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ ↦ hoaRampLimit T₀ ħ ε + (2 * Real.pi ^ 2 * ε ^ 2)⁻¹)
      (𝓝[≠] 0) (𝓝 (-T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2))) := by
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous (fun ε : ℝ ↦ ε ^ 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
  have hzero : Tendsto (fun ε : ℝ ↦ hoaRampLimit T₀ ħ ε -
      (-(2 * Real.pi ^ 2 * ε ^ 2)⁻¹ - T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2))) (𝓝[≠] 0) (𝓝 0) :=
    (isBigO_hoaRampLimit_sub T₀ hħ).trans_tendsto hsq
  have hadd := hzero.add_const (-T₀ ^ 2 / (4 * Real.pi ^ 2 * ħ ^ 2))
  simp only [zero_add] at hadd
  exact hadd.congr fun ε ↦ by ring

end HOARampIntegral

/-! ### Section 2.2: Time-Domain SFF Lorentzian Delta-Limit Ramp -/

section TimeDomainSFF

/-- Lorentzian Fourier representation via `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs`. -/
theorem fourier_lorentzian_eq_sokhotskiDeltaKernel {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ) - (δ : ℂ) * ((|ω| : ℝ) : ℂ))) =
      ((2 * Real.sokhotskiDeltaKernel δ x : ℝ) : ℂ) := by
  have hfun : (fun ω : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ) - (δ : ℂ) * ((|ω| : ℝ) : ℂ))) =
      fun ω : ℝ ↦ Complex.exp ((x : ℂ) * (ω : ℂ) * Complex.I) * (Real.exp (-(δ * |ω|)) : ℂ) := by
    ext ω; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfun, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hδ x, Real.sokhotskiDeltaKernel_def]
  congr 1; ring_nf

/-- Normalized `(2π)⁻¹` Lorentzian Fourier delta approximation. -/
theorem fourier_lorentzian_div_two_pi {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ) - (δ : ℂ) * ((|ω| : ℝ) : ℂ))) =
      ((Real.sokhotskiDeltaKernel δ x / Real.pi : ℝ) : ℂ) := by
  rw [fourier_lorentzian_eq_sokhotskiDeltaKernel hδ x]
  push_cast; field_simp [Real.pi_ne_zero]

private lemma tendsto_integral_Icc_mul_sokhotskiDeltaKernel {T₀ T₁ ħ t : ℝ} (hħ : 0 < ħ)
    (ht₀ : T₀ / ħ < t) (ht₁ : t < T₁ / ħ) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc T₀ T₁))
    (hφ_lip : ∃ L : ℝ, ∀ T ∈ Icc T₀ T₁, |φ T - φ (ħ * t)| ≤ L * |T - ħ * t|) :
    Tendsto
      (fun δ : ℝ ↦ ∫ T in T₀..T₁, φ T * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 (ħ * φ (ħ * t))) := by
  have hT : T₀ ≤ T₁ := ((div_lt_div_iff_of_pos_right hħ).mp (ht₀.trans ht₁)).le
  let a := T₀ / ħ - t; let b := T₁ / ħ - t
  have ha : a < 0 := sub_neg.mpr ht₀; have hb : 0 < b := sub_pos.mpr ht₁
  have hker_int : Tendsto
      (fun δ : ℝ ↦ ∫ T in T₀..T₁, Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)
      (𝓝[>] 0) (𝓝 ħ) := by
    have hev (δ : ℝ) (hδ : 0 < δ) :
        (∫ T in T₀..T₁, Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi) =
          (ħ / Real.pi) * (Real.arctan (b / δ) - Real.arctan (a / δ)) := by
      have hchg := intervalIntegral.integral_comp_mul_add
        (f := Real.sokhotskiDeltaKernel δ) (a := T₀) (b := T₁) (inv_ne_zero hħ.ne') (-t)
      rw [show ħ⁻¹ * T₀ + -t = a by simp only [a, div_eq_mul_inv]; ring,
        show ħ⁻¹ * T₁ + -t = b by simp only [b, div_eq_mul_inv]; ring,
        Real.integral_sokhotskiDeltaKernel hδ a b, smul_eq_mul, inv_inv] at hchg
      have hmul : (∫ T in T₀..T₁, Real.sokhotskiDeltaKernel δ (T / ħ - t)) =
          ħ * (Real.arctan (b / δ) - Real.arctan (a / δ)) := by
        have hcongr : (∫ T in T₀..T₁, Real.sokhotskiDeltaKernel δ (T / ħ - t)) =
            ∫ T in T₀..T₁, Real.sokhotskiDeltaKernel δ (ħ⁻¹ * T + -t) :=
          intervalIntegral.integral_congr fun T _ ↦ by rw [show T / ħ - t = ħ⁻¹ * T + -t by ring]
        exact hcongr.trans hchg
      rw [intervalIntegral.integral_div, hmul]
      field_simp [hħ.ne', Real.pi_ne_zero]
    have htop_arg : Tendsto (fun δ : ℝ ↦ b / δ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
    have htop := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp htop_arg
    have hbot_arg : Tendsto (fun δ : ℝ ↦ a / δ) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (neg_pos.mpr ha) tendsto_inv_nhdsGT_zero)).congr
        fun δ ↦ by dsimp; ring
    have hbot := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hbot_arg
    have harctan : Tendsto (fun δ : ℝ ↦ Real.arctan (b / δ) - Real.arctan (a / δ))
        (𝓝[>] 0) (𝓝 Real.pi) := by simpa [sub_neg_eq_add, add_halves] using htop.sub hbot
    have hlim := harctan.const_mul (ħ / Real.pi)
    rw [(show (ħ / Real.pi) * Real.pi = ħ by field_simp [Real.pi_ne_zero])] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hev δ hδ).symm
  obtain ⟨L, hL⟩ := hφ_lip
  have hrem : Tendsto (fun δ : ℝ ↦ ∫ T in T₀..T₁,
      (φ T - φ (ħ * t)) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    let F : ℝ → ℝ → ℝ := fun δ T ↦
      (φ T - φ (ħ * t)) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)
    have hF_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F δ) (volume.restrict (Ι T₀ T₁)) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [uIoc_of_le hT]
      refine ((ContinuousOn.mul (hφ_cont.sub continuousOn_const) ?_).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact ((Real.continuous_sokhotskiDeltaKernel hδ.ne').comp
        ((continuous_id.div_const ħ).sub continuous_const)).div_const Real.pi |>.continuousOn
    have h_bd : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ᵐ T ∂volume, T ∈ Ι T₀ T₁ → ‖F δ T‖ ≤ |L| * ħ / (2 * Real.pi) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      refine .of_forall fun T hTmem ↦ ?_
      rw [uIoc_of_le hT] at hTmem
      have hT_icc : T ∈ Icc T₀ T₁ := Ioc_subset_Icc_self hTmem
      have hker0 := Real.sokhotskiDeltaKernel_nonneg hδ.le (T / ħ - t)
      have hu : |T / ħ - t| * Real.sokhotskiDeltaKernel δ (T / ħ - t) ≤ 1 / 2 := by
        rw [Real.sokhotskiDeltaKernel_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [sq_nonneg (|T / ħ - t| - δ), sq_abs (T / ħ - t)]
      have hdiff : |T - ħ * t| = ħ * |T / ħ - t| := by
        rw [show T - ħ * t = ħ * (T / ħ - t) by field_simp [hħ.ne'], abs_mul, abs_of_pos hħ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hker0 Real.pi_pos.le)]
      calc |φ T - φ (ħ * t)| * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)
          ≤ (|L| * ħ * |T / ħ - t|) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi) := by
            gcongr
            exact (hL T hT_icc).trans (by
              rw [hdiff, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self L) hħ.le) (abs_nonneg _))
        _ = (|L| * ħ / Real.pi) * (|T / ħ - t| * Real.sokhotskiDeltaKernel δ (T / ħ - t)) := by ring
        _ ≤ (|L| * ħ / Real.pi) * (1 / 2) := by gcongr
        _ = |L| * ħ / (2 * Real.pi) := by ring
    have h_lim : ∀ᵐ T ∂volume, T ∈ Ι T₀ T₁ → Tendsto (fun δ ↦ F δ T) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (ħ * t))] with T hTne _
      have hne : T / ħ - t ≠ 0 := fun h ↦
        hTne (show T = ħ * t by rw [← sub_eq_zero.mp h]; field_simp [hħ.ne'])
      have hden0 : (T / ħ - t) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg 0)).ne'
      have hcont : ContinuousAt (fun δ : ℝ ↦
          (φ T - φ (ħ * t)) * (δ / ((T / ħ - t) ^ 2 + δ ^ 2) / Real.pi)) 0 :=
        ContinuousAt.mul continuousAt_const
          ((ContinuousAt.div continuousAt_id (continuousAt_const.add (continuousAt_id.pow 2))
            hden0).div_const Real.pi)
      have hfun : (fun δ : ℝ ↦ F δ T) =
          fun δ : ℝ ↦ (φ T - φ (ħ * t)) * (δ / ((T / ħ - t) ^ 2 + δ ^ 2) / Real.pi) := by
        ext δ; simp [F, Real.sokhotskiDeltaKernel_def]
      rw [hfun]
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ |L| * ħ / (2 * Real.pi)) hF_meas h_bd intervalIntegrable_const h_lim
  have hsum := (hker_int.const_mul (φ (ħ * t))).add hrem
  rw [add_zero, mul_comm (φ (ħ * t)) ħ] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hc1 : Continuous fun T : ℝ ↦
      φ (ħ * t) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi) :=
    continuous_const.mul (((Real.continuous_sokhotskiDeltaKernel hδ.ne').comp
      ((continuous_id.div_const ħ).sub continuous_const)).div_const Real.pi)
  have hc2 : ContinuousOn (fun T : ℝ ↦ (φ T - φ (ħ * t)) *
      (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)) (Icc T₀ T₁) :=
    (hφ_cont.sub continuousOn_const).mul (((Real.continuous_sokhotskiDeltaKernel hδ.ne').comp
      ((continuous_id.div_const ħ).sub continuous_const)).div_const Real.pi).continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (hc1.intervalIntegrable T₀ T₁) (hc2.intervalIntegrable_of_Icc hT)]
  exact intervalIntegral.integral_congr fun T _ ↦ by ring

/-- Time-domain delta-limit evaluation for `n = +1` on `[T₀, T₁]` containing `ħ t`. -/
theorem tendsto_integral_mul_sokhotskiDeltaKernel_Icc {T₀ T₁ ħ t : ℝ} (hħ : 0 < ħ)
    (ht₀ : T₀ / ħ < t) (ht₁ : t < T₁ / ħ) :
    Tendsto
      (fun δ : ℝ ↦ ∫ T in T₀..T₁, T * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 (ħ ^ 2 * t)) := by
  have h := tendsto_integral_Icc_mul_sokhotskiDeltaKernel hħ ht₀ ht₁
    (by fun_prop : Continuous fun T : ℝ ↦ T).continuousOn ⟨1, fun T _ ↦ by simp⟩
  rw [show ħ * (ħ * t) = ħ ^ 2 * t by ring] at h
  exact h

/-- Vanishing of the `n = -1` time-reversed branch in the time-domain delta limit (`T₀ ≥ 0`,
`t > 0`). -/
theorem tendsto_integral_mul_sokhotskiDeltaKernel_neg_Icc {T₀ T₁ ħ t : ℝ} (hT₀ : 0 ≤ T₀)
    (hT : T₀ ≤ T₁) (hħ : 0 < ħ) (ht : 0 < t) :
    Tendsto
      (fun δ : ℝ ↦ ∫ T in T₀..T₁, T * (Real.sokhotskiDeltaKernel δ (-T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 0) := by
  have hmaj : Tendsto (fun δ : ℝ ↦ (T₁ - T₀) * (T₁ * (δ / (Real.pi * t ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
      (T₁ - T₀) * (T₁ * (δ / (Real.pi * t ^ 2)))).tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := T₁ * (δ / (Real.pi * t ^ 2))) (a := T₀) (b := T₁)
    (f := fun T : ℝ ↦ T * (Real.sokhotskiDeltaKernel δ (-T / ħ - t) / Real.pi))
    fun T hTmem ↦ by
      rw [uIoc_of_le hT] at hTmem
      have hT0 : 0 ≤ T := hT₀.trans hTmem.1.le
      have hker0 := Real.sokhotskiDeltaKernel_nonneg hδ.le (-T / ħ - t)
      have hpos : 0 ≤ T / ħ := div_nonneg hT0 hħ.le
      have h1 : t ≤ T / ħ + t := by linarith
      have h2 : (-T / ħ - t) ^ 2 = (T / ħ + t) ^ 2 := by ring
      have hden_ge : t ^ 2 ≤ (-T / ħ - t) ^ 2 + δ ^ 2 := by
        rw [h2]; nlinarith [sq_nonneg δ]
      have hker_le :
          Real.sokhotskiDeltaKernel δ (-T / ħ - t) / Real.pi ≤ δ / (Real.pi * t ^ 2) := by
        rw [Real.sokhotskiDeltaKernel_def, div_div, mul_comm Real.pi (t ^ 2)]
        exact div_le_div_of_nonneg_left hδ.le (by positivity)
          (mul_le_mul_of_nonneg_right hden_ge Real.pi_pos.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT0 (div_nonneg hker0 Real.pi_pos.le))]
      exact mul_le_mul hTmem.2 hker_le (div_nonneg hker0 Real.pi_pos.le) (hT₀.trans hT)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT)] at hle
  rw [mul_comm (T₁ - T₀)]
  exact hle

/-- Time-domain spectral form factor ramp (eqs 2.35--2.38): `(t / (2π)) ∫_E e^{-2β E} dE`. -/
theorem tendsto_timeDomainSFF_ramp {T₀ T₁ ħ t β : ℝ} (Eset : Set ℝ) (hT₀ : 0 ≤ T₀)
    (hħ : 0 < ħ) (ht₀ : T₀ / ħ < t) (ht₁ : t < T₁ / ħ) :
    Tendsto
      (fun δ : ℝ ↦ (∫ E in Eset, Real.exp (-2 * β * E)) *
        ((2 * Real.pi * ħ ^ 2)⁻¹ *
          ((∫ T in T₀..T₁, T * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)) +
            ∫ T in T₀..T₁, T * (Real.sokhotskiDeltaKernel δ (-T / ħ - t) / Real.pi))))
      (𝓝[>] 0) (𝓝 ((t / (2 * Real.pi)) * ∫ E in Eset, Real.exp (-2 * β * E))) := by
  have htpos := lt_of_le_of_lt (div_nonneg hT₀ hħ.le) ht₀
  have hT : T₀ ≤ T₁ := ((div_lt_div_iff_of_pos_right hħ).mp (ht₀.trans ht₁)).le
  have h := (((tendsto_integral_mul_sokhotskiDeltaKernel_Icc hħ ht₀ ht₁).add
    (tendsto_integral_mul_sokhotskiDeltaKernel_neg_Icc hT₀ hT hħ htpos)).const_mul
    (2 * Real.pi * ħ ^ 2)⁻¹).const_mul (∫ E in Eset, Real.exp (-2 * β * E))
  rw [add_zero, show (2 * Real.pi * ħ ^ 2)⁻¹ * (ħ ^ 2 * t) = t / (2 * Real.pi) by
    field_simp [Real.pi_ne_zero, hħ.ne'],
    mul_comm (∫ E in Eset, Real.exp (-2 * β * E)) (t / (2 * Real.pi))] at h
  exact h

/-- Exponentially regulated half-line time-domain delta limit on `Ioi T₀`. -/
theorem tendsto_integral_Ioi_mul_exp_mul_sokhotskiDeltaKernel {T₀ ħ t η : ℝ} (hħ : 0 < ħ)
    (ht : T₀ / ħ < t) (hη : 0 < η) :
    Tendsto
      (fun δ : ℝ ↦ ∫ T in Ioi T₀,
        T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 (ħ ^ 2 * t * Real.exp (-η * ħ * t))) := by
  let T₁ := max (ħ * t + 1) (T₀ + 1)
  have ht₁ : t < T₁ / ħ := by rw [lt_div_iff₀ hħ]; linarith [le_max_left (ħ * t + 1) (T₀ + 1)]
  have hT₀T₁ : T₀ < T₁ := by linarith [le_max_right (ħ * t + 1) (T₀ + 1)]
  have hT_int : IntegrableOn (fun T : ℝ ↦ |T| * Real.exp (-η * T)) (Ioi T₁) := by
    have hIoi0 : IntegrableOn (fun T : ℝ ↦ |T| * Real.exp (-η * T)) (Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hη).congr_fun
        (fun T (hT : 0 < T) ↦ by simp [abs_of_pos hT, neg_mul]) measurableSet_Ioi
    rcases le_or_gt 0 T₁ with h1 | h1
    · exact hIoi0.mono_set (Ioi_subset_Ioi h1)
    · rw [← Ioc_union_Ioi_eq_Ioi h1.le]
      exact ((by fun_prop : Continuous fun T : ℝ ↦
        |T| * Real.exp (-η * T)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
        hIoi0
  have hint_full (δ : ℝ) (hδ : 0 < δ) : IntegrableOn (fun T : ℝ ↦
      T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)) (Ioi T₀) := by
    have hmeas : Continuous fun T : ℝ ↦
        T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi) :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (((Real.continuous_sokhotskiDeltaKernel hδ.ne').comp
          ((continuous_id.div_const ħ).sub continuous_const)).div_const Real.pi)
    have hIoi0 : IntegrableOn (fun T : ℝ ↦
        T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)) (Ioi 0) := by
      refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hη).const_mul (Real.pi * δ)⁻¹).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T (hT : 0 < T)
      have hker_le : Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi ≤ (Real.pi * δ)⁻¹ := by
        rw [Real.sokhotskiDeltaKernel_def, div_div, mul_comm _ Real.pi]
        have hden : Real.pi * δ ^ 2 ≤ Real.pi * ((T / ħ - t) ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) Real.pi_pos.le
        have hinv : δ / (Real.pi * δ ^ 2) = (Real.pi * δ)⁻¹ := by
          field_simp [Real.pi_ne_zero, hδ.ne']
        exact (div_le_div_of_nonneg_left hδ.le (by positivity) hden).trans_eq hinv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hT.le (Real.exp_pos _).le),
        abs_of_nonneg (div_nonneg (Real.sokhotskiDeltaKernel_nonneg hδ.le _) Real.pi_pos.le),
        pow_one, neg_mul, mul_comm (Real.pi * δ)⁻¹]
      gcongr
    rcases le_or_gt 0 T₀ with h0 | h0
    · exact hIoi0.mono_set (Ioi_subset_Ioi h0)
    · rw [← Ioc_union_Ioi_eq_Ioi h0.le]
      exact (hmeas.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hIoi0
  have htail : Tendsto (fun δ : ℝ ↦ ∫ T in Ioi T₁,
      T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 0) := by
    let C := ∫ T in Ioi T₁, |T| * Real.exp (-η * T)
    refine squeeze_zero_norm' ?_ (by simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
      (δ * ħ ^ 2 / Real.pi) * C).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    calc ‖∫ T in Ioi T₁,
          T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)‖
        ≤ ∫ T in Ioi T₁,
          ‖T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ T in Ioi T₁, (δ * ħ ^ 2 / Real.pi) * (|T| * Real.exp (-η * T)) := by
          refine setIntegral_mono_on ((hint_full δ hδ).mono_set (Ioi_subset_Ioi hT₀T₁.le)).norm
            (hT_int.const_mul _) measurableSet_Ioi fun T (hT : T₁ < T) ↦ ?_
          have hgap : ħ⁻¹ ≤ T / ħ - t := by
            have : ħ * t + 1 < T := lt_of_le_of_lt (le_max_left _ _) hT
            rw [le_sub_iff_add_le, le_div_iff₀ hħ]; linarith [mul_inv_cancel₀ hħ.ne']
          have hden : ħ⁻¹ ^ 2 ≤ (T / ħ - t) ^ 2 + δ ^ 2 := by
            nlinarith [inv_pos.mpr hħ, sq_nonneg δ]
          have hker_le :
              Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi ≤ δ * ħ ^ 2 / Real.pi := by
            rw [Real.sokhotskiDeltaKernel_def, div_div, div_le_div_iff₀ (by positivity) Real.pi_pos]
            calc δ * Real.pi = (δ * ħ ^ 2) * (Real.pi * ħ⁻¹ ^ 2) := by
                  field_simp [hħ.ne']
              _ ≤ (δ * ħ ^ 2) * (((T / ħ - t) ^ 2 + δ ^ 2) * Real.pi) := by
                  rw [mul_comm _ Real.pi]; gcongr
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (div_nonneg (Real.sokhotskiDeltaKernel_nonneg hδ.le _) Real.pi_pos.le)]
          exact (mul_le_mul_of_nonneg_left hker_le (by positivity)).trans_eq (by ring)
      _ = (δ * ħ ^ 2 / Real.pi) * C := integral_const_mul _ _
  have hwin : Tendsto (fun δ : ℝ ↦ ∫ T in T₀..T₁,
      T * Real.exp (-η * T) * (Real.sokhotskiDeltaKernel δ (T / ħ - t) / Real.pi))
      (𝓝[>] 0) (𝓝 (ħ ^ 2 * t * Real.exp (-η * ħ * t))) := by
    let φ : ℝ → ℝ := fun T ↦ T * Real.exp (-η * T)
    let M := (1 + η * max (|T₀|) (|T₁|)) * Real.exp (-η * T₀)
    have hlip : ∀ T ∈ Icc T₀ T₁, |φ T - φ (ħ * t)| ≤ M * |T - ħ * t| := fun T hT ↦ by
      have hd : ∀ x ∈ Icc T₀ T₁, HasDerivAt φ ((1 - η * x) * Real.exp (-η * x)) x := fun x _ ↦
        ((hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul (-η)).exp)).congr_deriv
          (by simp; ring)
      have hbd : ∀ x ∈ Icc T₀ T₁, ‖(1 - η * x) * Real.exp (-η * x)‖ ≤ M := fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hx1 : |1 - η * x| ≤ 1 + η * max (|T₀|) (|T₁|) := by
          have hxa : |x| ≤ max (|T₀|) (|T₁|) := abs_le.mpr
            ⟨by linarith [hx.1, neg_abs_le T₀, le_max_left (|T₀|) (|T₁|)],
             by linarith [hx.2, le_abs_self T₁, le_max_right (|T₀|) (|T₁|)]⟩
          exact (abs_sub _ _).trans (by
            rw [abs_one, abs_mul, abs_of_pos hη]; gcongr)
        exact mul_le_mul hx1 (Real.exp_le_exp.mpr (by nlinarith [hx.1])) (Real.exp_pos _).le
          (by positivity)
      have hmem : ħ * t ∈ Icc T₀ T₁ :=
        ⟨by rw [mul_comm]; exact ((div_lt_iff₀ hħ).mp ht).le,
         by rw [mul_comm]; exact ((lt_div_iff₀ hħ).mp ht₁).le⟩
      exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hd x hx).hasDerivWithinAt) hbd (convex_Icc T₀ T₁) hmem hT
    have h := tendsto_integral_Icc_mul_sokhotskiDeltaKernel hħ ht ht₁
      (by fun_prop : Continuous φ).continuousOn ⟨M, hlip⟩
    rw [show ħ * φ (ħ * t) = ħ ^ 2 * t * Real.exp (-η * ħ * t) by dsimp only [φ]; ring_nf] at h
    exact h
  have hsum := hwin.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [intervalIntegral.integral_of_le hT₀T₁.le, ← Ioc_union_Ioi_eq_Ioi hT₀T₁.le]
  exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((hint_full δ hδ).mono_set Ioc_subset_Ioi_self)
    ((hint_full δ hδ).mono_set (Ioi_subset_Ioi hT₀T₁.le))).symm

end TimeDomainSFF

/-! ### Section 2.3: Exact HOA Logarithmic Kernel `g_{+-}` -/

section HOALogKernel

/-- Regularized HOA logarithmic kernel `g_{+-}^{(η)}(ε)`. -/
noncomputable def hoaLogKernel (T₀ ħ ε η : ℝ) : ℂ :=
  ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
    Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹)

lemma hoaLogKernel_def :
    hoaLogKernel = fun (T₀ ħ ε η : ℝ) ↦ ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
      Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹) := by rfl

@[simp] lemma hoaLogKernel_apply (T₀ ħ ε η : ℝ) : hoaLogKernel T₀ ħ ε η = ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
    Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹) := by rfl

private lemma hoa_arg_eq (T₀ ħ ε η : ℝ) :
    ((η : ℂ) - Complex.I * (ε : ℂ)) * ((T₀ / ħ : ℝ) : ℂ) =
      -Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * ((T₀ / ħ : ℝ) : ℂ) := by
  ring_nf; simp [Complex.I_sq]

/-- Identification `hoaLogKernel T₀ ħ ε η = E₁ ((η - i ε) T₀ / ħ)` via `expIntegralE1`. -/
theorem hoaLogKernel_eq_expIntegralE1 {T₀ ħ η : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) (hη : 0 < η)
    (ε : ℝ) :
    hoaLogKernel T₀ ħ ε η =
      Complex.expIntegralE1 (((η : ℂ) - Complex.I * (ε : ℂ)) * ((T₀ / ħ : ℝ) : ℂ)) := by
  let w := ((η : ℂ) - Complex.I * (ε : ℂ)) * ((T₀ / ħ : ℝ) : ℂ)
  have hw_re : 0 < w.re := by
    have : w.re = η * (T₀ / ħ) := by simp [w]
    rw [this]; positivity
  rw [Complex.expIntegralE1_eq_integral_Ioi hw_re, hoaLogKernel_apply]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi' (fun T : ℝ ↦ (T : ℂ)⁻¹ *
    Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * (T : ℂ) * (ħ : ℂ)⁻¹)) 1 hT₀
  rw [mul_one, Complex.real_smul] at hchg
  rw [← hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
  have hT₀c : (T₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT₀.ne'
  have hexp : Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) *
      ((T₀ * t : ℝ) : ℂ) * (ħ : ℂ)⁻¹) = Complex.exp (-(w * (t : ℂ))) := by
    congr 1; dsimp only [w]; push_cast; rw [div_eq_mul_inv]; ring_nf; simp only [Complex.I_sq]
    ring
  rw [hexp]; push_cast; field_simp [hT₀c, ht0]

/-- Conjugate symmetry `g_{+-}^*(E₁, E₂) = g_{+-}(E₂, E₁)` (eq 2.59). -/
theorem conj_hoaLogKernel (T₀ ħ ε η : ℝ) :
    starRingEnd ℂ (hoaLogKernel T₀ ħ ε η) = hoaLogKernel T₀ ħ (-ε) η := by
  rw [hoaLogKernel_apply, hoaLogKernel_apply, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ ?_
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_add,
    Complex.conj_I, Complex.ofReal_neg]
  congr 2; ring

/-- Complex derivative of `E₁(-i z T₀ / ħ)` on `Im z > 0`. -/
theorem hasDerivAt_expIntegralE1_hoa {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ ↦ Complex.expIntegralE1 (-Complex.I * w * ((T₀ / ħ : ℝ) : ℂ)))
      (-Complex.exp (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) / z) z := by
  let c : ℂ := ((T₀ / ħ : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hT₀ hħ).ne'
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hre_pos : 0 < (-Complex.I * z * c).re := by
    rw [(show (-Complex.I * z * c).re = z.im * (T₀ / ħ) by simp [c])]
    exact mul_pos hz (div_pos hT₀ hħ)
  have hmem : -Complex.I * z * c ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w * c) (-Complex.I * c) z := by
    simpa [mul_assoc] using (((hasDerivAt_id z).const_mul (-Complex.I)).mul_const c)
  refine ((Complex.hasDerivAt_expIntegralE1 hmem).comp z hlin).congr_deriv ?_
  rw [show -(-Complex.I * z * c) = Complex.I * z * c by ring]
  field_simp [hz0, hc0, Complex.I_ne_zero]; ring

/-- Real `ε`-derivative of the regularized HOA logarithmic kernel. -/
theorem hasDerivAt_hoaLogKernel {T₀ ħ η : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) (hη : 0 < η) (ε : ℝ) :
    HasDerivAt (fun ε' : ℝ ↦ hoaLogKernel T₀ ħ ε' η)
      (-Complex.exp (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * ((T₀ / ħ : ℝ) : ℂ)) /
        ((ε : ℂ) + Complex.I * (η : ℂ))) ε := by
  have hzim : 0 < ((ε : ℂ) + Complex.I * (η : ℂ)).im := by simp [hη]
  have hz_deriv : HasDerivAt (fun ε' : ℝ ↦ (ε' : ℂ) + Complex.I * (η : ℂ)) 1 ε := by
    simpa using ((hasDerivAt_id ε).ofReal_comp).add_const (Complex.I * (η : ℂ))
  refine (((hasDerivAt_expIntegralE1_hoa hT₀ hħ hzim).scomp ε hz_deriv).congr_of_eventuallyEq
    (.of_forall fun ε' ↦ ?_)).congr_deriv (by simp)
  dsimp only [Function.comp_apply]
  rw [hoaLogKernel_eq_expIntegralE1 hT₀ hħ hη ε', hoa_arg_eq]

private lemma norm_complexExpIntegralSeries_tail_le {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖∑' n : ℕ, w ^ (n + k + 1) / (((n + k + 1 : ℕ) : ℂ) * ((n + k + 1).factorial : ℂ))‖ ≤
      Real.exp 1 * ‖w‖ ^ (k + 1) := by
  have hs := (hasSum_nat_add_iff' k).mpr (SiegelShidlovsky.hasSum_complexExpIntegralSeries w)
  have hexp1 : Real.exp 1 = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp [div_eq_mul_inv]
  have hfac : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) (Real.exp 1) := by
    have hsum := (Real.summable_pow_div_factorial 1).hasSum
    have heq : (fun n : ℕ ↦ (1 : ℝ) ^ n / (n.factorial : ℝ)) = fun n ↦ (n.factorial : ℝ)⁻¹ :=
      funext fun n ↦ by simp [one_div]
    rw [heq, ← hexp1] at hsum
    exact hsum
  have hexp : HasSum (fun n : ℕ ↦ ‖w‖ ^ (k + 1) * (n.factorial : ℝ)⁻¹)
      (‖w‖ ^ (k + 1) * Real.exp 1) := hfac.mul_left _
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖w ^ (n + k + 1) / (((n + k + 1 : ℕ) : ℂ) * ((n + k + 1).factorial : ℂ))‖) := by
    simpa [add_assoc] using hs.summable.norm
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  rw [mul_comm (Real.exp 1), ← hexp.tsum_eq]
  refine hsum_norm.tsum_le_tsum (fun n ↦ ?_) hexp.summable
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hpow : ‖w‖ ^ (n + k + 1) ≤ ‖w‖ ^ (k + 1) := by
    rw [show n + k + 1 = (k + 1) + n by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) _) (pow_le_one₀ (norm_nonneg w) hw)
  have hden : (n.factorial : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) * ((n + k + 1).factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ ((n + k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have h2 : (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) n.factorial]
  exact (div_le_div₀ (pow_nonneg (norm_nonneg w) _) hpow (Nat.cast_pos.mpr (Nat.factorial_pos n))
    hden).trans_eq (div_eq_mul_inv _ _)

private lemma expIntegralE1_hoa_decomp {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) {z : ℂ} (hz : z ≠ 0) :
    Complex.expIntegralE1 (-Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) =
      -Complex.log (-Complex.I * z) - (Real.eulerMascheroniConstant : ℂ) -
        (Real.log (T₀ / ħ) : ℂ) -
        SiegelShidlovsky.complexExpIntegralSeries (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) := by
  rw [Complex.expIntegralE1_apply, Complex.log_mul_ofReal (T₀ / ħ) (div_pos hT₀ hħ) (-Complex.I * z)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz),
    show -(-Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) = Complex.I * z * ((T₀ / ħ : ℝ) : ℂ) by ring]
  ring

/-- Quantitative `O(|ε + iη|)` small-argument bound for `hoaLogKernel`. -/
theorem hoaLogKernel_sub_log_bound {T₀ ħ η : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) (hη : 0 < η)
    {ε : ℝ} (hsmall : ‖(ε : ℂ) + Complex.I * (η : ℂ)‖ * (T₀ / ħ) ≤ 1) :
    ‖hoaLogKernel T₀ ħ ε η + Complex.log (-Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ))) +
        (Real.eulerMascheroniConstant : ℂ) + (Real.log (T₀ / ħ) : ℂ)‖ ≤
      Real.exp 1 * (T₀ / ħ) * ‖(ε : ℂ) + Complex.I * (η : ℂ)‖ := by
  let z := (ε : ℂ) + Complex.I * (η : ℂ)
  have hz : z ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp [z] at this; linarith
  rw [hoaLogKernel_eq_expIntegralE1 hT₀ hħ hη ε, hoa_arg_eq, expIntegralE1_hoa_decomp hT₀ hħ hz,
    show -Complex.log (-Complex.I * z) - (Real.eulerMascheroniConstant : ℂ) -
      (Real.log (T₀ / ħ) : ℂ) -
      SiegelShidlovsky.complexExpIntegralSeries (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) +
      Complex.log (-Complex.I * z) + (Real.eulerMascheroniConstant : ℂ) +
      (Real.log (T₀ / ħ) : ℂ) =
      -SiegelShidlovsky.complexExpIntegralSeries (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) by ring,
    norm_neg, SiegelShidlovsky.complexExpIntegralSeries_apply]
  have hwn : ‖Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)‖ = ‖z‖ * (T₀ / ħ) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hT₀ hħ).le]
  have hle := norm_complexExpIntegralSeries_tail_le (by rw [hwn]; exact hsmall) 0
  simpa [pow_one] using hle.trans_eq (by rw [hwn]; ring)

/-- Quantitative `O(|ε + iη|²)` expansion extracting the linear term `-i (ε + iη) (T₀ / ħ)`. -/
theorem hoaLogKernel_sub_linear_bound {T₀ ħ η : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) (hη : 0 < η)
    {ε : ℝ} (hsmall : ‖(ε : ℂ) + Complex.I * (η : ℂ)‖ * (T₀ / ħ) ≤ 1) :
    ‖hoaLogKernel T₀ ħ ε η - (-Complex.log (-Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ))) -
        (Real.eulerMascheroniConstant : ℂ) - (Real.log (T₀ / ħ) : ℂ) -
        Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * ((T₀ / ħ : ℝ) : ℂ))‖ ≤
      Real.exp 1 * (T₀ / ħ) ^ 2 * ‖(ε : ℂ) + Complex.I * (η : ℂ)‖ ^ 2 := by
  let z := (ε : ℂ) + Complex.I * (η : ℂ); let w := Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)
  have hz : z ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp [z] at this; linarith
  rw [hoaLogKernel_eq_expIntegralE1 hT₀ hħ hη ε, hoa_arg_eq, expIntegralE1_hoa_decomp hT₀ hħ hz,
    show -Complex.log (-Complex.I * z) - (Real.eulerMascheroniConstant : ℂ) -
      (Real.log (T₀ / ħ) : ℂ) - SiegelShidlovsky.complexExpIntegralSeries w -
      (-Complex.log (-Complex.I * z) - (Real.eulerMascheroniConstant : ℂ) -
        (Real.log (T₀ / ħ) : ℂ) - w) = -(SiegelShidlovsky.complexExpIntegralSeries w - w) by ring,
    norm_neg]
  have hs := (hasSum_nat_add_iff' 1).mpr (SiegelShidlovsky.hasSum_complexExpIntegralSeries w)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_one,
    Nat.factorial_one, mul_one, div_one] at hs
  have hwn : ‖w‖ = ‖z‖ * (T₀ / ħ) := by
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hT₀ hħ).le]
  rw [← hs.tsum_eq]
  simpa [add_assoc] using
    (norm_complexExpIntegralSeries_tail_le (by rw [hwn]; exact hsmall) 1).trans_eq
      (by rw [hwn]; ring)

/-- Small-argument logarithmic limit of `E₁(-i z T₀ / ħ)` (eq 2.60). -/
theorem tendsto_hoaLogKernel_add_log {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) :
    Tendsto (fun z : ℂ ↦ Complex.expIntegralE1 (-Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) +
        Complex.log (-Complex.I * z) + (Real.eulerMascheroniConstant : ℂ) +
        (Real.log (T₀ / ħ) : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ ↦ -Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun z : ℂ ↦
      -Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (Complex.tendsto_expIntegralE1_add_eulerMascheroni_add_log.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [Function.comp_apply]
  rw [Complex.log_mul_ofReal (T₀ / ħ) (div_pos hT₀ hħ)
    (-Complex.I * z) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz)]
  ring

/-- Small-argument `O(z)` asymptotic of `E₁(-i z T₀ / ħ) + log (-i z) + γ + log (T₀ / ħ)`. -/
theorem isBigO_hoaLogKernel_add_log {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) :
    (fun z : ℂ ↦ Complex.expIntegralE1 (-Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) +
        Complex.log (-Complex.I * z) + (Real.eulerMascheroniConstant : ℂ) +
        (Real.log (T₀ / ħ) : ℂ))
      =O[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ z := by
  refine IsBigO.of_bound (Real.exp 1 * (T₀ / ħ)) ?_
  have hball : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ ≤ ħ / T₀ :=
    ((continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const
      (by simp only [norm_zero]; exact div_pos hħ hT₀)
  filter_upwards [self_mem_nhdsWithin, hball] with z (hz : z ≠ 0) hz_le
  rw [expIntegralE1_hoa_decomp hT₀ hħ hz,
    show -Complex.log (-Complex.I * z) - (Real.eulerMascheroniConstant : ℂ) -
      (Real.log (T₀ / ħ) : ℂ) -
      SiegelShidlovsky.complexExpIntegralSeries (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) +
      Complex.log (-Complex.I * z) + (Real.eulerMascheroniConstant : ℂ) +
      (Real.log (T₀ / ħ) : ℂ) =
      -SiegelShidlovsky.complexExpIntegralSeries (Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)) by ring,
    norm_neg, SiegelShidlovsky.complexExpIntegralSeries_apply]
  have hwn : ‖Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)‖ = ‖z‖ * (T₀ / ħ) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hT₀ hħ).le]
  have hw1 : ‖Complex.I * z * ((T₀ / ħ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [hwn]; exact (mul_le_mul_of_nonneg_right hz_le (div_pos hT₀ hħ).le).trans_eq
      (by field_simp [hT₀.ne', hħ.ne'])
  simpa [pow_one] using (norm_complexExpIntegralSeries_tail_le hw1 0).trans_eq (by rw [hwn]; ring)

/-- As `η → 0⁺`, subtracting `-log (-i(ε + iη)) - γ - log(T₀/ħ)` leaves
`-complexExpIntegralSeries (i ε T₀ / ħ)`. -/
theorem tendsto_hoaLogKernel_add_log_nhdsGT_zero {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) (ε : ℝ) :
    Tendsto
      (fun η : ℝ ↦ hoaLogKernel T₀ ħ ε η +
        Complex.log (-Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ))) +
        (Real.eulerMascheroniConstant : ℂ) + (Real.log (T₀ / ħ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (-SiegelShidlovsky.complexExpIntegralSeries
        (Complex.I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)))) := by
  let g : ℝ → ℂ := fun η ↦ -SiegelShidlovsky.complexExpIntegralSeries
    (Complex.I * ((ε : ℂ) + Complex.I * (η : ℂ)) * ((T₀ / ħ : ℝ) : ℂ))
  have hcont : Continuous g :=
    (SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp (by fun_prop)).neg
  refine (by simpa [g] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto g (𝓝[>] 0) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  let z := (ε : ℂ) + Complex.I * (η : ℂ)
  have hz : z ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp [z] at this; linarith
  rw [hoaLogKernel_eq_expIntegralE1 hT₀ hħ hη ε, hoa_arg_eq, expIntegralE1_hoa_decomp hT₀ hħ hz]
  dsimp only [g, z]; ring

/-- The `η → 0⁺` regular remainder has purely imaginary linear part and `O(ε²)` real part. -/
theorem re_limit_hoaLogKernel_isBigO_sq {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) :
    (∀ ε : ℝ, (-Complex.I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)).re = 0) ∧
      (fun ε : ℝ ↦ (-SiegelShidlovsky.complexExpIntegralSeries
        (Complex.I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ))).re)
        =O[𝓝 0] fun ε : ℝ ↦ ε ^ 2 := by
  refine ⟨fun ε ↦ by simp, IsBigO.of_bound (Real.exp 1 * (T₀ / ħ) ^ 2) ?_⟩
  have hball : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ ħ / T₀ :=
    (continuous_abs.tendsto 0).eventually_le_const (by simp only [abs_zero]; exact div_pos hħ hT₀)
  filter_upwards [hball] with ε hε
  let w := Complex.I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)
  have hwn : ‖w‖ = |ε| * (T₀ / ħ) := by
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (div_pos hT₀ hħ).le]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]; exact (mul_le_mul_of_nonneg_right hε (div_pos hT₀ hħ).le).trans_eq
      (by field_simp [hT₀.ne', hħ.ne'])
  have hs := (hasSum_nat_add_iff' 1).mpr (SiegelShidlovsky.hasSum_complexExpIntegralSeries w)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_one,
    Nat.factorial_one, mul_one, div_one] at hs
  have hre : (-SiegelShidlovsky.complexExpIntegralSeries w).re =
      (-(SiegelShidlovsky.complexExpIntegralSeries w - w)).re := by simp [w]
  rw [Real.norm_eq_abs, hre]
  calc |(-(SiegelShidlovsky.complexExpIntegralSeries w - w)).re|
      ≤ ‖-(SiegelShidlovsky.complexExpIntegralSeries w - w)‖ := Complex.abs_re_le_norm _
    _ = ‖SiegelShidlovsky.complexExpIntegralSeries w - w‖ := norm_neg _
    _ ≤ Real.exp 1 * ‖w‖ ^ 2 := by
        rw [← hs.tsum_eq]
        simpa [add_assoc] using norm_complexExpIntegralSeries_tail_le hw1 1
    _ = Real.exp 1 * (T₀ / ħ) ^ 2 * ‖ε ^ 2‖ := by
        rw [hwn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε), mul_pow, sq_abs]; ring

end HOALogKernel

end Papers.arxiv_2608_02743
