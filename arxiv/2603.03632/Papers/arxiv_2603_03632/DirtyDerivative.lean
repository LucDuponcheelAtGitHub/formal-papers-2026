/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2603_03632.DynamicFilter

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Dirty-Derivative Velocity Estimator and Essential Error Bounds

Formalizes `Remark rem:dirty_derivative` of Section 3.1 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 476–482), establishing that on compact time intervals `[t₀, t₁]` where the closed-loop state
velocity `ẋ` is essentially bounded, the dirty-derivative estimator
`ρ'(t) = τ_d⁻¹ (x(t) - ρ(t))`, `x̂̇(t) = τ_d⁻¹ (x(t) - ρ(t))` (`τ_d > 0`) produces a strongly
measurable and essentially bounded estimation error `e(t) = x̂̇(t) - ẋ(t)` consistent with the
error model `\eqref{eq:error_model}`.

## Main declarations

* `Papers.arxiv_2603_03632.essSupNormOn`, `Papers.arxiv_2603_03632.essSupNormOn_nonneg`,
  `Papers.arxiv_2603_03632.ae_norm_le_essSupNormOn`: essential supremum norm
  `essSup_{t ∈ s} ‖e t‖`.
* `Papers.arxiv_2603_03632.dirtyDerivative`, `Papers.arxiv_2603_03632.IsDirtyDerivative`.
* `Papers.arxiv_2603_03632.dirtyDerivative_exp_sub_eq_integral`: exact variation-of-constants
  representation of `x(t) - ρ(t)`.
* `Papers.arxiv_2603_03632.dirtyDerivative_aestronglyMeasurable_error`,
  `Papers.arxiv_2603_03632.dirtyDerivative_ae_norm_error_le`,
  `Papers.arxiv_2603_03632.dirtyDerivative_eLpNorm_ne_top`,
  `Papers.arxiv_2603_03632.dirtyDerivative_essSupNormOn_le`: measurability and explicit `L^∞`
  error bound `essSup_{[t₀, t₁]} ‖e‖ ≤ τ_d⁻¹ ‖x(t₀) - ρ(t₀)‖ + 2 M_x`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 3.1,
  `rem:dirty_derivative` (lines 476–482).

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

section EssentialSupremum

/-- Essential supremum norm `essSup_{t ∈ s} ‖e t‖` of a trajectory error `e : ℝ → E` over a
measurable set `s : Set ℝ`. -/
noncomputable def essSupNormOn {E : Type*} [NormedAddCommGroup E] (e : ℝ → E) (s : Set ℝ) : ℝ :=
  (MeasureTheory.eLpNorm e ⊤ (volume.restrict s)).toReal

/-- Definitional expansion of `essSupNormOn`. -/
theorem essSupNormOn_def {E : Type*} [NormedAddCommGroup E] (e : ℝ → E) (s : Set ℝ) :
    essSupNormOn e s = (MeasureTheory.eLpNorm e ⊤ (volume.restrict s)).toReal := rfl

/-- Nonnegativity of `essSupNormOn`. -/
theorem essSupNormOn_nonneg {E : Type*} [NormedAddCommGroup E] (e : ℝ → E) (s : Set ℝ) :
    0 ≤ essSupNormOn e s :=
  ENNReal.toReal_nonneg

/-- Almost-everywhere pointwise norm bound `‖e t‖ ≤ essSupNormOn e s` on `s` whenever `e` is
a.e. strongly measurable and has finite `L^∞` seminorm on `s`. -/
theorem ae_norm_le_essSupNormOn {E : Type*} [NormedAddCommGroup E] {e : ℝ → E} {s : Set ℝ}
    (he_meas : AEStronglyMeasurable e (volume.restrict s))
    (he : MeasureTheory.eLpNorm e ⊤ (volume.restrict s) ≠ ⊤) :
    ∀ᵐ t ∂volume.restrict s, ‖e t‖ ≤ essSupNormOn e s := by
  have hae := MeasureTheory.ae_le_eLpNormEssSup (f := e) (μ := volume.restrict s)
  rw [← MeasureTheory.eLpNorm_exponent_top he_meas] at hae
  filter_upwards [hae] with t ht
  rw [← ofReal_norm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal he).mp ht

end EssentialSupremum

section DirtyDerivativeEstimator

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Dirty-derivative velocity estimate `x̂̇(t) := τ_d⁻¹ (x(t) - ρ(t))`
(`Remark rem:dirty_derivative`). -/
noncomputable def dirtyDerivative (νE : Seminorm ℝ (∀ i, E i)) (τd : ℝ)
    (x ρ : ℝ → WithNorm (∀ i, E i) νE) (t : ℝ) : ∀ i, E i :=
  τd⁻¹ • (x t - ρ t).val

/-- Definitional expansion of `dirtyDerivative`. -/
theorem dirtyDerivative_def (νE : Seminorm ℝ (∀ i, E i)) (τd : ℝ)
    (x ρ : ℝ → WithNorm (∀ i, E i) νE) (t : ℝ) :
    dirtyDerivative νE τd x ρ t = τd⁻¹ • (x t - ρ t).val := rfl

/-- Componentwise evaluation formula for `dirtyDerivative`. -/
@[simp, grind =]
theorem dirtyDerivative_apply (νE : Seminorm ℝ (∀ i, E i)) (τd : ℝ)
    (x ρ : ℝ → WithNorm (∀ i, E i) νE) (t : ℝ) (i : Fin N) :
    dirtyDerivative νE τd x ρ t i = τd⁻¹ • ((x t).val i - (ρ t).val i) := rfl

/-- Dirty-derivative filter equation `ρ'(t) = τ_d⁻¹ • (x(t) - ρ(t))` (`τ_d > 0`) for an
absolutely continuous state trajectory `x` on `[t₀, t₁]` (`Remark rem:dirty_derivative`). -/
def IsDirtyDerivative (νE : Seminorm ℝ (∀ i, E i))
    (τd t₀ t₁ : ℝ) (x ρ : ℝ → WithNorm (∀ i, E i) νE) : Prop :=
  0 < τd ∧ t₀ ≤ t₁ ∧
    AbsolutelyContinuousOnInterval x t₀ t₁ ∧
    AbsolutelyContinuousOnInterval ρ t₀ t₁ ∧
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt ρ (τd⁻¹ • (x t - ρ t)) t

/-- Definitional expansion of `IsDirtyDerivative`. -/
theorem isDirtyDerivative_def (νE : Seminorm ℝ (∀ i, E i))
    (τd t₀ t₁ : ℝ) (x ρ : ℝ → WithNorm (∀ i, E i) νE) :
    IsDirtyDerivative νE τd t₀ t₁ x ρ =
      (0 < τd ∧ t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval x t₀ t₁ ∧
        AbsolutelyContinuousOnInterval ρ t₀ t₁ ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt ρ (τd⁻¹ • (x t - ρ t)) t) := rfl

/-- Unfolding characterization of `IsDirtyDerivative`. -/
@[simp, grind =]
theorem isDirtyDerivative_iff {νE : Seminorm ℝ (∀ i, E i)}
    {τd t₀ t₁ : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE} :
    IsDirtyDerivative νE τd t₀ t₁ x ρ ↔
      0 < τd ∧ t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval x t₀ t₁ ∧
        AbsolutelyContinuousOnInterval ρ t₀ t₁ ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt ρ (τd⁻¹ • (x t - ρ t)) t := Iff.rfl

/-- Exact variation-of-constants identity for the dirty-derivative residual `x(t) - ρ(t)`:
`exp (t / τ_d) • (x(t) - ρ(t)) - exp (t₀ / τ_d) • (x(t₀) - ρ(t₀)) =
  ∫ σ in t₀..t, exp (σ / τ_d) • deriv x σ`. -/
theorem dirtyDerivative_exp_sub_eq_integral [∀ i, FiniteDimensional ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {τd t₀ t₁ : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE}
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    Real.exp (t / τd) • (x t - ρ t) - Real.exp (t₀ / τd) • (x t₀ - ρ t₀) =
      ∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ := by
  obtain ⟨_, ht₀₁, hx_ac, hρ_ac, hρ_ode⟩ := hdirty
  have hsub : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]
    exact Icc_subset_Icc_right ht.2
  have hφ_c1 : ContDiff ℝ 1 (fun σ : ℝ ↦ Real.exp (σ / τd)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const τd)
  have hφ_ac : AbsolutelyContinuousOnInterval (fun σ : ℝ ↦ Real.exp (σ / τd)) t₀ t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
      fun _ _ ↦ hφ_c1.contDiffAt
  have hdiff_ac : AbsolutelyContinuousOnInterval (fun σ : ℝ ↦ x σ - ρ σ) t₀ t :=
    (hx_ac.mono hsub).sub (hρ_ac.mono hsub)
  have hg_ac : AbsolutelyContinuousOnInterval
      (fun σ ↦ Real.exp (σ / τd) • (x σ - ρ σ)) t₀ t :=
    (hφ_ac.prodMk hdiff_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × WithNorm (∀ i, E i) νE ↦ p.1 • p.2)
      fun _ _ ↦ contDiff_smul.contDiffAt
  have hg_deriv : ∀ᵐ σ, σ ∈ uIoc t₀ t →
      HasDerivAt (fun s ↦ Real.exp (s / τd) • (x s - ρ s))
        (Real.exp (σ / τd) • deriv x σ) σ := by
    rw [uIoc_of_le ht.1]
    have hae_ρ := (ae_restrict_iff' measurableSet_Icc).mp hρ_ode
    have hae_x := hx_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    filter_upwards [hae_ρ, hae_x] with σ hσ_ρ hσ_x hmem
    have hmem1 : σ ∈ Icc t₀ t₁ := ⟨hmem.1.le, hmem.2.trans ht.2⟩
    have hσ_uicc : σ ∈ uIcc t₀ t₁ := (uIcc_of_le ht₀₁).symm ▸ hmem1
    have hφ_d : HasDerivAt (fun s : ℝ ↦ Real.exp (s / τd)) (Real.exp (σ / τd) * τd⁻¹) σ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id σ).mul_const τd⁻¹).exp
    have hdiff_d : HasDerivAt (fun s ↦ x s - ρ s) (deriv x σ - τd⁻¹ • (x σ - ρ σ)) σ :=
      (hσ_x hσ_uicc).hasDerivAt.sub (hσ_ρ hmem1)
    refine (hφ_d.smul hdiff_d).congr_deriv ?_
    rw [smul_sub, smul_smul, sub_add_cancel]
  exact (hg_ac.integral_eq_sub_of_ae_hasDerivAt hg_deriv).symm

/-- **Measurability of the dirty-derivative estimation error (`Remark rem:dirty_derivative`)**:
under `IsDirtyDerivative`, `e(t) = x̂̇(t) - ẋ(t)` is a.e. strongly measurable on `[t₀, t₁]`. -/
theorem dirtyDerivative_aestronglyMeasurable_error [∀ i, FiniteDimensional ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {τd t₀ t₁ : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE}
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) :
    AEStronglyMeasurable (estimationError νE x (dirtyDerivative νE τd x ρ))
      (volume.restrict (Icc t₀ t₁)) := by
  obtain ⟨_, ht₀₁, hx_ac, hρ_ac, _⟩ := hdirty
  have heq : estimationError νE x (dirtyDerivative νE τd x ρ) =
      fun t ↦ τd⁻¹ • (x t - ρ t) - deriv x t := by
    ext t i
    simp [estimationError_apply, dirtyDerivative_apply]
  rw [heq]
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := (uIcc_of_le ht₀₁).symm ▸ hx_ac.continuousOn
  have hρ_cont : ContinuousOn ρ (Icc t₀ t₁) := (uIcc_of_le ht₀₁).symm ▸ hρ_ac.continuousOn
  have hdiff_meas : AEStronglyMeasurable (fun t ↦ τd⁻¹ • (x t - ρ t))
      (volume.restrict (Icc t₀ t₁)) :=
    (ContinuousOn.const_smul (hx_cont.sub hρ_cont) τd⁻¹).aestronglyMeasurable measurableSet_Icc
  have hderiv_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Icc t₀ t₁)) := by
    have hμ : volume.restrict (Icc t₀ t₁) = volume.restrict (Ioc t₀ t₁) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hμ]
    exact hx_ac.intervalIntegrable_deriv_of_finiteDimensional.1.aestronglyMeasurable
  exact hdiff_meas.sub hderiv_meas

/-- **Essential boundedness of the dirty-derivative error (`Remark rem:dirty_derivative`)**:
if `‖ẋ(t)‖ ≤ M_x` a.e. on `[t₀, t₁]` (with `0 ≤ M_x`), then for a.e. `t ∈ [t₀, t₁]`,
`‖e(t)‖ ≤ τ_d⁻¹ * ‖x(t₀) - ρ(t₀)‖ + 2 * M_x`, so `e ∈ L^∞([t₀, t₁])`. -/
theorem dirtyDerivative_ae_norm_error_le [∀ i, FiniteDimensional ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {τd t₀ t₁ M_x : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE}
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) (hMx : 0 ≤ M_x)
    (hderiv_bd : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖deriv x t‖ ≤ M_x) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ‖estimationError νE x (dirtyDerivative νE τd x ρ) t‖ ≤
        τd⁻¹ * ‖x t₀ - ρ t₀‖ + 2 * M_x := by
  have hτd : 0 < τd := hdirty.1
  have ht₀₁ : t₀ ≤ t₁ := hdirty.2.1
  have hx_ac : AbsolutelyContinuousOnInterval x t₀ t₁ := hdirty.2.2.1
  have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖x t - ρ t‖ ≤ ‖x t₀ - ρ t₀‖ + τd * M_x := by
    intro t ht
    have heq := dirtyDerivative_exp_sub_eq_integral hdirty ht
    have hsol : x t - ρ t = Real.exp (-((t - t₀) / τd)) • (x t₀ - ρ t₀) +
        Real.exp (-t / τd) • ∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ := by
      have h1 : Real.exp (t / τd) • (x t - ρ t) =
          Real.exp (t₀ / τd) • (x t₀ - ρ t₀) +
            ∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ :=
        eq_add_of_sub_eq' heq
      have h2 := congrArg (fun v : WithNorm (∀ i, E i) νE ↦ Real.exp (-t / τd) • v) h1
      rw [smul_smul, ← Real.exp_add, show -t / τd + t / τd = 0 by ring, Real.exp_zero, one_smul,
        smul_add, smul_smul, ← Real.exp_add, show -t / τd + t₀ / τd = -((t - t₀) / τd) by ring]
        at h2
      exact h2
    have hsub : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]
      exact Icc_subset_Icc_right ht.2
    have hx_int : IntervalIntegrable (deriv x) volume t₀ t :=
      hx_ac.intervalIntegrable_deriv_of_finiteDimensional.mono_set hsub
    have hφ_cont : Continuous (fun σ : ℝ ↦ Real.exp (σ / τd)) :=
      (Real.contDiff_exp (n := 1)).continuous.comp (continuous_id.div_const τd)
    have hexp_deriv_int : IntervalIntegrable (fun σ ↦ Real.exp (σ / τd) • deriv x σ)
        volume t₀ t :=
      hx_int.continuousOn_smul hφ_cont.continuousOn
    have hbound_int : IntervalIntegrable (fun σ ↦ Real.exp (σ / τd) * M_x) volume t₀ t :=
      Continuous.intervalIntegrable (by fun_prop) t₀ t
    have hae_sub : ∀ᵐ σ ∂volume.restrict (Icc t₀ t), ‖deriv x σ‖ ≤ M_x :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_bd
    have hint_norm : ‖∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ‖ ≤
        ∫ σ in t₀..t, Real.exp (σ / τd) * M_x := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      exact intervalIntegral.integral_mono_ae_restrict ht.1 hexp_deriv_int.norm hbound_int
        (hae_sub.mono fun σ hσ ↦ by
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left hσ (Real.exp_pos _).le)
    have hexp_int_le : Real.exp (-t / τd) * ∫ σ in t₀..t, Real.exp (σ / τd) * M_x ≤ τd * M_x := by
      rw [← intervalIntegral.integral_const_mul]
      have heq_kern : ∫ σ in t₀..t, Real.exp (-t / τd) * (Real.exp (σ / τd) * M_x) =
          (∫ σ in t₀..t, Real.exp (-τd⁻¹ * (t - σ))) * M_x := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heq_kern]
      have hkern_le : ∫ σ in t₀..t, Real.exp (-τd⁻¹ * (t - σ)) ≤ 1 / τd⁻¹ :=
        intervalIntegral_exp_neg_mul_sub_le (inv_pos.mpr hτd)
      rw [one_div, inv_inv] at hkern_le
      exact mul_le_mul_of_nonneg_right hkern_le hMx
    have hexp_init_le : Real.exp (-((t - t₀) / τd)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (sub_nonneg.mpr ht.1) hτd.le
    calc ‖x t - ρ t‖
      _ ≤ ‖Real.exp (-((t - t₀) / τd)) • (x t₀ - ρ t₀)‖ +
            ‖Real.exp (-t / τd) • ∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ‖ := by
          rw [hsol]
          exact norm_add_le _ _
      _ = Real.exp (-((t - t₀) / τd)) * ‖x t₀ - ρ t₀‖ +
            Real.exp (-t / τd) * ‖∫ σ in t₀..t, Real.exp (σ / τd) • deriv x σ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ 1 * ‖x t₀ - ρ t₀‖ +
            Real.exp (-t / τd) * ∫ σ in t₀..t, Real.exp (σ / τd) * M_x :=
          add_le_add
            (mul_le_mul_of_nonneg_right hexp_init_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hint_norm (Real.exp_pos _).le)
      _ ≤ ‖x t₀ - ρ t₀‖ + τd * M_x := by
          rw [one_mul]
          exact add_le_add le_rfl hexp_int_le
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_bd] with t hdt ht
  have he_eq : estimationError νE x (dirtyDerivative νE τd x ρ) t =
      τd⁻¹ • (x t - ρ t) - deriv x t := by
    ext i
    simp [estimationError_apply, dirtyDerivative_apply]
  rw [he_eq]
  calc ‖τd⁻¹ • (x t - ρ t) - deriv x t‖
    _ ≤ ‖τd⁻¹ • (x t - ρ t)‖ + ‖deriv x t‖ := norm_sub_le _ _
    _ = τd⁻¹ * ‖x t - ρ t‖ + ‖deriv x t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτd.le)]
    _ ≤ τd⁻¹ * (‖x t₀ - ρ t₀‖ + τd * M_x) + M_x :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hdiff_le t ht) (inv_nonneg.mpr hτd.le))
          (hdt ht)
    _ = τd⁻¹ * ‖x t₀ - ρ t₀‖ + 2 * M_x := by
        field_simp [hτd.ne']
        ring

/-- Finiteness of the `L^∞([t₀, t₁])` seminorm of the dirty-derivative estimation error
(`Remark rem:dirty_derivative`). -/
theorem dirtyDerivative_eLpNorm_ne_top [∀ i, FiniteDimensional ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {τd t₀ t₁ M_x : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE}
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) (hMx : 0 ≤ M_x)
    (hderiv_bd : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖deriv x t‖ ≤ M_x) :
    MeasureTheory.eLpNorm (estimationError νE x (dirtyDerivative νE τd x ρ)) ⊤
      (volume.restrict (Icc t₀ t₁)) ≠ ⊤ := by
  rw [MeasureTheory.eLpNorm_exponent_top (dirtyDerivative_aestronglyMeasurable_error hdirty)]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (MeasureTheory.eLpNormEssSup_le_of_ae_bound
      (dirtyDerivative_ae_norm_error_le hdirty hMx hderiv_bd))

/-- **Essential supremum bound for the dirty-derivative error (`Remark rem:dirty_derivative`)**:
`essSupNormOn (estimationError νE x (dirtyDerivative νE τd x ρ)) (Icc t₀ t₁)` is bounded by
`τ_d⁻¹ * ‖x t₀ - ρ t₀‖ + 2 * M_x`. -/
theorem dirtyDerivative_essSupNormOn_le [∀ i, FiniteDimensional ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {τd t₀ t₁ M_x : ℝ} {x ρ : ℝ → WithNorm (∀ i, E i) νE}
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) (hMx : 0 ≤ M_x)
    (hderiv_bd : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖deriv x t‖ ≤ M_x) :
    essSupNormOn (estimationError νE x (dirtyDerivative νE τd x ρ)) (Icc t₀ t₁) ≤
      τd⁻¹ * ‖x t₀ - ρ t₀‖ + 2 * M_x := by
  have hC_nn : 0 ≤ τd⁻¹ * ‖x t₀ - ρ t₀‖ + 2 * M_x := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hdirty.1.le) (norm_nonneg _))
    (mul_nonneg zero_le_two hMx)
  rw [essSupNormOn_def,
    MeasureTheory.eLpNorm_exponent_top (dirtyDerivative_aestronglyMeasurable_error hdirty)]
  exact ENNReal.toReal_le_of_le_ofReal hC_nn
    (MeasureTheory.eLpNormEssSup_le_of_ae_bound
      (dirtyDerivative_ae_norm_error_le hdirty hMx hderiv_bd))

end DirtyDerivativeEstimator

end Papers.arxiv_2603_03632
