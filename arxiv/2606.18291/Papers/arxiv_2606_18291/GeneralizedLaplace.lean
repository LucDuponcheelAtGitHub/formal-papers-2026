module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18291.GeneralizedDerivative
public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Generalized Laplace Transform and Operational Properties

Formalizes the generalized Laplace kernel conditions, deformed time scale $x(t) = \int_0^t
T(\omega, \alpha)^{-1}\,d\omega$ and its inverse $u = x^{-1}$, the eigenfunction
$E_\alpha(c, t) = \exp(c\,x(t))$, the generalized Laplace transform $\mathcal{L}_T^\alpha[f](s)$,
its change-of-variables bridge to the classical Laplace transform, and the derivative transform rule
for locally absolutely continuous functions.

## Main declarations

* `IsGenLaplaceKernel`: standing kernel assumptions (continuity and positivity on $(0, \infty)$,
  integrability of $1/T(\cdot, \alpha)$ near $0$, divergence of $\int_0^\infty T(\omega,
  \alpha)^{-1}\,d\omega = \infty$), instantiated for the constant kernel $1$ and Khalil kernel
  $\omega^{1 - \alpha}$.
* `genTimeScale`, `genTimeScaleInv`, `genEigenfunc`, `genEigenfuncℂ`: deformed time scale $x(t)$,
  its positive-ray inverse $u(r)$, and generalized eigenfunction $E_\alpha(c, t)$.
* `HasGenLaplace`, `genLaplace`, `HasGenLaplaceReal`, `genLaplaceReal`: complex and real
  generalized Laplace transforms $\mathcal{L}_T^\alpha[f](s)$ and existence predicates.
* `genLaplace_linear_comb`, `genLaplace_eigenfunc_mul`, `genLaplace_eq_laplaceTransform`,
  `genLaplace_comp_genTimeScale`, `genLaplace_const_one`, `genLaplace_genEigenfunc`,
  `genLaplace_genDerivWithin`: linearity, exponential shift, change-of-variables reduction to the
  classical Laplace transform, elementary evaluations, and derivative transform rule.
* `eqOn_of_genLaplaceReal_eq`, `eqOn_of_genLaplace_eq`: Lerch uniqueness for $\mathcal{L}_T^\alpha$.

## Source correspondence

Corresponds to Section 2 of Lopez, Carmenate, and Correa-Morris,
*A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics*, `arXiv:2606.18291`:
* Standing assumptions & eigenfunction (`main.tex` lines 185–227): `IsGenLaplaceKernel`,
  `genTimeScale`, `genTimeScaleInv`, `genEigenfunc`, `genEigenfuncℂ`,
  `hasGenDerivWithinAt_genEigenfunc`, `HasGenLaplace`, `genLaplace`.
* `\label{p:propL}` (1)–(2): `hasGenLaplace_linear_comb`, `genLaplace_linear_comb`,
  `hasGenLaplace_eigenfunc_mul_iff`, `genLaplace_eigenfunc_mul`.
* `\label{t:cv}`: `hasGenLaplace_iff_integrableOn_laplace`, `genLaplace_eq_laplaceTransform`,
  `genLaplaceReal_eq_realLaplaceTransform`.
* `\label{c:cv}`: `hasGenLaplace_comp_genTimeScale_iff`, `genLaplace_comp_genTimeScale`.
* `\label{t:LG}`: `genLaplace_genDerivWithin`, `genLaplaceReal_genDerivWithin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Kernel Hypotheses and Deformed Time Scale -/

section KernelAndTimeScale

/-- Standing hypotheses on a generalized Laplace kernel `T` at order `α`: `ω ↦ T ω α` is
continuous and strictly positive on `(0, ∞)`, `ω ↦ (T ω α)⁻¹` is integrable near `0`, and
`∫_0^t (T ω α)⁻¹ dω → ∞` as `t → ∞`. -/
structure IsGenLaplaceKernel (T : ℝ → ℝ → ℝ) (α : ℝ) : Prop where
  /-- Continuity on `(0, ∞)`. -/
  continuousOn_pos : ContinuousOn (fun ω ↦ T ω α) (Ioi 0)
  /-- Positivity on `(0, ∞)`. -/
  pos_on_Ioi : ∀ ω ∈ Ioi (0 : ℝ), 0 < T ω α
  /-- Local integrability of `1 / T(·, α)` at `0⁺`. -/
  integrableOn_zero_nhds : ∃ ε > 0, IntegrableOn (fun ω ↦ (T ω α)⁻¹) (Ioc 0 ε)
  /-- Divergence of the total deformed time `∫_0^∞ (T ω α)⁻¹ dω = ∞`. -/
  tendsto_integral_atTop :
    Tendsto (fun t ↦ ∫ ω in (0 : ℝ)..t, (T ω α)⁻¹) atTop atTop

/-- The deformed time scale `x(t) = ∫_0^t (T ω α)⁻¹ dω`. -/
noncomputable def genTimeScale (T : ℝ → ℝ → ℝ) (α t : ℝ) : ℝ :=
  ∫ ω in (0 : ℝ)..t, (T ω α)⁻¹

/-- Definitional unfolding lemma for `genTimeScale`. -/
theorem genTimeScale_def (T : ℝ → ℝ → ℝ) (α : ℝ) :
    genTimeScale T α = fun t ↦ ∫ ω in (0 : ℝ)..t, (T ω α)⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `genTimeScale`. -/
@[grind =]
theorem genTimeScale_apply (T : ℝ → ℝ → ℝ) (α t : ℝ) :
    genTimeScale T α t = ∫ ω in (0 : ℝ)..t, (T ω α)⁻¹ := by
  rfl

/-- At `t = 0`, the deformed time scale vanishes: `x(0) = 0`. -/
@[simp]
theorem genTimeScale_zero (T : ℝ → ℝ → ℝ) (α : ℝ) :
    genTimeScale T α 0 = 0 := by
  simp [genTimeScale_apply]

/-- For a valid generalized Laplace kernel, `(T · α)⁻¹` is interval-integrable on `[0, t]` for
every `t ≥ 0`. -/
theorem IsGenLaplaceKernel.intervalIntegrable_inv {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume 0 t := by
  obtain ⟨ε, hε, hintε⟩ := hK.integrableOn_zero_nhds
  by_cases hle : t ≤ ε
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hintε.mono_set (Ioc_subset_Ioc_right hle)
  · have het : ε ≤ t := le_of_not_ge hle
    have h0ε : IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume 0 ε :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mpr hintε
    have hcont : ContinuousOn (fun ω ↦ (T ω α)⁻¹) (uIcc ε t) := by
      rw [uIcc_of_le het]
      refine (hK.continuousOn_pos.mono ?_).inv₀ ?_
      · intro ω hω; exact lt_of_lt_of_le hε hω.1
      · intro ω hω; exact (hK.pos_on_Ioi ω (lt_of_lt_of_le hε hω.1)).ne'
    exact h0ε.trans hcont.intervalIntegrable

/-- The integrand `(T · α)⁻¹` is interval-integrable on `[a, b]` for all `0 ≤ a` and `0 ≤ b`. -/
theorem IsGenLaplaceKernel.intervalIntegrable_inv_of_nonneg {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hK : IsGenLaplaceKernel T α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume a b :=
  (hK.intervalIntegrable_inv ha).symm.trans (hK.intervalIntegrable_inv hb)

/-- On `[0, ∞)`, `genTimeScale T α` is nonnegative. -/
theorem IsGenLaplaceKernel.genTimeScale_nonneg {T : ℝ → ℝ → ℝ} {α t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 ≤ t) :
    0 ≤ genTimeScale T α t := by
  rw [genTimeScale_apply, intervalIntegral.integral_of_le ht]
  exact setIntegral_nonneg measurableSet_Ioc fun ω hω ↦
    (inv_pos.mpr (hK.pos_on_Ioi ω hω.1)).le

/-- `genTimeScale T α` is continuous on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.continuousOn_genTimeScale {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    ContinuousOn (genTimeScale T α) (Ici 0) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume 0 (t + 1) :=
    hK.intervalIntegrable_inv hb
  have hac : AbsolutelyContinuousOnInterval (genTimeScale T α) 0 (t + 1) := by
    have h0mem : (0 : ℝ) ∈ uIcc 0 (t + 1) := left_mem_uIcc
    simpa only [genTimeScale_def] using
      hint.absolutelyContinuousOnInterval_intervalIntegral' h0mem
  have hcont_uIcc : ContinuousOn (genTimeScale T α) (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le hb] using hac.continuousOn
  by_cases ht0 : t = 0
  · subst ht0
    have hmem : Icc (0 : ℝ) (0 + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by simp,
        fun x hx ↦ ⟨hx.2, by linarith [mem_Iio.mp hx.1]⟩⟩
    exact (hcont_uIcc 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin hmem
  · have htpos : 0 < t := lt_of_le_of_ne (mem_Ici.mp ht) (Ne.symm ht0)
    have hnhds : Icc 0 (t + 1) ∈ 𝓝 t := Icc_mem_nhds htpos (by linarith)
    exact ((hcont_uIcc t ⟨htpos.le, by linarith⟩).continuousAt hnhds).continuousWithinAt

/-- At every `t > 0`, `genTimeScale T α` has derivative `(T t α)⁻¹`. -/
theorem IsGenLaplaceKernel.hasDerivAt_genTimeScale {T : ℝ → ℝ → ℝ} {α t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 < t) :
    HasDerivAt (genTimeScale T α) (T t α)⁻¹ t := by
  have hint : IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume 0 t :=
    hK.intervalIntegrable_inv ht.le
  have hcont : ContinuousOn (fun ω ↦ (T ω α)⁻¹) (Ioi 0) :=
    hK.continuousOn_pos.inv₀ fun ω hω ↦ (hK.pos_on_Ioi ω hω).ne'
  have hmeas : StronglyMeasurableAtFilter (fun ω ↦ (T ω α)⁻¹) (𝓝 t) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hcontAt : ContinuousAt (fun ω ↦ (T ω α)⁻¹) t :=
    (hcont t ht).continuousAt (isOpen_Ioi.mem_nhds ht)
  simpa only [genTimeScale_def] using
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- `genTimeScale T α` is strictly increasing on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.strictMonoOn_genTimeScale {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    StrictMonoOn (genTimeScale T α) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht1 : 0 ≤ t₁ := mem_Ici.mp ht₁
  have ht2 : 0 ≤ t₂ := mem_Ici.mp ht₂
  have hdiff : genTimeScale T α t₂ - genTimeScale T α t₁ =
      ∫ ω in t₁..t₂, (T ω α)⁻¹ := by
    simp only [genTimeScale_apply]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hK.intervalIntegrable_inv ht1)
      (hK.intervalIntegrable_inv_of_nonneg ht1 ht2)
    linarith
  have hpos_int : 0 < ∫ ω in t₁..t₂, (T ω α)⁻¹ := by
    let m := (t₁ + t₂) / 2
    have hm1 : t₁ < m := by dsimp [m]; linarith
    have hm2 : m < t₂ := by dsimp [m]; linarith
    have hm_pos : 0 < m := by linarith
    have hint1 : IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume t₁ m :=
      hK.intervalIntegrable_inv_of_nonneg ht1 hm_pos.le
    have hint2 : IntervalIntegrable (fun ω ↦ (T ω α)⁻¹) volume m t₂ :=
      hK.intervalIntegrable_inv_of_nonneg hm_pos.le ht2
    have hsplit : ∫ ω in t₁..t₂, (T ω α)⁻¹ =
        (∫ ω in t₁..m, (T ω α)⁻¹) + ∫ ω in m..t₂, (T ω α)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hnn1 : 0 ≤ ∫ ω in t₁..m, (T ω α)⁻¹ := by
      rw [intervalIntegral.integral_of_le hm1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun ω hω ↦
        (inv_pos.mpr (hK.pos_on_Ioi ω (ht1.trans_lt hω.1))).le
    have hpos2 : 0 < ∫ ω in m..t₂, (T ω α)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint2
        (fun ω hω ↦ inv_pos.mpr (hK.pos_on_Ioi ω (hm_pos.trans hω.1))) hm2
    linarith
  linarith

/-- For `t > 0`, `genTimeScale T α t > 0`. -/
theorem IsGenLaplaceKernel.genTimeScale_pos {T : ℝ → ℝ → ℝ} {α t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 < t) :
    0 < genTimeScale T α t := by
  simpa only [genTimeScale_zero] using hK.strictMonoOn_genTimeScale (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr ht.le) ht

/-- `genTimeScale T α` tends to `+∞` at `+∞`. -/
theorem IsGenLaplaceKernel.tendsto_genTimeScale_atTop {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    Tendsto (genTimeScale T α) atTop atTop :=
  hK.tendsto_integral_atTop

/-- `genTimeScale T α` is a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem IsGenLaplaceKernel.bijOn_genTimeScale_Ici {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    BijOn (genTimeScale T α) (Ici 0) (Ici 0) := by
  refine ⟨fun t ht ↦ hK.genTimeScale_nonneg (mem_Ici.mp ht),
    hK.strictMonoOn_genTimeScale.injOn, fun r hr ↦ ?_⟩
  have hcont : ContinuousOn (genTimeScale T α) (Ici 0) := hK.continuousOn_genTimeScale
  have hiv := intermediate_value_Ici (a := (0 : ℝ)) hcont hK.tendsto_genTimeScale_atTop
  rw [genTimeScale_zero] at hiv
  exact hiv (mem_Ici.mp hr)

/-- `genTimeScale T α` is a bijection from `(0, ∞)` onto `(0, ∞)`. -/
theorem IsGenLaplaceKernel.bijOn_genTimeScale_Ioi {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    BijOn (genTimeScale T α) (Ioi 0) (Ioi 0) := by
  refine ⟨fun t ht ↦ hK.genTimeScale_pos (mem_Ioi.mp ht),
    hK.strictMonoOn_genTimeScale.injOn.mono Ioi_subset_Ici_self, fun r hr ↦ ?_⟩
  obtain ⟨t, htIci, htr⟩ := hK.bijOn_genTimeScale_Ici.surjOn (Ioi_subset_Ici_self hr)
  refine ⟨t, lt_of_le_of_ne (mem_Ici.mp htIci) ?_, htr⟩
  rintro rfl
  rw [genTimeScale_zero] at htr
  exact (mem_Ioi.mp hr).ne htr

/-- The inverse time-scale function `u = x⁻¹` on `[0, ∞)`, returning `0` on `(-∞, 0)`. -/
noncomputable def genTimeScaleInv (T : ℝ → ℝ → ℝ) (α r : ℝ) : ℝ := by
  classical
  exact if 0 ≤ r then Function.invFunOn (genTimeScale T α) (Ici 0) r else 0

/-- Definitional unfolding lemma for `genTimeScaleInv`. -/
theorem genTimeScaleInv_def (T : ℝ → ℝ → ℝ) (α r : ℝ) :
    genTimeScaleInv T α r =
      if 0 ≤ r then Function.invFunOn (genTimeScale T α) (Ici 0) r else 0 := by
  rfl

/-- `genTimeScaleInv` on `[0, ∞)` lands in `[0, ∞)`. -/
theorem IsGenLaplaceKernel.genTimeScaleInv_mem_Ici {T : ℝ → ℝ → ℝ} {α r : ℝ}
    (hK : IsGenLaplaceKernel T α) (hr : 0 ≤ r) :
    0 ≤ genTimeScaleInv T α r := by
  rw [genTimeScaleInv_def, ite_eq_left hr]
  have hmem : r ∈ genTimeScale T α '' Ici 0 :=
    hK.bijOn_genTimeScale_Ici.surjOn (mem_Ici.mpr hr)
  exact Function.invFunOn_mem hmem

/-- Right inverse property `genTimeScale T α (genTimeScaleInv T α r) = r` for `r ≥ 0`. -/
@[simp]
theorem IsGenLaplaceKernel.genTimeScale_genTimeScaleInv {T : ℝ → ℝ → ℝ} {α r : ℝ}
    (hK : IsGenLaplaceKernel T α) (hr : 0 ≤ r) :
    genTimeScale T α (genTimeScaleInv T α r) = r := by
  rw [genTimeScaleInv_def, ite_eq_left hr]
  have hmem : r ∈ genTimeScale T α '' Ici 0 :=
    hK.bijOn_genTimeScale_Ici.surjOn (mem_Ici.mpr hr)
  exact Function.invFunOn_eq hmem

/-- Left inverse property `genTimeScaleInv T α (genTimeScale T α t) = t` for `t ≥ 0`. -/
@[simp]
theorem IsGenLaplaceKernel.genTimeScaleInv_genTimeScale {T : ℝ → ℝ → ℝ} {α t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 ≤ t) :
    genTimeScaleInv T α (genTimeScale T α t) = t := by
  have hx : 0 ≤ genTimeScale T α t := hK.genTimeScale_nonneg ht
  rw [genTimeScaleInv_def, ite_eq_left hx]
  exact hK.strictMonoOn_genTimeScale.injOn.leftInvOn_invFunOn (mem_Ici.mpr ht)

/-- At `r = 0`, `genTimeScaleInv T α 0 = 0`. -/
@[simp]
theorem IsGenLaplaceKernel.genTimeScaleInv_zero {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    genTimeScaleInv T α 0 = 0 := by
  simpa only [genTimeScale_zero] using hK.genTimeScaleInv_genTimeScale le_rfl

/-- For `r > 0`, `genTimeScaleInv T α r > 0`. -/
theorem IsGenLaplaceKernel.genTimeScaleInv_pos {T : ℝ → ℝ → ℝ} {α r : ℝ}
    (hK : IsGenLaplaceKernel T α) (hr : 0 < r) :
    0 < genTimeScaleInv T α r := by
  refine lt_of_le_of_ne (hK.genTimeScaleInv_mem_Ici hr.le) ?_
  intro h0
  have heq := hK.genTimeScale_genTimeScaleInv hr.le
  rw [← h0, genTimeScale_zero] at heq
  exact hr.ne heq

/-- `genTimeScaleInv T α` is strictly increasing on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.strictMonoOn_genTimeScaleInv {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    StrictMonoOn (genTimeScaleInv T α) (Ici 0) := by
  intro r₁ hr1 r₂ hr2 hlt
  by_contra! hle
  have hmono := hK.strictMonoOn_genTimeScale.monotoneOn
    (hK.genTimeScaleInv_mem_Ici hr2) (hK.genTimeScaleInv_mem_Ici hr1) hle
  rw [hK.genTimeScale_genTimeScaleInv hr2, hK.genTimeScale_genTimeScaleInv hr1] at hmono
  exact not_le_of_gt hlt hmono

/-- `genTimeScaleInv T α` is continuous on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.continuousOn_genTimeScaleInv {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) :
    ContinuousOn (genTimeScaleInv T α) (Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hrpos
  · have hsurj : SurjOn (genTimeScaleInv T α) (Ici 0) (Ioi (genTimeScaleInv T α 0)) := by
      rw [hK.genTimeScaleInv_zero]
      intro t ht
      exact ⟨genTimeScale T α t, mem_Ici.mpr (hK.genTimeScale_nonneg (mem_Ioi.mp ht).le),
        hK.genTimeScaleInv_genTimeScale (mem_Ioi.mp ht).le⟩
    exact hK.strictMonoOn_genTimeScaleInv.continuousWithinAt_right_of_surjOn
      self_mem_nhdsWithin hsurj
  · have himg : Ici (0 : ℝ) ⊆ genTimeScaleInv T α '' Ici 0 := by
      intro t ht
      exact ⟨genTimeScale T α t, mem_Ici.mpr (hK.genTimeScale_nonneg (mem_Ici.mp ht)),
        hK.genTimeScaleInv_genTimeScale (mem_Ici.mp ht)⟩
    have hcontAt : ContinuousAt (genTimeScaleInv T α) r :=
      hK.strictMonoOn_genTimeScaleInv.continuousAt_of_image_mem_nhds
        (Ici_mem_nhds hrpos)
        (Filter.mem_of_superset (Ici_mem_nhds (hK.genTimeScaleInv_pos hrpos)) himg)
    exact hcontAt.continuousWithinAt

/-- At every `r > 0`, `genTimeScaleInv T α` has derivative `T (genTimeScaleInv T α r) α`. -/
theorem IsGenLaplaceKernel.hasDerivAt_genTimeScaleInv {T : ℝ → ℝ → ℝ} {α r : ℝ}
    (hK : IsGenLaplaceKernel T α) (hr : 0 < r) :
    HasDerivAt (genTimeScaleInv T α) (T (genTimeScaleInv T α r) α) r := by
  set u := genTimeScaleInv T α r
  have hu_pos : 0 < u := hK.genTimeScaleInv_pos hr
  have hT_pos : 0 < T u α := hK.pos_on_Ioi u hu_pos
  have hf : HasDerivAt (genTimeScale T α) (T u α)⁻¹ u := hK.hasDerivAt_genTimeScale hu_pos
  have hf_inv : ((T u α)⁻¹) ≠ 0 := (inv_pos.mpr hT_pos).ne'
  have hcont : ContinuousAt (genTimeScaleInv T α) r :=
    (hK.continuousOn_genTimeScaleInv r hr.le).continuousAt (Ici_mem_nhds hr)
  have hleft : ∀ᶠ y in 𝓝 r, genTimeScale T α (genTimeScaleInv T α y) = y := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact hK.genTimeScale_genTimeScaleInv (le_of_lt hy)
  have hderiv := hf.of_local_left_inverse hcont hf_inv hleft
  simpa only [inv_inv] using hderiv

/-- Concrete instance: the constant kernel `T _ _ = 1` satisfies `IsGenLaplaceKernel`. -/
theorem isGenLaplaceKernel_const_one (α : ℝ) :
    IsGenLaplaceKernel (fun _ _ ↦ 1) α where
  continuousOn_pos := continuousOn_const
  pos_on_Ioi := fun _ _ ↦ zero_lt_one
  integrableOn_zero_nhds := ⟨1, zero_lt_one, by simp⟩
  tendsto_integral_atTop := by
    simp only [inv_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact tendsto_id

/-- Concrete instance: the Khalil conformable kernel `T ω α = ω ^ (1 - α)` satisfies
`IsGenLaplaceKernel` for every `0 < α`. -/
theorem isGenLaplaceKernel_khalil {α : ℝ} (hα0 : 0 < α) :
    IsGenLaplaceKernel (fun ω a ↦ ω ^ (1 - a)) α where
  continuousOn_pos := ContinuousOn.rpow continuousOn_id continuousOn_const fun ω hω ↦
    Or.inl (mem_Ioi.mp hω).ne'
  pos_on_Ioi := fun ω hω ↦ Real.rpow_pos_of_pos hω _
  integrableOn_zero_nhds := by
    refine ⟨1, zero_lt_one, ?_⟩
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hint : IntervalIntegrable (fun ω : ℝ ↦ ω ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint ⊢
    refine hint.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [← Real.rpow_neg hω.1.le, show -(1 - α) = α - 1 by ring]
  tendsto_integral_atTop := by
    have h_eq : ∀ t : ℝ, 0 ≤ t →
        (∫ ω in (0 : ℝ)..t, (ω ^ (1 - α))⁻¹) = t ^ α / α := by
      intro t ht
      have hpow : EqOn (fun ω : ℝ ↦ (ω ^ (1 - α))⁻¹) (fun ω : ℝ ↦ ω ^ (α - 1)) (uIoc 0 t) := by
        intro ω hω
        rw [uIoc_of_le ht] at hω
        dsimp only
        rw [← Real.rpow_neg hω.1.le]
        congr 1; ring
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun ω hω ↦ hpow hω)]
      rw [integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow hα0.ne', show α - 1 + 1 = α by ring]
    refine Tendsto.congr' ?_ ((tendsto_rpow_atTop hα0).atTop_div_const hα0)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (h_eq t ht).symm

end KernelAndTimeScale

/-! ### 2. Generalized Eigenfunction and Generalized Laplace Transform -/

section GenLaplaceDefs

/-- Real generalized eigenfunction `E_α(c, t) = exp (c * genTimeScale T α t)`. -/
noncomputable def genEigenfunc (T : ℝ → ℝ → ℝ) (α c t : ℝ) : ℝ :=
  Real.exp (c * genTimeScale T α t)

/-- Definitional unfolding lemma for `genEigenfunc`. -/
theorem genEigenfunc_def (T : ℝ → ℝ → ℝ) (α c : ℝ) :
    genEigenfunc T α c = fun t ↦ Real.exp (c * genTimeScale T α t) := by
  rfl

/-- Pointwise evaluation formula for `genEigenfunc`. -/
@[grind =]
theorem genEigenfunc_apply (T : ℝ → ℝ → ℝ) (α c t : ℝ) :
    genEigenfunc T α c t = Real.exp (c * genTimeScale T α t) := by
  rfl

/-- At `t = 0`, `E_α(c, 0) = 1`. -/
@[simp]
theorem genEigenfunc_zero (T : ℝ → ℝ → ℝ) (α c : ℝ) :
    genEigenfunc T α c 0 = 1 := by
  simp [genEigenfunc_apply]

/-- `genEigenfunc T α c t` is always strictly positive. -/
theorem genEigenfunc_pos (T : ℝ → ℝ → ℝ) (α c t : ℝ) :
    0 < genEigenfunc T α c t :=
  Real.exp_pos _

/-- Multiplicative law `E_α(c₁ + c₂, t) = E_α(c₁, t) * E_α(c₂, t)`. -/
theorem genEigenfunc_add (T : ℝ → ℝ → ℝ) (α c₁ c₂ t : ℝ) :
    genEigenfunc T α (c₁ + c₂) t = genEigenfunc T α c₁ t * genEigenfunc T α c₂ t := by
  simp [genEigenfunc_apply, add_mul, Real.exp_add]

/-- Negation identity `E_α(-c, t) = (E_α(c, t))⁻¹`. -/
theorem genEigenfunc_neg (T : ℝ → ℝ → ℝ) (α c t : ℝ) :
    genEigenfunc T α (-c) t = (genEigenfunc T α c t)⁻¹ := by
  simp [genEigenfunc_apply, Real.exp_neg]

/-- Complex generalized eigenfunction `E_α(c, t) = exp (c * (genTimeScale T α t : ℂ))`. -/
noncomputable def genEigenfuncℂ (T : ℝ → ℝ → ℝ) (α : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (c * (genTimeScale T α t : ℂ))

/-- Definitional unfolding lemma for `genEigenfuncℂ`. -/
theorem genEigenfuncℂ_def (T : ℝ → ℝ → ℝ) (α : ℝ) (c : ℂ) :
    genEigenfuncℂ T α c = fun t ↦ Complex.exp (c * (genTimeScale T α t : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `genEigenfuncℂ`. -/
@[grind =]
theorem genEigenfuncℂ_apply (T : ℝ → ℝ → ℝ) (α : ℝ) (c : ℂ) (t : ℝ) :
    genEigenfuncℂ T α c t = Complex.exp (c * (genTimeScale T α t : ℂ)) := by
  rfl

/-- At `t = 0`, `genEigenfuncℂ T α c 0 = 1`. -/
@[simp]
theorem genEigenfuncℂ_zero (T : ℝ → ℝ → ℝ) (α : ℝ) (c : ℂ) :
    genEigenfuncℂ T α c 0 = 1 := by
  simp [genEigenfuncℂ_apply]

/-- For real parameter `c : ℝ`, `genEigenfuncℂ T α (c : ℂ) t = (genEigenfunc T α c t : ℂ)`. -/
@[simp]
theorem genEigenfuncℂ_ofReal (T : ℝ → ℝ → ℝ) (α c t : ℝ) :
    genEigenfuncℂ T α (c : ℂ) t = (genEigenfunc T α c t : ℂ) := by
  simp [genEigenfuncℂ_apply, genEigenfunc_apply, Complex.ofReal_exp]

/-- Multiplicative law for `genEigenfuncℂ`. -/
theorem genEigenfuncℂ_add (T : ℝ → ℝ → ℝ) (α : ℝ) (c₁ c₂ : ℂ) (t : ℝ) :
    genEigenfuncℂ T α (c₁ + c₂) t = genEigenfuncℂ T α c₁ t * genEigenfuncℂ T α c₂ t := by
  simp [genEigenfuncℂ_apply, add_mul, Complex.exp_add]

/-- Ordinary derivative of `E_α(c, ·)` at `t > 0`: `(E_α(c, t))' = c * E_α(c, t) / T(t, α)`. -/
theorem IsGenLaplaceKernel.hasDerivAt_genEigenfunc {T : ℝ → ℝ → ℝ} {α c t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 < t) :
    HasDerivAt (genEigenfunc T α c) (c * genEigenfunc T α c t / T t α) t := by
  have hx := (hK.hasDerivAt_genTimeScale ht).const_mul c
  convert hx.exp using 1
  · rw [genEigenfunc_def]
  · rw [genEigenfunc_apply]
    ring

/-- Eigenfunction property: `G_T^α (E_α(c, ·))(t) = c * E_α(c, t)` on `(0, ∞)` for
`0 < α ≤ 1`. -/
theorem IsGenLaplaceKernel.hasGenDerivWithinAt_genEigenfunc {T : ℝ → ℝ → ℝ} {α c t : ℝ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    HasGenDerivWithinAt T α (genEigenfunc T α c) (c * genEigenfunc T α c t) (Ioi 0) t := by
  have hT : 0 < T t α := hK.pos_on_Ioi t ht
  have hInt : (Ioi (0 : ℝ)).Nontrivial := ⟨1, by simp, 2, by simp, by norm_num⟩
  rw [hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 (convex_Ioi 0) hInt ht hT]
  exact (hK.hasDerivAt_genEigenfunc (c := c) ht).hasDerivWithinAt (s := Ioi 0)

/-- Existence predicate for the complex generalized Laplace transform `L_T^α[f](s)`:
`E_α(-s, t) * f(t) / T(t, α)` is Lebesgue integrable on `(0, ∞)`. -/
def HasGenLaplace (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) : Prop :=
  IntegrableOn (fun t ↦ genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ)) (Ioi 0)

/-- Definitional characterization of `HasGenLaplace`. -/
theorem hasGenLaplace_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {s : ℂ} :
    HasGenLaplace T α f s ↔
      IntegrableOn (fun t ↦ genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ))
        (Ioi 0) := by
  rfl

/-- Simp characterization of `HasGenLaplace`. -/
@[simp, grind =]
theorem hasGenLaplace_iff {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {s : ℂ} :
    HasGenLaplace T α f s ↔
      IntegrableOn (fun t ↦ genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ))
        (Ioi 0) := by
  rfl

/-- Generalized Laplace transform `L_T^α[f](s) = ∫_{(0, ∞)} E_α(-s, t) f(t) / T(t, α) dt`. -/
noncomputable def genLaplace (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ)

/-- Definitional unfolding lemma for `genLaplace`. -/
theorem genLaplace_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    genLaplace T α f s =
      ∫ t in Ioi (0 : ℝ), genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ) := by
  rfl

/-- Pointwise evaluation formula for `genLaplace`. -/
@[grind =]
theorem genLaplace_apply (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    genLaplace T α f s =
      ∫ t in Ioi (0 : ℝ), genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ) := by
  rfl

/-- Real-valued existence predicate for `L_T^α[f](σ)` at real `σ : ℝ`. -/
def HasGenLaplaceReal (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (σ : ℝ) : Prop :=
  IntegrableOn (fun t ↦ genEigenfunc T α (-σ) t * f t * (T t α)⁻¹) (Ioi 0)

/-- Real generalized Laplace transform `L_T^α[f](σ)` for `σ : ℝ`. -/
noncomputable def genLaplaceReal (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), genEigenfunc T α (-σ) t * f t * (T t α)⁻¹

/-- Definitional unfolding lemma for `HasGenLaplaceReal`. -/
theorem hasGenLaplaceReal_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {σ : ℝ} :
    HasGenLaplaceReal T α f σ ↔
      IntegrableOn (fun t ↦ genEigenfunc T α (-σ) t * f t * (T t α)⁻¹) (Ioi 0) := by
  rfl

/-- Definitional unfolding lemma for `genLaplaceReal`. -/
theorem genLaplaceReal_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    genLaplaceReal T α f σ =
      ∫ t in Ioi (0 : ℝ), genEigenfunc T α (-σ) t * f t * (T t α)⁻¹ := by
  rfl

/-- Real-parameter equivalence between `HasGenLaplace` and `HasGenLaplaceReal`. -/
theorem hasGenLaplace_ofReal_iff {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {σ : ℝ} :
    HasGenLaplace T α f (σ : ℂ) ↔ HasGenLaplaceReal T α f σ := by
  simp only [hasGenLaplace_iff, hasGenLaplaceReal_def]
  have hfun : (fun t ↦ genEigenfuncℂ T α (-(σ : ℂ)) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ)) =
      fun t ↦ ((genEigenfunc T α (-σ) t * f t * (T t α)⁻¹ : ℝ) : ℂ) := by
    ext t
    rw [← Complex.ofReal_neg, genEigenfuncℂ_ofReal]
    push_cast; rfl
  rw [hfun]
  constructor
  · intro h
    exact (Complex.reCLM.integrableOn_comp h).congr_fun
      (fun t _ ↦ (Complex.ofReal_re _).symm) measurableSet_Ioi
  · intro h
    exact Complex.ofRealCLM.integrableOn_comp h

/-- At a real parameter `σ : ℝ`, `genLaplace` equals the coercion of `genLaplaceReal`. -/
theorem genLaplace_ofReal (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    genLaplace T α f (σ : ℂ) = (genLaplaceReal T α f σ : ℂ) := by
  rw [genLaplace_apply, genLaplaceReal_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_neg, genEigenfuncℂ_ofReal]
  push_cast; rfl

end GenLaplaceDefs

/-! ### 3. Operational Properties and Classical Laplace Equivalence (`p:propL`, `t:cv`, `c:cv`) -/

section OperationalProperties

/-- Linearity of generalized Laplace integrability (`p:propL` (1)). -/
theorem hasGenLaplace_linear_comb {T : ℝ → ℝ → ℝ} {α c k : ℝ} {f g : ℝ → ℝ} {s : ℂ}
    (hf : HasGenLaplace T α f s) (hg : HasGenLaplace T α g s) :
    HasGenLaplace T α (fun t ↦ c * f t + k * g t) s := by
  rw [hasGenLaplace_iff] at hf hg ⊢
  have hfun : (fun t ↦ genEigenfuncℂ T α (-s) t * ((c * f t + k * g t : ℝ) : ℂ) *
        ((T t α)⁻¹ : ℂ)) =
      fun t ↦ (c : ℂ) * (genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ)) +
        (k : ℂ) * (genEigenfuncℂ T α (-s) t * (g t : ℂ) * ((T t α)⁻¹ : ℂ)) := by
    ext t; push_cast; ring
  rw [hfun]
  exact (hf.const_mul (c : ℂ)).add (hg.const_mul (k : ℂ))

/-- Linearity of `genLaplace` (`p:propL` (1)). -/
theorem genLaplace_linear_comb {T : ℝ → ℝ → ℝ} {α c k : ℝ} {f g : ℝ → ℝ} {s : ℂ}
    (hf : HasGenLaplace T α f s) (hg : HasGenLaplace T α g s) :
    genLaplace T α (fun t ↦ c * f t + k * g t) s =
      (c : ℂ) * genLaplace T α f s + (k : ℂ) * genLaplace T α g s := by
  rw [hasGenLaplace_iff] at hf hg
  have hfun : (fun t ↦ genEigenfuncℂ T α (-s) t * ((c * f t + k * g t : ℝ) : ℂ) *
        ((T t α)⁻¹ : ℂ)) =
      fun t ↦ (c : ℂ) * (genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ)) +
        (k : ℂ) * (genEigenfuncℂ T α (-s) t * (g t : ℂ) * ((T t α)⁻¹ : ℂ)) := by
    ext t; push_cast; ring
  simp only [genLaplace_apply, hfun]
  rw [integral_add (hf.const_mul (c : ℂ)) (hg.const_mul (k : ℂ)),
    integral_const_mul, integral_const_mul]

/-- Real linearity of `genLaplaceReal` (`p:propL` (1)). -/
theorem genLaplaceReal_linear_comb {T : ℝ → ℝ → ℝ} {α c k σ : ℝ} {f g : ℝ → ℝ}
    (hf : HasGenLaplaceReal T α f σ) (hg : HasGenLaplaceReal T α g σ) :
    genLaplaceReal T α (fun t ↦ c * f t + k * g t) σ =
      c * genLaplaceReal T α f σ + k * genLaplaceReal T α g σ := by
  have h := genLaplace_linear_comb (c := c) (k := k)
    (hasGenLaplace_ofReal_iff.mpr hf) (hasGenLaplace_ofReal_iff.mpr hg)
  simp only [genLaplace_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Exponential shift integrability equivalence (`p:propL` (2)). -/
theorem hasGenLaplace_eigenfunc_mul_iff {T : ℝ → ℝ → ℝ} {α c : ℝ} {f : ℝ → ℝ} {s : ℂ} :
    HasGenLaplace T α (fun t ↦ genEigenfunc T α c t * f t) s ↔
      HasGenLaplace T α f (s - (c : ℂ)) := by
  simp only [hasGenLaplace_iff]
  have hfun : (fun t ↦ genEigenfuncℂ T α (-s) t * ((genEigenfunc T α c t * f t : ℝ) : ℂ) *
        ((T t α)⁻¹ : ℂ)) =
      fun t ↦ genEigenfuncℂ T α (-(s - (c : ℂ))) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ) := by
    ext t
    rw [Complex.ofReal_mul, ← genEigenfuncℂ_ofReal T α c t, ← mul_assoc, ← genEigenfuncℂ_add,
      show (-s + (c : ℂ)) = -(s - (c : ℂ)) by ring]
  rw [hfun]

/-- Exponential shift theorem (`p:propL` (2)):
`L_T^α[E_α(c, t) f(t)](s) = L_T^α[f](s - c)`. -/
theorem genLaplace_eigenfunc_mul {T : ℝ → ℝ → ℝ} {α c : ℝ} {f : ℝ → ℝ} {s : ℂ} :
    genLaplace T α (fun t ↦ genEigenfunc T α c t * f t) s =
      genLaplace T α f (s - (c : ℂ)) := by
  simp only [genLaplace_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_mul, ← genEigenfuncℂ_ofReal T α c t, ← mul_assoc, ← genEigenfuncℂ_add,
    show (-s + (c : ℂ)) = -(s - (c : ℂ)) by ring]

/-- Real exponential shift theorem (`p:propL` (2)). -/
theorem genLaplaceReal_eigenfunc_mul {T : ℝ → ℝ → ℝ} {α c σ : ℝ} {f : ℝ → ℝ} :
    genLaplaceReal T α (fun t ↦ genEigenfunc T α c t * f t) σ =
      genLaplaceReal T α f (σ - c) := by
  have hc := genLaplace_eigenfunc_mul (T := T) (α := α) (c := c) (f := f) (s := (σ : ℂ))
  rw [← Complex.ofReal_sub, genLaplace_ofReal, genLaplace_ofReal] at hc
  exact Complex.ofReal_injective hc

/-- Change-of-variables integrability equivalence (`t:cv`):
`HasGenLaplace T α f s` iff `r ↦ exp(-s * r) * f(u(r))` is integrable on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_iff_integrableOn_laplace {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) (f : ℝ → ℝ) (s : ℂ) :
    HasGenLaplace T α f s ↔
      IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f (genTimeScaleInv T α r) : ℂ))
        (Ioi 0) := by
  have hx' : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (genTimeScale T α) (T t α)⁻¹ (Ioi 0) t :=
    fun t ht ↦ (hK.hasDerivAt_genTimeScale ht).hasDerivWithinAt
  have hmono : MonotoneOn (genTimeScale T α) (Ioi 0) :=
    hK.strictMonoOn_genTimeScale.monotoneOn.mono Ioi_subset_Ici_self
  have himg : genTimeScale T α '' Ioi 0 = Ioi 0 := hK.bijOn_genTimeScale_Ioi.image_eq
  have heq := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := genTimeScale T α) (f' := fun t ↦ (T t α)⁻¹) (s := Ioi 0)
    (g := fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f (genTimeScaleInv T α r) : ℂ))
    measurableSet_Ioi hx' hmono
  rw [himg] at heq
  rw [hasGenLaplace_iff, heq]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Complex.real_smul, hK.genTimeScaleInv_genTimeScale (mem_Ioi.mp ht).le,
    genEigenfuncℂ_apply]
  push_cast; ring

/-- Change-of-variables theorem (`t:cv`): `L_T^α[f](s) = L[f ∘ genTimeScaleInv T α](s)`. -/
theorem IsGenLaplaceKernel.genLaplace_eq_laplaceTransform {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) {f : ℝ → ℝ} {s : ℂ} :
    genLaplace T α f s =
      LaplaceTransform.laplaceTransform (fun r ↦ f (genTimeScaleInv T α r)) s := by
  have hx' : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (genTimeScale T α) (T t α)⁻¹ (Ioi 0) t :=
    fun t ht ↦ (hK.hasDerivAt_genTimeScale ht).hasDerivWithinAt
  have hmono : MonotoneOn (genTimeScale T α) (Ioi 0) :=
    hK.strictMonoOn_genTimeScale.monotoneOn.mono Ioi_subset_Ici_self
  have himg : genTimeScale T α '' Ioi 0 = Ioi 0 := hK.bijOn_genTimeScale_Ioi.image_eq
  have heq := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := genTimeScale T α) (f' := fun t ↦ (T t α)⁻¹) (s := Ioi 0)
    (g := fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f (genTimeScaleInv T α r) : ℂ))
    measurableSet_Ioi hx' hmono
  rw [himg, ← LaplaceTransform.laplaceTransform_def] at heq
  rw [genLaplace_apply, heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.real_smul, hK.genTimeScaleInv_genTimeScale (mem_Ioi.mp ht).le,
    genEigenfuncℂ_apply]
  push_cast; ring

/-- Real change-of-variables theorem (`t:cv`):
`genLaplaceReal T α f σ = realLaplaceTransform (f ∘ genTimeScaleInv T α) σ`. -/
theorem IsGenLaplaceKernel.genLaplaceReal_eq_realLaplaceTransform {T : ℝ → ℝ → ℝ} {α σ : ℝ}
    (hK : IsGenLaplaceKernel T α) {f : ℝ → ℝ} :
    genLaplaceReal T α f σ =
      LaplaceTransform.realLaplaceTransform (fun r ↦ f (genTimeScaleInv T α r)) σ := by
  have hc := hK.genLaplace_eq_laplaceTransform (f := f) (s := (σ : ℂ))
  rw [genLaplace_ofReal, LaplaceTransform.laplaceTransform_ofReal] at hc
  exact Complex.ofReal_injective hc

/-- Equivalence of Laplace existence for `f ∘ genTimeScale T α` (`c:cv`). -/
theorem IsGenLaplaceKernel.hasGenLaplace_comp_genTimeScale_iff {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) (f : ℝ → ℝ) (s : ℂ) :
    HasGenLaplace T α (fun t ↦ f (genTimeScale T α t)) s ↔
      IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f r : ℂ)) (Ioi 0) := by
  rw [hK.hasGenLaplace_iff_integrableOn_laplace]
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  rw [hK.genTimeScale_genTimeScaleInv (mem_Ioi.mp hr).le]

/-- Corollary (`c:cv`): if `L[f](s)` exists, then `L_T^α[f ∘ x](s)` exists and equals `L[f](s)`. -/
theorem IsGenLaplaceKernel.genLaplace_comp_genTimeScale {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) {f : ℝ → ℝ} {s : ℂ}
    (hf : IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f r : ℂ)) (Ioi 0)) :
    HasGenLaplace T α (fun t ↦ f (genTimeScale T α t)) s ∧
      genLaplace T α (fun t ↦ f (genTimeScale T α t)) s =
        LaplaceTransform.laplaceTransform f s := by
  have hgen : HasGenLaplace T α (fun t ↦ f (genTimeScale T α t)) s :=
    (hK.hasGenLaplace_comp_genTimeScale_iff f s).mpr hf
  refine ⟨hgen, ?_⟩
  rw [hK.genLaplace_eq_laplaceTransform, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [hK.genTimeScale_genTimeScaleInv (mem_Ioi.mp hr).le]

/-- Existence of `L_T^α[1](s)` for `Re(s) > 0`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_const_one {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) {s : ℂ} (hs : 0 < s.re) :
    HasGenLaplace T α (fun _ ↦ 1) s := by
  have h := hK.hasGenLaplace_comp_genTimeScale_iff (fun _ ↦ (1 : ℝ)) s
  simp only [Complex.ofReal_one, mul_one] at h
  exact h.mpr (integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0)

/-- Evaluation `L_T^α[1](s) = 1 / s` for `Re(s) > 0`. -/
theorem IsGenLaplaceKernel.genLaplace_const_one {T : ℝ → ℝ → ℝ} {α : ℝ}
    (hK : IsGenLaplaceKernel T α) {s : ℂ} (hs : 0 < s.re) :
    genLaplace T α (fun _ ↦ 1) s = 1 / s := by
  have hc := hK.genLaplace_comp_genTimeScale (f := fun _ ↦ (1 : ℝ)) (s := s) (by
    simp only [Complex.ofReal_one, mul_one]
    exact integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0)
  rw [hc.2, LaplaceTransform.laplaceTransform_def]
  simp only [Complex.ofReal_one, mul_one]
  rw [integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Existence of `L_T^α[E_α(c, ·)](s)` for `Re(s) > c`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_genEigenfunc {T : ℝ → ℝ → ℝ} {α c : ℝ}
    (hK : IsGenLaplaceKernel T α) {s : ℂ} (hs : c < s.re) :
    HasGenLaplace T α (genEigenfunc T α c) s := by
  have h1 : HasGenLaplace T α (fun t ↦ genEigenfunc T α c t * (1 : ℝ)) s :=
    hasGenLaplace_eigenfunc_mul_iff.mpr (hK.hasGenLaplace_const_one (by simpa using sub_pos.mpr hs))
  simpa only [mul_one] using h1

/-- Evaluation `L_T^α[E_α(c, ·)](s) = 1 / (s - c)` for `Re(s) > c`. -/
theorem IsGenLaplaceKernel.genLaplace_genEigenfunc {T : ℝ → ℝ → ℝ} {α c : ℝ}
    (hK : IsGenLaplaceKernel T α) {s : ℂ} (hs : c < s.re) :
    genLaplace T α (genEigenfunc T α c) s = 1 / (s - (c : ℂ)) := by
  have heq := genLaplace_eigenfunc_mul (T := T) (α := α) (c := c) (f := fun _ ↦ (1 : ℝ)) (s := s)
  simp only [mul_one] at heq
  rw [heq, hK.genLaplace_const_one (by simpa using sub_pos.mpr hs)]

end OperationalProperties

/-! ### 4. Derivative Transform Rule and Lerch Uniqueness (`t:LG`) -/

section DerivativeTransformAndUniqueness

private lemma genLaplace_ibp_interval {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0)) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b,
        genEigenfuncℂ T α (-s) t *
          (((genDerivWithin T α f (Ici 0) t : ℝ) : ℂ) * ((T t α)⁻¹ : ℂ)) =
      genEigenfuncℂ T α (-s) b * (f b : ℂ) - (f 0 : ℂ) +
        s * ∫ t in (0 : ℝ)..b,
          genEigenfuncℂ T α (-s) t * (f t : ℂ) * ((T t α)⁻¹ : ℂ) := by
  let g₁ : ℝ → ℂ := fun t ↦ genEigenfuncℂ T α (-s) t
  let g₂ : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let df : ℝ → ℂ := fun t ↦ ((genDerivWithin T α f (Ici 0) t : ℝ) : ℂ)
  have hx_ac : AbsolutelyContinuousOnInterval (genTimeScale T α) 0 b := by
    have hint := hK.intervalIntegrable_inv hb
    simpa only [genTimeScale_def] using
      hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hg₁_ac : AbsolutelyContinuousOnInterval g₁ 0 b := by
    have hφ : ContDiff ℝ 1 (fun r : ℝ ↦ Complex.exp (-s * Complex.ofRealCLM r)) :=
      ((contDiff_const (c := -s)).mul Complex.ofRealCLM.contDiff).cexp
    exact hx_ac.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt
  have hf_ac_b : AbsolutelyContinuousOnInterval f 0 b :=
    (locallyAbsolutelyContinuousOn_iff.mp hf_ac) hb Icc_subset_Ici_self
  have hg₂_ac : AbsolutelyContinuousOnInterval g₂ 0 b :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf_ac_b
  have hg₁' : ∀ᵐ t, t ∈ uIoc 0 b →
      HasDerivAt g₁ (g₁ t * (-s * ((T t α)⁻¹ : ℂ))) t := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le hb] at ht
    have hx' : HasDerivAt (fun t ↦ -s * (genTimeScale T α t : ℂ))
        (-s * ((T t α)⁻¹ : ℂ)) t := by
      have hd := ((hK.hasDerivAt_genTimeScale ht.1).ofReal_comp).const_mul (-s)
      rwa [Complex.ofReal_inv] at hd
    simpa only [g₁, genEigenfuncℂ_def, mul_comm (Complex.exp _) _] using hx'.cexp
  have hg₂' : ∀ᵐ t, t ∈ uIoc 0 b →
      HasDerivAt g₂ (df t * ((T t α)⁻¹ : ℂ)) t := by
    filter_upwards [hg₂_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    have hmem_Ioc : t ∈ Ioc 0 b := by rwa [← uIoc_of_le hb]
    have hdiff_at : DifferentiableAt ℝ g₂ t := ht (uIoc_subset_uIcc hmem)
    have hf_diff : DifferentiableAt ℝ f t := by
      have hre : (Complex.reCLM ∘ g₂) = f := rfl
      rw [← hre]
      exact Complex.reCLM.differentiableAt.comp t hdiff_at
    have hT : 0 < T t α := hK.pos_on_Ioi t hmem_Ioc.1
    have hgen_eq : genDerivWithin T α f (Ici 0) t = T t α * deriv f t := by
      have hInt : (Ici (0 : ℝ)).Nontrivial := ⟨0, le_rfl, 1, by norm_num, by norm_num⟩
      rw [genDerivWithin_eq_mul_derivWithin hα0 hα1 (convex_Ici 0) hInt hmem_Ioc.1.le hT,
        derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi,
          hmem_Ioc.1⟩)]
    have hd_complex : HasDerivAt g₂ ((deriv f t : ℝ) : ℂ) t := hf_diff.hasDerivAt.ofReal_comp
    convert hd_complex using 1
    dsimp only [df]
    rw [hgen_eq]
    push_cast
    field_simp [hT.ne']
  have hmul := hg₁_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg₂_ac hg₁' hg₂'
  have hg0 : g₁ 0 * g₂ 0 = (f 0 : ℂ) := by simp [g₁, g₂]
  rw [hg0] at hmul
  rw [hmul, sub_eq_add_neg (g₁ b * g₂ b - (f 0 : ℂ)), ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

private lemma tendsto_genEigenfuncℂ_mul_zero {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0))
    (hf_lap : HasGenLaplace T α f s)
    (hf_dlap : HasGenLaplace T α (genDerivWithin T α f (Ici 0)) s) :
    Tendsto (fun b : ℝ ↦ genEigenfuncℂ T α (-s) b * (f b : ℂ)) atTop (𝓝 0) := by
  let g₁ : ℝ → ℂ := fun t ↦ genEigenfuncℂ T α (-s) t
  let g₂ : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let df : ℝ → ℂ := fun t ↦ ((genDerivWithin T α f (Ici 0) t : ℝ) : ℂ)
  have hf_int_lhs : IntegrableOn (fun t ↦ g₁ t * (df t * ((T t α)⁻¹ : ℂ))) (Ioi 0) := by
    rw [hasGenLaplace_iff] at hf_dlap
    refine hf_dlap.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₁, df]
    ring
  have hf_int_rhs : IntegrableOn (fun t ↦ g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)) (Ioi 0) := by
    rw [hasGenLaplace_iff] at hf_lap
    exact hf_lap
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi 0 hf_int_lhs tendsto_id
  have hlim_rhs := intervalIntegral_tendsto_integral_Ioi 0 hf_int_rhs tendsto_id
  have hprod_lim : Tendsto (fun b : ℝ ↦ g₁ b * g₂ b) atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), g₁ t * (df t * ((T t α)⁻¹ : ℂ))) +
        (f 0 : ℂ) + (-s) * ∫ t in Ioi (0 : ℝ), g₁ t * g₂ t * ((T t α)⁻¹ : ℂ))) := by
    have htarget : Tendsto (fun b : ℝ ↦
        (∫ t in (0 : ℝ)..b, g₁ t * (df t * ((T t α)⁻¹ : ℂ))) + (f 0 : ℂ) +
          (-s) * ∫ t in (0 : ℝ)..b, g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)) atTop
        (𝓝 ((∫ t in Ioi (0 : ℝ), g₁ t * (df t * ((T t α)⁻¹ : ℂ))) +
          (f 0 : ℂ) + (-s) * ∫ t in Ioi (0 : ℝ), g₁ t * g₂ t * ((T t α)⁻¹ : ℂ))) :=
      (hlim_lhs.add tendsto_const_nhds).add (hlim_rhs.const_mul (-s))
    refine htarget.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have h_ibp := genLaplace_ibp_interval (s := s) hK hα0 hα1 hf_ac hb
    dsimp only [g₁, g₂, df] at h_ibp ⊢
    rw [h_ibp]
    ring
  set L : ℂ := (∫ t in Ioi (0 : ℝ), g₁ t * (df t * ((T t α)⁻¹ : ℂ))) +
    (f 0 : ℂ) + (-s) * ∫ t in Ioi (0 : ℝ), g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)
  by_cases hL : L = 0
  · rwa [hL] at hprod_lim
  · exfalso
    have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
    have hnorm := hprod_lim.norm
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hnorm (Ioi_mem_nhds (by linarith : ‖L‖ / 2 < ‖L‖)))
    set B₀ := max B 1
    have hB₀ : 0 < B₀ := by positivity
    have hlower : ∀ t ≥ B₀, (‖L‖ / 2) * (T t α)⁻¹ ≤ ‖g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)‖ := by
      intro t ht
      have hnt : ‖L‖ / 2 < ‖g₁ t * g₂ t‖ := hB t (le_trans (le_max_left B 1) ht)
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
        (hK.pos_on_Ioi t (hB₀.trans_le ht)).le]
      exact mul_le_mul_of_nonneg_right hnt.le
        (inv_nonneg.mpr (hK.pos_on_Ioi t (hB₀.trans_le ht)).le)
    have hint_tail : IntegrableOn (fun t ↦ (T t α)⁻¹) (Ioi B₀) := by
      have hmul_int : IntegrableOn (fun t ↦ ‖g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)‖) (Ioi B₀) :=
        (hf_int_rhs.mono_set (Ioi_subset_Ioi hB₀.le)).norm
      have hconst_int : IntegrableOn (fun t ↦ (‖L‖ / 2) * (T t α)⁻¹) (Ioi B₀) := by
        refine hmul_int.mono' ?_ ?_
        · have hcont : ContinuousOn (fun t ↦ (‖L‖ / 2) * (T t α)⁻¹) (Ioi B₀) :=
            continuousOn_const.mul ((hK.continuousOn_pos.mono (Ioi_subset_Ioi hB₀.le)).inv₀
              fun t ht ↦ (hK.pos_on_Ioi t (hB₀.trans ht)).ne')
          exact hcont.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have htpos : 0 < t := hB₀.trans ht
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (inv_nonneg.mpr (hK.pos_on_Ioi t htpos).le))]
          exact hlower t ht.le
      have hinv : IntegrableOn (fun t ↦ (‖L‖ / 2)⁻¹ * ((‖L‖ / 2) * (T t α)⁻¹)) (Ioi B₀) :=
        hconst_int.const_mul (‖L‖ / 2)⁻¹
      refine IntegrableOn.congr_fun hinv (fun t _ ↦ ?_) measurableSet_Ioi
      have hne : ‖L‖ / 2 ≠ 0 := by linarith
      field_simp [hne]
    have hdiv := hK.tendsto_genTimeScale_atTop
    have hbound_top : ∀ b ≥ B₀, genTimeScale T α b ≤
        genTimeScale T α B₀ + ∫ t in Ioi B₀, (T t α)⁻¹ := by
      intro b hb
      have hsplit : genTimeScale T α b = genTimeScale T α B₀ + ∫ t in B₀..b, (T t α)⁻¹ := by
        simp only [genTimeScale_apply]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hK.intervalIntegrable_inv hB₀.le)
          (hK.intervalIntegrable_inv_of_nonneg hB₀.le (hB₀.le.trans hb))).symm
      rw [hsplit]
      have hle_Ioi : ∫ t in B₀..b, (T t α)⁻¹ ≤ ∫ t in Ioi B₀, (T t α)⁻¹ := by
        rw [intervalIntegral.integral_of_le hb]
        refine setIntegral_mono_set hint_tail ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (inv_pos.mpr (hK.pos_on_Ioi t (hB₀.trans ht))).le
      linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hdiv (Ioi_mem_atTop
      (genTimeScale T α B₀ + ∫ t in Ioi B₀, (T t α)⁻¹)))
    have hge := mem_Ioi.mp (hM (max M B₀) (le_max_left M B₀))
    have hle := hbound_top (max M B₀) (le_max_right M B₀)
    linarith

/-- Derivative transform rule (`t:LG`): if `f` is locally absolutely continuous on `[0, ∞)` and
both `L_T^α[f](s)` and `L_T^α[G_T^α f](s)` exist (`0 < α ≤ 1`), then
`L_T^α[G_T^α f](s) = s * L_T^α[f](s) - f(0)`. -/
theorem IsGenLaplaceKernel.genLaplace_genDerivWithin {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0))
    (hf_lap : HasGenLaplace T α f s)
    (hf_dlap : HasGenLaplace T α (genDerivWithin T α f (Ici 0)) s) :
    genLaplace T α (genDerivWithin T α f (Ici 0)) s =
      s * genLaplace T α f s - (f 0 : ℂ) := by
  let g₁ : ℝ → ℂ := fun t ↦ genEigenfuncℂ T α (-s) t
  let g₂ : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let df : ℝ → ℂ := fun t ↦ ((genDerivWithin T α f (Ici 0) t : ℝ) : ℂ)
  have hf_int_lhs : IntegrableOn (fun t ↦ g₁ t * (df t * ((T t α)⁻¹ : ℂ))) (Ioi 0) := by
    rw [hasGenLaplace_iff] at hf_dlap
    refine hf_dlap.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₁, df]
    ring
  have hf_int_rhs : IntegrableOn (fun t ↦ g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)) (Ioi 0) := by
    rw [hasGenLaplace_iff] at hf_lap
    exact hf_lap
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi 0 hf_int_lhs tendsto_id
  have hlim_rhs := intervalIntegral_tendsto_integral_Ioi 0 hf_int_rhs tendsto_id
  have hzero := tendsto_genEigenfuncℂ_mul_zero hK hα0 hα1 hf_ac hf_lap hf_dlap
  have hlim_comb : Tendsto (fun b : ℝ ↦ g₁ b * g₂ b - (f 0 : ℂ) +
      s * ∫ t in (0 : ℝ)..b, g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)) atTop
      (𝓝 (0 - (f 0 : ℂ) + s * ∫ t in Ioi (0 : ℝ), g₁ t * g₂ t * ((T t α)⁻¹ : ℂ))) :=
    (hzero.sub_const _).add (hlim_rhs.const_mul s)
  have hlim_lhs' : Tendsto (fun b : ℝ ↦ g₁ b * g₂ b - (f 0 : ℂ) +
      s * ∫ t in (0 : ℝ)..b, g₁ t * g₂ t * ((T t α)⁻¹ : ℂ)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g₁ t * (df t * ((T t α)⁻¹ : ℂ)))) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact genLaplace_ibp_interval hK hα0 hα1 hf_ac hb
  have heq := tendsto_nhds_unique hlim_lhs' hlim_comb
  have hlhs_eq : genLaplace T α (genDerivWithin T α f (Ici 0)) s =
      ∫ t in Ioi (0 : ℝ), g₁ t * (df t * ((T t α)⁻¹ : ℂ)) := by
    rw [genLaplace_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g₁, df]
    ring
  rw [hlhs_eq, heq, genLaplace_apply]
  dsimp only [g₁, g₂]
  ring

/-- Real-parameter derivative transform rule (`t:LG`). -/
theorem IsGenLaplaceKernel.genLaplaceReal_genDerivWithin {T : ℝ → ℝ → ℝ} {α σ : ℝ}
    {f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0))
    (hf_lap : HasGenLaplaceReal T α f σ)
    (hf_dlap : HasGenLaplaceReal T α (genDerivWithin T α f (Ici 0)) σ) :
    genLaplaceReal T α (genDerivWithin T α f (Ici 0)) σ =
      σ * genLaplaceReal T α f σ - f 0 := by
  have hc := hK.genLaplace_genDerivWithin hα0 hα1 hf_ac
    (hasGenLaplace_ofReal_iff.mpr hf_lap) (hasGenLaplace_ofReal_iff.mpr hf_dlap)
  simp only [genLaplace_ofReal] at hc
  exact Complex.ofReal_injective (by simpa using hc)

/-- Lerch uniqueness for `genLaplaceReal`: two functions continuous on `[0, ∞)` whose real
generalized Laplace transforms agree for all `σ ≥ σ₀` must agree on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.eqOn_of_genLaplaceReal_eq {T : ℝ → ℝ → ℝ} {α σ₀ : ℝ}
    {f g : ℝ → ℝ} (hK : IsGenLaplaceKernel T α)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : HasGenLaplaceReal T α f σ₀) (hg_int : HasGenLaplaceReal T α g σ₀)
    (heq : ∀ σ ≥ σ₀, genLaplaceReal T α f σ = genLaplaceReal T α g σ) :
    Set.EqOn f g (Ici 0) := by
  let fhat : ℝ → ℝ := fun r ↦ f (genTimeScaleInv T α r)
  let ghat : ℝ → ℝ := fun r ↦ g (genTimeScaleInv T α r)
  have hfhat_cont : ContinuousOn fhat (Ioi 0) :=
    hf_cont.comp (hK.continuousOn_genTimeScaleInv.mono Ioi_subset_Ici_self)
      fun r hr ↦ mem_Ici.mpr (hK.genTimeScaleInv_mem_Ici (mem_Ioi.mp hr).le)
  have hghat_cont : ContinuousOn ghat (Ioi 0) :=
    hg_cont.comp (hK.continuousOn_genTimeScaleInv.mono Ioi_subset_Ici_self)
      fun r hr ↦ mem_Ici.mpr (hK.genTimeScaleInv_mem_Ici (mem_Ioi.mp hr).le)
  have hfhat_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) * fhat r) (Ioi 0) := by
    have h1 := (hK.hasGenLaplace_iff_integrableOn_laplace f (σ₀ : ℂ)).mp
      (hasGenLaplace_ofReal_iff.mpr hf_int)
    have h1' := Complex.reCLM.integrableOn_comp h1
    refine h1'.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply, Complex.reCLM_apply, fhat]
    rw [show -(σ₀ : ℂ) * (r : ℂ) = ((-(σ₀ * r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hghat_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) * ghat r) (Ioi 0) := by
    have h1 := (hK.hasGenLaplace_iff_integrableOn_laplace g (σ₀ : ℂ)).mp
      (hasGenLaplace_ofReal_iff.mpr hg_int)
    have h1' := Complex.reCLM.integrableOn_comp h1
    refine h1'.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply, Complex.reCLM_apply, ghat]
    rw [show -(σ₀ : ℂ) * (r : ℂ) = ((-(σ₀ * r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlap_eq : ∀ σ ≥ σ₀,
      ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * fhat r =
        ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * ghat r := by
    intro σ hσ
    have hce : ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * fhat r =
        LaplaceTransform.realLaplaceTransform fhat σ := by
      rw [LaplaceTransform.realLaplaceTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring_nf
    have hcg : ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * ghat r =
        LaplaceTransform.realLaplaceTransform ghat σ := by
      rw [LaplaceTransform.realLaplaceTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring_nf
    rw [hce, hcg, ← hK.genLaplaceReal_eq_realLaplaceTransform,
      ← hK.genLaplaceReal_eq_realLaplaceTransform]
    exact heq σ hσ
  have hhat_eq : Set.EqOn fhat ghat (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn hfhat_cont hghat_cont hfhat_int hghat_int hlap_eq
  have hpos_eq : Set.EqOn f g (Ioi 0) := by
    intro t ht
    have hxr : genTimeScale T α t ∈ Ioi (0 : ℝ) := hK.genTimeScale_pos (mem_Ioi.mp ht)
    have he := hhat_eq hxr
    dsimp only [fhat, ghat] at he
    rwa [hK.genTimeScaleInv_genTimeScale (mem_Ioi.mp ht).le] at he
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
  · have hlimf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlimg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : f =ᶠ[𝓝[>] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hpos_eq hx
    exact tendsto_nhds_unique hlimf (hlimg.congr' hev.symm)
  · exact hpos_eq htpos

/-- Complex Lerch uniqueness for `genLaplace`: if `f, g` are continuous on `[0, ∞)`, have
`HasGenLaplace` at real `σ₀`, and `genLaplace T α f s = genLaplace T α g s` for all `s` with
`σ₀ ≤ s.re`, then `f = g` on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.eqOn_of_genLaplace_eq {T : ℝ → ℝ → ℝ} {α σ₀ : ℝ}
    {f g : ℝ → ℝ} (hK : IsGenLaplaceKernel T α)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : HasGenLaplace T α f (σ₀ : ℂ)) (hg_int : HasGenLaplace T α g (σ₀ : ℂ))
    (heq : ∀ s : ℂ, σ₀ ≤ s.re → genLaplace T α f s = genLaplace T α g s) :
    Set.EqOn f g (Ici 0) := by
  refine hK.eqOn_of_genLaplaceReal_eq hf_cont hg_cont
    (hasGenLaplace_ofReal_iff.mp hf_int) (hasGenLaplace_ofReal_iff.mp hg_int) fun σ hσ ↦ ?_
  have hc := heq (σ : ℂ) (by simpa using hσ)
  rw [genLaplace_ofReal, genLaplace_ofReal] at hc
  exact Complex.ofReal_injective hc

end DerivativeTransformAndUniqueness

end Papers.arxiv_2606_18291
