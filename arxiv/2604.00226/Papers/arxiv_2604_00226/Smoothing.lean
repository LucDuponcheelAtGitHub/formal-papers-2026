module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Smoothings of the Positive Part Function

This module formalizes the kernel-based smoothing of the positive part function
`x ↦ max 0 x` used in the `δ`-smoothed risk-averse optimization formulation of
Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`).

## Main declarations

- `Papers.«arxiv-2604.00226».SmoothingKernelAssump`: regularity, normalization,
  first-moment, sign-bias, and connected-positivity assumptions on a smoothing
  kernel `ζ : ℝ → ℝ`.
- `Papers.«arxiv-2604.00226».smoothingDeriv`: the antiderivative
  `A_δ(τ) = ∫_{-∞}^τ (1 / δ) ζ(σ / δ) dσ`.
- `Papers.«arxiv-2604.00226».smoothPosPart`: the smoothed positive part
  `(x)_{+, δ} = ∫_{-∞}^x A_δ(τ) dτ`.
- `Papers.«arxiv-2604.00226».smoothingLowerConst`,
  `Papers.«arxiv-2604.00226».smoothingUpperConst`: the uniform error constants
  `Δ₁ = max (∫ σ ζ(σ) dσ) 0` and `Δ₂ = ∫_{-∞}^0 |σ| ζ(σ) dσ`.
- `Papers.«arxiv-2604.00226».hasDerivAt_smoothingDeriv`,
  `Papers.«arxiv-2604.00226».hasDerivAt_smoothPosPart`,
  `Papers.«arxiv-2604.00226».contDiff_smoothPosPart_two`: `C²` regularity and
  first/second derivatives of `(·)_{+, δ}`.
- `Papers.«arxiv-2604.00226».smoothPosPart_sub_posPart_bounds`,
  `Papers.«arxiv-2604.00226».abs_smoothPosPart_sub_posPart_le`,
  `Papers.«arxiv-2604.00226».smoothPosPart_tendstoUniformly`: uniform `O(δ)`
  convergence of `(·)_{+, δ}` to `max 0 ·`.
- `Papers.«arxiv-2604.00226».smoothPosPart_le_posPart_or_posPart_le_smoothPosPart`,
  `Papers.«arxiv-2604.00226».not_smoothPosPart_eq_posPart`: one-sided comparison
  against `max 0 ·` and mutual exclusivity.

## Source correspondence

Corresponds to Section 3.2
of `arXiv:2604.00226v2`:

- Assumption 3.2 → `SmoothingKernelAssump`
- eq. (3.5) → `smoothingDeriv`, `smoothPosPart`
- eq. (3.6) → `hasDerivAt_smoothingDeriv`,
  `hasDerivAt_smoothPosPart`, `contDiff_smoothPosPart_two`
- eq. (3.7) → `smoothPosPart_eq_ibp`
- eq. (3.8) →
  `smoothPosPart_sub_posPart_bounds`
- Lemma 3.1 →
  `smoothPosPart_tendstoUniformly` (i),
  `smoothPosPart_le_posPart_or_posPart_le_smoothPosPart` and
  `not_smoothPosPart_eq_posPart` (ii).

## Source notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Pointwise

namespace Papers.arxiv_2604_00226

/-! ### Smoothing kernel assumptions -/

/-- Assumptions on a probability density kernel `ζ : ℝ → ℝ` used to construct a
`C²` smoothing of the positive part function `x ↦ max 0 x`. -/
structure SmoothingKernelAssump (ζ : ℝ → ℝ) : Prop where
  /-- `ζ` is continuous on `ℝ`. -/
  continuous : Continuous ζ
  /-- `ζ` is globally bounded on `ℝ`. -/
  bounded : ∃ C : ℝ, ∀ x : ℝ, |ζ x| ≤ C
  /-- `ζ` is pointwise nonnegative. -/
  nonneg : ∀ x : ℝ, 0 ≤ ζ x
  /-- `ζ` integrates to `1` over `ℝ`. -/
  integral_eq_one : ∫ x : ℝ, ζ x = 1
  /-- `ζ` has finite first absolute moment `∫ |x| ζ(x) dx < ∞`. -/
  integrable_mul_abs : Integrable (fun x : ℝ ↦ ζ x * |x|)
  /-- Either the mean `∫ x ζ(x) dx` is nonpositive or `ζ` has zero negative-half
  absolute moment `∫_{-∞}^0 |x| ζ(x) dx = 0`. -/
  moment_or_support :
    (∫ x : ℝ, ζ x * x) ≤ 0 ∨ (∫ x in Iic (0 : ℝ), ζ x * |x|) = 0
  /-- The positivity set `{x : ℝ | 0 < ζ x}` is connected. -/
  isConnected_pos : IsConnected {x : ℝ | 0 < ζ x}

/-- Any kernel satisfying `SmoothingKernelAssump` is integrable over `ℝ`. -/
lemma SmoothingKernelAssump.integrable {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) :
    Integrable ζ := by
  by_contra h
  have h0 : ∫ x : ℝ, ζ x = 0 := integral_undef h
  linarith [hζ.integral_eq_one]

/-- The signed first moment integrand `x ↦ ζ x * x` is integrable. -/
lemma SmoothingKernelAssump.integrable_mul_id {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) :
    Integrable (fun x : ℝ ↦ ζ x * x) := by
  refine hζ.integrable_mul_abs.mono'
    (hζ.continuous.mul continuous_id).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ.nonneg x)]

/-! ### Definitions of the smoothing and its derivative -/

/-- The cumulative distribution function `A_δ(τ) = ∫_{-∞}^τ (1 / δ) ζ(σ / δ) dσ`
associated with the scaled kernel `ζ`. -/
noncomputable def smoothingDeriv (ζ : ℝ → ℝ) (δ τ : ℝ) : ℝ :=
  ∫ σ in Iic τ, (1 / δ) * ζ (σ / δ)

/-- The `δ`-smoothed positive part `(x)_{+, δ} = ∫_{-∞}^x A_δ(τ) dτ`. -/
noncomputable def smoothPosPart (ζ : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  ∫ τ in Iic x, smoothingDeriv ζ δ τ

/-- Unfolding identity for `smoothingDeriv`. -/
lemma smoothingDeriv_def (ζ : ℝ → ℝ) (δ τ : ℝ) :
    smoothingDeriv ζ δ τ = ∫ σ in Iic τ, (1 / δ) * ζ (σ / δ) :=
  (rfl)

/-- Unfolding identity for `smoothPosPart`. -/
lemma smoothPosPart_def (ζ : ℝ → ℝ) (δ x : ℝ) :
    smoothPosPart ζ δ x = ∫ τ in Iic x, smoothingDeriv ζ δ τ :=
  (rfl)

/-! ### Private change-of-variables and integrability helpers -/

private lemma smul_Iic_of_pos {c a : ℝ} (hc : 0 < c) :
    c • Iic a = Iic (c * a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left hx hc.le
  · intro hy
    refine ⟨c⁻¹ * y, ?_, mul_inv_cancel_left₀ hc.ne' y⟩
    have hmul := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hc.le)
    simpa [inv_mul_cancel_left₀ hc.ne'] using hmul

private lemma setIntegral_comp_div_Iic {f : ℝ → ℝ} {δ a : ℝ} (hδ : 0 < δ) :
    (∫ σ in Iic a, f (σ / δ)) = δ * ∫ u in Iic (a / δ), f u := by
  have h1 : (fun σ : ℝ ↦ f (σ / δ)) = fun σ : ℝ ↦ f (δ⁻¹ • σ) := by
    ext σ
    simp [div_eq_inv_mul]
  rw [h1, Measure.setIntegral_comp_smul_of_pos volume f (Iic a) (inv_pos.2 hδ)]
  simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul]
  rw [smul_Iic_of_pos (inv_pos.2 hδ), inv_mul_eq_div]

private lemma integrable_scaled_kernel {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun σ : ℝ ↦ (1 / δ) * ζ (σ / δ)) :=
  (hζ.integrable.comp_div hδ.ne').const_mul (1 / δ)

private lemma integrable_scaled_moment {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun σ : ℝ ↦ (σ / δ) * ζ (σ / δ)) := by
  have h : Integrable (fun u : ℝ ↦ u * ζ u) := by
    simpa [mul_comm] using hζ.integrable_mul_id
  exact h.comp_div hδ.ne'

/-! ### Basic properties of `smoothingDeriv` and `smoothPosPart` -/

/-- Change-of-variables representation `A_δ(τ) = ∫_{-∞}^{τ/δ} ζ(u) du`. -/
lemma smoothingDeriv_eq_integral_Iic {ζ : ℝ → ℝ} {δ τ : ℝ} (hδ : 0 < δ) :
    smoothingDeriv ζ δ τ = ∫ u in Iic (τ / δ), ζ u := by
  rw [smoothingDeriv_def, integral_const_mul, setIntegral_comp_div_Iic hδ]
  field_simp [hδ.ne']

/-- `A_δ(τ)` is nonnegative for every `τ ∈ ℝ`. -/
lemma smoothingDeriv_nonneg {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    0 ≤ smoothingDeriv ζ δ τ := by
  rw [smoothingDeriv_eq_integral_Iic hδ]
  exact setIntegral_nonneg measurableSet_Iic fun u _ ↦ hζ.nonneg u

/-- `A_δ(τ) ≤ 1` for every `τ ∈ ℝ`. -/
lemma smoothingDeriv_le_one {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    smoothingDeriv ζ δ τ ≤ 1 := by
  rw [smoothingDeriv_eq_integral_Iic hδ, ← hζ.integral_eq_one]
  exact setIntegral_le_integral hζ.integrable (Eventually.of_forall hζ.nonneg)

/-- `A_δ` is monotonically nondecreasing. -/
lemma smoothingDeriv_mono {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    Monotone (smoothingDeriv ζ δ) := by
  intro a b hab
  rw [smoothingDeriv_eq_integral_Iic hδ, smoothingDeriv_eq_integral_Iic hδ]
  exact setIntegral_mono_set hζ.integrable.integrableOn
    (Eventually.of_forall hζ.nonneg)
    (Eventually.of_forall (Iic_subset_Iic.2 (div_le_div_of_nonneg_right hab hδ.le)))

private lemma integrable_smoothing_prod {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q ↦ (1 / δ) * ζ (q.2 / δ)) p)
      ((volume.restrict (Iic x)).prod (volume.restrict (Iic x))) := by
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hcont : Continuous (fun q : ℝ × ℝ ↦ (1 / δ) * ζ (q.2 / δ)) :=
    continuous_const.mul (hζ.continuous.comp (continuous_snd.div_const δ))
  have haesm :
      AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ S.indicator (fun q ↦ (1 / δ) * ζ (q.2 / δ)) p)
        ((volume.restrict (Iic x)).prod (volume.restrict (Iic x))) :=
    (hcont.measurable.indicator hS).aestronglyMeasurable
  rw [integrable_prod_iff' haesm]
  have hinner : ∀ σ : ℝ,
      Integrable (fun τ : ℝ ↦ S.indicator (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ))
        (volume.restrict (Iic x)) := by
    intro σ
    have hEq : (fun τ : ℝ ↦ S.indicator (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)) =
        (Ici σ).indicator (fun _ : ℝ ↦ (1 / δ) * ζ (σ / δ)) := by
      ext τ
      by_cases h : σ ≤ τ <;> simp [S, h]
    rw [hEq, integrable_indicator_iff measurableSet_Ici]
    change Integrable (fun _ : ℝ ↦ (1 / δ) * ζ (σ / δ))
      ((volume.restrict (Iic x)).restrict (Ici σ))
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hfin : (volume.restrict (Ici σ ∩ Iic x)) univ < ⊤ := by
      rw [Measure.restrict_apply_univ, inter_comm,
        show Iic x ∩ Ici σ = Icc σ x by ext t; simp [and_comm]]
      exact measure_Icc_lt_top
    have : IsFiniteMeasure (volume.restrict (Ici σ ∩ Iic x)) := ⟨hfin⟩
    exact integrable_const _
  refine ⟨Eventually.of_forall hinner, ?_⟩
  have hnorm_eq : ∀ σ ∈ Iic x,
      (∫ τ in Iic x, ‖S.indicator (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)‖) =
        (x - σ) * ((1 / δ) * ζ (σ / δ)) := by
    intro σ hσ
    have hnonneg : 0 ≤ (1 / δ) * ζ (σ / δ) :=
      mul_nonneg (one_div_nonneg.2 hδ.le) (hζ.nonneg _)
    have hEq : (fun τ : ℝ ↦ ‖S.indicator (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)‖) =
        (Ici σ).indicator (fun _ : ℝ ↦ (1 / δ) * ζ (σ / δ)) := by
      ext τ
      by_cases h : σ ≤ τ
      · rw [Set.indicator_of_mem (show (τ, σ) ∈ S from h),
          Real.norm_of_nonneg hnonneg, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (show (τ, σ) ∉ S from h), norm_zero,
          Set.indicator_of_notMem h]
    rw [hEq, setIntegral_indicator measurableSet_Ici]
    rw [show Iic x ∩ Ici σ = Icc σ x by ext t; simp [and_comm]]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hσ)]
  have hmaj : IntegrableOn (fun σ : ℝ ↦ (x - σ) * ((1 / δ) * ζ (σ / δ))) (Iic x) := by
    have h1 : Integrable (fun σ : ℝ ↦ x * ((1 / δ) * ζ (σ / δ))) :=
      (integrable_scaled_kernel hζ hδ).const_mul x
    have h2 : Integrable (fun σ : ℝ ↦ (σ / δ) * ζ (σ / δ)) :=
      integrable_scaled_moment hζ hδ
    have heq : (fun σ : ℝ ↦ (x - σ) * ((1 / δ) * ζ (σ / δ))) =
        fun σ : ℝ ↦ x * ((1 / δ) * ζ (σ / δ)) - (σ / δ) * ζ (σ / δ) := by
      ext σ
      ring
    rw [heq]
    exact (h1.sub h2).integrableOn
  refine hmaj.congr_fun ?_ measurableSet_Iic
  intro σ hσ
  exact (hnorm_eq σ hσ).symm

/-- `A_δ` is integrable on `(-∞, x]` for every `x ∈ ℝ` and `δ > 0`. -/
lemma integrableOn_smoothingDeriv_Iic {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    IntegrableOn (smoothingDeriv ζ δ) (Iic x) := by
  have hprod := integrable_smoothing_prod hζ hδ x
  have hleft :
      IntegrableOn
        (fun τ ↦ ∫ σ in Iic x,
          Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ))
        (Iic x) :=
    hprod.integral_prod_left
  refine hleft.congr_fun ?_ measurableSet_Iic
  intro τ hτ
  dsimp only
  rw [smoothingDeriv_def]
  have hEq : (fun σ : ℝ ↦
      Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)) =
      (Iic τ).indicator (fun σ ↦ (1 / δ) * ζ (σ / δ)) := by
    ext σ
    by_cases h : σ ≤ τ <;> simp [h]
  rw [hEq, setIntegral_indicator measurableSet_Iic,
    inter_eq_right.2 (Iic_subset_Iic.2 hτ)]

/-- Fubini representation `(x)_{+, δ} = ∫_{-∞}^x (x - σ) (1 / δ) ζ(σ / δ) dσ`. -/
lemma smoothPosPart_eq_integral_sub_mul {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothPosPart ζ δ x = ∫ σ in Iic x, (x - σ) * ((1 / δ) * ζ (σ / δ)) := by
  have hprod := integrable_smoothing_prod hζ hδ x
  have hLHS :
      smoothPosPart ζ δ x =
        ∫ τ in Iic x, ∫ σ in Iic x,
          Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
            (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ) := by
    rw [smoothPosPart_def]
    refine setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ ?_
    rw [smoothingDeriv_def]
    have hEq : (fun σ : ℝ ↦
        Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
          (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)) =
        (Iic τ).indicator (fun σ ↦ (1 / δ) * ζ (σ / δ)) := by
      ext σ
      by_cases h : σ ≤ τ <;> simp [h]
    rw [hEq, setIntegral_indicator measurableSet_Iic,
      inter_eq_right.2 (Iic_subset_Iic.2 hτ)]
  have hRHS :
      (∫ σ in Iic x, ∫ τ in Iic x,
          Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
            (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)) =
        ∫ σ in Iic x, (x - σ) * ((1 / δ) * ζ (σ / δ)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun σ hσ ↦ ?_
    have hEq : (fun τ : ℝ ↦
        Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
          (fun q ↦ (1 / δ) * ζ (q.2 / δ)) (τ, σ)) =
        (Ici σ).indicator (fun _ : ℝ ↦ (1 / δ) * ζ (σ / δ)) := by
      ext τ
      by_cases h : σ ≤ τ <;> simp [h]
    rw [hEq, setIntegral_indicator measurableSet_Ici,
      show Iic x ∩ Ici σ = Icc σ x by ext t; simp [and_comm],
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hσ)]
  rw [hLHS, ← integral_prod _ hprod, integral_prod_symm _ hprod, hRHS]

/-- Integration-by-parts identity
`(x)_{+, δ} = -∫_{-∞}^x (σ / δ) ζ(σ / δ) dσ + A_δ(x) x`. -/
lemma smoothPosPart_eq_ibp {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothPosPart ζ δ x =
      -(∫ σ in Iic x, (σ / δ) * ζ (σ / δ)) + smoothingDeriv ζ δ x * x := by
  rw [smoothPosPart_eq_integral_sub_mul hζ hδ x]
  have h1 : IntegrableOn (fun σ : ℝ ↦ x * ((1 / δ) * ζ (σ / δ))) (Iic x) :=
    ((integrable_scaled_kernel hζ hδ).const_mul x).integrableOn
  have h2 : IntegrableOn (fun σ : ℝ ↦ (σ / δ) * ζ (σ / δ)) (Iic x) :=
    (integrable_scaled_moment hζ hδ).integrableOn
  have hEq : (fun σ : ℝ ↦ (x - σ) * ((1 / δ) * ζ (σ / δ))) =
      fun σ : ℝ ↦ x * ((1 / δ) * ζ (σ / δ)) - (σ / δ) * ζ (σ / δ) := by
    ext σ
    ring
  rw [hEq, integral_sub h1 h2, integral_const_mul, ← smoothingDeriv_def]
  ring

/-- The smoothed positive part `(x)_{+, δ}` is nonnegative. -/
lemma smoothPosPart_nonneg {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ smoothPosPart ζ δ x := by
  rw [smoothPosPart_def]
  exact setIntegral_nonneg measurableSet_Iic fun τ _ ↦ smoothingDeriv_nonneg hζ hδ τ

/-- The smoothed positive part `(·)_{+, δ}` is monotonically nondecreasing. -/
lemma smoothPosPart_mono {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    Monotone (smoothPosPart ζ δ) := by
  intro a b hab
  rw [smoothPosPart_def, smoothPosPart_def]
  exact setIntegral_mono_set (integrableOn_smoothingDeriv_Iic hζ hδ b)
    (Eventually.of_forall (smoothingDeriv_nonneg hζ hδ))
    (Eventually.of_forall (Iic_subset_Iic.2 hab))

/-! ### Derivatives and `C²` regularity -/

/-- Derivative of `A_δ`: `A_δ'(x) = (1 / δ) ζ(x / δ)`. -/
lemma hasDerivAt_smoothingDeriv {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothingDeriv ζ δ) ((1 / δ) * ζ (x / δ)) x := by
  have hint : Integrable (fun σ : ℝ ↦ (1 / δ) * ζ (σ / δ)) :=
    integrable_scaled_kernel hζ hδ
  have hcont : Continuous (fun σ : ℝ ↦ (1 / δ) * ζ (σ / δ)) :=
    continuous_const.mul (hζ.continuous.comp (continuous_id.div_const δ))
  have hEq : smoothingDeriv ζ δ =
      fun t : ℝ ↦
        (∫ σ in Iic x, (1 / δ) * ζ (σ / δ)) +
          ∫ σ in x..t, (1 / δ) * ζ (σ / δ) := by
    ext t
    rw [smoothingDeriv_def, ← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn
      hint.integrableOn]
    ring
  rw [hEq]
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ σ in x..t, (1 / δ) * ζ (σ / δ))
      ((1 / δ) * ζ (x / δ)) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  simpa using hd.const_add (∫ σ in Iic x, (1 / δ) * ζ (σ / δ))

/-- Derivative of `(·)_{+, δ}`: `(x)_{+, δ}' = A_δ(x)`. -/
lemma hasDerivAt_smoothPosPart {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothPosPart ζ δ) (smoothingDeriv ζ δ x) x := by
  have hcont : Continuous (smoothingDeriv ζ δ) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_smoothingDeriv hζ hδ t).continuousAt
  have hEq : smoothPosPart ζ δ =
      fun t : ℝ ↦
        (∫ τ in Iic x, smoothingDeriv ζ δ τ) +
          ∫ τ in x..t, smoothingDeriv ζ δ τ := by
    ext t
    rw [smoothPosPart_def,
      ← intervalIntegral.integral_Iic_sub_Iic (integrableOn_smoothingDeriv_Iic hζ hδ x)
        (integrableOn_smoothingDeriv_Iic hζ hδ t)]
    ring
  rw [hEq]
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ τ in x..t, smoothingDeriv ζ δ τ)
      (smoothingDeriv ζ δ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  simpa using hd.const_add (∫ τ in Iic x, smoothingDeriv ζ δ τ)

/-- The smoothed positive part `(·)_{+, δ}` is twice continuously differentiable
on `ℝ`. -/
theorem contDiff_smoothPosPart_two {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (smoothPosPart ζ δ) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothPosPart hζ hδ x).differentiableAt,
    fun h1 ↦ False.elim (by cases h1), ?_⟩
  have hderiv1 : deriv (smoothPosPart ζ δ) = smoothingDeriv ζ δ := by
    ext x
    exact (hasDerivAt_smoothPosPart hζ hδ x).deriv
  rw [hderiv1, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothingDeriv hζ hδ x).differentiableAt, ?_⟩
  have hderiv2 : deriv (smoothingDeriv ζ δ) = fun x ↦ (1 / δ) * ζ (x / δ) := by
    ext x
    exact (hasDerivAt_smoothingDeriv hζ hδ x).deriv
  rw [hderiv2]
  exact continuous_const.mul (hζ.continuous.comp (continuous_id.div_const δ))

/-! ### Uniform error bounds, one-sided dominance, `liminf`, and Lipschitz properties -/

/-- Lower error constant `Δ₁ = max (∫ σ ζ(σ) dσ) 0`. -/
noncomputable def smoothingLowerConst (ζ : ℝ → ℝ) : ℝ :=
  max (∫ σ : ℝ, σ * ζ σ) 0

/-- Upper error constant `Δ₂ = ∫_{-∞}^0 |σ| ζ(σ) dσ`. -/
noncomputable def smoothingUpperConst (ζ : ℝ → ℝ) : ℝ :=
  ∫ σ in Iic (0 : ℝ), |σ| * ζ σ

/-- Unfolding identity for `smoothingLowerConst`. -/
lemma smoothingLowerConst_def (ζ : ℝ → ℝ) :
    smoothingLowerConst ζ = max (∫ σ : ℝ, σ * ζ σ) 0 :=
  (rfl)

/-- Unfolding identity for `smoothingUpperConst`. -/
lemma smoothingUpperConst_def (ζ : ℝ → ℝ) :
    smoothingUpperConst ζ = ∫ σ in Iic (0 : ℝ), |σ| * ζ σ :=
  (rfl)

private lemma smoothingLowerConst_nonneg (ζ : ℝ → ℝ) :
    0 ≤ smoothingLowerConst ζ :=
  le_max_right _ _

/-- Uniform upper and lower error bounds
`-δ Δ₁ ≤ (x)_{+, δ} - max 0 x ≤ δ Δ₂` for all `x ∈ ℝ` and `δ > 0`. -/
theorem smoothPosPart_sub_posPart_bounds {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    -(δ * smoothingLowerConst ζ) ≤ smoothPosPart ζ δ x - max 0 x ∧
      smoothPosPart ζ δ x - max 0 x ≤ δ * smoothingUpperConst ζ := by
  have hint_id : Integrable (fun u : ℝ ↦ u * ζ u) := by
    simpa [mul_comm] using hζ.integrable_mul_id
  have hint_abs : Integrable (fun u : ℝ ↦ |u| * ζ u) := by
    simpa [mul_comm] using hζ.integrable_mul_abs
  have hcov :
      (∫ σ in Iic x, (σ / δ) * ζ (σ / δ)) = δ * ∫ u in Iic (x / δ), u * ζ u :=
    setIntegral_comp_div_Iic (f := fun u ↦ u * ζ u) hδ
  constructor
  · by_cases hx : 0 < x
    · have hmax : max 0 x = x := max_eq_right hx.le
      rw [hmax, smoothPosPart_eq_ibp hζ hδ x, hcov]
      have hA_sub :
          smoothingDeriv ζ δ x - 1 = -(∫ u in Ioi (x / δ), ζ u) := by
        rw [smoothingDeriv_eq_integral_Iic hδ, ← hζ.integral_eq_one,
          ← intervalIntegral.integral_Iic_add_Ioi hζ.integrable.integrableOn
            hζ.integrable.integrableOn]
        ring
      have hAx :
          -(δ * ∫ u in Iic (x / δ), u * ζ u) + smoothingDeriv ζ δ x * x - x =
            -(δ * ∫ u in Iic (x / δ), u * ζ u) -
              δ * ((x / δ) * ∫ u in Ioi (x / δ), ζ u) := by
        have hmul : smoothingDeriv ζ δ x * x - x = (smoothingDeriv ζ δ x - 1) * x := by
          ring
        rw [add_sub_assoc, hmul, hA_sub]
        field_simp [hδ.ne']
        ring
      rw [hAx]
      have htail :
          (x / δ) * ∫ u in Ioi (x / δ), ζ u ≤ ∫ u in Ioi (x / δ), u * ζ u := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hζ.integrable.const_mul _).integrableOn
          hint_id.integrableOn measurableSet_Ioi fun u hu ↦ ?_
        exact mul_le_mul_of_nonneg_right (le_of_lt hu) (hζ.nonneg u)
      have hsum :
          (∫ u in Iic (x / δ), u * ζ u) + (x / δ) * ∫ u in Ioi (x / δ), ζ u ≤
            ∫ u : ℝ, u * ζ u := by
        rw [← intervalIntegral.integral_Iic_add_Ioi (b := x / δ) hint_id.integrableOn
          hint_id.integrableOn]
        linarith
      have hle : ∫ u : ℝ, u * ζ u ≤ smoothingLowerConst ζ := le_max_left _ _
      nlinarith
    · have hxle : x ≤ 0 := le_of_not_gt hx
      have hmax : max 0 x = 0 := max_eq_left hxle
      rw [hmax, sub_zero]
      have h0 : 0 ≤ smoothPosPart ζ δ x := smoothPosPart_nonneg hζ hδ x
      have h1 : 0 ≤ δ * smoothingLowerConst ζ :=
        mul_nonneg hδ.le (smoothingLowerConst_nonneg ζ)
      linarith
  · rw [smoothPosPart_eq_ibp hζ hδ x, hcov]
    have hAx_le : smoothingDeriv ζ δ x * x ≤ max 0 x := by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left hx]
        exact mul_nonpos_of_nonneg_of_nonpos (smoothingDeriv_nonneg hζ hδ x) hx
      · rw [max_eq_right hx]
        nlinarith [smoothingDeriv_le_one hζ hδ x]
    have hneg_le : -(∫ u in Iic (x / δ), u * ζ u) ≤ smoothingUpperConst ζ := by
      rw [smoothingUpperConst_def]
      rcases le_total (x / δ) 0 with hxd | hxd
      · calc
          -(∫ u in Iic (x / δ), u * ζ u)
              = ∫ u in Iic (x / δ), (-u) * ζ u := by
                rw [← integral_neg]
                congr 1; ext u; ring
          _ = ∫ u in Iic (x / δ), |u| * ζ u := by
                refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
                rw [abs_of_nonpos (le_trans hu hxd)]
          _ ≤ ∫ u in Iic (0 : ℝ), |u| * ζ u :=
                setIntegral_mono_set hint_abs.integrableOn
                  (Eventually.of_forall fun u ↦ mul_nonneg (abs_nonneg u) (hζ.nonneg u))
                  (Eventually.of_forall (Iic_subset_Iic.2 hxd))
      · have hsplit :
            (∫ u in Iic (x / δ), u * ζ u) =
              (∫ u in Iic (0 : ℝ), u * ζ u) + ∫ u in Ioc (0 : ℝ) (x / δ), u * ζ u := by
          rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hint_id.integrableOn hint_id.integrableOn, Iic_union_Ioc_eq_Iic hxd]
        have hpos_part : 0 ≤ ∫ u in Ioc (0 : ℝ) (x / δ), u * ζ u :=
          setIntegral_nonneg measurableSet_Ioc fun u hu ↦
            mul_nonneg hu.1.le (hζ.nonneg u)
        have hneg_part :
            -(∫ u in Iic (0 : ℝ), u * ζ u) = ∫ u in Iic (0 : ℝ), |u| * ζ u := by
          rw [← integral_neg]
          refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
          rw [abs_of_nonpos hu]
          ring
        linarith
    nlinarith

/-- Uniform `O(δ)` absolute error bound between `(x)_{+, δ}` and `max 0 x`. -/
theorem abs_smoothPosPart_sub_posPart_le {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |smoothPosPart ζ δ x - max 0 x| ≤
      δ * max (smoothingLowerConst ζ) (smoothingUpperConst ζ) := by
  have ⟨hlo, hhi⟩ := smoothPosPart_sub_posPart_bounds hζ hδ x
  rw [abs_le]
  constructor
  · have h1 : smoothingLowerConst ζ ≤
        max (smoothingLowerConst ζ) (smoothingUpperConst ζ) := le_max_left _ _
    nlinarith
  · have h2 : smoothingUpperConst ζ ≤
        max (smoothingLowerConst ζ) (smoothingUpperConst ζ) := le_max_right _ _
    nlinarith

/-- Uniform convergence `(·)_{+, δ} → max 0 ·` as `δ ↓ 0`. -/
theorem smoothPosPart_tendstoUniformly {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) :
    TendstoUniformly (fun δ x ↦ smoothPosPart ζ δ x) (fun x ↦ max 0 x) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set M := max (smoothingLowerConst ζ) (smoothingUpperConst ζ)
  have hM : 0 ≤ M := le_trans (smoothingLowerConst_nonneg ζ) (le_max_left _ _)
  have hpos : 0 < ε / (M + 1) := div_pos hε (by linarith)
  have hIio : Iio (ε / (M + 1)) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hIio] with δ hδ_pos hδ_lt x
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |smoothPosPart ζ δ x - max 0 x| ≤ δ * M :=
      abs_smoothPosPart_sub_posPart_le hζ hδ_pos x
    _ ≤ δ * (M + 1) := by nlinarith [le_of_lt hδ_pos]
    _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hδ_lt (by linarith)
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- Given `δ > 0`, either `(·)_{+, δ} ≤ max 0 ·` everywhere or
`max 0 · ≤ (·)_{+, δ}` everywhere. -/
theorem smoothPosPart_le_posPart_or_posPart_le_smoothPosPart {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ, smoothPosPart ζ δ x ≤ max 0 x) ∨
      (∀ x : ℝ, max 0 x ≤ smoothPosPart ζ δ x) := by
  rcases hζ.moment_or_support with hmom | hsupp
  · right
    intro x
    have hlo := (smoothPosPart_sub_posPart_bounds hζ hδ x).1
    have hD1 : smoothingLowerConst ζ = 0 := by
      rw [smoothingLowerConst_def]
      have hcomm : (∫ σ : ℝ, σ * ζ σ) = ∫ σ : ℝ, ζ σ * σ := by
        congr 1; ext σ; ring
      rw [hcomm]
      exact max_eq_right hmom
    rw [hD1, mul_zero, neg_zero] at hlo
    linarith
  · left
    intro x
    have hhi := (smoothPosPart_sub_posPart_bounds hζ hδ x).2
    have hD2 : smoothingUpperConst ζ = 0 := by
      rw [smoothingUpperConst_def]
      have hcomm : (∫ σ in Iic (0 : ℝ), |σ| * ζ σ) = ∫ σ in Iic (0 : ℝ), ζ σ * |σ| := by
        congr 1; ext σ; ring
      rw [hcomm, hsupp]
    rw [hD2, mul_zero] at hhi
    linarith

/-- The smoothing `(·)_{+, δ}` never coincides pointwise with `max 0 ·`
(so the two one-sided alternatives are mutually exclusive). -/
theorem not_smoothPosPart_eq_posPart {ζ : ℝ → ℝ}
    (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, smoothPosPart ζ δ x ≠ max 0 x := by
  by_contra hall
  push Not at hall
  have hdiff_zero : DifferentiableAt ℝ (fun x : ℝ ↦ max (0 : ℝ) x) 0 := by
    have hfun : (fun x : ℝ ↦ max (0 : ℝ) x) = smoothPosPart ζ δ := by
      ext x
      exact (hall x).symm
    rw [hfun]
    exact (hasDerivAt_smoothPosPart hζ hδ 0).differentiableAt
  have hd : HasDerivAt (fun x : ℝ ↦ max (0 : ℝ) x)
      (deriv (fun x : ℝ ↦ max (0 : ℝ) x) 0) 0 := hdiff_zero.hasDerivAt
  have hright : HasDerivWithinAt (fun x : ℝ ↦ max (0 : ℝ) x) 1 (Ici 0) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr ?_ (by simp)
    intro x hx
    exact max_eq_right hx
  have hleft : HasDerivWithinAt (fun x : ℝ ↦ max (0 : ℝ) x) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ (by simp)
    intro x hx
    exact max_eq_left hx
  have h1 : deriv (fun x : ℝ ↦ max (0 : ℝ) x) 0 = 1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hright
  have h0 : deriv (fun x : ℝ ↦ max (0 : ℝ) x) 0 = 0 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft
  linarith

end Papers.arxiv_2604_00226
