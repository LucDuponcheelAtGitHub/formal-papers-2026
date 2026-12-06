module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Algebra.Algebra.Bilinear
public import Papers.arxiv_2602_02106.SemiclassicalFlow
public import Papers.arxiv_2602_02106.TightBinding
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Krylov Trajectories, Operator-Growth Crossovers, and Compact Generating Functionals

Formalization of Section 7 (lines 1032--1100) and Appendix A (lines 1139--1170) of Murugan and
van Zyl (`arXiv:2602.02106v2`), proved under standard Lean axioms:
- Section 7 (`main.tex` lines 1032--1094): `HasDynamicalFreeEnergy`, `HasRealSCGF`,
  `countingCumulant`, `countingCumulant_eq_cumulant`, `HasKrylovSusceptibility`,
  `krylovRateFunction` (real tilt `θ = i χ ∈ ℝ` per Footnote 4), `crossoverLanczos`,
  `rationalCrossoverLanczos`, `crossover_growingManifold_log_growth`,
  `rationalCrossover_trajectory_log_growth`, `crossoverEscapeTime`, and
  `rationalCrossover_transitIntegral`.
- Appendix A (`main.tex` lines 1139--1168): `lanczosProd`, `lanczosRaise`, `lanczosDiag`,
  `lanczosLower`, `lanczosHamiltonianAction`, `lanczosZState`, `lanczosZOverlap` (sharp
  `Finset.range n` product `∏_{m=0}^{n-1} b_m^2` vs `main.tex:1159`), `eulerDeriv`,
  `eulerDeriv_lanczosZOverlap`, and `lanczosZState_factored_quotient`. -/

public section
noncomputable section

namespace Papers.arxiv_2602_02106

open Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

/-! ## 1. Dynamical Free Energy, Counting Cumulants, and Susceptibility -/

/-- Long-time dynamical free energy limit `Ψ(χ) = lim_{t → ∞} t⁻¹ logZ(χ, t)`. -/
@[nolint defsWithUnderscore]
def HasDynamicalFreeEnergy (logZ : ℝ → ℝ → ℂ) (Ψ : ℝ → ℂ) : Prop :=
  ∀ χ : ℝ, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * logZ χ t) atTop (𝓝 (Ψ χ))
theorem hasDynamicalFreeEnergy_def : HasDynamicalFreeEnergy = fun logZ Ψ ↦
    ∀ χ : ℝ, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * logZ χ t) atTop (𝓝 (Ψ χ)) := by rfl
@[simp] theorem hasDynamicalFreeEnergy_iff (logZ : ℝ → ℝ → ℂ) (Ψ : ℝ → ℂ) :
    HasDynamicalFreeEnergy logZ Ψ ↔
      ∀ χ : ℝ, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * logZ χ t) atTop (𝓝 (Ψ χ)) := by rfl
/-- Long-time real-tilted scaled CGF `ψ(θ) = lim_{t → ∞} t⁻¹ cgf_t(θ, t)`. -/
@[nolint defsWithUnderscore]
def HasRealSCGF (cgf_t : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * cgf_t θ t) atTop (𝓝 (ψ θ))
theorem hasRealSCGF_def : HasRealSCGF = fun cgf_t ψ ↦
    ∀ θ : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * cgf_t θ t) atTop (𝓝 (ψ θ)) := by rfl
@[simp] theorem hasRealSCGF_iff (cgf_t : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) :
    HasRealSCGF cgf_t ψ ↔ ∀ θ : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * cgf_t θ t) atTop (𝓝 (ψ θ)) := by rfl
/-- Counting-field cumulant `κ_m = (-i)^m (d^m / dχ^m) logZ(χ)|_{χ = 0}`. -/
@[nolint defsWithUnderscore]
def countingCumulant (logZ : ℝ → ℂ) (m : ℕ) : ℂ := (-Complex.I) ^ m * iteratedDeriv m logZ 0
theorem countingCumulant_def :
    countingCumulant = fun logZ m ↦ (-Complex.I) ^ m * iteratedDeriv m logZ 0 := by rfl
@[simp] theorem countingCumulant_apply (logZ : ℝ → ℂ) (m : ℕ) :
    countingCumulant logZ m = (-Complex.I) ^ m * iteratedDeriv m logZ 0 := by rfl

private lemma iteratedDeriv_comp_ofReal_const_mul {G : ℂ → ℂ} (c : ℂ) : ∀ (k : ℕ) {x : ℝ},
    AnalyticAt ℂ G (c * (x : ℂ)) →
      iteratedDeriv k (fun s : ℝ ↦ G (c * (s : ℂ))) x = c ^ k * iteratedDeriv k G (c * (x : ℂ))
  | 0, _, _ => by simp
  | k + 1, x, hG => by
    have hev : iteratedDeriv k (fun s : ℝ ↦ G (c * (s : ℂ))) =ᶠ[𝓝 x]
        fun s : ℝ ↦ c ^ k * iteratedDeriv k G (c * (s : ℂ)) :=
      ((continuous_const.mul Complex.continuous_ofReal).continuousAt.eventually
        ((isOpen_analyticAt ℂ G).mem_nhds hG)).mono fun _ ↦ iteratedDeriv_comp_ofReal_const_mul c k
    have hGk : AnalyticAt ℂ (iteratedDeriv k G) (c * (x : ℂ)) := by
      rw [iteratedDeriv_eq_iterate]; exact hG.iterated_deriv k
    have hd : HasDerivAt (fun w : ℂ ↦ iteratedDeriv k G (c * w))
        (deriv (iteratedDeriv k G) (c * (x : ℂ)) * c) (x : ℂ) :=
      ((hGk.differentiableAt.hasDerivAt.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul c)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd.comp_ofReal.const_mul (c ^ k)).deriv,
      ← iteratedDeriv_succ]; ring
private lemma iteratedDeriv_ofReal_comp (f : ℝ → ℝ) : ∀ (k : ℕ) (x : ℝ),
    iteratedDeriv k (fun θ : ℝ ↦ (f θ : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ)
  | 0, _ => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun θ : ℝ ↦ (f θ : ℂ)) =
      fun θ : ℝ ↦ ((iteratedDeriv k f θ : ℝ) : ℂ) from funext (iteratedDeriv_ofReal_comp f k),
      iteratedDeriv_succ]
    let fk : ℝ → ℝ := fun θ ↦ iteratedDeriv k f θ
    change deriv (fun θ : ℝ ↦ (fk θ : ℂ)) x = ((deriv fk x : ℝ) : ℂ)
    by_cases hd : DifferentiableAt ℝ fk x
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
    · have hdC : ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ (fk θ : ℂ)) x := fun hc ↦
        hd ((Complex.reCLM.differentiableAt.comp x hc).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))
      rw [deriv_zero_of_not_differentiableAt hdC, deriv_zero_of_not_differentiableAt hd,
        Complex.ofReal_zero]

/-- Wick-rotation bridge from `countingCumulant logZ m` to `ProbabilityTheory.cumulant X m μ` when
`G : ℂ → ℂ` is complex `C^m` at `0`, agrees with `cgf X μ` on `(-r, r)`, and `logZ χ = G (i χ)`. -/
theorem countingCumulant_eq_cumulant {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {logZ : ℝ → ℂ} {G : ℂ → ℂ} {r : ℝ} {m : ℕ} (hr : 0 < r) (hG : ContDiffAt ℂ m G 0)
    (hreal : ∀ θ : ℝ, |θ| < r → G θ = (cgf X μ θ : ℂ))
    (hlogZ : ∀ᶠ χ : ℝ in 𝓝 0, logZ χ = G (Complex.I * χ)) :
    countingCumulant logZ m = (cumulant X m μ : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [countingCumulant_apply, pow_zero, one_mul, iteratedDeriv_zero, hlogZ.self_of_nhds]
    simpa [cumulant_def] using hreal 0 (by simpa using hr)
  · have hmn : ((m : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have han : AnalyticAt ℂ G 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
      (hG.eventually hmn).mono fun _ hz ↦ hz.differentiableAt (Nat.cast_ne_zero.mpr hm)
    have hI : iteratedDeriv m (fun χ : ℝ ↦ G (Complex.I * χ)) 0 =
        Complex.I ^ m * iteratedDeriv m G 0 := by
      simpa using iteratedDeriv_comp_ofReal_const_mul Complex.I m (x := 0) (by simpa using han)
    have h1 : iteratedDeriv m (fun θ : ℝ ↦ G (1 * (θ : ℂ))) 0 = iteratedDeriv m G 0 := by
      simpa using iteratedDeriv_comp_ofReal_const_mul (1 : ℂ) m (x := 0) (by simpa using han)
    have hev_r : (fun θ : ℝ ↦ G (1 * (θ : ℂ))) =ᶠ[𝓝 0] fun θ : ℝ ↦ (cgf X μ θ : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with θ hθ
      rw [one_mul]; exact hreal θ (by simpa [Real.dist_eq] using hθ)
    have hIc : (-Complex.I) ^ m * Complex.I ^ m = 1 := by
      rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
    have hev_Z : logZ =ᶠ[𝓝 0] fun χ : ℝ ↦ G (Complex.I * χ) := hlogZ
    rw [countingCumulant_apply, hev_Z.iteratedDeriv_eq m, hI, ← h1, hev_r.iteratedDeriv_eq m,
      iteratedDeriv_ofReal_comp, cumulant_def, ← mul_assoc, hIc, one_mul]
/-- First counting-field cumulant equals `∫ ω, X ω ∂μ` under exponential integrability. -/
theorem countingCumulant_one_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ))
    {logZ : ℝ → ℂ} {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : ContDiffAt ℂ (1 : ℕ) G 0)
    (hreal : ∀ θ : ℝ, |θ| < r → G θ = (cgf X μ θ : ℂ))
    (hlogZ : ∀ᶠ χ : ℝ in 𝓝 0, logZ χ = G (Complex.I * χ)) :
    countingCumulant logZ 1 = ((∫ ω, X ω ∂μ : ℝ) : ℂ) := by
  rw [countingCumulant_eq_cumulant hr hG hreal hlogZ, cumulant_one_eq_integral hX]
/-- Second counting-field cumulant equals `variance X μ` under exponential integrability. -/
theorem countingCumulant_two_eq_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ))
    {logZ : ℝ → ℂ} {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : ContDiffAt ℂ (2 : ℕ) G 0)
    (hreal : ∀ θ : ℝ, |θ| < r → G θ = (cgf X μ θ : ℂ))
    (hlogZ : ∀ᶠ χ : ℝ in 𝓝 0, logZ χ = G (Complex.I * χ)) :
    countingCumulant logZ 2 = (variance X μ : ℂ) := by
  rw [countingCumulant_eq_cumulant hr hG hreal hlogZ, cumulant_two_eq_variance hX]
/-- Long-time Krylov susceptibility `χ_K = lim_{t → ∞} t⁻¹ var_n(t)`. -/
@[nolint defsWithUnderscore]
def HasKrylovSusceptibility (var_n : ℝ → ℝ) (χ_K : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ * var_n t) atTop (𝓝 χ_K)
theorem hasKrylovSusceptibility_def : HasKrylovSusceptibility = fun var_n χ_K ↦
    Tendsto (fun t : ℝ ↦ t⁻¹ * var_n t) atTop (𝓝 χ_K) := by rfl
@[simp] theorem hasKrylovSusceptibility_iff (var_n : ℝ → ℝ) (χ_K : ℝ) :
    HasKrylovSusceptibility var_n χ_K ↔ Tendsto (fun t : ℝ ↦ t⁻¹ * var_n t) atTop (𝓝 χ_K) := by rfl
/-- Linear CGF scaling `cgf_t θ t = t * ψ θ` yields Krylov susceptibility `iteratedDeriv 2 ψ 0`. -/
theorem hasKrylovSusceptibility_of_linear_cgf (ψ : ℝ → ℝ) :
    HasKrylovSusceptibility (fun t ↦ iteratedDeriv 2 (fun θ ↦ t * ψ θ) 0) (iteratedDeriv 2 ψ 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [iteratedDeriv_const_mul_field, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
/-- Variance susceptibility `iteratedDeriv 2 ψ 0` under linear CGF scaling near `0`. -/
theorem hasKrylovSusceptibility_variance_of_linear_cgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X_t : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}
    (hX : ∀ᶠ t : ℝ in atTop, 0 ∈ interior (integrableExpSet (X_t t) μ))
    (hlin : ∀ᶠ t : ℝ in atTop, cgf (X_t t) μ =ᶠ[𝓝 0] fun θ ↦ t * ψ θ) :
    HasKrylovSusceptibility (fun t ↦ variance (X_t t) μ) (iteratedDeriv 2 ψ 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hX, hlin] with t ht htX htlin
    rw [← cumulant_two_eq_variance htX, cumulant_def, htlin.iteratedDeriv_eq 2,
      iteratedDeriv_const_mul_field, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-! ## 2. Large-Deviation Rate Function via Legendre--Fenchel Conjugacy -/

/-- Large-deviation rate function `Φ(v) = sup_{θ ∈ ℝ} (θ v - ψ(θ))` via `fenchelConjugate`. -/
@[nolint defsWithUnderscore]
def krylovRateFunction (ψ : ℝ → EReal) (v : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) ψ v
theorem krylovRateFunction_def :
    krylovRateFunction = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) := by rfl
@[simp] theorem krylovRateFunction_apply (ψ : ℝ → EReal) (v : ℝ) :
    krylovRateFunction ψ v = ⨆ θ : ℝ, (((θ * v : ℝ) : EReal) - ψ θ) := by
  rw [krylovRateFunction, TauCeti.fenchelConjugate_apply]; rfl
/-- Convexity of the epigraph of `krylovRateFunction ψ`. -/
theorem convex_epigraph_krylovRateFunction (ψ : ℝ → EReal) :
    Convex ℝ {p : ℝ × ℝ | krylovRateFunction ψ p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) ψ
/-- Lower semicontinuity of `krylovRateFunction ψ` on `ℝ`. -/
theorem lowerSemicontinuous_krylovRateFunction (ψ : ℝ → EReal) :
    LowerSemicontinuous (krylovRateFunction ψ) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun _ ↦ continuous_const.mul continuous_id) ψ
/-- Non-negativity `0 ≤ krylovRateFunction ψ v` whenever `ψ 0 ≤ 0`. -/
theorem krylovRateFunction_nonneg {ψ : ℝ → EReal} (h0 : ψ 0 ≤ 0) (v : ℝ) :
    0 ≤ krylovRateFunction ψ v := by
  refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) ψ 0 v)
  change (0 : EReal) ≤ (((0 * v : ℝ) : EReal) - ψ 0); rw [zero_mul, EReal.coe_zero]
  induction hψ : ψ 0 using EReal.rec with
  | bot => simp
  | coe r =>
    rw [hψ] at h0; have hr : r ≤ 0 := EReal.coe_le_coe_iff.mp h0
    rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  | top => rw [hψ] at h0; exact absurd h0 (by simp)
/-- Vanishing of `krylovRateFunction` at `v₀` when `ψ₀ 0 = 0` and `∀ θ, θ * v₀ ≤ ψ₀ θ`. -/
theorem krylovRateFunction_eq_zero_of_minorant {ψ₀ : ℝ → ℝ} {v₀ : ℝ} (h0 : ψ₀ 0 = 0)
    (hmin : ∀ θ : ℝ, θ * v₀ ≤ ψ₀ θ) : krylovRateFunction (fun θ ↦ (ψ₀ θ : EReal)) v₀ = 0 := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun θ ↦ ?_)
    (krylovRateFunction_nonneg (by simp [h0]) v₀)
  change (((θ * v₀ : ℝ) : EReal) - (ψ₀ θ : EReal)) ≤ (0 : EReal)
  rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [hmin θ]
/-- Vanishing of `krylovRateFunction` at `v₀` for convex `ψ₀` with `ψ₀ 0 = 0` and `ψ₀'(0) = v₀`. -/
theorem krylovRateFunction_eq_zero_of_convexOn {ψ₀ : ℝ → ℝ} {v₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ₀) (h0 : ψ₀ 0 = 0) (hd : HasDerivAt ψ₀ v₀ 0) :
    krylovRateFunction (fun θ ↦ (ψ₀ θ : EReal)) v₀ = 0 := by
  refine krylovRateFunction_eq_zero_of_minorant h0 fun θ ↦ ?_
  rcases lt_trichotomy θ 0 with hθ | rfl | hθ
  · have hsl := hconv.slope_le_of_hasDerivAt (Set.mem_univ θ) (Set.mem_univ 0) hθ hd
    rw [slope_def_field, h0, zero_sub, zero_sub] at hsl
    linarith [(div_le_iff₀ (neg_pos.mpr hθ)).mp hsl]
  · simp [h0]
  · have hsl := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ θ) hθ hd
    rw [slope_def_field, h0, sub_zero, sub_zero] at hsl; linarith [(le_div_iff₀ hθ).mp hsl]
/-- Quadratic SCGF `ψ₀(θ) = v₀ θ + (χ_K / 2) θ^2` (`0 < χ_K`) has rate `(v - v₀)^2 / (2 χ_K)`. -/
theorem krylovRateFunction_quadratic {v₀ χ_K : ℝ} (hχ : 0 < χ_K) (v : ℝ) :
    krylovRateFunction (fun θ ↦ ((v₀ * θ + (χ_K / 2) * θ ^ 2 : ℝ) : EReal)) v =
      (((v - v₀) ^ 2 / (2 * χ_K) : ℝ) : EReal) := by
  have hsq : ∀ θ : ℝ, θ * v - (v₀ * θ + (χ_K / 2) * θ ^ 2) =
      (v - v₀) ^ 2 / (2 * χ_K) - (χ_K / 2) * (θ - (v - v₀) / χ_K) ^ 2 := fun θ ↦ by
    have hne : χ_K ≠ 0 := hχ.ne'; field_simp; ring
  refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun θ ↦ ?_) ?_
  · change (((θ * v : ℝ) : EReal) - ((v₀ * θ + (χ_K / 2) * θ ^ 2 : ℝ) : EReal)) ≤ _
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hsq θ]; nlinarith [sq_nonneg (θ - (v - v₀) / χ_K)]
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun θ ↦ ((v₀ * θ + (χ_K / 2) * θ ^ 2 : ℝ) : EReal)) ((v - v₀) / χ_K) v)
    change (((v - v₀) ^ 2 / (2 * χ_K) : ℝ) : EReal) ≤ ((((v - v₀) / χ_K * v : ℝ) : EReal) - _)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hsq ((v - v₀) / χ_K), sub_self]; norm_num

/-! ## 3. Integrability--Chaos Crossover Profile and Escape Time -/

/-- Coarse-grained crossover Lanczos profile `b(n) = α * n * f(n / nStar) + γ`. -/
@[nolint defsWithUnderscore]
def crossoverLanczos (α γ nStar : ℝ) (f : ℝ → ℝ) (n : ℝ) : ℝ := α * n * f (n / nStar) + γ
theorem crossoverLanczos_def :
    crossoverLanczos = fun α γ nStar f n ↦ α * n * f (n / nStar) + γ := by rfl
@[simp] theorem crossoverLanczos_apply (α γ nStar : ℝ) (f : ℝ → ℝ) (n : ℝ) :
    crossoverLanczos α γ nStar f n = α * n * f (n / nStar) + γ := by rfl
/-- Rational interpolation crossover Lanczos profile with `f(x) = x / (1 + x)`. -/
@[nolint defsWithUnderscore]
def rationalCrossoverLanczos (α γ nStar n : ℝ) : ℝ :=
  crossoverLanczos α γ nStar (fun x ↦ x / (1 + x)) n
theorem rationalCrossoverLanczos_def : rationalCrossoverLanczos = fun α γ nStar n ↦
    crossoverLanczos α γ nStar (fun x ↦ x / (1 + x)) n := by rfl
@[simp] theorem rationalCrossoverLanczos_apply (α γ nStar n : ℝ) :
    rationalCrossoverLanczos α γ nStar n = α * n * ((n / nStar) / (1 + n / nStar)) + γ := by rfl
private lemma rationalCrossoverLanczos_eq_div {α γ nStar n : ℝ} (hstar : nStar ≠ 0)
    (hsum : n + nStar ≠ 0) :
    rationalCrossoverLanczos α γ nStar n = α * n ^ 2 / (n + nStar) + γ := by
  have h1 : 1 + n / nStar ≠ 0 := fun h0 ↦ hsum <| by
    have hmul := congrArg (· * nStar) h0
    simp only [add_mul, one_mul, div_mul_cancel₀ _ hstar, zero_mul] at hmul; linarith
  have hsum' : nStar + n ≠ 0 := add_comm nStar n ▸ hsum
  rw [rationalCrossoverLanczos_apply]; field_simp; ring
/-- Exact Laurent decomposition `b(n) = α * n + (γ - α * nStar) + α * nStar^2 / (n + nStar)`. -/
theorem rationalCrossoverLanczos_decomp {α γ nStar n : ℝ} (hstar : nStar ≠ 0)
    (hsum : n + nStar ≠ 0) : rationalCrossoverLanczos α γ nStar n =
      α * n + (γ - α * nStar) + α * nStar ^ 2 / (n + nStar) := by
  rw [rationalCrossoverLanczos_eq_div hstar hsum]; field_simp; ring
/-- Small-`n` quadratic scaling `(b(n) - γ) / (α * n^2 / nStar) → 1` as `n → 0⁺`. -/
theorem rationalCrossoverLanczos_small_n {α γ nStar : ℝ} (hα : α ≠ 0) (hstar : 0 < nStar) :
    Tendsto (fun n ↦ (rationalCrossoverLanczos α γ nStar n - γ) / (α * n ^ 2 / nStar))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun n : ℝ ↦ nStar / (n + nStar)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
  refine (by simpa [zero_add, div_self hstar.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun n : ℝ ↦ nStar / (n + nStar)) (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  have hn_pos : 0 < n := hn; have := hn_pos.ne'; have := hstar.ne'
  rw [rationalCrossoverLanczos_eq_div hstar.ne' (by linarith), add_sub_cancel_right]; field_simp
/-- Exact derivative `b'(n) = α * (1 - nStar^2 / (n + nStar)^2)`. -/
theorem hasDerivAt_rationalCrossoverLanczos {α γ nStar n : ℝ} (hstar : nStar ≠ 0)
    (hsum : n + nStar ≠ 0) : HasDerivAt (rationalCrossoverLanczos α γ nStar)
      (α * (1 - nStar ^ 2 / (n + nStar) ^ 2)) n := by
  have hev : rationalCrossoverLanczos α γ nStar =ᶠ[𝓝 n]
      fun x ↦ α * x + (γ - α * nStar) + α * nStar ^ 2 * (x + nStar)⁻¹ := by
    filter_upwards [(isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds hsum]
      with x (hx : x + nStar ≠ 0) using
        (rationalCrossoverLanczos_decomp hstar hx).trans (by rw [div_eq_mul_inv])
  have hd1 : HasDerivAt (fun x : ℝ ↦ α * x + (γ - α * nStar)) α n :=
    ((((hasDerivAt_id n).const_mul α).add_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ α * nStar ^ 2 * (x + nStar)⁻¹)
      (α * nStar ^ 2 * (-((n + nStar) ^ 2)⁻¹)) n :=
    (((((hasDerivAt_id n).add_const nStar).inv hsum).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; ring)
  exact ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv (by ring)
/-- Large-`n` asymptotic linear slope `b(n) / n → α` as `n → ∞`. -/
theorem rationalCrossoverLanczos_div_tendsto {α γ nStar : ℝ} (hstar : 0 < nStar) :
    Tendsto (fun n ↦ rationalCrossoverLanczos α γ nStar n / n) atTop (𝓝 α) := by
  have h1 : Tendsto (fun n : ℝ ↦ (γ - α * nStar) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun n : ℝ ↦ α * nStar ^ 2 / (n * (n + nStar))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_id.atTop_mul_atTop₀ (tendsto_id.atTop_add tendsto_const_nhds))
  refine (by simpa using ((tendsto_const_nhds (x := α)).add h1).add h2 :
    Tendsto (fun n : ℝ ↦ α + (γ - α * nStar) / n + α * nStar ^ 2 / (n * (n + nStar)))
      atTop (𝓝 α)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [rationalCrossoverLanczos_decomp hstar.ne' (by linarith)]; have := hn.ne'; field_simp
/-- Large-`n` derivative convergence `b'(n) → α` as `n → ∞`. -/
theorem deriv_rationalCrossoverLanczos_tendsto {α γ nStar : ℝ} (hstar : 0 < nStar) :
    Tendsto (fun n ↦ deriv (rationalCrossoverLanczos α γ nStar) n) atTop (𝓝 α) := by
  have hsq : Tendsto (fun n : ℝ ↦ nStar ^ 2 / (n + nStar) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| by
      simpa [sq] using (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
        (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim := (tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq)
  simp only [sub_zero, mul_one] at hlim; exact hlim.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact ((hasDerivAt_rationalCrossoverLanczos hstar.ne' (by linarith)).deriv).symm
/-- Weak-hyperbolicity bounds `0 ≤ b'(n) ≤ α * c * (c + 2) / (c + 1)^2` on `[0, c * nStar]`. -/
theorem deriv_rationalCrossoverLanczos_bounds {α γ nStar c n : ℝ}
    (hα : 0 < α) (hstar : 0 < nStar) (hc : 0 ≤ c) (hn0 : 0 ≤ n) (hnc : n ≤ c * nStar) :
    0 ≤ deriv (rationalCrossoverLanczos α γ nStar) n ∧
      deriv (rationalCrossoverLanczos α γ nStar) n ≤ α * (c * (c + 2) / (c + 1) ^ 2) := by
  have hsum : 0 < n + nStar := by linarith
  rw [(hasDerivAt_rationalCrossoverLanczos hstar.ne' hsum.ne').deriv]
  have hhigh : (n + nStar) ^ 2 ≤ (c + 1) ^ 2 * nStar ^ 2 := by
    have : n + nStar ≤ (c + 1) * nStar := by linarith
    nlinarith
  have hdiv_le := (div_le_one (sq_pos_of_pos hsum)).mpr (by nlinarith : nStar ^ 2 ≤ (n + nStar) ^ 2)
  have hone_le : 1 / (c + 1) ^ 2 ≤ nStar ^ 2 / (n + nStar) ^ 2 :=
    (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hsum)).mpr (by linarith)
  have hident : 1 - 1 / (c + 1) ^ 2 = c * (c + 2) / (c + 1) ^ 2 := by
    have hc1 : (c + 1) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'; field_simp; ring
  exact ⟨mul_nonneg hα.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hα.le⟩

private lemma tendsto_div_atTop_of_hasDerivAt_tendsto {g g' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ᶠ t : ℝ in atTop, HasDerivAt g (g' t) t) (hlim : Tendsto g' atTop (𝓝 L)) :
    Tendsto (fun t ↦ g t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hg; obtain ⟨T₂, hT₂⟩ := hlim (ε / 2) (half_pos hε)
  set T := max 0 (max T₁ T₂); set C := |g T - L * T|; have hT0 : 0 ≤ T := le_max_left _ _
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max (T + 1) (2 * C / ε + 1), fun t ht ↦ ?_⟩
  have htT : T ≤ t := by linarith [(le_max_left (T + 1) (2 * C / ε + 1)).trans ht]
  have ht_pos : 0 < t := by linarith [(le_max_left (T + 1) (2 * C / ε + 1)).trans ht]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc T t)
    (f := fun y ↦ g y - L * y) (f' := fun s ↦ g' s - L)
    (fun s hs ↦ ((((hT₁ s (hTT₁.trans hs.1)).sub ((hasDerivAt_id s).const_mul L)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hT₂ s (hTT₂.trans hs.1)).le) (convex_Icc T t)
    (Set.left_mem_Icc.mpr htT) (Set.right_mem_Icc.mpr htT)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at hmvt
  have htri : |g t - L * t| ≤ C + ε / 2 * t := by
    linarith [abs_sub_abs_le_abs_sub (g t - L * t) (g T - L * T), mul_nonneg (half_pos hε).le hT0]
  have hdiv : |g t / t - L| ≤ C / t + ε / 2 := by
    rw [show g t / t - L = (g t - L * t) / t by field_simp, abs_div, abs_of_pos ht_pos]
    simpa [add_div, mul_div_cancel_right₀ _ ht_pos.ne'] using
      div_le_div_of_nonneg_right htri ht_pos.le
  have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hε.le; field_simp at hmul
  rw [Real.dist_eq]; linarith [(div_lt_iff₀ ht_pos).mpr (by linarith : C < ε / 2 * t)]
private lemma monotoneOn_Ici_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t) (hg' : ∀ t : ℝ, 0 < t → 0 ≤ g' t) :
    MonotoneOn g (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hg t ht.le).deriv]; exact hg' t ht

/-- Equivalence between `IsSemiclassicalTrajectory b b' n (fun _ ↦ -π / 2)` and `n' = 2 * b(n)`. -/
theorem isSemiclassicalTrajectory_growingManifold_iff (b b' n : ℝ → ℝ) :
    IsSemiclassicalTrajectory b b' n (fun _ ↦ -Real.pi / 2) ↔
      ∀ t : ℝ, HasDerivAt n (2 * b (n t)) t := by
  rw [isSemiclassicalTrajectory_iff]
  refine ⟨fun h t ↦ (h t).1.congr_deriv (by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring),
    fun h t ↦ ⟨(h t).congr_deriv (by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring),
      (hasDerivAt_const t (-Real.pi / 2)).congr_deriv
        (by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero])⟩⟩
/-- Late-time exponential growth rate `2 * α` along `p = -π / 2` for positive monotone `f → 1`. -/
theorem crossover_growingManifold_log_growth {α γ nStar : ℝ} {f n : ℝ → ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hstar : 0 < nStar) (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ioi 0)) (hf_lim : Tendsto f atTop (𝓝 1))
    (hn0 : 0 < n 0)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * crossoverLanczos α γ nStar f (n t)) t) :
    Tendsto (fun t ↦ Real.log (n t) / t) atTop (𝓝 (2 * α)) := by
  have hcont : ContinuousOn n (Set.Ici 0) :=
    fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt
  have hpos_d : ∀ s : ℝ, 0 < n s → 0 ≤ 2 * crossoverLanczos α γ nStar f (n s) := fun s hns ↦ by
    rw [crossoverLanczos_apply]
    linarith [mul_nonneg (mul_nonneg hα.le hns.le) (hf_pos _ (div_pos hns hstar)).le]
  have hn_pos : ∀ t : ℝ, 0 ≤ t → 0 < n t := fun t ht ↦ by
    by_contra hle; push Not at hle; let S : Set ℝ := Set.Icc 0 t ∩ {s : ℝ | n s ≤ 0}
    have hclosed : IsClosed S := (hcont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
    have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
    have hmem : sInf S ∈ S := hcomp.sInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (sInf S))
      (hcont.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ (hode s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hode s hs.1.le).deriv]; refine hpos_d s ?_
        by_contra hc; push Not at hc; exact not_le_of_gt hs.2
          (csInf_le hcomp.bddBelow ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, hc⟩)
    have hns : n (sInf S) ≤ 0 := hmem.2
    linarith [hmono (Set.left_mem_Icc.mpr hmem.1.1) (Set.right_mem_Icc.mpr hmem.1.1) hmem.1.1]
  have hn_ge : ∀ t : ℝ, 0 ≤ t → n 0 ≤ n t := fun t ht ↦ monotoneOn_Ici_of_hasDerivAt hode
    (fun s hs ↦ hpos_d s (hn_pos s hs.le)) Set.self_mem_Ici ht ht
  set δ := f (n 0 / nStar); have hδ_pos : 0 < δ := hf_pos _ (div_pos hn0 hstar)
  set c₀ := 2 * α * n 0 * δ with hc₀_def; have hc₀_pos : 0 < c₀ := by positivity
  have hn_lin : ∀ t : ℝ, 0 ≤ t → n 0 + c₀ * t ≤ n t := fun t ht ↦ by
    have hdm := monotoneOn_Ici_of_hasDerivAt (g := fun s ↦ n s - c₀ * s)
      (g' := fun s ↦ 2 * crossoverLanczos α γ nStar f (n s) - c₀)
      (fun s hs ↦ (((hode s hs).sub ((hasDerivAt_id s).const_mul c₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)) fun s hs ↦ by
        rw [crossoverLanczos_apply, hc₀_def]; have hns : n 0 ≤ n s := hn_ge s hs.le
        have hfx : δ ≤ f (n s / nStar) := hf_mono (div_pos hn0 hstar)
          (div_pos (hn0.trans_le hns) hstar) (div_le_div_of_nonneg_right hns hstar.le)
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul hns hfx hδ_pos.le (hn0.le.trans hns)) hα.le]
    linarith [hdm Set.self_mem_Ici ht ht]
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hn_lin t ht)
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hc₀_pos))
  have hlog_d : ∀ᶠ t : ℝ in atTop,
      HasDerivAt (fun s ↦ Real.log (n s)) (2 * (α * f (n t / nStar) + γ / n t)) t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; have hnt_ne := (hn_pos t ht).ne'
    refine ((hode t ht).log hnt_ne).congr_deriv ?_; rw [crossoverLanczos_apply]; field_simp
  exact tendsto_div_atTop_of_hasDerivAt_tendsto hlog_d <| by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (((tendsto_const_nhds (x := α)).mul (hf_lim.comp (hn_top.atTop_div_const hstar))).add
        (tendsto_const_nhds.div_atTop hn_top))
/-- Late-time exponential growth rate `2 * α` along `p = -π / 2` for `rationalCrossoverLanczos`. -/
theorem rationalCrossover_growingManifold_log_growth {α γ nStar : ℝ} {n : ℝ → ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hstar : 0 < nStar) (hn0 : 0 < n 0)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * rationalCrossoverLanczos α γ nStar (n t)) t) :
    Tendsto (fun t ↦ Real.log (n t) / t) atTop (𝓝 (2 * α)) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x / (1 + x)) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hinv : Tendsto (fun x : ℝ ↦ (x⁻¹ + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
  refine crossover_growingManifold_log_growth hα hγ hstar (fun x hx ↦ div_pos hx (by linarith))
    hmono (hinv.congr' ?_) hn0
    (fun t ht ↦ by simpa only [rationalCrossoverLanczos_def] using hode t ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  have := hx.ne'; have : 1 + x ≠ 0 := by positivity
  have : x⁻¹ + 1 ≠ 0 := by positivity
  field_simp
/-- Trajectory form of `rationalCrossover_growingManifold_log_growth` along `p = -π / 2`. -/
theorem rationalCrossover_trajectory_log_growth {α γ nStar : ℝ} {b' n : ℝ → ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hstar : 0 < nStar) (hn0 : 0 < n 0)
    (htraj : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt n (-2 * rationalCrossoverLanczos α γ nStar (n t) * Real.sin (-Real.pi / 2)) t ∧
      HasDerivAt (fun _ ↦ -Real.pi / 2) (-2 * b' (n t) * Real.cos (-Real.pi / 2)) t) :
    Tendsto (fun t ↦ Real.log (n t) / t) atTop (𝓝 (2 * α)) :=
  rationalCrossover_growingManifold_log_growth hα hγ hstar hn0 fun t ht ↦
    (htraj t ht).1.congr_deriv (by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring)
/-- Parametric crossover escape-time scale `t_*(α, nStar) = log(nStar) / (2 * α)`. -/
@[nolint defsWithUnderscore]
def crossoverEscapeTime (α nStar : ℝ) : ℝ := Real.log nStar / (2 * α)
theorem crossoverEscapeTime_def :
    crossoverEscapeTime = fun α nStar ↦ Real.log nStar / (2 * α) := by rfl
@[simp] theorem crossoverEscapeTime_apply (α nStar : ℝ) :
    crossoverEscapeTime α nStar = Real.log nStar / (2 * α) := by rfl
/-- Divergence `crossoverEscapeTime α nStar → ∞` as `nStar → ∞` for `0 < α`. -/
theorem tendsto_crossoverEscapeTime_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (crossoverEscapeTime α) atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity)
/-- Exact integral transit time of `rationalCrossoverLanczos α 0 nStar` from `n₀ > 0` to `nStar`. -/
theorem rationalCrossover_transitIntegral {α n₀ nStar : ℝ}
    (hα : 0 < α) (hn₀ : 0 < n₀) (hstar : 0 < nStar) :
    ∫ x in n₀..nStar, (2 * rationalCrossoverLanczos α 0 nStar x)⁻¹ =
      (Real.log (nStar / n₀) + nStar / n₀ - 1) / (2 * α) := by
  let F : ℝ → ℝ := fun x ↦ (Real.log x - nStar / x) / (2 * α)
  have hderiv : ∀ x ∈ Set.uIcc n₀ nStar,
      HasDerivAt F (2 * rationalCrossoverLanczos α 0 nStar x)⁻¹ x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (lt_min hn₀ hstar) hx.1; have hx_ne : x ≠ 0 := hx_pos.ne'
    have hd_div : HasDerivAt (fun y ↦ nStar / y) (-(nStar / x ^ 2)) x :=
      (((hasDerivAt_inv hx_ne).const_mul nStar).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp; rw [div_eq_mul_inv])).congr_deriv (by ring)
    refine ((((Real.hasDerivAt_log hx_ne).sub hd_div).div_const (2 * α)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [rationalCrossoverLanczos_eq_div hstar.ne' (by linarith), add_zero]
    have := hα.ne'; field_simp; ring
  have hcont : ContinuousOn (fun x ↦ (2 * rationalCrossoverLanczos α 0 nStar x)⁻¹)
      (Set.uIcc n₀ nStar) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (lt_min hn₀ hstar) hx.1
    refine (ContinuousAt.inv₀ (continuousAt_const.mul ?_) ?_).continuousWithinAt
    · simp only [rationalCrossoverLanczos_def, crossoverLanczos_def]
      exact ((continuousAt_const.mul continuousAt_id).mul
        ((continuousAt_id.div_const _).div (continuousAt_const.add (continuousAt_id.div_const _))
          (by dsimp; positivity))).add continuousAt_const
    · dsimp; rw [rationalCrossoverLanczos_eq_div hstar.ne' (by linarith), add_zero]; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, div_self hstar.ne', ← sub_div]
  rw [show (Real.log nStar - 1) - (Real.log n₀ - nStar / n₀) =
      (Real.log nStar - Real.log n₀) + nStar / n₀ - 1 by ring, Real.log_div hstar.ne' hn₀.ne']

/-! ## 4. Appendix A: Generalized Coherent States and Moment Generating Overlaps -/

/-- Cumulative Lanczos product `∏_{m = 0}^{n - 1} b_m`. -/
@[nolint defsWithUnderscore]
def lanczosProd (b : ℕ → ℝ) (n : ℕ) : ℝ := ∏ m ∈ Finset.range n, b m
theorem lanczosProd_def (b : ℕ → ℝ) (n : ℕ) : lanczosProd b n = ∏ m ∈ Finset.range n, b m := by rfl
@[simp] theorem lanczosProd_zero (b : ℕ → ℝ) : lanczosProd b 0 = 1 := by
  rw [lanczosProd, Finset.prod_range_zero]
@[simp] theorem lanczosProd_succ (b : ℕ → ℝ) (n : ℕ) :
    lanczosProd b (n + 1) = lanczosProd b n * b n := by
  rw [lanczosProd, lanczosProd, Finset.prod_range_succ]
/-- Squared cumulative Lanczos product `(lanczosProd b n)^2 = ∏_{m = 0}^{n - 1} b_m^2`. -/
theorem lanczosProd_sq (b : ℕ → ℝ) (n : ℕ) :
    (lanczosProd b n) ^ 2 = ∏ m ∈ Finset.range n, (b m) ^ 2 := by
  rw [lanczosProd_def, Finset.prod_pow]
/-- Lanczos raising operator `L_+` acting on `ℕ → ℂ`. -/
@[nolint defsWithUnderscore]
def lanczosRaise (b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else (b (k - 1) : ℂ) * φ (k - 1)
theorem lanczosRaise_def :
    lanczosRaise = fun b φ k ↦ if k = 0 then 0 else (b (k - 1) : ℂ) * φ (k - 1) := by rfl
@[simp] theorem lanczosRaise_zero (b : ℕ → ℝ) (φ : ℕ → ℂ) : lanczosRaise b φ 0 = 0 := by rfl
@[simp] theorem lanczosRaise_succ (b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) :
    lanczosRaise b φ (k + 1) = (b k : ℂ) * φ k := by rfl
/-- Lanczos diagonal operator `L_0` acting on `ℕ → ℂ`. -/
@[nolint defsWithUnderscore]
def lanczosDiag (a : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) : ℂ := (a k : ℂ) * φ k
theorem lanczosDiag_def : lanczosDiag = fun a φ k ↦ (a k : ℂ) * φ k := by rfl
@[simp] theorem lanczosDiag_apply (a : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) :
    lanczosDiag a φ k = (a k : ℂ) * φ k := by rfl
/-- Lanczos lowering operator `L_-` acting on `ℕ → ℂ`. -/
@[nolint defsWithUnderscore]
def lanczosLower (b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) : ℂ := (b k : ℂ) * φ (k + 1)
theorem lanczosLower_def : lanczosLower = fun b φ k ↦ (b k : ℂ) * φ (k + 1) := by rfl
@[simp] theorem lanczosLower_apply (b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) :
    lanczosLower b φ k = (b k : ℂ) * φ (k + 1) := by rfl
/-- Full tridiagonal Lanczos decomposition `H = L_+ + L_0 + L_-` on `ℕ → ℂ`. -/
@[nolint defsWithUnderscore]
def lanczosHamiltonianAction (a b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) : ℂ :=
  lanczosRaise b φ k + lanczosDiag a φ k + lanczosLower b φ k
theorem lanczosHamiltonianAction_def : lanczosHamiltonianAction = fun a b φ k ↦
    lanczosRaise b φ k + lanczosDiag a φ k + lanczosLower b φ k := by rfl
@[simp] theorem lanczosHamiltonianAction_apply (a b : ℕ → ℝ) (φ : ℕ → ℂ) (k : ℕ) :
    lanczosHamiltonianAction a b φ k =
      lanczosRaise b φ k + lanczosDiag a φ k + lanczosLower b φ k := by rfl

private lemma lanczosRaise_mul_krylovState (b : ℕ → ℝ) (c : ℂ) (m : ℕ) :
    lanczosRaise b (fun k ↦ c * krylovState m k) =
      fun k ↦ (c * (b m : ℂ)) * krylovState (m + 1) k := by
  ext (_ | k); · simp [krylovState_apply]
  simp only [lanczosRaise_succ, krylovState_apply, Nat.add_right_cancel_iff]
  rcases eq_or_ne k m with rfl | hne <;> simp [*]; ring
/-- Algebraic `n`-step raising identity `(L_+^n |K_0⟩)_k = (∏_{m < n} b_m) |K_n⟩_k`. -/
theorem iterate_lanczosRaise_krylovState_zero (b : ℕ → ℝ) (n : ℕ) :
    (lanczosRaise b)^[n] (krylovState 0) =
      fun k ↦ ((lanczosProd b n : ℂ) • krylovState n : KrylovChain) k := by
  induction n with
  | zero => ext k; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, show (fun k ↦ ((lanczosProd b m : ℂ) • krylovState m :
        KrylovChain) k) = fun k ↦ (lanczosProd b m : ℂ) * krylovState m k from funext fun k ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul],
      lanczosRaise_mul_krylovState]
    ext k; simp only [lanczosProd_succ, Complex.ofReal_mul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
private lemma iterate_lanczosLower_mul_krylovState (b : ℕ → ℝ) : ∀ (n : ℕ) (c : ℂ),
    (lanczosLower b)^[n] (fun k ↦ c * krylovState n k) =
      fun k ↦ c * (lanczosProd b n : ℂ) * krylovState 0 k
  | 0, _ => by ext k; simp
  | n + 1, c => by
    have h1 : lanczosLower b (fun k ↦ c * krylovState (n + 1) k) =
        fun k ↦ (c * (b n : ℂ)) * krylovState n k := by
      ext k; simp only [lanczosLower_apply, krylovState_apply, Nat.add_right_cancel_iff]
      rcases eq_or_ne k n with rfl | hne <;> simp [*]; ring
    rw [Function.iterate_succ_apply, h1, iterate_lanczosLower_mul_krylovState b n]
    ext k; simp only [lanczosProd_succ, Complex.ofReal_mul]; ring
/-- Vacuum expectation identity `(L_-^n (L_+^n |K_0⟩))_0 = ∏_{m = 0}^{n - 1} b_m^2`. -/
theorem iterate_lanczosLower_iterate_lanczosRaise_zero (b : ℕ → ℝ) (n : ℕ) :
    ((lanczosLower b)^[n] ((lanczosRaise b)^[n] (krylovState 0))) 0 =
      ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) := by
  have hR : (lanczosRaise b)^[n] (krylovState 0) =
      fun k ↦ (lanczosProd b n : ℂ) * krylovState n k := by
    rw [iterate_lanczosRaise_krylovState_zero]; ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hR, iterate_lanczosLower_mul_krylovState]
  simp only [krylovState_apply, ↓reduceIte, mul_one, ← sq, ← Complex.ofReal_pow, lanczosProd_sq]
/-- Norm-squared overlap `⟪L_+^n |K_0⟩, L_+^n |K_0⟩⟫_ℂ = ∏_{m = 0}^{n - 1} b_m^2`. -/
theorem inner_iterate_lanczosRaise_self (b : ℕ → ℝ) (n : ℕ) :
    ⟪(lanczosProd b n : ℂ) • krylovState n, (lanczosProd b n : ℂ) • krylovState n⟫_ℂ =
      ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) := by
  rw [inner_smul_left, inner_smul_right, inner_krylovState_self, mul_one, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← sq, lanczosProd_sq]
/-- Coordinate sequence `z^n / n! * ∏_{m < n} b_m` of `|z) = e^{z L_+} |K_0⟩`. -/
@[nolint defsWithUnderscore]
def lanczosZCoord (b : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n / (n.factorial : ℂ) * (lanczosProd b n : ℂ)
theorem lanczosZCoord_def :
    lanczosZCoord = fun b z n ↦ z ^ n / (n.factorial : ℂ) * (lanczosProd b n : ℂ) := by rfl
@[simp] theorem lanczosZCoord_apply (b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    lanczosZCoord b z n = z ^ n / (n.factorial : ℂ) * (lanczosProd b n : ℂ) := by rfl
private lemma norm_sq_lanczosZCoord (b : ℕ → ℝ) (z : ℂ) (n : ℕ) : ‖lanczosZCoord b z n‖ ^ 2 =
    ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2 := by
  rw [lanczosZCoord_apply, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, sq_abs, lanczosProd_sq, ← pow_mul, mul_comm n 2]
private lemma memℓp_lanczosZCoord {b : ℕ → ℝ} {z : ℂ} (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2)) :
    Memℓp (lanczosZCoord b z) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
    hsum.congr fun n ↦ by rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_sq_lanczosZCoord]
/-- Unnormalized generalized Krylov coherent state `|z) = e^{z L_+} |K_0⟩` in `KrylovChain`. -/
@[nolint defsWithUnderscore]
def lanczosZState (b : ℕ → ℝ) (z : ℂ) : KrylovChain := by
  classical exact if h : Memℓp (lanczosZCoord b z) 2 then ⟨lanczosZCoord b z, h⟩ else 0
/-- Coordinate evaluation of `lanczosZState b z` under square-summability. -/
theorem lanczosZState_apply {b : ℕ → ℝ} {z : ℂ} (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2)) (n : ℕ) :
    lanczosZState b z n = z ^ n / (n.factorial : ℂ) * (lanczosProd b n : ℂ) := by
  classical simp [lanczosZState, memℓp_lanczosZCoord hsum]
/-- Matrix element `⟪krylovState n, lanczosZState b z⟫_ℂ = z^n / n! * lanczosProd b n`. -/
theorem inner_krylovState_lanczosZState {b : ℕ → ℝ} {z : ℂ} (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2)) (n : ℕ) :
    ⟪krylovState n, lanczosZState b z⟫_ℂ = z ^ n / (n.factorial : ℂ) * (lanczosProd b n : ℂ) := by
  rw [inner_krylovState_left, lanczosZState_apply hsum]
/-- Bilinear analytic overlap series `lanczosZOverlap b w z` representing `(w̄ | z)`. -/
@[nolint defsWithUnderscore]
def lanczosZOverlap (b : ℕ → ℝ) (w z : ℂ) : ℂ :=
  ∑' n : ℕ, (w * z) ^ n / ((n.factorial : ℂ) ^ 2) * ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ)
theorem lanczosZOverlap_def : lanczosZOverlap = fun b w z ↦ ∑' n : ℕ,
    (w * z) ^ n / ((n.factorial : ℂ) ^ 2) * ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem lanczosZOverlap_apply (b : ℕ → ℝ) (w z : ℂ) : lanczosZOverlap b w z = ∑' n : ℕ,
    (w * z) ^ n / ((n.factorial : ℂ) ^ 2) * ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) := by rfl
/-- Diagonal coherent-state overlap `(z̄ | z) = ⟪lanczosZState b z, lanczosZState b z⟫_ℂ`. -/
theorem inner_lanczosZState_self {b : ℕ → ℝ} {z : ℂ} (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2)) :
    ⟪lanczosZState b z, lanczosZState b z⟫_ℂ = ∑' n : ℕ,
      ((‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
  rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← norm_sq_lanczosZCoord, lanczosZState_apply hsum, lanczosZCoord_apply]
/-- Identification of `⟪lanczosZState b z, lanczosZState b z⟫_ℂ` with `lanczosZOverlap`. -/
theorem inner_lanczosZState_eq_lanczosZOverlap {b : ℕ → ℝ} {z : ℂ} (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2)) :
    ⟪lanczosZState b z, lanczosZState b z⟫_ℂ = lanczosZOverlap b (starRingEnd ℂ z) z := by
  rw [inner_lanczosZState_self hsum, lanczosZOverlap_apply]; refine tsum_congr fun n ↦ ?_
  rw [Complex.conj_mul', pow_mul]; push_cast; rfl
/-- Iterated Euler differential operator `(z ∂_z)^m` on `ℂ → ℂ`. -/
@[nolint defsWithUnderscore]
def eulerDeriv : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | m + 1, f => fun z ↦ z * deriv (eulerDeriv m f) z
@[simp] theorem eulerDeriv_zero (f : ℂ → ℂ) : eulerDeriv 0 f = f := by rfl
@[simp] theorem eulerDeriv_succ (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    eulerDeriv (m + 1) f z = z * deriv (eulerDeriv m f) z := by rfl
/-- Monomial eigenfunction identity `(z ∂_z)^m (z^n) = n^m z^n` for all `m, n : ℕ`. -/
theorem eulerDeriv_pow (m n : ℕ) (z : ℂ) :
    eulerDeriv m (fun w ↦ w ^ n) z = (n : ℂ) ^ m * z ^ n := by
  induction m generalizing z with
  | zero => simp
  | succ k ih =>
    rw [eulerDeriv_succ, show eulerDeriv k (fun w ↦ w ^ n) = fun w ↦ (n : ℂ) ^ k * w ^ n
      from funext ih, ((hasDerivAt_pow n z).const_mul ((n : ℂ) ^ k)).deriv]
    rcases n with _ | p; · simp [zero_pow (Nat.succ_ne_zero k)]
    simp only [Nat.add_sub_cancel]; ring

private lemma summable_pow_mul_of_lt_radius {c : ℕ → ℂ} {R R₁ : ℝ} (hR₁ : 0 ≤ R₁) (hRR : R₁ < R)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ * R ^ n)) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖c n‖ * R₁ ^ n) := by
  have hR_pos : 0 < R := lt_of_le_of_lt hR₁ hRR
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (R₁ / R) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k <| by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR₁ hR_pos.le), div_lt_one hR_pos]; exact hRR
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff N] at hc ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hc
  have hd := hN (n + N) (Nat.le_add_left N n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  rw [show R₁ ^ (n + N) = (R₁ / R) ^ (n + N) * R ^ (n + N) by
    rw [← mul_pow, div_mul_cancel₀ _ hR_pos.ne'],
    show ((n + N : ℕ) : ℝ) ^ k * ‖c (n + N)‖ * ((R₁ / R) ^ (n + N) * R ^ (n + N)) =
      (((n + N : ℕ) : ℝ) ^ k * (R₁ / R) ^ (n + N)) * (‖c (n + N)‖ * R ^ (n + N)) by ring]
  simpa using mul_le_mul_of_nonneg_right hd.le (mul_nonneg (norm_nonneg _) (pow_nonneg hR_pos.le _))
private lemma eulerDeriv_powerSeries {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ * R ^ n)) : ∀ (m : ℕ) {w : ℂ}, ‖w‖ < R →
      eulerDeriv m (fun u ↦ ∑' n : ℕ, c n * u ^ n) w = ∑' n : ℕ, (n : ℂ) ^ m * c n * w ^ n
  | 0, _, _ => by simp
  | m + 1, w, hw => by
    set R₁ := (‖w‖ + R) / 2 with hR₁_def; have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    have ⟨hR₁_pos, hw_lt, hR₁_lt⟩ : 0 < R₁ ∧ ‖w‖ < R₁ ∧ R₁ < R :=
      ⟨by linarith, by linarith, by linarith⟩
    have hev : eulerDeriv m (fun u ↦ ∑' n : ℕ, c n * u ^ n) =ᶠ[𝓝 w]
        fun u ↦ ∑' n : ℕ, (n : ℂ) ^ m * c n * u ^ n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hw_lt : w ∈ Metric.ball 0 R₁)]
        with u hu using eulerDeriv_powerSeries hR hc m ((mem_ball_zero_iff.mp hu).trans hR₁_lt)
    have hu_dom := (summable_pow_mul_of_lt_radius hR₁_pos.le hR₁_lt hc (m + 1)).mul_left R₁⁻¹
    have hg0 : Summable (fun n : ℕ ↦ (n : ℂ) ^ m * c n * (0 : ℂ) ^ n) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hn)]
    have hb_term : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) R₁ →
        ‖(n : ℂ) ^ m * c n * ((n : ℂ) * u ^ (n - 1))‖ ≤
          R₁⁻¹ * ((n : ℝ) ^ (m + 1) * ‖c n‖ * R₁ ^ n) := fun n u hu ↦ by
      rcases n with _ | k; · simp [zero_pow (Nat.succ_ne_zero m)]
      have hpow := pow_le_pow_left₀ (norm_nonneg u) (mem_ball_zero_iff.mp hu).le k
      rw [Nat.add_sub_cancel]; simp only [norm_mul, norm_pow, Complex.norm_natCast]
      rw [show R₁⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (m + 1) * ‖c (k + 1)‖ * R₁ ^ (k + 1)) =
          ((k + 1 : ℕ) : ℝ) ^ m * ‖c (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * R₁ ^ k) by
        rw [pow_succ R₁ k, pow_succ ((k + 1 : ℕ) : ℝ) m]; have := hR₁_pos.ne'; field_simp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity)
    have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_dom Metric.isOpen_ball
      (convex_ball (0 : ℂ) R₁).isPreconnected
      (fun n u _ ↦ (hasDerivAt_pow n u).const_mul ((n : ℂ) ^ m * c n)) hb_term
      (Metric.mem_ball_self hR₁_pos) hg0 (by simpa using hw_lt)
    rw [eulerDeriv_succ, hev.deriv_eq, hd_tsum.deriv, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rcases n with _ | k; · simp [zero_pow (Nat.succ_ne_zero m)]
    simp only [Nat.add_sub_cancel, pow_succ]; ring
/-- Moment-generating property of `lanczosZOverlap`: `(z ∂_z)^m (w ↦ (z̄ | w))|_{w = z}` equals
`∑' n, n^m |⟨K_n | z)|^2` whenever `‖z‖ < r` lies inside a convergence disk. -/
theorem eulerDeriv_lanczosZOverlap {b : ℕ → ℝ} {z : ℂ} {r : ℝ} (hz : ‖z‖ < r)
    (hr : Summable (fun n : ℕ ↦
      r ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ k ∈ Finset.range n, (b k) ^ 2)) (m : ℕ) :
    eulerDeriv m (fun w ↦ lanczosZOverlap b (starRingEnd ℂ z) w) z =
      ∑' n : ℕ, (n : ℂ) ^ m * (‖⟪krylovState n, lanczosZState b z⟫_ℂ‖ ^ 2 : ℂ) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz
  have hsum_z := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz.le _) (sq_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) hr
  let c : ℕ → ℂ := fun n ↦ (starRingEnd ℂ z) ^ n / ((n.factorial : ℂ) ^ 2) *
    ((∏ k ∈ Finset.range n, (b k) ^ 2 : ℝ) : ℂ)
  have hfn : (fun w ↦ lanczosZOverlap b (starRingEnd ℂ z) w) = fun w ↦ ∑' n : ℕ, c n * w ^ n := by
    ext w; rw [lanczosZOverlap_apply]; refine tsum_congr fun n ↦ ?_; simp only [c, mul_pow]; ring
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hp : 0 ≤ ∏ k ∈ Finset.range n, (b k) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hzr : ‖z‖ ^ n * r ^ n ≤ r ^ (2 * n) := by
        rw [← mul_pow, pow_mul, sq]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz.le hr_pos.le) n
      simp only [c, norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      calc ‖z‖ ^ n / (n.factorial : ℝ) ^ 2 * (∏ k ∈ Finset.range n, (b k) ^ 2) * r ^ n
          = (‖z‖ ^ n * r ^ n) / (n.factorial : ℝ) ^ 2 * ∏ k ∈ Finset.range n, (b k) ^ 2 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzr (sq_nonneg _)) hp) hr
  rw [hfn, eulerDeriv_powerSeries hr_pos hc_sum m hz]; refine tsum_congr fun n ↦ ?_
  rw [inner_krylovState_lanczosZState hsum_z, ← lanczosZCoord_apply, ← Complex.ofReal_pow,
    norm_sq_lanczosZCoord]; simp only [c]
  have hzz : (starRingEnd ℂ z) ^ n * z ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.conj_mul', pow_mul]; push_cast; rfl
  calc (n : ℂ) ^ m * ((starRingEnd ℂ z) ^ n / ((n.factorial : ℂ) ^ 2) *
        ((∏ k ∈ Finset.range n, (b k) ^ 2 : ℝ) : ℂ)) * z ^ n
      = (n : ℂ) ^ m * (((starRingEnd ℂ z) ^ n * z ^ n) / ((n.factorial : ℂ) ^ 2) *
        ((∏ k ∈ Finset.range n, (b k) ^ 2 : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hzz]; push_cast; rfl
/-- Factored overlap quotient `(⟨z | L_+^n K_0⟩ ⟨L_+^n K_0 | z⟩) / ⟨L_+^n K_0 | L_+^n K_0⟩
= |⟨K_n | z⟩|^2` when `b k ≠ 0` for all `k < n`. -/
theorem lanczosZState_factored_quotient {b : ℕ → ℝ} {z : ℂ} {n : ℕ} (hb : ∀ k < n, b k ≠ 0) :
    (⟪lanczosZState b z, (lanczosProd b n : ℂ) • krylovState n⟫_ℂ *
        ⟪(lanczosProd b n : ℂ) • krylovState n, lanczosZState b z⟫_ℂ) /
      ⟪(lanczosProd b n : ℂ) • krylovState n, (lanczosProd b n : ℂ) • krylovState n⟫_ℂ =
    (‖⟪krylovState n, lanczosZState b z⟫_ℂ‖ ^ 2 : ℂ) := by
  have hp : (lanczosProd b n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    rw [lanczosProd_def]; exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hb k (Finset.mem_range.mp hk)
  rw [inner_iterate_lanczosRaise_self, ← lanczosProd_sq, Complex.ofReal_pow, inner_smul_right,
    inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm (lanczosZState b z) (krylovState n),
    ← Complex.conj_mul']; field_simp
/-- Entire convergence witness: if `|b m| ≤ C`, the overlap series converges for every `r ≥ 0`. -/
theorem summable_lanczosZ_of_le_const {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m : ℕ, |b m| ≤ C) (r : ℝ) (hr : 0 ≤ r) : Summable (fun n : ℕ ↦
      r ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2) := by
  have hexp : Summable (fun n : ℕ ↦ (r * C) ^ (2 * n) / ((n.factorial : ℝ) ^ 1)) := by
    simpa [pow_mul, pow_one] using Real.summable_pow_div_factorial ((r * C) ^ 2)
  have hprod : ∀ n : ℕ, ∏ m ∈ Finset.range n, (b m) ^ 2 ≤ C ^ (2 * n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.mul_succ, pow_add]
      exact mul_le_mul ih (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb k) 2)
        (sq_nonneg _) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hexp
  have hfac : (n.factorial : ℝ) ^ 1 ≤ (n.factorial : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  calc r ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2
      ≤ (r * C) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) := by
        rw [mul_pow, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_left (hprod n) (by positivity)
    _ ≤ (r * C) ^ (2 * n) / ((n.factorial : ℝ) ^ 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

end Papers.arxiv_2602_02106
