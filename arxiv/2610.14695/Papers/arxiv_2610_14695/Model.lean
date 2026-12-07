module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Model, Identified Curve, and Continuous Relevance Parameter

This module formalizes Section 2 of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- Working logistic propensity `expit`, `linearPred`, `workingPropensity`, conditional-independence
  exclusion restriction `ShadowExclusion`, propensity-weighted score `propensityWeightedScore`,
  the stacked estimating vector `momentVector`, and its `Z`-coordinate `zMomentCoord`.
- **The identified curve** (Proposition 2.1): local implicit-function existence, uniqueness,
  and derivative `-J(s)⁻¹ ∂F/∂s`, together with global open-closed continuation along any convex
  interval `S ⊆ ℝ` on which solutions remain precompact in the parameter domain.
- **Factorization of the identifying signal** (Lemma 2.1, eq. (5)):
  mean zero, unit-variance preservation, and covariance `ρ` for the continuous relevance
  parametrization `Z = ρ S + √(1 - ρ²) ν`, and exact factorization `E[g_Z(θ(s))] = ρ · φ(s)`
  along the identified curve.

## Main declarations

- `Papers.arxiv_2610_14695.expit`, `Papers.arxiv_2610_14695.workingPropensity`,
  `Papers.arxiv_2610_14695.ShadowExclusion`, `Papers.arxiv_2610_14695.propensityWeightedScore`,
  `Papers.arxiv_2610_14695.momentVector`, `Papers.arxiv_2610_14695.zMomentCoord`.
- `Papers.arxiv_2610_14695.existsUnique_local_identifiedCurve`,
  `Papers.arxiv_2610_14695.existsUnique_global_identifiedCurve`.
- `Papers.arxiv_2610_14695.relevanceParam`,
  `Papers.arxiv_2610_14695.integral_relevanceParam`,
  `Papers.arxiv_2610_14695.variance_relevanceParam`,
  `Papers.arxiv_2610_14695.cov_relevanceParam`,
  `Papers.arxiv_2610_14695.integral_zMomentCoord_eq_mul`.

## Source correspondence

- eq. (1): `expit`, `linearPred`, `workingPropensity`.
- eq. (2): `ShadowExclusion`.
- eq. (3): `propensityWeightedScore`, `weightingResidual`, `momentVector`,
  `zMomentCoord`.
- Proposition 2.1: `existsUnique_local_identifiedCurve`,
  `existsUnique_global_identifiedCurve`.
- eq. (4) & Lemma 2.1 (eq. (5)):
  `relevanceParam`, `integral_relevanceParam`, `variance_relevanceParam`, `cov_relevanceParam`,
  `integral_zMomentCoord_eq_mul`.

## Source notes

See `README.md` (`## Formalization Notes`) for global-continuation domain bounds on
Proposition 2.1.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Pointwise Topology ProbabilityTheory

/-! ### Working propensity, exclusion restriction, and moment coordinates -/

section PropensityModel

/-- Inverse logit link $\mathrm{expit}(u) = (1 + e^{-u})^{-1}$, realized via `Real.sigmoid`. -/
@[expose] noncomputable def expit (u : ℝ) : ℝ := Real.sigmoid u

/-- Definitional expansion of `expit`. -/
theorem expit_def : expit = Real.sigmoid := rfl

/-- Pointwise formula $\mathrm{expit}(u) = (1 + e^{-u})^{-1}$. -/
@[simp, grind =]
theorem expit_apply (u : ℝ) : expit u = (1 + exp (-u))⁻¹ := rfl

/-- Strict positivity of `expit`. -/
theorem expit_pos (u : ℝ) : 0 < expit u := Real.sigmoid_pos u

/-- Upper bound `expit u < 1`. -/
theorem expit_lt_one (u : ℝ) : expit u < 1 := Real.sigmoid_lt_one u

/-- Symmetry `expit (-u) = 1 - expit u`. -/
theorem expit_neg (u : ℝ) : expit (-u) = 1 - expit u := Real.sigmoid_neg u

/-- Reciprocal of `expit u` equals `1 + exp (-u)`. -/
theorem inv_expit_eq_one_add_exp (u : ℝ) : (expit u)⁻¹ = 1 + exp (-u) := by
  simp only [expit_apply, inv_inv]

/-- Data-dependent linear predictor $w = \langle \gamma_X, x \rangle + \gamma_Y y$ on an arbitrary
real inner product covariate space `E`. -/
@[expose] noncomputable def linearPred {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γX : E) (γY : ℝ) (y : ℝ) (x : E) : ℝ :=
  inner ℝ γX x + γY * y

/-- Definitional unfolding of `linearPred`. -/
theorem linearPred_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γX : E) (γY : ℝ) : linearPred γX γY = fun y x ↦ inner ℝ γX x + γY * y := rfl

/-- Pointwise evaluation of `linearPred`. -/
@[simp, grind =]
theorem linearPred_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γX : E) (γY y : ℝ) (x : E) :
    linearPred γX γY y x = inner ℝ γX x + γY * y := rfl

/-- Working response propensity $\pi_\gamma(y, x) = \mathrm{expit}(\gamma_0 +
\langle \gamma_X, x \rangle + \gamma_Y y)$. -/
@[expose] noncomputable def workingPropensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ₀ : ℝ) (γX : E) (γY : ℝ) (y : ℝ) (x : E) : ℝ :=
  expit (γ₀ + linearPred γX γY y x)

/-- Definitional unfolding of `workingPropensity`. -/
theorem workingPropensity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ₀ : ℝ) (γX : E) (γY : ℝ) :
    workingPropensity γ₀ γX γY = fun y x ↦ expit (γ₀ + linearPred γX γY y x) := rfl

/-- Pointwise evaluation of `workingPropensity`. -/
@[simp, grind =]
theorem workingPropensity_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ₀ : ℝ) (γX : E) (γY y : ℝ) (x : E) :
    workingPropensity γ₀ γX γY y x = expit (γ₀ + inner ℝ γX x + γY * y) := by
  simp only [workingPropensity, linearPred_apply, add_assoc]

/-- Strict positivity of `workingPropensity`. -/
theorem workingPropensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ₀ : ℝ) (γX : E) (γY y : ℝ) (x : E) :
    0 < workingPropensity γ₀ γX γY y x :=
  expit_pos _

/-- Upper bound `workingPropensity γ₀ γX γY y x < 1`. -/
theorem workingPropensity_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ₀ : ℝ) (γX : E) (γY y : ℝ) (x : E) :
    workingPropensity γ₀ γX γY y x < 1 :=
  expit_lt_one _

/-- Reciprocal identity `(workingPropensity γ₀ γX γY y x)⁻¹ = 1 + exp (-(γ₀ + w))`. -/
theorem inv_workingPropensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ₀ : ℝ) (γX : E) (γY y : ℝ) (x : E) :
    (workingPropensity γ₀ γX γY y x)⁻¹ = 1 + exp (-(γ₀ + linearPred γX γY y x)) := by
  rw [workingPropensity, inv_expit_eq_one_add_exp]

/-- Shadow-variable exclusion restriction $Z \perp\!\!\!\perp R \mid (Y, X)$ under `P`. -/
@[expose] def ShadowExclusion {Ω 𝓨 𝓧 𝓩 𝓡 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓡]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → 𝓨) (X : Ω → 𝓧) (Z : Ω → 𝓩) (R : Ω → 𝓡)
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) : Prop :=
  Z ⟂ᵢ[fun ω ↦ (Y ω, X ω), hYX; P] R

/-- Definitional characterization of `ShadowExclusion`. -/
@[simp, grind =]
theorem shadowExclusion_iff {Ω 𝓨 𝓧 𝓩 𝓡 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓡]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → 𝓨) (X : Ω → 𝓧) (Z : Ω → 𝓩) (R : Ω → 𝓡)
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) :
    ShadowExclusion P Y X Z R hYX ↔ Z ⟂ᵢ[fun ω ↦ (Y ω, X ω), hYX; P] R :=
  Iff.rfl

/-- Propensity-weighted estimating score $(R / \pi_\gamma)\,\psi$. -/
@[expose] noncomputable def propensityWeightedScore {Ω F : Type*} [SMul ℝ F]
    (R prop : Ω → ℝ) (ψ : Ω → F) (ω : Ω) : F :=
  (R ω / prop ω) • ψ ω

/-- Definitional unfolding of `propensityWeightedScore`. -/
theorem propensityWeightedScore_def {Ω F : Type*} [SMul ℝ F]
    (R prop : Ω → ℝ) (ψ : Ω → F) :
    propensityWeightedScore R prop ψ = fun ω ↦ (R ω / prop ω) • ψ ω := rfl

/-- Pointwise evaluation of `propensityWeightedScore`. -/
@[simp, grind =]
theorem propensityWeightedScore_apply {Ω F : Type*} [SMul ℝ F]
    (R prop : Ω → ℝ) (ψ : Ω → F) (ω : Ω) :
    propensityWeightedScore R prop ψ ω = (R ω / prop ω) • ψ ω := rfl

/-- Inverse-probability weighting residual $R / \pi_\gamma - 1$. -/
@[expose] noncomputable def weightingResidual {Ω : Type*} (R prop : Ω → ℝ) (ω : Ω) : ℝ :=
  R ω / prop ω - 1

/-- Definitional unfolding of `weightingResidual`. -/
theorem weightingResidual_def {Ω : Type*} (R prop : Ω → ℝ) :
    weightingResidual R prop = fun ω ↦ R ω / prop ω - 1 := rfl

/-- Pointwise evaluation of `weightingResidual`. -/
@[simp, grind =]
theorem weightingResidual_apply {Ω : Type*} (R prop : Ω → ℝ) (ω : Ω) :
    weightingResidual R prop ω = R ω / prop ω - 1 := rfl

/-- Stacked estimating moment vector `((R / π_γ) • ψ, (R / π_γ - 1) • h)`. -/
@[expose] noncomputable def momentVector {Ω F₁ F₂ : Type*} [SMul ℝ F₁] [SMul ℝ F₂]
    (R prop : Ω → ℝ) (ψ : Ω → F₁) (h : Ω → F₂) (ω : Ω) : F₁ × F₂ :=
  (propensityWeightedScore R prop ψ ω, weightingResidual R prop ω • h ω)

/-- Definitional unfolding of `momentVector`. -/
theorem momentVector_def {Ω F₁ F₂ : Type*} [SMul ℝ F₁] [SMul ℝ F₂]
    (R prop : Ω → ℝ) (ψ : Ω → F₁) (h : Ω → F₂) :
    momentVector R prop ψ h =
      fun ω ↦ (propensityWeightedScore R prop ψ ω, weightingResidual R prop ω • h ω) := rfl

/-- Pointwise evaluation of `momentVector`. -/
@[simp, grind =]
theorem momentVector_apply {Ω F₁ F₂ : Type*} [SMul ℝ F₁] [SMul ℝ F₂]
    (R prop : Ω → ℝ) (ψ : Ω → F₁) (h : Ω → F₂) (ω : Ω) :
    momentVector R prop ψ h ω = ((R ω / prop ω) • ψ ω, (R ω / prop ω - 1) • h ω) := rfl

/-- The $Z$-coordinate $g_Z = (R / \pi_\gamma - 1) Z$ of the stacked estimating vector. -/
@[expose] noncomputable def zMomentCoord {Ω : Type*} (R prop Z : Ω → ℝ) (ω : Ω) : ℝ :=
  weightingResidual R prop ω * Z ω

/-- Definitional unfolding of `zMomentCoord`. -/
theorem zMomentCoord_def {Ω : Type*} (R prop Z : Ω → ℝ) :
    zMomentCoord R prop Z = fun ω ↦ weightingResidual R prop ω * Z ω := rfl

/-- Pointwise evaluation of `zMomentCoord`. -/
@[simp, grind =]
theorem zMomentCoord_apply {Ω : Type*} (R prop Z : Ω → ℝ) (ω : Ω) :
    zMomentCoord R prop Z ω = (R ω / prop ω - 1) * Z ω := rfl

end PropensityModel

/-! ### The identified curve via the implicit function theorem and continuation -/

section IdentifiedCurve

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Local identified curve** (Proposition 2.1, local part): if `Φ : ℝ × E → F` is $C^1$ near
`(s₀, η₀)` with `Φ (s₀, η₀) = 0` and invertible partial derivative `D₂Φ(s₀, η₀)`, then there exists
a `C^1` curve `η : ℝ → E` with `η s₀ = η₀`, locally solving `Φ (s, η s) = 0`, unique on a
neighborhood of `(s₀, η₀)`, with derivative `-J(s₀)⁻¹ (∂Φ/∂s)(s₀, η₀)`. -/
theorem existsUnique_local_identifiedCurve
    {Φ : ℝ × E → F} {s₀ : ℝ} {η₀ : E}
    (hΦ_zero : Φ (s₀, η₀) = 0)
    (hΦ_diff : ContDiffAt ℝ 1 Φ (s₀, η₀))
    (hJ : (fderiv ℝ Φ (s₀, η₀) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible) :
    ∃ η : ℝ → E,
      η s₀ = η₀ ∧
      ContDiffAt ℝ 1 η s₀ ∧
      (∀ᶠ s in 𝓝 s₀, Φ (s, η s) = 0) ∧
      (∀ᶠ p : ℝ × E in 𝓝 (s₀, η₀), Φ p = 0 ↔ η p.1 = p.2) ∧
      HasStrictFDerivAt η
        (-(fderiv ℝ Φ (s₀, η₀) ∘L ContinuousLinearMap.inr ℝ ℝ E).inverse ∘L
          (fderiv ℝ Φ (s₀, η₀) ∘L ContinuousLinearMap.inl ℝ ℝ E)) s₀ := by
  let η := hΦ_diff.implicitFunction (by simp) hJ
  refine ⟨η, hΦ_diff.implicitFunction_apply_self (by simp) hJ,
    hΦ_diff.contDiffAt_implicitFunction (by simp) hJ, ?_, ?_,
    hΦ_diff.hasStrictFDerivAt_implicitFunction (by simp) hJ⟩
  · filter_upwards [hΦ_diff.eventually_apply_implicitFunction (by simp) hJ] with s hs
    simpa [hΦ_zero] using hs
  · filter_upwards [hΦ_diff.eventually_apply_eq_iff_implicitFunction (by simp) hJ] with p hp
    simpa [hΦ_zero] using hp

private lemma exists_local_c1_ball
    {U : Set (ℝ × E)} (hU : IsOpen U) {V : Set E} (hV : IsOpen V)
    {Φ : ℝ × E → F} {s₀ : ℝ} {η₀ : E}
    (hs₀η₀ : (s₀, η₀) ∈ U) (hη₀V : η₀ ∈ V) (hΦ_zero : Φ (s₀, η₀) = 0)
    (hΦ_diff : ContDiffOn ℝ 1 Φ U)
    (hJ : (fderiv ℝ Φ (s₀, η₀) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible) :
    ∃ (δ ε : ℝ) (η : ℝ → E), 0 < δ ∧ 0 < ε ∧
      Metric.ball s₀ δ ×ˢ Metric.ball η₀ ε ⊆ U ∧
      Metric.ball η₀ ε ⊆ V ∧
      (∀ s ∈ Metric.ball s₀ δ, η s ∈ Metric.ball η₀ ε ∧ Φ (s, η s) = 0) ∧
      ContDiffOn ℝ 1 η (Metric.ball s₀ δ) ∧
      η s₀ = η₀ ∧
      (∀ s ∈ Metric.ball s₀ δ, ∀ y ∈ Metric.ball η₀ ε, Φ (s, y) = 0 → y = η s) := by
  have hΦ_at : ContDiffAt ℝ 1 Φ (s₀, η₀) := hΦ_diff.contDiffAt (hU.mem_nhds hs₀η₀)
  let η := hΦ_at.implicitFunction (by simp) hJ
  have hη₀ : η s₀ = η₀ := hΦ_at.implicitFunction_apply_self (by simp) hJ
  have hη_c1 : ContDiffAt ℝ 1 η s₀ := hΦ_at.contDiffAt_implicitFunction (by simp) hJ
  have hev_sol : ∀ᶠ s in 𝓝 s₀, Φ (s, η s) = 0 := by
    filter_upwards [hΦ_at.eventually_apply_implicitFunction (by simp) hJ] with s hs
    simpa [hΦ_zero] using hs
  have hev_uniq : ∀ᶠ p : ℝ × E in 𝓝 (s₀, η₀), Φ p = 0 ↔ η p.1 = p.2 := by
    filter_upwards [hΦ_at.eventually_apply_eq_iff_implicitFunction (by simp) hJ] with p hp
    simpa [hΦ_zero] using hp
  have hev_c1 : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 1 η s := hη_c1.eventually (by simp)
  have hev_U : ∀ᶠ p : ℝ × E in 𝓝 (s₀, η₀), p ∈ U := hU.mem_nhds hs₀η₀
  have hev_V : ∀ᶠ y in 𝓝 η₀, y ∈ V := hV.mem_nhds hη₀V
  rw [nhds_prod_eq] at hev_uniq hev_U
  have hprod : ∀ᶠ p : ℝ × E in 𝓝 s₀ ×ˢ 𝓝 η₀,
      p ∈ U ∧ p.2 ∈ V ∧ (Φ p = 0 ↔ η p.1 = p.2) := by
    filter_upwards [hev_U, hev_V.prod_inr (𝓝 s₀), hev_uniq] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hp⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp hs₂
  have hη_mem : ∀ᶠ s in 𝓝 s₀, η s ∈ Metric.ball η₀ ε := by
    have hmem : Metric.ball η₀ ε ∈ 𝓝 (η s₀) := by rw [hη₀]; exact Metric.ball_mem_nhds η₀ hε
    exact hη_c1.continuousAt.eventually hmem
  have hcomb : ∀ᶠ s in 𝓝 s₀,
      s ∈ s₁ ∧ η s ∈ Metric.ball η₀ ε ∧ Φ (s, η s) = 0 ∧ ContDiffAt ℝ 1 η s :=
    (Filter.eventually_iff.mpr hs₁).and (hη_mem.and (hev_sol.and hev_c1))
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp hcomb
  refine ⟨δ, ε, η, hδ, hε, ?_, ?_, ?_, ?_, hη₀, ?_⟩
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact (hp ⟨(hball_δ hs).1, hball_ε hy⟩).1
  · intro y hy
    have hmem : (s₀, y) ∈ s₁ ×ˢ s₂ := ⟨mem_of_mem_nhds hs₁, hball_ε hy⟩
    exact (hp hmem).2.1
  · intro s hs
    exact ⟨(hball_δ hs).2.1, (hball_δ hs).2.2.1⟩
  · intro s hs
    exact ((hball_δ hs).2.2.2).contDiffWithinAt
  · intro s hs y hy hΦ
    exact ((hp ⟨(hball_δ hs).1, hball_ε hy⟩).2.2.mp hΦ).symm

private lemma eq_on_preconnected_of_zero
    {U : Set (ℝ × E)} (hU : IsOpen U) {V : Set E}
    {C : Set ℝ} (hC : IsPreconnected C) (hCV : C ×ˢ V ⊆ U)
    {Φ : ℝ × E → F} (hΦ_diff : ContDiffOn ℝ 1 Φ U)
    (hJ : ∀ s ∈ C, ∀ η ∈ V, Φ (s, η) = 0 →
      (fderiv ℝ Φ (s, η) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    {η₁ η₂ : ℝ → E} {s₁ : ℝ} (hs₁ : s₁ ∈ C)
    (hcont₁ : ContinuousOn η₁ C) (hcont₂ : ContinuousOn η₂ C)
    (hsol₁ : ∀ s ∈ C, η₁ s ∈ V ∧ Φ (s, η₁ s) = 0)
    (hsol₂ : ∀ s ∈ C, η₂ s ∈ V ∧ Φ (s, η₂ s) = 0)
    (heq : η₁ s₁ = η₂ s₁) :
    ∀ s ∈ C, η₁ s = η₂ s := by
  let A : Set C := {x : C | η₁ x.1 = η₂ x.1}
  have hA_closed : IsClosed A := by
    have h1 : Continuous (fun x : C ↦ η₁ x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcont₁
    have h2 : Continuous (fun x : C ↦ η₂ x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcont₂
    exact isClosed_eq h1 h2
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro ⟨s, hs⟩ hsA
    change η₁ s = η₂ s at hsA
    have hs1 := hsol₁ s hs
    have hΦ_at : ContDiffAt ℝ 1 Φ (s, η₁ s) :=
      hΦ_diff.contDiffAt (hU.mem_nhds (hCV ⟨hs, hs1.1⟩))
    obtain ⟨g, _, _, _, hg_uniq, _⟩ :=
      existsUnique_local_identifiedCurve hs1.2 hΦ_at (hJ s hs (η₁ s) hs1.1 hs1.2)
    have h1_nhds : Tendsto (fun x : C ↦ (x.1, η₁ x.1)) (𝓝 ⟨s, hs⟩) (𝓝 (s, η₁ s)) :=
      Tendsto.prodMk_nhds continuous_subtype_val.continuousAt
        (continuousOn_iff_continuous_domRestrict.mp hcont₁).continuousAt
    have h2_nhds : Tendsto (fun x : C ↦ (x.1, η₂ x.1)) (𝓝 ⟨s, hs⟩) (𝓝 (s, η₁ s)) := by
      have h2t : Tendsto (fun x : C ↦ (x.1, η₂ x.1)) (𝓝 ⟨s, hs⟩) (𝓝 (s, η₂ s)) :=
        Tendsto.prodMk_nhds continuous_subtype_val.continuousAt
          (continuousOn_iff_continuous_domRestrict.mp hcont₂).continuousAt
      rwa [← hsA] at h2t
    filter_upwards [h1_nhds.eventually hg_uniq, h2_nhds.eventually hg_uniq] with x hx1 hx2
    change η₁ x.1 = η₂ x.1
    rw [← hx1.mp (hsol₁ x.1 x.2).2, ← hx2.mp (hsol₂ x.1 x.2).2]
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨s₁, hs₁⟩, heq⟩
  intro s hs
  have : (⟨s, hs⟩ : C) ∈ A := hA_univ ▸ Set.mem_univ _
  exact this

private lemma exists_right_identifiedBranch
    {U : Set (ℝ × E)} (hU : IsOpen U) {S : Set ℝ} (hS : Convex ℝ S)
    {V : Set E} (hV : IsOpen V) (hSV : S ×ˢ V ⊆ U)
    {Φ : ℝ × E → F} {s₀ b : ℝ} {η₀ : E}
    (hs₀ : s₀ ∈ S) (hb : b ∈ S) (hs₀b : s₀ ≤ b)
    (hη₀ : η₀ ∈ V) (hΦ_zero : Φ (s₀, η₀) = 0)
    (hΦ_diff : ContDiffOn ℝ 1 Φ U)
    (hJ : ∀ s ∈ S, ∀ η ∈ V, Φ (s, η) = 0 →
      (fderiv ℝ Φ (s, η) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hK : ∃ K ⊆ V, IsCompact K ∧ ∀ s ∈ Set.Icc s₀ b, ∀ η ∈ V, Φ (s, η) = 0 → η ∈ K) :
    ∃ η : ℝ → E,
      ContinuousOn η (Set.Icc s₀ b) ∧ η s₀ = η₀ ∧
        ∀ s ∈ Set.Icc s₀ b, η s ∈ V ∧ Φ (s, η s) = 0 := by
  obtain ⟨K, hKV, hK_compact, hK_mem⟩ := hK
  have hIcc_sub : Set.Icc s₀ b ⊆ S := hS.ordConnected.out hs₀ hb
  let T : Set ℝ := {c ∈ Set.Icc s₀ b | ∃ η : ℝ → E,
    ContinuousOn η (Set.Icc s₀ c) ∧ η s₀ = η₀ ∧
      ∀ s ∈ Set.Icc s₀ c, η s ∈ V ∧ Φ (s, η s) = 0}
  have hs₀T : s₀ ∈ T := by
    refine ⟨⟨le_rfl, hs₀b⟩, fun _ ↦ η₀, continuousOn_const, rfl, ?_⟩
    intro s hs
    have hseq : s = s₀ := le_antisymm hs.2 hs.1
    subst hseq
    exact ⟨hη₀, hΦ_zero⟩
  have hT_bdd : BddAbove T := ⟨b, fun _ hc ↦ hc.1.2⟩
  let cStar : ℝ := sSup T
  have hcStar_ge : s₀ ≤ cStar := le_csSup hT_bdd hs₀T
  have hcStar_le : cStar ≤ b := csSup_le ⟨s₀, hs₀T⟩ (fun _ hc ↦ hc.1.2)
  have hcStar_mem : cStar ∈ T := by
    by_contra hnot
    have hs₀_lt : s₀ < cStar := lt_of_le_of_ne hcStar_ge (fun h ↦ hnot (h ▸ hs₀T))
    have hmem_Ico (s : ℝ) (hs : s ∈ Set.Ico s₀ cStar) :
        ∃ c ∈ T, s < c := by
      by_contra hnone
      push Not at hnone
      have hcStar_le_s : cStar ≤ s := csSup_le ⟨s₀, hs₀T⟩ hnone
      linarith [hs.2]
    have hbranch (c : ℝ) (hc : c ∈ T) : ∃ η : ℝ → E,
        ContinuousOn η (Set.Icc s₀ c) ∧ η s₀ = η₀ ∧
          ∀ s ∈ Set.Icc s₀ c, η s ∈ V ∧ Φ (s, η s) = 0 := hc.2
    let η : ℝ → E := fun s ↦
      if hs : s ∈ Set.Ico s₀ cStar then
        (hbranch (hmem_Ico s hs).choose (hmem_Ico s hs).choose_spec.1).choose s
      else η₀
    have hη_agree : ∀ c ∈ T, ∀ s ∈ Set.Ico s₀ cStar, s ≤ c →
        ∀ g : ℝ → E, ContinuousOn g (Set.Icc s₀ c) → g s₀ = η₀ →
          (∀ t ∈ Set.Icc s₀ c, g t ∈ V ∧ Φ (t, g t) = 0) →
          η s = g s := by
      intro c hc s hs hsc g hg_cont hg0 hg_sol
      dsimp only [η]
      split_ifs
      let c₁ := (hmem_Ico s hs).choose
      have hc₁T : c₁ ∈ T := (hmem_Ico s hs).choose_spec.1
      have hsc₁ : s < c₁ := (hmem_Ico s hs).choose_spec.2
      let g₁ := (hbranch c₁ hc₁T).choose
      have hg₁ := (hbranch c₁ hc₁T).choose_spec
      let m := min c₁ c
      have hm_sub : Set.Icc s₀ m ⊆ S :=
        (Set.Icc_subset_Icc_right (min_le_right _ _ |>.trans hc.1.2)).trans hIcc_sub
      exact eq_on_preconnected_of_zero hU isPreconnected_Icc
        (Set.prod_mono hm_sub Subset.rfl |>.trans hSV)
        hΦ_diff (fun t ht ↦ hJ t (hm_sub ht))
        (⟨le_rfl, le_min (hs.1.trans hsc₁.le) (hs.1.trans hsc)⟩ : s₀ ∈ Set.Icc s₀ m)
        (hg₁.1.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
        (hg_cont.mono (Set.Icc_subset_Icc_right (min_le_right _ _)))
        (fun t ht ↦ hg₁.2.2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
        (fun t ht ↦ hg_sol t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
        (hg₁.2.1.trans hg0.symm) s ⟨hs.1, le_min hsc₁.le hsc⟩
    have hη_sol_Ico : ∀ s ∈ Set.Ico s₀ cStar, η s ∈ K ∧ Φ (s, η s) = 0 := by
      intro s hs
      let c₁ := (hmem_Ico s hs).choose
      have hc₁T : c₁ ∈ T := (hmem_Ico s hs).choose_spec.1
      have hsc₁ : s < c₁ := (hmem_Ico s hs).choose_spec.2
      let g₁ := (hbranch c₁ hc₁T).choose
      have hg₁ := (hbranch c₁ hc₁T).choose_spec
      have h_eq : η s = g₁ s := hη_agree c₁ hc₁T s hs hsc₁.le g₁ hg₁.1 hg₁.2.1 hg₁.2.2
      have hg₁s := hg₁.2.2 s ⟨hs.1, hsc₁.le⟩
      rw [h_eq]
      exact ⟨hK_mem s ⟨hs.1, hsc₁.le.trans hc₁T.1.2⟩ (g₁ s) hg₁s.1 hg₁s.2, hg₁s.2⟩
    have hη_cont_Ico : ContinuousOn η (Set.Ico s₀ cStar) := by
      intro s hs
      let c₁ := (hmem_Ico s hs).choose
      have hc₁T : c₁ ∈ T := (hmem_Ico s hs).choose_spec.1
      have hsc₁ : s < c₁ := (hmem_Ico s hs).choose_spec.2
      let g₁ := (hbranch c₁ hc₁T).choose
      have hg₁ := (hbranch c₁ hc₁T).choose_spec
      have hg₁_cont : ContinuousWithinAt g₁ (Set.Ico s₀ cStar ∩ Set.Iio c₁) s :=
        (hg₁.1.continuousWithinAt ⟨hs.1, hsc₁.le⟩).mono fun t ht ↦ ⟨ht.1.1, ht.2.le⟩
      have h_eq : Set.EqOn η g₁ (Set.Ico s₀ cStar ∩ Set.Iio c₁) :=
        fun t ht ↦ hη_agree c₁ hc₁T t ht.1 ht.2.le g₁ hg₁.1 hg₁.2.1 hg₁.2.2
      have hη_inter : ContinuousWithinAt η (Set.Ico s₀ cStar ∩ Set.Iio c₁) s :=
        hg₁_cont.congr_of_mem h_eq ⟨hs, hsc₁⟩
      exact (continuousWithinAt_inter (Iio_mem_nhds hsc₁)).mp hη_inter
    have hIco_mem : Set.Ico s₀ cStar ∈ 𝓝[<] cStar := Ico_mem_nhdsLT hs₀_lt
    have hmap_le : Filter.map η (𝓝[<] cStar) ≤ 𝓟 K := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [hIco_mem] with s hs
      exact (hη_sol_Ico s hs).1
    have : NeBot (𝓝[<] cStar) := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨y₀, hy₀K, hy₀_cl⟩ := hK_compact.exists_clusterPt hmap_le
    have hy₀V : y₀ ∈ V := hKV hy₀K
    have hcStarS : cStar ∈ S := hIcc_sub ⟨hcStar_ge, hcStar_le⟩
    have hΦ_cStar : Φ (cStar, y₀) = 0 := by
      by_contra hneq
      have hΦ_cont : ContinuousAt Φ (cStar, y₀) :=
        hΦ_diff.continuousOn.continuousAt (hU.mem_nhds (hSV ⟨hcStarS, hy₀V⟩))
      have hopen_ne : IsOpen ({(0 : F)}ᶜ : Set F) := isClosed_singleton.isOpen_compl
      have hmem_prod : {p : ℝ × E | Φ p ≠ 0} ∈ 𝓝 (cStar, y₀) :=
        hΦ_cont.preimage_mem_nhds (hopen_ne.mem_nhds hneq)
      rw [nhds_prod_eq] at hmem_prod
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmem_prod
      have hfreq : ∃ᶠ s in 𝓝[<] cStar, η s ∈ B :=
        MapClusterPt.frequently hy₀_cl (by filter_upwards [hB] with y hy; exact hy)
      have hev : ∀ᶠ s in 𝓝[<] cStar, s ∈ A ∩ Set.Ico s₀ cStar :=
        Filter.inter_mem (nhdsWithin_le_nhds hA) hIco_mem
      obtain ⟨s, hsB, hsA, hsIco⟩ := (hfreq.and_eventually hev).exists
      have hne0 : Φ (s, η s) ≠ 0 := hAB ⟨hsA, hsB⟩
      exact hne0 (hη_sol_Ico s hsIco).2
    obtain ⟨δ, ε, g, hδ, hε, _, hball_V, hg_sol, hg_c1, hg_pt, hg_uniq⟩ :=
      exists_local_c1_ball hU hV (hSV ⟨hcStarS, hy₀V⟩) hy₀V hΦ_cStar hΦ_diff
        (hJ cStar hcStarS y₀ hy₀V hΦ_cStar)
    have hfreq_ball : ∃ᶠ s in 𝓝[<] cStar, η s ∈ Metric.ball y₀ ε :=
      MapClusterPt.frequently hy₀_cl
        (by filter_upwards [Metric.ball_mem_nhds y₀ hε] with y hy; exact hy)
    have hev_ball : ∀ᶠ s in 𝓝[<] cStar, s ∈ Metric.ball cStar δ ∩ Set.Ico s₀ cStar :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds cStar hδ)) hIco_mem
    obtain ⟨s₁, hs₁_y, hs₁_s, hs₁_Ico⟩ := (hfreq_ball.and_eventually hev_ball).exists
    have h_eq_s₁ : η s₁ = g s₁ :=
      hg_uniq s₁ hs₁_s (η s₁) hs₁_y (hη_sol_Ico s₁ hs₁_Ico).2
    have hIco_sub_ball : Set.Ico s₁ cStar ⊆ Metric.ball cStar δ := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_Ico.2)] at hs₁_s
      linarith [ht.1]
    have hIco_sub_S : Set.Ico s₁ cStar ⊆ S :=
      fun t ht ↦ hIcc_sub ⟨hs₁_Ico.1.trans ht.1, ht.2.le.trans hcStar_le⟩
    have hη_eq_g : ∀ t ∈ Set.Ico s₁ cStar, η t = g t :=
      eq_on_preconnected_of_zero hU isPreconnected_Ico
        (Set.prod_mono hIco_sub_S Subset.rfl |>.trans hSV)
        hΦ_diff (fun t ht ↦ hJ t (hIco_sub_S ht)) ⟨le_rfl, hs₁_Ico.2⟩
        (hη_cont_Ico.mono (Set.Ico_subset_Ico_left hs₁_Ico.1))
        (hg_c1.continuousOn.mono hIco_sub_ball)
        (fun t ht ↦ let hsol := hη_sol_Ico t ⟨hs₁_Ico.1.trans ht.1, ht.2⟩
          ⟨hKV hsol.1, hsol.2⟩)
        (fun t ht ↦ let hsol := hg_sol t (hIco_sub_ball ht)
          ⟨hball_V hsol.1, hsol.2⟩)
        h_eq_s₁
    let η' : ℝ → E := fun s ↦ if s < cStar then η s else g s
    have hη'_cont : ContinuousOn η' (Set.Icc s₀ cStar) := by
      have h1 : ContinuousOn η' (Set.Icc s₀ s₁) := by
        refine (hη_cont_Ico.mono (show Set.Icc s₀ s₁ ⊆ Set.Ico s₀ cStar from
          fun s hs ↦ ⟨hs.1, hs.2.trans_lt hs₁_Ico.2⟩)).congr ?_
        intro s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans_lt hs₁_Ico.2) h
      have hIcc_ball : Set.Icc s₁ cStar ⊆ Metric.ball cStar δ := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact Metric.mem_ball_self hδ
        · exact hIco_sub_ball ⟨ht.1, hlt⟩
      have h2 : ContinuousOn η' (Set.Icc s₁ cStar) := by
        refine (hg_c1.continuousOn.mono hIcc_ball).congr ?_
        intro s hs
        by_cases hlt : s < cStar
        · simp [η', hlt, hη_eq_g s ⟨hs.1, hlt⟩]
        · have hseq : s = cStar := le_antisymm hs.2 (le_of_not_gt hlt)
          subst hseq
          simp [η']
      have hunion : Set.Icc s₀ cStar = Set.Icc s₀ s₁ ∪ Set.Icc s₁ cStar :=
        (Set.Icc_union_Icc_eq_Icc hs₁_Ico.1 hs₁_Ico.2.le).symm
      rw [hunion]
      exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨h1, h2⟩
    have hη'_s₀ : η' s₀ = η₀ := by
      dsimp only [η']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs₀_lt h]
      let c₁ := (hmem_Ico s₀ ⟨le_rfl, hs₀_lt⟩).choose
      have hc₁T : c₁ ∈ T := (hmem_Ico s₀ ⟨le_rfl, hs₀_lt⟩).choose_spec.1
      have hs₀c₁ : s₀ < c₁ := (hmem_Ico s₀ ⟨le_rfl, hs₀_lt⟩).choose_spec.2
      let g₁ := (hbranch c₁ hc₁T).choose
      have hg₁ := (hbranch c₁ hc₁T).choose_spec
      exact (hη_agree c₁ hc₁T s₀ ⟨le_rfl, hs₀_lt⟩ hs₀c₁.le g₁ hg₁.1 hg₁.2.1 hg₁.2.2).trans
        hg₁.2.1
    have hη'_sol : ∀ s ∈ Set.Icc s₀ cStar, η' s ∈ V ∧ Φ (s, η' s) = 0 := by
      intro s hs
      by_cases hlt : s < cStar
      · have hsol := hη_sol_Ico s ⟨hs.1, hlt⟩
        simpa [η', hlt] using And.intro (hKV hsol.1) hsol.2
      · have hseq : s = cStar := le_antisymm hs.2 (le_of_not_gt hlt)
        subst hseq
        dsimp only [η']
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl cStar)), hg_pt]
        exact ⟨hy₀V, hΦ_cStar⟩
    exact hnot ⟨⟨hcStar_ge, hcStar_le⟩, η', hη'_cont, hη'_s₀, hη'_sol⟩
  have hcStar_eq : cStar = b := by
    by_contra hlt
    have hcStar_lt : cStar < b := lt_of_le_of_ne hcStar_le hlt
    obtain ⟨η, hη_cont, hη₀_eq, hη_sol⟩ := hcStar_mem.2
    have hcStarS : cStar ∈ S := hIcc_sub ⟨hcStar_ge, hcStar_le⟩
    have hηc := hη_sol cStar ⟨hcStar_ge, le_rfl⟩
    obtain ⟨δ, ε, g, hδ, hε, _, hball_V, hg_sol, hg_c1, hg_pt, _⟩ :=
      exists_local_c1_ball hU hV (hSV ⟨hcStarS, hηc.1⟩) hηc.1 hηc.2 hΦ_diff
        (hJ cStar hcStarS (η cStar) hηc.1 hηc.2)
    let c' := min b (cStar + δ / 2)
    have hcStar_lt_c' : cStar < c' := lt_min hcStar_lt (lt_add_of_pos_right cStar (half_pos hδ))
    let η' : ℝ → E := fun s ↦ if s ≤ cStar then η s else g s
    have hη'_cont : ContinuousOn η' (Set.Icc s₀ c') := by
      have h1 : ContinuousOn η' (Set.Icc s₀ cStar) :=
        hη_cont.congr (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h)
      have h2 : ContinuousOn g (Set.Icc cStar c') := by
        refine hg_c1.continuousOn.mono fun s hs ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : s ≤ cStar + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
      have h2' : ContinuousOn η' (Set.Icc cStar c') := by
        refine h2.congr fun s hs ↦ ?_
        by_cases hle : s ≤ cStar
        · have hseq : s = cStar := le_antisymm hle hs.1
          rw [hseq]
          dsimp only [η']
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
          exact hg_pt.symm
        · simp [η', hle]
      have hunion : Set.Icc s₀ c' = Set.Icc s₀ cStar ∪ Set.Icc cStar c' :=
        (Set.Icc_union_Icc_eq_Icc hcStar_ge hcStar_lt_c'.le).symm
      rw [hunion]
      exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨h1, h2'⟩
    have hc'T : c' ∈ T := by
      refine ⟨⟨hcStar_ge.trans hcStar_lt_c'.le, min_le_left _ _⟩, η', hη'_cont, ?_, ?_⟩
      · simp [η', hcStar_ge, hη₀_eq]
      · intro s hs
        by_cases hle : s ≤ cStar
        · simpa [η', hle] using hη_sol s ⟨hs.1, hle⟩
        · have hball : s ∈ Metric.ball cStar δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hle))]
            have : s ≤ cStar + δ / 2 := hs.2.trans (min_le_right _ _)
            linarith
          have hgs := hg_sol s hball
          simpa [η', hle] using And.intro (hball_V hgs.1) hgs.2
    have hc'_le : c' ≤ cStar := le_csSup hT_bdd hc'T
    linarith [hcStar_lt_c']
  rw [← hcStar_eq]
  exact hcStar_mem.2

private lemma exists_left_identifiedBranch
    {U : Set (ℝ × E)} (hU : IsOpen U) {S : Set ℝ} (hS : Convex ℝ S)
    {V : Set E} (hV : IsOpen V) (hSV : S ×ˢ V ⊆ U)
    {Φ : ℝ × E → F} {a s₀ : ℝ} {η₀ : E}
    (ha : a ∈ S) (hs₀ : s₀ ∈ S) (has₀ : a ≤ s₀)
    (hη₀ : η₀ ∈ V) (hΦ_zero : Φ (s₀, η₀) = 0)
    (hΦ_diff : ContDiffOn ℝ 1 Φ U)
    (hJ : ∀ s ∈ S, ∀ η ∈ V, Φ (s, η) = 0 →
      (fderiv ℝ Φ (s, η) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hK : ∃ K ⊆ V, IsCompact K ∧ ∀ s ∈ Set.Icc a s₀, ∀ η ∈ V, Φ (s, η) = 0 → η ∈ K) :
    ∃ η : ℝ → E,
      ContinuousOn η (Set.Icc a s₀) ∧ η s₀ = η₀ ∧
        ∀ s ∈ Set.Icc a s₀, η s ∈ V ∧ Φ (s, η s) = 0 := by
  let L : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  let U' : Set (ℝ × E) := L ⁻¹' U
  let Φ' : ℝ × E → F := Φ ∘ L
  have hU' : IsOpen U' := hU.preimage L.continuous
  have hS' : Convex ℝ (-S) := hS.neg
  have hSV' : (-S) ×ˢ V ⊆ U' := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact hSV ⟨Set.mem_neg.mp ht, hy⟩
  have hΦ'_diff : ContDiffOn ℝ 1 Φ' U' :=
    hΦ_diff.comp L.contDiff.contDiffOn (fun _ hp ↦ hp)
  have hJ' : ∀ t ∈ -S, ∀ η ∈ V, Φ' (t, η) = 0 →
      (fderiv ℝ Φ' (t, η) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    intro t ht η hηV hΦ't
    have hΦ_at : DifferentiableAt ℝ Φ (L (t, η)) :=
      (hΦ_diff.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hSV' ⟨ht, hηV⟩))
    have hfderiv : fderiv ℝ Φ' (t, η) = (fderiv ℝ Φ (L (t, η))) ∘L L := by
      simpa [Φ', L.fderiv] using fderiv_comp (t, η) hΦ_at L.differentiableAt
    have hL_inr : L ∘L ContinuousLinearMap.inr ℝ ℝ E = ContinuousLinearMap.inr ℝ ℝ E := by
      ext y <;> simp [L]
    rw [hfderiv, ContinuousLinearMap.comp_assoc, hL_inr]
    exact hJ (-t) (Set.mem_neg.mp ht) η hηV hΦ't
  have hK' : ∃ K ⊆ V, IsCompact K ∧
      ∀ t ∈ Set.Icc (-s₀) (-a), ∀ η ∈ V, Φ' (t, η) = 0 → η ∈ K := by
    obtain ⟨K, hKV, hK_c, hK_m⟩ := hK
    refine ⟨K, hKV, hK_c, fun t ht η hηV hΦ't ↦ ?_⟩
    exact hK_m (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩ η hηV hΦ't
  obtain ⟨η_rev, hcont_rev, h0_rev, hsol_rev⟩ :=
    exists_right_identifiedBranch hU' hS' hV hSV' (Set.mem_neg.mpr (by simpa using hs₀))
      (Set.mem_neg.mpr (by simpa using ha)) (neg_le_neg has₀) hη₀
      (by simpa [Φ', L] using hΦ_zero) hΦ'_diff hJ' hK'
  refine ⟨fun s ↦ η_rev (-s), ?_, ?_, ?_⟩
  · exact hcont_rev.comp continuous_neg.continuousOn fun s hs ↦
      ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  · simpa using h0_rev
  · intro s hs
    simpa [Φ', L] using hsol_rev (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩

/-- **Global identified curve** (Proposition 2.1): on a convex interval `S ⊆ ℝ` containing `s₀`,
if `Φ` is `C¹` on an open `U ⊇ S ×ˢ V`, `Φ (s₀, η₀) = 0`, the partial Jacobian `D₂Φ` is
invertible along zeros in `S ×ˢ V`, and zeros over compact subintervals `[a, b] ⊆ S` stay inside
compact subsets of `V`, then there exists a unique continuous curve `η : ℝ → E` on `S` with
`η s₀ = η₀` and `Φ (s, η s) = 0`, which is `C¹` on `interior S` with derivative
`-J(s)⁻¹ (∂Φ/∂s)(s, η s)` and is locally unique near `(s₀, η₀)`. -/
theorem existsUnique_global_identifiedCurve
    {U : Set (ℝ × E)} (hU : IsOpen U) {S : Set ℝ} (hS : Convex ℝ S)
    {V : Set E} (hV : IsOpen V) (hSV : S ×ˢ V ⊆ U)
    {Φ : ℝ × E → F} {s₀ : ℝ} {η₀ : E}
    (hs₀ : s₀ ∈ S) (hη₀ : η₀ ∈ V) (hΦ_zero : Φ (s₀, η₀) = 0)
    (hΦ_diff : ContDiffOn ℝ 1 Φ U)
    (hJ : ∀ s ∈ S, ∀ η ∈ V, Φ (s, η) = 0 →
      (fderiv ℝ Φ (s, η) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hK : ∀ a b, a ∈ S → b ∈ S → a ≤ b →
      ∃ K ⊆ V, IsCompact K ∧ ∀ s ∈ Set.Icc a b, ∀ η ∈ V, Φ (s, η) = 0 → η ∈ K) :
    ∃ η : ℝ → E,
      η s₀ = η₀ ∧
      (∀ s ∈ S, η s ∈ V ∧ Φ (s, η s) = 0) ∧
      ContinuousOn η S ∧
      (∀ s ∈ interior S, ContDiffAt ℝ 1 η s ∧
        HasDerivAt η
          (-((fderiv ℝ Φ (s, η s) ∘L ContinuousLinearMap.inr ℝ ℝ E).inverse
            ((fderiv ℝ Φ (s, η s) ∘L ContinuousLinearMap.inl ℝ ℝ E) 1))) s) ∧
      (∀ η' : ℝ → E, ContinuousOn η' S → η' s₀ = η₀ →
        (∀ s ∈ S, η' s ∈ V ∧ Φ (s, η' s) = 0) → ∀ s ∈ S, η' s = η s) ∧
      (∀ᶠ p : ℝ × E in 𝓝 (s₀, η₀), p.1 ∈ S → (Φ p = 0 ↔ η p.1 = p.2)) := by
  classical
  have h_right (b : ℝ) (hb : b ∈ S) (hb_ge : s₀ ≤ b) :
      ∃ g : ℝ → E, ContinuousOn g (Set.Icc s₀ b) ∧ g s₀ = η₀ ∧
        ∀ s ∈ Set.Icc s₀ b, g s ∈ V ∧ Φ (s, g s) = 0 :=
    exists_right_identifiedBranch hU hS hV hSV hs₀ hb hb_ge hη₀ hΦ_zero hΦ_diff hJ
      (hK s₀ b hs₀ hb hb_ge)
  have h_left (a : ℝ) (ha : a ∈ S) (ha_le : a ≤ s₀) :
      ∃ g : ℝ → E, ContinuousOn g (Set.Icc a s₀) ∧ g s₀ = η₀ ∧
        ∀ s ∈ Set.Icc a s₀, g s ∈ V ∧ Φ (s, g s) = 0 :=
    exists_left_identifiedBranch hU hS hV hSV ha hs₀ ha_le hη₀ hΦ_zero hΦ_diff hJ
      (hK a s₀ ha hs₀ ha_le)
  let η : ℝ → E := fun s ↦
    if hs : s ∈ S then
      if hle : s₀ ≤ s then (h_right s hs hle).choose s
      else (h_left s hs (le_of_not_ge hle)).choose s
    else η₀
  have hη₀_eq : η s₀ = η₀ := by
    have hle : s₀ ≤ s₀ := le_rfl
    dsimp only [η]
    split_ifs
    exact (h_right s₀ hs₀ le_rfl).choose_spec.2.1
  have hη_sol : ∀ s ∈ S, η s ∈ V ∧ Φ (s, η s) = 0 := by
    intro s hs
    by_cases hle : s₀ ≤ s
    · dsimp only [η]
      split_ifs
      exact (h_right s hs hle).choose_spec.2.2 s ⟨hle, le_rfl⟩
    · dsimp only [η]
      split_ifs
      exact (h_left s hs (le_of_not_ge hle)).choose_spec.2.2 s ⟨le_rfl, le_of_not_ge hle⟩
  have hη_eq_right : ∀ b ∈ S, s₀ ≤ b → ∀ g : ℝ → E, ContinuousOn g (Set.Icc s₀ b) →
      g s₀ = η₀ → (∀ t ∈ Set.Icc s₀ b, g t ∈ V ∧ Φ (t, g t) = 0) →
      ∀ t ∈ Set.Icc s₀ b, η t = g t := by
    intro b hb hb_ge g hg_cont hg0 hg_sol t ht
    have htS : t ∈ S := hS.ordConnected.out hs₀ hb ht
    have hle : s₀ ≤ t := ht.1
    dsimp only [η]
    split_ifs
    let g_t := (h_right t htS ht.1).choose
    have hgt := (h_right t htS ht.1).choose_spec
    have hsub : Set.Icc s₀ t ⊆ S := hS.ordConnected.out hs₀ htS
    exact eq_on_preconnected_of_zero hU isPreconnected_Icc
      (Set.prod_mono hsub Subset.rfl |>.trans hSV) hΦ_diff (fun u hu ↦ hJ u (hsub hu))
      ⟨le_rfl, ht.1⟩ hgt.1 (hg_cont.mono (Set.Icc_subset_Icc_right ht.2))
      hgt.2.2 (fun u hu ↦ hg_sol u ⟨hu.1, hu.2.trans ht.2⟩)
      (hgt.2.1.trans hg0.symm) t ⟨ht.1, le_rfl⟩
  have hη_eq_left : ∀ a ∈ S, a ≤ s₀ → ∀ g : ℝ → E, ContinuousOn g (Set.Icc a s₀) →
      g s₀ = η₀ → (∀ t ∈ Set.Icc a s₀, g t ∈ V ∧ Φ (t, g t) = 0) →
      ∀ t ∈ Set.Icc a s₀, η t = g t := by
    intro a ha ha_le g hg_cont hg0 hg_sol t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hη₀_eq.trans hg0.symm
    · have htS : t ∈ S := hS.ordConnected.out ha hs₀ ht
      have hnot : ¬ s₀ ≤ t := not_le_of_gt hlt
      dsimp only [η]
      split_ifs
      let g_t := (h_left t htS hlt.le).choose
      have hgt := (h_left t htS hlt.le).choose_spec
      have hsub : Set.Icc t s₀ ⊆ S := hS.ordConnected.out htS hs₀
      exact eq_on_preconnected_of_zero hU isPreconnected_Icc
        (Set.prod_mono hsub Subset.rfl |>.trans hSV) hΦ_diff (fun u hu ↦ hJ u (hsub hu))
        ⟨hlt.le, le_rfl⟩ hgt.1 (hg_cont.mono (Set.Icc_subset_Icc_left ht.1))
        hgt.2.2 (fun u hu ↦ hg_sol u ⟨ht.1.trans hu.1, hu.2⟩)
        (hgt.2.1.trans hg0.symm) t ⟨le_rfl, hlt.le⟩
  have hη_cont_Icc : ∀ a b, a ∈ S → b ∈ S → a ≤ s₀ → s₀ ≤ b →
      ContinuousOn η (Set.Icc a b) := by
    intro a b ha hb ha_le hb_ge
    obtain ⟨gl, hgl_cont, hgl0, hgl_sol⟩ := h_left a ha ha_le
    obtain ⟨gr, hgr_cont, hgr0, hgr_sol⟩ := h_right b hb hb_ge
    have h1 : ContinuousOn η (Set.Icc a s₀) :=
      hgl_cont.congr (fun t ht ↦ hη_eq_left a ha ha_le gl hgl_cont hgl0 hgl_sol t ht)
    have h2 : ContinuousOn η (Set.Icc s₀ b) :=
      hgr_cont.congr (fun t ht ↦ hη_eq_right b hb hb_ge gr hgr_cont hgr0 hgr_sol t ht)
    rw [← Set.Icc_union_Icc_eq_Icc ha_le hb_ge]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨h1, h2⟩
  have hη_cont : ContinuousOn η S := by
    intro s hs
    by_cases hleft : ∃ a ∈ S, a < s <;> by_cases hright : ∃ b ∈ S, s < b
    · obtain ⟨a, haS, has⟩ := hleft
      obtain ⟨b, hbS, hsb⟩ := hright
      let a' := min a s₀
      let b' := max b s₀
      have ha'S : a' ∈ S := by
        rcases min_cases a s₀ with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> simpa [a', hmin]
      have hb'S : b' ∈ S := by
        rcases max_cases b s₀ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> simpa [b', hmax]
      have ha's : a' < s := lt_of_le_of_lt (min_le_left _ _) has
      have hsb' : s < b' := lt_of_lt_of_le hsb (le_max_left _ _)
      have hc : ContinuousOn η (Set.Icc a' b') :=
        hη_cont_Icc a' b' ha'S hb'S (min_le_right _ _) (le_max_right _ _)
      have hnhds : Set.Icc a' b' ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioo_mem_nhds ha's hsb') Set.Ioo_subset_Icc_self
      exact (hc.continuousAt hnhds).continuousWithinAt
    · obtain ⟨a, haS, has⟩ := hleft
      let a' := min a s₀
      have ha'S : a' ∈ S := by
        rcases min_cases a s₀ with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> simpa [a', hmin]
      have ha's : a' < s := lt_of_le_of_lt (min_le_left _ _) has
      have hs₀s : s₀ ≤ s := by
        by_contra hnot
        exact hright ⟨s₀, hs₀, lt_of_not_ge hnot⟩
      have hc : ContinuousOn η (Set.Icc a' s) :=
        hη_cont_Icc a' s ha'S hs (min_le_right _ _) hs₀s
      have hsub : S ∩ Set.Ioi a' ⊆ Set.Icc a' s := by
        intro t ht
        refine ⟨ht.2.le, ?_⟩
        by_contra hnot
        exact hright ⟨t, ht.1, lt_of_not_ge hnot⟩
      have h_inter : ContinuousWithinAt η (S ∩ Set.Ioi a') s :=
        (hc.continuousWithinAt ⟨ha's.le, le_rfl⟩).mono hsub
      exact (continuousWithinAt_inter (Ioi_mem_nhds ha's)).mp h_inter
    · obtain ⟨b, hbS, hsb⟩ := hright
      let b' := max b s₀
      have hb'S : b' ∈ S := by
        rcases max_cases b s₀ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> simpa [b', hmax]
      have hsb' : s < b' := lt_of_lt_of_le hsb (le_max_left _ _)
      have hss₀ : s ≤ s₀ := by
        by_contra hnot
        exact hleft ⟨s₀, hs₀, lt_of_not_ge hnot⟩
      have hc : ContinuousOn η (Set.Icc s b') :=
        hη_cont_Icc s b' hs hb'S hss₀ (le_max_right _ _)
      have hsub : S ∩ Set.Iio b' ⊆ Set.Icc s b' := by
        intro t ht
        refine ⟨?_, ht.2.le⟩
        by_contra hnot
        exact hleft ⟨t, ht.1, lt_of_not_ge hnot⟩
      have h_inter : ContinuousWithinAt η (S ∩ Set.Iio b') s :=
        (hc.continuousWithinAt ⟨le_rfl, hsb'.le⟩).mono hsub
      exact (continuousWithinAt_inter (Iio_mem_nhds hsb')).mp h_inter
    · have hsub : S ⊆ {s} := by
        intro t ht
        have h1 : s ≤ t := le_of_not_gt fun h ↦ hleft ⟨t, ht, h⟩
        have h2 : t ≤ s := le_of_not_gt fun h ↦ hright ⟨t, ht, h⟩
        exact le_antisymm h2 h1
      exact continuousWithinAt_singleton.mono hsub
  have hη_deriv : ∀ s ∈ interior S, ContDiffAt ℝ 1 η s ∧
      HasDerivAt η
        (-((fderiv ℝ Φ (s, η s) ∘L ContinuousLinearMap.inr ℝ ℝ E).inverse
          ((fderiv ℝ Φ (s, η s) ∘L ContinuousLinearMap.inl ℝ ℝ E) 1))) s := by
    intro s hs_int
    have hsS : s ∈ S := interior_subset hs_int
    have hS_nhds : S ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs_int
    have hsol_s := hη_sol s hsS
    have hΦ_at : ContDiffAt ℝ 1 Φ (s, η s) :=
      hΦ_diff.contDiffAt (hU.mem_nhds (hSV ⟨hsS, hsol_s.1⟩))
    obtain ⟨g, _, hg_c1, _, hg_uniq, hg_deriv⟩ :=
      existsUnique_local_identifiedCurve hsol_s.2 hΦ_at (hJ s hsS (η s) hsol_s.1 hsol_s.2)
    have htend : Tendsto (fun t ↦ (t, η t)) (𝓝 s) (𝓝 (s, η s)) :=
      Tendsto.prodMk_nhds continuousAt_id (hη_cont.continuousAt hS_nhds)
    have h_eq : η =ᶠ[𝓝 s] g := by
      filter_upwards [hS_nhds, htend.eventually hg_uniq] with t htS ht_uniq
      exact (ht_uniq.mp (hη_sol t htS).2).symm
    refine ⟨hg_c1.congr_of_eventuallyEq h_eq, ?_⟩
    have hstrict := hg_deriv.congr_of_eventuallyEq h_eq.symm
    simpa [neg_apply, ContinuousLinearMap.comp_apply] using
      hasFDerivAt_iff_hasDerivAt.mp hstrict.hasFDerivAt
  have hη_uniq_S : ∀ η' : ℝ → E, ContinuousOn η' S → η' s₀ = η₀ →
      (∀ s ∈ S, η' s ∈ V ∧ Φ (s, η' s) = 0) → ∀ s ∈ S, η' s = η s := by
    intro η' hcont' h0' hsol'
    exact eq_on_preconnected_of_zero hU hS.isPreconnected hSV hΦ_diff hJ hs₀
      hcont' hη_cont hsol' hη_sol (h0'.trans hη₀_eq.symm)
  have hη_uniq_loc : ∀ᶠ p : ℝ × E in 𝓝 (s₀, η₀), p.1 ∈ S → (Φ p = 0 ↔ η p.1 = p.2) := by
    obtain ⟨δ, ε, g, hδ, hε, _, hball_V, hg_sol, hg_c1, hg_pt, hg_uniq⟩ :=
      exists_local_c1_ball hU hV (hSV ⟨hs₀, hη₀⟩) hη₀ hΦ_zero hΦ_diff
        (hJ s₀ hs₀ η₀ hη₀ hΦ_zero)
    let C : Set ℝ := S ∩ Metric.ball s₀ δ
    have hC_conv : Convex ℝ C := hS.inter (convex_ball s₀ δ)
    have hC_sub : C ⊆ S := Set.inter_subset_left
    have hη_eq_g : ∀ t ∈ C, η t = g t :=
      eq_on_preconnected_of_zero hU hC_conv.isPreconnected
        (Set.prod_mono hC_sub Subset.rfl |>.trans hSV) hΦ_diff
        (fun t ht ↦ hJ t (hC_sub ht)) ⟨hs₀, Metric.mem_ball_self hδ⟩
        (hη_cont.mono hC_sub) (hg_c1.continuousOn.mono Set.inter_subset_right)
        (fun t ht ↦ hη_sol t (hC_sub ht))
        (fun t ht ↦ let hgs := hg_sol t ht.2; ⟨hball_V hgs.1, hgs.2⟩)
        (hη₀_eq.trans hg_pt.symm)
    have hnhds : Metric.ball s₀ δ ×ˢ Metric.ball η₀ ε ∈ 𝓝 (s₀, η₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds s₀ hδ) (Metric.ball_mem_nhds η₀ hε)
    filter_upwards [hnhds] with p hp hpS
    have h_eq : η p.1 = g p.1 := hη_eq_g p.1 ⟨hpS, hp.1⟩
    rw [h_eq]
    constructor
    · intro hΦp
      exact (hg_uniq p.1 hp.1 p.2 hp.2 hΦp).symm
    · intro hgp
      change Φ (p.1, p.2) = 0
      rw [← hgp]
      exact (hg_sol p.1 hp.1).2
  exact ⟨η, hη₀_eq, hη_sol, hη_cont, hη_deriv, hη_uniq_S, hη_uniq_loc⟩

end IdentifiedCurve

/-! ### Continuous relevance parametrization and signal factorization -/

section RelevanceParam

/-- Continuous relevance parametrization `Z = ρ S + √(1 - ρ²) ν` (eq. (4)). -/
@[expose] noncomputable def relevanceParam {Ω : Type*} (ρ : ℝ) (S ν : Ω → ℝ) (ω : Ω) : ℝ :=
  ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω

/-- Definitional unfolding of `relevanceParam`. -/
theorem relevanceParam_def {Ω : Type*} (ρ : ℝ) (S ν : Ω → ℝ) :
    relevanceParam ρ S ν = fun ω ↦ ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω := rfl

/-- Pointwise evaluation of `relevanceParam`. -/
@[simp, grind =]
theorem relevanceParam_apply {Ω : Type*} (ρ : ℝ) (S ν : Ω → ℝ) (ω : Ω) :
    relevanceParam ρ S ν ω = ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω := rfl

/-- Mean zero of `relevanceParam ρ S ν` when `S` and `ν` have mean zero. -/
theorem integral_relevanceParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ : ℝ) {S ν : Ω → ℝ} (hS : Integrable S P) (hν : Integrable ν P)
    (hS_mean : ∫ ω, S ω ∂P = 0) (hν_mean : ∫ ω, ν ω ∂P = 0) :
    ∫ ω, relevanceParam ρ S ν ω ∂P = 0 := by
  simp only [relevanceParam_apply]
  rw [integral_add (hS.const_mul ρ) (hν.const_mul _),
    integral_const_mul, integral_const_mul, hS_mean, hν_mean]
  ring

/-- Unit-variance preservation for `relevanceParam` (eq. (4)): when `ρ² ≤ 1` and
`S, ν` have unit variance and zero covariance, `Var[relevanceParam ρ S ν; P] = 1`. -/
theorem variance_relevanceParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S ν : Ω → ℝ}
    (hS_mem : MemLp S 2 P) (hν_mem : MemLp ν 2 P)
    (hS_var : Var[S; P] = 1) (hν_var : Var[ν; P] = 1)
    (hcov : cov[S, ν; P] = 0) :
    Var[relevanceParam ρ S ν; P] = 1 := by
  have h1 : MemLp (fun ω ↦ ρ * S ω) 2 P := hS_mem.const_mul ρ
  have h2 : MemLp (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * ν ω) 2 P :=
    hν_mem.const_mul (Real.sqrt (1 - ρ ^ 2))
  rw [relevanceParam_def, variance_fun_add h1 h2, variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, hS_var, hν_var, hcov]
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ)
  linarith

/-- Covariance with `S` equals `ρ` for `relevanceParam` (eq. (4)). -/
theorem cov_relevanceParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ρ : ℝ) {S ν : Ω → ℝ}
    (hS_mem : MemLp S 2 P) (hν_mem : MemLp ν 2 P)
    (hS_var : Var[S; P] = 1) (hcov : cov[S, ν; P] = 0) :
    cov[relevanceParam ρ S ν, S; P] = ρ := by
  have h1 : MemLp (fun ω ↦ ρ * S ω) 2 P := hS_mem.const_mul ρ
  have h2 : MemLp (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * ν ω) 2 P :=
    hν_mem.const_mul (Real.sqrt (1 - ρ ^ 2))
  rw [relevanceParam_def]
  change cov[(fun ω ↦ ρ * S ω) + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * ν ω), S; P] = ρ
  rw [covariance_add_left h1 h2 hS_mem, covariance_const_mul_left,
    covariance_const_mul_left, covariance_self hS_mem.aestronglyMeasurable.aemeasurable,
    covariance_comm ν S, hS_var, hcov]
  ring

/-- **Signal factorization** (Lemma 2.1, eq. (5)): along any curve
`s ↦ (γ₀ s, γX s, s)` with `Z = relevanceParam ρ S ν` and `ν` independent of `(R, Y, X)` of
mean zero, the `Z`-coordinate moment expectation factorizes as `ρ · φ(s)` where `φ(s)` is
independent of `ρ`. -/
theorem integral_zMomentCoord_eq_mul {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (γ₀ : ℝ → ℝ) (γX : ℝ → E) (s ρ : ℝ) {R Y S ν : Ω → ℝ} {X : Ω → E}
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, Y ω, X ω)))
    (hν_mean : ∫ ω, ν ω ∂P = 0)
    (hν_int : Integrable ν P)
    (hw_int : Integrable
      (fun ω ↦ weightingResidual R
        (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω')) ω) P)
    (hwS_int : Integrable
      (fun ω ↦ weightingResidual R
        (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω')) ω * S ω) P) :
    ∫ ω, zMomentCoord R
      (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω'))
      (relevanceParam ρ S ν) ω ∂P =
    ρ * ∫ ω, weightingResidual R
      (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω')) ω * S ω ∂P := by
  let w : Ω → ℝ := fun ω ↦
    weightingResidual R (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω')) ω
  let g₁ : ℝ × ℝ × E → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2.1, inner ℝ (γX s) p.2.2)
  let g₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 / expit (γ₀ s + q.2.2 + s * q.2.1) - 1
  have hg₁ : Measurable g₁ := by
    refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
    have hcont : Continuous (fun x : E ↦ inner ℝ (γX s) x) :=
      continuous_inner.comp (continuous_const.prodMk continuous_id)
    exact hcont.measurable.comp (measurable_snd.comp measurable_snd)
  have hg₂ : Continuous g₂ := by
    refine Continuous.sub (Continuous.div continuous_fst (continuous_sigmoid.comp ?_) ?_)
      continuous_const
    · exact (continuous_const.add (continuous_snd.comp continuous_snd)).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))
    · intro q
      exact (expit_pos _).ne'
  have hfw : Measurable (g₂ ∘ g₁) := hg₂.measurable.comp hg₁
  have h_comp : (g₂ ∘ g₁) ∘ (fun ω ↦ (R ω, Y ω, X ω)) = w := by
    ext ω
    simp [w, g₁, g₂, weightingResidual_apply, workingPropensity_apply]
  have h_ind : ν ⟂ᵢ[P] w := by
    simpa [h_comp] using hν_indep.comp measurable_id hfw
  have hwν_int : Integrable (fun ω ↦ w ω * ν ω) P :=
    (h_ind.integrable_mul hν_int hw_int).congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hwν_mean : ∫ ω, w ω * ν ω ∂P = 0 := by
    have hprod := h_ind.integral_fun_mul_eq_mul_integral
      hν_int.aestronglyMeasurable hw_int.aestronglyMeasurable
    simp only [hν_mean, zero_mul] at hprod
    rw [← hprod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hsplit : (fun ω ↦ zMomentCoord R
      (fun ω' ↦ workingPropensity (γ₀ s) (γX s) s (Y ω') (X ω'))
      (relevanceParam ρ S ν) ω) =
      fun ω ↦ ρ * (w ω * S ω) + Real.sqrt (1 - ρ ^ 2) * (w ω * ν ω) := by
    ext ω
    simp only [zMomentCoord_apply, relevanceParam_apply, w, weightingResidual_apply]
    ring
  rw [hsplit, integral_add (hwS_int.const_mul ρ) (hwν_int.const_mul _),
    integral_const_mul, integral_const_mul, hwν_mean]
  ring

end RelevanceParam

end Papers.arxiv_2610_14695
