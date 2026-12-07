module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2610_07404.Orders
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# One-Dimensional Projected Convex Order, Symmetric Laws, and Radial Gaussian Comparison

This module formalizes Section 1.3 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`), building on
`Papers.«arxiv-2610.07404».Orders`:

1. **One-dimensional projected convex order**: `ProjectedConvexOrder` and `ProjectedConvexOrderRV`,
   unit-sphere and stop-loss characterizations (`projectedConvexOrderRV_iff_sphere`,
   `projectedConvexOrderRV_iff_sphere_stopLoss`, `projectedConvexOrderRV_iff_sphere_abs_sub`),
   implication from `ConvexOrderRV`, and coincidence in dimension at most one.
2. **Symmetric real random variables**: `IsSymmetricMeasure`, `IsSymmetricRV`, and equivalence
   between convex order for symmetric laws and increasing convex order of absolute values
   (`convexOrderRV_iff_increasingConvexOrderRV_abs`).
3. **Radial random vectors and centred Gaussian laws**: `IsRadialMeasure`, `IsRadialRV`, the
   Jourdain–Pagès linear transformation theorem (`IsRadialRV.convexOrderRV_of_mul_transpose_le`),
   its `L¹` converse under `A * Aᵀ ≤ B * Bᵀ` (`IsRadialRV.tfae_convexOrderRV_toEuclideanLin`),
   and Loewner covariance comparison for centred multivariate Gaussian vectors
   (`tfae_convexOrderRV_multivariateGaussian`).

## Main declarations

* `Papers.«arxiv-2610.07404».ProjectedConvexOrder`,
  `Papers.«arxiv-2610.07404».ProjectedConvexOrderRV`: one-dimensional projected convex order.
* `Papers.«arxiv-2610.07404».IsSymmetricMeasure`, `Papers.«arxiv-2610.07404».IsSymmetricRV`,
  `Papers.«arxiv-2610.07404».IsRadialMeasure`, `Papers.«arxiv-2610.07404».IsRadialRV`: origin
  symmetry and orthogonal invariance predicates.
* `Papers.«arxiv-2610.07404».projectedConvexOrderRV_iff_sphere_stopLoss`: unit-sphere stop-loss
  characterization of projected convex order.
* `Papers.«arxiv-2610.07404».convexOrderRV_iff_increasingConvexOrderRV_abs`: absolute-value
  increasing convex order characterization for symmetric real random variables.
* `Papers.«arxiv-2610.07404».IsRadialRV.tfae_convexOrderRV_toEuclideanLin`: equivalence of convex
  order, projected convex order, and `A * Aᵀ ≤ B * Bᵀ` for radial linear images.
* `Papers.«arxiv-2610.07404».tfae_convexOrderRV_multivariateGaussian`: equivalence of convex order,
  projected convex order, and Loewner covariance dominance for centred Gaussian vectors.

## Source correspondence

* Section 1.3, Definition 1 (Eq. (2)), Remark 2, and Lemma 3:
  `ProjectedConvexOrder`, `ProjectedConvexOrderRV`, `projectedConvexOrderRV_iff_sphere`,
  `projectedConvexOrderRV_iff_sphere_stopLoss`, `ConvexOrderRV.projectedConvexOrderRV`,
  `projectedConvexOrderRV_iff_convexOrderRV_of_finrank_le_one`,
  `convexOrderRV_iff_increasingConvexOrderRV_abs`.
* Section 1.3, radial linear images, Remark 3, and Eq. (3):
  `IsRadialMeasure`, `IsRadialRV`, `IsRadialRV.convexOrderRV_of_mul_transpose_le`,
  `IsRadialRV.integral_abs_inner_toEuclideanLin`, `IsRadialRV.tfae_convexOrderRV_toEuclideanLin`,
  `convexOrderRV_multivariateGaussian_iff_le`, `projectedConvexOrderRV_multivariateGaussian_iff_le`,
  `tfae_convexOrderRV_multivariateGaussian`.

## Formalization notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace MatrixOrder BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 4. One-dimensional projected convex order and symmetric laws -/

section ProjectedConvexOrder

/-- **One-dimensional projected convex order (`ProjectedConvexOrder`)** between Borel measures `μ`
and `ν` on a real inner product space `E`: both have finite first moments and every directional
pushforward `x ↦ ⟪ξ, x⟫` stands in scalar `ProbabilityTheory.ConvexOrder`. -/
def ProjectedConvexOrder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) : Prop :=
  ProbabilityTheory.HasFiniteFirstMoment μ ∧ ProbabilityTheory.HasFiniteFirstMoment ν ∧
    ∀ ξ : E, ProbabilityTheory.ConvexOrder (μ.map fun x ↦ ⟪ξ, x⟫) (ν.map fun y ↦ ⟪ξ, y⟫)

/-- Definitional unfolding of `ProjectedConvexOrder`. -/
lemma projectedConvexOrder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    ProjectedConvexOrder μ ν =
      (ProbabilityTheory.HasFiniteFirstMoment μ ∧ ProbabilityTheory.HasFiniteFirstMoment ν ∧
        ∀ ξ : E, ProbabilityTheory.ConvexOrder (μ.map fun x ↦ ⟪ξ, x⟫) (ν.map fun y ↦ ⟪ξ, y⟫)) := by
  rfl

@[simp, grind =]
lemma projectedConvexOrder_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} :
    ProjectedConvexOrder μ ν ↔
      ProbabilityTheory.HasFiniteFirstMoment μ ∧ ProbabilityTheory.HasFiniteFirstMoment ν ∧
        ∀ ξ : E, ProbabilityTheory.ConvexOrder (μ.map fun x ↦ ⟪ξ, x⟫) (ν.map fun y ↦ ⟪ξ, y⟫) := by
  rfl

/-- **One-dimensional projected convex order (`ProjectedConvexOrderRV`)** between `E`-valued random
vectors `X : Ω₁ → E` under `ℙ₁` and `Y : Ω₂ → E` under `ℙ₂`: both belong to `L¹` and every scalar
projection `ω ↦ ⟪ξ, X ω⟫` is dominated in `ConvexOrderRV` by `ω ↦ ⟪ξ, Y ω⟫`. -/
def ProjectedConvexOrderRV {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → E) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → E) : Prop :=
  Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
    ∀ ξ : E, ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫)

/-- Definitional unfolding of `ProjectedConvexOrderRV`. -/
lemma projectedConvexOrderRV_def {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℙ₁ : Measure Ω₁) (X : Ω₁ → E) (ℙ₂ : Measure Ω₂) (Y : Ω₂ → E) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y =
      (Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ ξ : E, ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫)) := by
  rfl

@[simp, grind =]
lemma projectedConvexOrderRV_iff {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E} :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧
        ∀ ξ : E, ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫) := by
  rfl

lemma ProjectedConvexOrderRV.integrable_left {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable X ℙ₁ :=
  h.1

lemma ProjectedConvexOrderRV.integrable_right {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) : Integrable Y ℙ₂ :=
  h.2.1

lemma ProjectedConvexOrderRV.convexOrderRV_inner {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    (h : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) (ξ : E) :
    ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫) :=
  h.2.2 ξ

/-- Reflexivity of `ProjectedConvexOrderRV` for any `L¹` random vector in a real inner
product space. -/
lemma ProjectedConvexOrderRV.refl {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ : Measure Ω} {X : Ω → E} (hX : Integrable X ℙ) :
    ProjectedConvexOrderRV ℙ X ℙ X :=
  ⟨hX, hX, fun ξ ↦ ConvexOrderRV.refl ((innerSL ℝ ξ).integrable_comp hX)⟩

/-- Transitivity of `ProjectedConvexOrderRV`. -/
theorem ProjectedConvexOrderRV.trans {Ω₁ Ω₂ Ω₃ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → E} {ℙ₂ : Measure Ω₂} {Y : Ω₂ → E}
    {ℙ₃ : Measure Ω₃} {Z : Ω₃ → E}
    (h₁ : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) (h₂ : ProjectedConvexOrderRV ℙ₂ Y ℙ₃ Z) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₃ Z :=
  ⟨h₁.integrable_left, h₂.integrable_right, fun ξ ↦
    (h₁.convexOrderRV_inner ξ).trans (h₂.convexOrderRV_inner ξ)⟩

/-- Bridge between random-variable `ProjectedConvexOrderRV` and measure-level
`ProjectedConvexOrder` on pushforward laws. -/
theorem projectedConvexOrderRV_iff_projectedConvexOrder_map {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      Integrable X ℙ₁ ∧ Integrable Y ℙ₂ ∧ ProjectedConvexOrder (ℙ₁.map X) (ℙ₂.map Y) := by
  refine ⟨fun ⟨hX, hY, hproj⟩ ↦ ⟨hX, hY, ?_⟩,
    fun ⟨hX, hY, _, _, hproj⟩ ↦ ⟨hX, hY, fun ξ ↦ ?_⟩⟩
  · have hμ_prob : IsProbabilityMeasure (ℙ₁.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
    have hν_prob : IsProbabilityMeasure (ℙ₂.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    have hμ_int : Integrable (id : E → E) (ℙ₁.map X) :=
      (integrable_map_measure hX.aestronglyMeasurable.aestronglyMeasurable_id_map
        hX.aemeasurable).mpr hX
    have hν_int : Integrable (id : E → E) (ℙ₂.map Y) :=
      (integrable_map_measure hY.aestronglyMeasurable.aestronglyMeasurable_id_map
        hY.aemeasurable).mpr hY
    refine ⟨ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hμ_prob, hμ_int⟩,
      ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_int⟩, fun ξ ↦ ?_⟩
    have hξ := (convexOrderRV_iff_convexOrder_map.mp (hproj ξ)).2.2
    have hmX : (ℙ₁.map X).map (innerSL ℝ ξ) = ℙ₁.map (innerSL ℝ ξ ∘ X) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hX.aemeasurable
    have hmY : (ℙ₂.map Y).map (innerSL ℝ ξ) = ℙ₂.map (innerSL ℝ ξ ∘ Y) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hY.aemeasurable
    change ProbabilityTheory.ConvexOrder ((ℙ₁.map X).map (innerSL ℝ ξ))
      ((ℙ₂.map Y).map (innerSL ℝ ξ))
    rwa [hmX, hmY]
  · rw [convexOrderRV_iff_convexOrder_map]
    refine ⟨(innerSL ℝ ξ).integrable_comp hX, (innerSL ℝ ξ).integrable_comp hY, ?_⟩
    have hmX : (ℙ₁.map X).map (innerSL ℝ ξ) = ℙ₁.map (innerSL ℝ ξ ∘ X) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hX.aemeasurable
    have hmY : (ℙ₂.map Y).map (innerSL ℝ ξ) = ℙ₂.map (innerSL ℝ ξ ∘ Y) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hY.aemeasurable
    have hξ : ProbabilityTheory.ConvexOrder ((ℙ₁.map X).map (innerSL ℝ ξ))
        ((ℙ₂.map Y).map (innerSL ℝ ξ)) := hproj ξ
    rwa [hmX, hmY] at hξ

/-- Invariance of `ProjectedConvexOrderRV` under `IdentDistrib`. -/
theorem IdentDistrib.projectedConvexOrderRV_iff {Ω₁ Ω₁' Ω₂ Ω₂' E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂] [MeasurableSpace Ω₂']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₁' : Measure Ω₁'} [IsProbabilityMeasure ℙ₁'] {X' : Ω₁' → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    {ℙ₂' : Measure Ω₂'} [IsProbabilityMeasure ℙ₂'] {Y' : Ω₂' → E}
    (hX : ProbabilityTheory.IdentDistrib X X' ℙ₁ ℙ₁')
    (hY : ProbabilityTheory.IdentDistrib Y Y' ℙ₂ ℙ₂') :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ProjectedConvexOrderRV ℙ₁' X' ℙ₂' Y' := by
  rw [projectedConvexOrderRV_iff_projectedConvexOrder_map,
    projectedConvexOrderRV_iff_projectedConvexOrder_map,
    hX.integrable_iff, hY.integrable_iff, hX.map_eq, hY.map_eq]

/-- **Multivariate convex order implies one-dimensional projected convex order**. -/
theorem ConvexOrderRV.projectedConvexOrderRV {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    (h : ConvexOrderRV ℙ₁ X ℙ₂ Y) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y := by
  refine ⟨h.integrable_left, h.integrable_right, fun ξ ↦ ?_⟩
  simpa using h.map_affine (innerSL ℝ ξ) 0

/-- Equality of vector expectations `𝔼[X] = 𝔼[Y]` under `ProjectedConvexOrderRV`. -/
theorem ProjectedConvexOrderRV.integral_eq {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    (h : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) :
    ∫ ω, X ω ∂ℙ₁ = ∫ ω, Y ω ∂ℙ₂ := by
  apply ext_inner_left ℝ
  intro ξ
  have hξ := (h.convexOrderRV_inner ξ).integral_eq
  have h1 : ∫ ω, ⟪ξ, X ω⟫ ∂ℙ₁ = ⟪ξ, ∫ ω, X ω ∂ℙ₁⟫ :=
    (innerSL ℝ ξ).integral_comp_comm h.integrable_left
  have h2 : ∫ ω, ⟪ξ, Y ω⟫ ∂ℙ₂ = ⟪ξ, ∫ ω, Y ω ∂ℙ₂⟫ :=
    (innerSL ℝ ξ).integral_comp_comm h.integrable_right
  linarith

/-- **Unit-sphere characterization of `ProjectedConvexOrderRV`**: by positive homogeneity, testing
`⟪ξ, X⟫ ≲_cx ⟪ξ, Y⟫` over all `ξ : E` is equivalent to testing over all unit vectors
`ξ ∈ Metric.sphere (0 : E) 1`. -/
theorem projectedConvexOrderRV_iff_sphere {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} (hY : Integrable Y ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ ξ ∈ Metric.sphere (0 : E) 1,
        ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫) := by
  rw [projectedConvexOrderRV_iff, and_iff_right hX, and_iff_right hY]
  refine ⟨fun h ξ _ ↦ h ξ, fun h ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [inner_zero_left]
    rw [convexOrderRV_iff]
    refine ⟨integrable_const 0, integrable_const 0, fun φ hφ ↦ by
      rw [extendedExpectation_eq_coe_integral (integrable_const _),
        extendedExpectation_eq_coe_integral (integrable_const _), integral_const, integral_const,
        probReal_univ, probReal_univ]⟩
  · have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    let u : E := ‖ξ‖⁻¹ • ξ
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm]
    have hscale := (h u hu).map_affine (‖ξ‖ • ContinuousLinearMap.id ℝ ℝ) 0
    have heqX : (fun ω ↦ (‖ξ‖ • ContinuousLinearMap.id ℝ ℝ) ⟪u, X ω⟫ + 0) =
        fun ω ↦ ⟪ξ, X ω⟫ := funext fun ω ↦ by
      simp [u, real_inner_smul_left, mul_inv_cancel_left₀ hnorm]
    have heqY : (fun ω ↦ (‖ξ‖ • ContinuousLinearMap.id ℝ ℝ) ⟪u, Y ω⟫ + 0) =
        fun ω ↦ ⟪ξ, Y ω⟫ := funext fun ω ↦ by
      simp [u, real_inner_smul_left, mul_inv_cancel_left₀ hnorm]
    rwa [heqX, heqY] at hscale

/-- **Stop-loss unit-sphere characterization of `ProjectedConvexOrderRV`** (Remark 2): for `L¹`
random vectors `X` and `Y`, `X ≲_{proj-cx} Y` holds if and only if
`𝔼[(⟪ξ, X⟫ - t)₊] ≤ 𝔼[(⟪ξ, Y⟫ - t)₊]` for all `ξ ∈ S^{d-1}` and `t : ℝ`. -/
theorem projectedConvexOrderRV_iff_sphere_stopLoss {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} (hY : Integrable Y ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ ξ ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ,
        ∫ ω, max (⟪ξ, X ω⟫ - t) 0 ∂ℙ₁ ≤ ∫ ω, max (⟪ξ, Y ω⟫ - t) 0 ∂ℙ₂ := by
  refine ⟨fun h ξ _ t ↦ ?_, fun hcall ↦ ?_⟩
  · have hξX : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := (innerSL ℝ ξ).integrable_comp hX
    have hξY : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := (innerSL ℝ ξ).integrable_comp hY
    have hicx := (convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq.mp
      (h.convexOrderRV_inner ξ)).1
    exact (increasingConvexOrderRV_iff_stopLoss hξX hξY).mp hicx t
  · rw [projectedConvexOrderRV_iff_sphere hX hY]
    intro ξ hξ
    have hξX : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := (innerSL ℝ ξ).integrable_comp hX
    have hξY : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := (innerSL ℝ ξ).integrable_comp hY
    have h_icx : IncreasingConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫) :=
      (increasingConvexOrderRV_iff_stopLoss hξX hξY).mpr (hcall ξ hξ)
    have hneg_ξ : -ξ ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hξ
    have h_icx_neg : IncreasingConvexOrderRV ℙ₁ (fun ω ↦ -⟪ξ, X ω⟫) ℙ₂ (fun ω ↦ -⟪ξ, Y ω⟫) := by
      refine (increasingConvexOrderRV_iff_stopLoss hξX.neg hξY.neg).mpr fun t ↦ ?_
      simpa [inner_neg_left] using hcall (-ξ) hneg_ξ t
    have hmean_le : ∫ ω, ⟪ξ, X ω⟫ ∂ℙ₁ ≤ ∫ ω, ⟪ξ, Y ω⟫ ∂ℙ₂ := by
      have h1 := h_icx.extendedExpectation_le monotone_id (convexOn_id convex_univ)
      dsimp only [id_eq] at h1
      rwa [extendedExpectation_eq_coe_integral hξX, extendedExpectation_eq_coe_integral hξY,
        EReal.coe_le_coe_iff] at h1
    have hmean_ge : ∫ ω, ⟪ξ, Y ω⟫ ∂ℙ₂ ≤ ∫ ω, ⟪ξ, X ω⟫ ∂ℙ₁ := by
      have h1 := h_icx_neg.extendedExpectation_le monotone_id (convexOn_id convex_univ)
      dsimp only [id_eq] at h1
      rwa [extendedExpectation_eq_coe_integral (f := fun ω ↦ -⟪ξ, X ω⟫) hξX.neg,
        extendedExpectation_eq_coe_integral (f := fun ω ↦ -⟪ξ, Y ω⟫) hξY.neg,
        integral_neg, integral_neg, EReal.coe_le_coe_iff, neg_le_neg_iff] at h1
    exact convexOrderRV_iff_increasingConvexOrderRV_and_integral_eq.mpr
      ⟨h_icx, le_antisymm hmean_le hmean_ge⟩

/-- **Absolute-deviation unit-sphere characterization of `ProjectedConvexOrderRV`**: for `L¹`
random vectors `X` and `Y`, `X ≲_{proj-cx} Y` holds if and only if
`𝔼[|⟪ξ, X⟫ - t|] ≤ 𝔼[|⟪ξ, Y⟫ - t|]` for all `ξ ∈ S^{d-1}` and `t : ℝ`. -/
theorem projectedConvexOrderRV_iff_sphere_abs_sub {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} (hY : Integrable Y ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ ξ ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ,
        ∫ ω, |⟪ξ, X ω⟫ - t| ∂ℙ₁ ≤ ∫ ω, |⟪ξ, Y ω⟫ - t| ∂ℙ₂ := by
  rw [projectedConvexOrderRV_iff_sphere hX hY]
  refine forall₂_congr fun ξ _ ↦ ?_
  have hξX : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := (innerSL ℝ ξ).integrable_comp hX
  have hξY : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := (innerSL ℝ ξ).integrable_comp hY
  exact (tfae_convexOrderRV_real hξX hξY).out 1 4

/-- **Coincidence of `ProjectedConvexOrderRV` and `ConvexOrderRV` in dimension `≤ 1`**: when
`Module.finrank ℝ E ≤ 1`, one-dimensional projected convex order coincides with multivariate convex
order. -/
theorem projectedConvexOrderRV_iff_convexOrderRV_of_finrank_le_one {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E ≤ 1)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ConvexOrderRV ℙ₁ X ℙ₂ Y := by
  refine ⟨fun h ↦ ?_, ConvexOrderRV.projectedConvexOrderRV⟩
  have hX := h.integrable_left
  have hY := h.integrable_right
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
  · have : Subsingleton E := subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ by
      have htop : (⊤ : Submodule ℝ E) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by simpa using h0)
      have hx : x ∈ (⊥ : Submodule ℝ E) := htop ▸ Submodule.mem_top
      simpa only [Submodule.mem_bot] using hx
    rw [convexOrderRV_iff]
    refine ⟨hX, hY, fun φ _ ↦ ?_⟩
    have heqX : (fun ω ↦ φ (X ω)) = fun _ ↦ φ 0 := funext fun ω ↦ congrArg φ (Subsingleton.elim _ _)
    have heqY : (fun ω ↦ φ (Y ω)) = fun _ ↦ φ 0 := funext fun ω ↦ congrArg φ (Subsingleton.elim _ _)
    rw [heqX, heqY, extendedExpectation_eq_coe_integral (integrable_const _),
      extendedExpectation_eq_coe_integral (integrable_const _), integral_const, integral_const,
      probReal_univ, probReal_univ]
  · let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    let v : E := b i₀
    have hv_repr (x : E) : x = ⟪v, x⟫ • v := by
      have hsum := b.sum_repr' x
      have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i₀} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; omega
      rw [huniv, Finset.sum_singleton] at hsum
      exact hsum.symm
    have hv_cx := h.convexOrderRV_inner v
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hmap := hv_cx.map_affine L 0
    have heqX : (fun ω ↦ L ⟪v, X ω⟫ + 0) = X := funext fun ω ↦ by
      simp [L, (hv_repr (X ω)).symm]
    have heqY : (fun ω ↦ L ⟪v, Y ω⟫ + 0) = Y := funext fun ω ↦ by
      simp [L, (hv_repr (Y ω)).symm]
    rwa [heqX, heqY] at hmap

end ProjectedConvexOrder

section SymmetricLaws

/-- Origin-symmetry of a measure `μ` on an additive group `E`: `μ.map (-·) = μ`. -/
def IsSymmetricMeasure {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E) : Prop :=
  μ.map (fun x ↦ -x) = μ

/-- Definitional unfolding of `IsSymmetricMeasure`. -/
lemma isSymmetricMeasure_def {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E) :
    IsSymmetricMeasure μ = (μ.map (fun x ↦ -x) = μ) := by
  rfl

@[simp, grind =]
lemma isSymmetricMeasure_iff {E : Type*} [AddGroup E] [MeasurableSpace E] {μ : Measure E} :
    IsSymmetricMeasure μ ↔ μ.map (fun x ↦ -x) = μ := by
  rfl

/-- Origin-symmetry of a random vector `X : Ω → E` under `ℙ`: `-X` has the same law as `X`. -/
def IsSymmetricRV {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]
    (ℙ : Measure Ω) (X : Ω → E) : Prop :=
  IsSymmetricMeasure (ℙ.map X)

/-- Definitional unfolding of `IsSymmetricRV`. -/
lemma isSymmetricRV_def {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]
    (ℙ : Measure Ω) (X : Ω → E) :
    IsSymmetricRV ℙ X = IsSymmetricMeasure (ℙ.map X) := by
  rfl

@[simp, grind =]
lemma isSymmetricRV_iff {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]
    {ℙ : Measure Ω} {X : Ω → E} :
    IsSymmetricRV ℙ X ↔ (ℙ.map X).map (fun x ↦ -x) = ℙ.map X := by
  rfl

/-- For a symmetric random vector `X : Ω → E` and an integrable test function `φ`,
`𝔼[φ(-X)] = 𝔼[φ(X)]`. -/
theorem IsSymmetricRV.integral_neg_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} {X : Ω → E} (hX_meas : AEMeasurable X ℙ) (hsym : IsSymmetricRV ℙ X)
    {φ : E → ℝ} (hφ_meas : Measurable φ) :
    ∫ ω, φ (-X ω) ∂ℙ = ∫ ω, φ (X ω) ∂ℙ := by
  have hneg_meas : Measurable (fun x : E ↦ -x) := continuous_neg.measurable
  have hL : ∫ x, φ (-x) ∂(ℙ.map X) = ∫ ω, φ (-X ω) ∂ℙ :=
    integral_map hX_meas (hφ_meas.comp hneg_meas).aestronglyMeasurable
  have hM : ∫ y, φ y ∂((ℙ.map X).map (fun x : E ↦ -x)) = ∫ x, φ (-x) ∂(ℙ.map X) :=
    integral_map hneg_meas.aemeasurable hφ_meas.aestronglyMeasurable
  have hR : ∫ x, φ x ∂(ℙ.map X) = ∫ ω, φ (X ω) ∂ℙ :=
    integral_map hX_meas hφ_meas.aestronglyMeasurable
  rw [← hL, ← hM, hsym, hR]

private lemma integrable_comp_lipschitz {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → E} (hZ : Integrable Z ℙ)
    {K : ℝ≥0} {φ : E → ℝ} (hlip : LipschitzWith K φ) :
    Integrable (fun ω ↦ φ (Z ω)) ℙ := by
  refine ((integrable_const ‖φ 0‖).add (hZ.norm.const_mul (K : ℝ))).mono'
    (hlip.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (ae_of_all ℙ fun ω ↦ ?_)
  have hd : ‖φ (Z ω) - φ 0‖ ≤ (K : ℝ) * ‖Z ω‖ := by
    simpa only [dist_eq_norm, sub_zero] using hlip.dist_le_mul (Z ω) 0
  calc ‖φ (Z ω)‖ = ‖φ 0 + (φ (Z ω) - φ 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖φ 0‖ + ‖φ (Z ω) - φ 0‖ := norm_add_le _ _
    _ ≤ ‖φ 0‖ + (K : ℝ) * ‖Z ω‖ := add_le_add_right hd _

/-- **Convex order for symmetric real random variables** (Lemma 3): for
real-valued `L¹` random variables `Ξ` and `Υ` with symmetric distributions, `Ξ ≲_cx Υ` holds if and
only if `|Ξ| ≲_icx |Υ|`. -/
theorem convexOrderRV_iff_increasingConvexOrderRV_abs {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {Ξ : Ω₁ → ℝ} (hΞ : Integrable Ξ ℙ₁)
    (hsymΞ : IsSymmetricRV ℙ₁ Ξ)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Υ : Ω₂ → ℝ} (hΥ : Integrable Υ ℙ₂)
    (hsymΥ : IsSymmetricRV ℙ₂ Υ) :
    ConvexOrderRV ℙ₁ Ξ ℙ₂ Υ ↔
      IncreasingConvexOrderRV ℙ₁ (fun ω ↦ |Ξ ω|) ℙ₂ (fun ω ↦ |Υ ω|) := by
  have habsΞ : Integrable (fun ω ↦ |Ξ ω|) ℙ₁ := hΞ.abs
  have habsΥ : Integrable (fun ω ↦ |Υ ω|) ℙ₂ := hΥ.abs
  refine ⟨fun hcx ↦ ?_, fun hicx ↦ ?_⟩
  · rw [increasingConvexOrderRV_iff_stopLoss habsΞ habsΥ]
    intro t
    let φ : ℝ → ℝ := fun x ↦ max (|x| - t) 0
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [φ]
      have htri : |a * x + b * y| - t ≤ a * (|x| - t) + b * (|y| - t) := by
        have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
          calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
            _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]
      have hle : a * (|x| - t) + b * (|y| - t) ≤
          a * max (|x| - t) 0 + b * max (|y| - t) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      have hnn : 0 ≤ a * max (|x| - t) 0 + b * max (|y| - t) 0 :=
        add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
      simpa only [smul_eq_mul] using max_le (htri.trans hle) hnn
    have hφΞ : Integrable (fun ω ↦ φ (Ξ ω)) ℙ₁ := (habsΞ.sub (integrable_const t)).pos_part
    have hφΥ : Integrable (fun ω ↦ φ (Υ ω)) ℙ₂ := (habsΥ.sub (integrable_const t)).pos_part
    exact hcx.integral_convexOn_le hφ_conv hφΞ hφΥ
  · rw [convexOrderRV_iff_forall_lipschitz hΞ hΥ]
    intro K φ hφ_conv hφ_lip
    let h : ℝ → ℝ := fun r ↦ (φ r + φ (-r)) / 2
    let htilde : ℝ → ℝ := fun r ↦ h (max r 0)
    have hh_even (r : ℝ) : h (-r) = h r := by dsimp only [h]; rw [neg_neg, add_comm]
    have hh_conv : ConvexOn ℝ Set.univ h := by
      have hneg_conv : ConvexOn ℝ Set.univ (fun r ↦ φ (-r)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have h2 := hφ_conv.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
        simp only [smul_eq_mul] at h2 ⊢
        have harg : -(a * x + b * y) = a * (-x) + b * (-y) := by
          simp only [mul_neg, neg_add_rev]; ring
        rw [harg]
        exact h2
      have hsum := (hφ_conv.add hneg_conv).smul (by positivity : (0 : ℝ) ≤ 1 / 2)
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
      dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
      linarith
    have hh_mono_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → h x ≤ h y := by
      intro x y hx hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hy_pos : 0 < y := hx.trans_lt hlt
        let a : ℝ := (y + x) / (2 * y)
        let b : ℝ := (y - x) / (2 * y)
        have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hy_pos.ne']; ring
        have hcomb : a • y + b • (-y) = x := by
          dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hy_pos.ne']; ring
        have hcv := hh_conv.2 (mem_univ y) (mem_univ (-y)) ha hb hab
        rw [hcomb, hh_even y] at hcv
        simp only [smul_eq_mul] at hcv
        linarith [show a * h y + b * h y = h y by rw [← add_mul, hab, one_mul]]
    have hhtilde_mono : Monotone htilde := fun x y hxy ↦
      hh_mono_nn (le_max_right x 0) (max_le_max_right 0 hxy)
    have hhtilde_conv : ConvexOn ℝ Set.univ htilde := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [htilde]
      have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
        max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
          (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have h1 : h (max (a * x + b * y) 0) ≤ h (a * max x 0 + b * max y 0) :=
        hh_mono_nn (le_max_right _ 0) hmax_le
      have h2 := hh_conv.2 (mem_univ (max x 0)) (mem_univ (max y 0)) ha hb hab
      simpa only [smul_eq_mul] using h1.trans h2
    have hφ_lip_neg : LipschitzWith K (fun r ↦ φ (-r)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [dist_neg_neg] using hφ_lip.dist_le_mul (-x) (-y)
    have hhtilde_lip : LipschitzWith (K + K) htilde := by
      have hh_lip : LipschitzWith (K + K) (fun r ↦ φ r + φ (-r)) := hφ_lip.add hφ_lip_neg
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      dsimp only [htilde, h]
      have hd := hh_lip.dist_le_mul (max x 0) (max y 0)
      have hm : dist (max x 0) (max y 0) ≤ dist x y :=
        (LipschitzWith.id.max_const 0).dist_le_mul x y |>.trans_eq (one_mul _)
      rw [Real.dist_eq, Real.dist_eq] at hd ⊢
      have hdiv : |(φ (max x 0) + φ (-max x 0)) / 2 - (φ (max y 0) + φ (-max y 0)) / 2| =
          |(φ (max x 0) + φ (-max x 0)) - (φ (max y 0) + φ (-max y 0))| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      rw [hdiv]
      have hle1 : |(φ (max x 0) + φ (-max x 0)) - (φ (max y 0) + φ (-max y 0))| ≤
          (K + K : ℝ≥0) * |x - y| := by
        rw [← Real.dist_eq x y]; exact hd.trans (mul_le_mul_of_nonneg_left hm (NNReal.coe_nonneg _))
      have hnonneg : 0 ≤ ((K + K : ℝ≥0) : ℝ) * |x - y| :=
        mul_nonneg (NNReal.coe_nonneg (K + K)) (abs_nonneg _)
      linarith
    have hintΞ : Integrable (fun ω ↦ htilde |Ξ ω|) ℙ₁ :=
      integrable_comp_lipschitz habsΞ hhtilde_lip
    have hintΥ : Integrable (fun ω ↦ htilde |Υ ω|) ℙ₂ :=
      integrable_comp_lipschitz habsΥ hhtilde_lip
    have hext := hicx.extendedExpectation_le hhtilde_mono hhtilde_conv
    rw [extendedExpectation_comp_eq_coe_integral hintΞ,
      extendedExpectation_comp_eq_coe_integral hintΥ, EReal.coe_le_coe_iff] at hext
    have hsym_int_X : ∫ ω, htilde |Ξ ω| ∂ℙ₁ = ∫ ω, φ (Ξ ω) ∂ℙ₁ := by
      have hpt (ω : Ω₁) : htilde |Ξ ω| = (φ (Ξ ω) + φ (-Ξ ω)) / 2 := by
        dsimp only [htilde, h]
        rw [max_eq_left (abs_nonneg (Ξ ω))]
        rcases le_total 0 (Ξ ω) with hw | hw
        · rw [abs_of_nonneg hw]
        · rw [abs_of_nonpos hw, neg_neg, add_comm]
      have hint1 : Integrable (fun ω ↦ φ (Ξ ω)) ℙ₁ := integrable_comp_lipschitz hΞ hφ_lip
      have hint2 : Integrable (fun ω ↦ φ (-Ξ ω)) ℙ₁ := integrable_comp_lipschitz hΞ hφ_lip_neg
      simp_rw [hpt, div_eq_mul_inv]
      rw [integral_mul_const, integral_add hint1 hint2,
        hsymΞ.integral_neg_eq hΞ.aemeasurable hφ_lip.continuous.measurable]
      ring
    have hsym_int_Y : ∫ ω, htilde |Υ ω| ∂ℙ₂ = ∫ ω, φ (Υ ω) ∂ℙ₂ := by
      have hpt (ω : Ω₂) : htilde |Υ ω| = (φ (Υ ω) + φ (-Υ ω)) / 2 := by
        dsimp only [htilde, h]
        rw [max_eq_left (abs_nonneg (Υ ω))]
        rcases le_total 0 (Υ ω) with hw | hw
        · rw [abs_of_nonneg hw]
        · rw [abs_of_nonpos hw, neg_neg, add_comm]
      have hint1 : Integrable (fun ω ↦ φ (Υ ω)) ℙ₂ := integrable_comp_lipschitz hΥ hφ_lip
      have hint2 : Integrable (fun ω ↦ φ (-Υ ω)) ℙ₂ := integrable_comp_lipschitz hΥ hφ_lip_neg
      simp_rw [hpt, div_eq_mul_inv]
      rw [integral_mul_const, integral_add hint1 hint2,
        hsymΥ.integral_neg_eq hΥ.aemeasurable hφ_lip.continuous.measurable]
      ring
    rw [hsym_int_X, hsym_int_Y] at hext
    exact hext

end SymmetricLaws

/-! ### 5. Radial random vectors, linear transformations, and Gaussian covariance comparison -/

section RadialAndGaussian

/-- **Orthogonal invariance (`IsRadialMeasure`)** of a Borel measure `μ` on a real inner product
space `E`: `μ.map O = μ` for every linear isometric equivalence `O : E ≃ₗᵢ[ℝ] E`. -/
def IsRadialMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ O : E ≃ₗᵢ[ℝ] E, μ.map O = μ

/-- Definitional unfolding of `IsRadialMeasure`. -/
lemma isRadialMeasure_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    IsRadialMeasure μ = (∀ O : E ≃ₗᵢ[ℝ] E, μ.map O = μ) := by
  rfl

@[simp, grind =]
lemma isRadialMeasure_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} :
    IsRadialMeasure μ ↔ ∀ O : E ≃ₗᵢ[ℝ] E, μ.map O = μ := by
  rfl

/-- **Radial random vector (`IsRadialRV`)**: an `E`-valued random vector `Z : Ω → E` under `ℙ`
whose pushforward law `ℙ.map Z` is invariant under the full orthogonal group `E ≃ₗᵢ[ℝ] E`. -/
def IsRadialRV {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (ℙ : Measure Ω) (Z : Ω → E) : Prop :=
  IsRadialMeasure (ℙ.map Z)

/-- Definitional unfolding of `IsRadialRV`. -/
lemma isRadialRV_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (ℙ : Measure Ω) (Z : Ω → E) :
    IsRadialRV ℙ Z = IsRadialMeasure (ℙ.map Z) := by
  rfl

@[simp, grind =]
lemma isRadialRV_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ℙ : Measure Ω} {Z : Ω → E} :
    IsRadialRV ℙ Z ↔ ∀ O : E ≃ₗᵢ[ℝ] E, (ℙ.map Z).map O = ℙ.map Z := by
  rfl

/-- Every radial random vector is origin-symmetric (`-·` is a linear isometric equivalence). -/
lemma IsRadialRV.isSymmetricRV {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ℙ : Measure Ω} {Z : Ω → E} (hZ : IsRadialRV ℙ Z) :
    IsSymmetricRV ℙ Z :=
  hZ (LinearIsometryEquiv.neg ℝ)

/-- The standard Gaussian measure `stdGaussian E` on any finite-dimensional real inner product Borel
space is radial (`IsRadialMeasure`). -/
theorem isRadialMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsRadialMeasure (ProbabilityTheory.stdGaussian E) :=
  fun O ↦ ProbabilityTheory.stdGaussian_map O

/-- Contractive linear endomorphism in finite dimensions lies in the convex hull of linear
isometric equivalences `H ≃ₗᵢ[ℝ] H` via polar decomposition `W = U |W|` and diagonal sign
reflection averages in the eigenbasis of `|W|`. -/
private lemma exists_convex_hull_linearIsometryEquiv_of_opNorm_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {W : H →L[ℝ] H} (hW : ‖W‖ ≤ 1) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (U : Fin m → (H ≃ₗᵢ[ℝ] H)),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ x : H, W x = ∑ k, w k • U k x := by
  let Wlin : H →ₗ[ℝ] H := W.toLinearMap
  obtain ⟨U₀, hU₀⟩ := Wlin.exists_linearIsometryEquiv_comp_operatorAbs_eq rfl
  let M : H →ₗ[ℝ] H := Wlin.operatorAbs
  have hM_pos : M.IsPositive := Wlin.isPositive_operatorAbs
  let hMsym := hM_pos.isSymmetric
  set d := Module.finrank ℝ H
  let b : OrthonormalBasis (Fin d) ℝ H := hMsym.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hMsym.eigenvalues rfl
  have hlam_nn (i : Fin d) : 0 ≤ lam i := hM_pos.nonneg_eigenvalues rfl i
  have hlam_le_one (i : Fin d) : lam i ≤ 1 := by
    have heig : M (b i) = lam i • b i := hMsym.apply_eigenvectorBasis rfl i
    have hnormM : ‖M (b i)‖ = |lam i| := by
      rw [heig, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    have hnormW : ‖M (b i)‖ = ‖W (b i)‖ := Wlin.norm_operatorAbs_apply (b i)
    have hle : ‖W (b i)‖ ≤ 1 := by
      calc ‖W (b i)‖ ≤ ‖W‖ * ‖b i‖ := W.le_opNorm (b i)
        _ = ‖W‖ * 1 := by rw [b.orthonormal.1 i]
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right hW zero_le_one
        _ = 1 := one_mul 1
    rw [abs_of_nonneg (hlam_nn i)] at hnormM
    linarith
  let S := Fin d → Bool
  let α_plus : Fin d → ℝ := fun i ↦ (1 + lam i) / 2
  let α_minus : Fin d → ℝ := fun i ↦ (1 - lam i) / 2
  let wt : S → ℝ := fun s ↦ ∏ i : Fin d, (if s i then α_plus i else α_minus i)
  have hwt_nn (s : S) : 0 ≤ wt s :=
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs <;> dsimp only [α_plus, α_minus] <;> linarith [hlam_nn i, hlam_le_one i]
  have hwt_sum : ∑ s : S, wt s = 1 := by
    have hprod : (∏ i : Fin d, ∑ b_val : Bool, (if b_val then α_plus i else α_minus i)) =
        ∑ s : S, wt s := by
      simpa [wt] using (Fintype.prod_sum (fun (i : Fin d) (b_val : Bool) ↦
        if b_val then α_plus i else α_minus i))
    rw [← hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only [α_plus, α_minus]; simp; ring
  let diagSign (s : S) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv :=
        { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ (if s i then (1 : ℝ) else -1) * v.ofLp i
          invFun := fun v ↦ WithLp.toLp 2 fun i ↦ (if s i then (1 : ℝ) else -1) * v.ofLp i
          map_add' := fun u v ↦ by ext i; simp [mul_add]
          map_smul' := fun c u ↦ by ext i; simp [mul_left_comm]
          left_inv := fun v ↦ by
            ext i; dsimp; split_ifs <;> ring
          right_inv := fun v ↦ by
            ext i; dsimp; split_ifs <;> ring }
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
          Real.norm_eq_abs, sq_abs]
        split_ifs <;> ring }
  let R (s : S) : H ≃ₗᵢ[ℝ] H := ((b.repr.trans (diagSign s)).trans b.repr.symm).trans U₀
  have hR_basis (s : S) (i : Fin d) :
      ((b.repr.trans (diagSign s)).trans b.repr.symm) (b i) =
        (if s i then (1 : ℝ) else -1) • b i := by
    apply b.repr.injective
    ext j
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, diagSign,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, map_smul, b.repr_self, PiLp.smul_apply, smul_eq_mul]
    rw [EuclideanSpace.single]
    change (if s j then (1 : ℝ) else -1) *
        (PiLp.single (p := 2) (β := fun _ : Fin d ↦ ℝ) i (1 : ℝ)).ofLp j =
      (if s i then (1 : ℝ) else -1) *
        (PiLp.single (p := 2) (β := fun _ : Fin d ↦ ℝ) i (1 : ℝ)).ofLp j
    rw [PiLp.ofLp_single]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hM_sum (x : H) : M x = ∑ s : S, wt s •
      (((b.repr.trans (diagSign s)).trans b.repr.symm) x) := by
    have hbasis (i : Fin d) : M (b i) = ∑ s : S, wt s •
        (((b.repr.trans (diagSign s)).trans b.repr.symm) (b i)) := by
      have heig : M (b i) = lam i • b i := hMsym.apply_eigenvectorBasis rfl i
      simp_rw [hR_basis _ i, smul_smul, ← Finset.sum_smul, heig]
      congr 1
      have hfactor : ∑ s : S, wt s * (if s i then (1 : ℝ) else -1) =
          ∑ s : S, ∏ j : Fin d,
            (if j = i then (if s j then α_plus j else α_minus j) *
              (if s j then (1 : ℝ) else -1) else (if s j then α_plus j else α_minus j)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hprod_split :
            (∏ j : Fin d, if j = i then (if s j then α_plus j else α_minus j) *
                (if s j then (1 : ℝ) else -1)
              else if s j then α_plus j else α_minus j) =
              (∏ j : Fin d, if s j then α_plus j else α_minus j) *
                (if s i then (1 : ℝ) else -1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ if s j then α_plus j else α_minus j)
              (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have herase :
              (∏ j ∈ Finset.univ.erase i,
                if j = i then (if s j then α_plus j else α_minus j) *
                  (if s j then (1 : ℝ) else -1)
                else if s j then α_plus j else α_minus j) =
              ∏ j ∈ Finset.univ.erase i, if s j then α_plus j else α_minus j :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim]
          rw [herase]; ring
        simpa [wt] using hprod_split.symm
      rw [hfactor]
      let g : Fin d → Bool → ℝ := fun j b_val ↦
        if j = i then (if b_val then α_plus j else α_minus j) * (if b_val then (1 : ℝ) else -1)
        else (if b_val then α_plus j else α_minus j)
      have hps : (∏ j : Fin d, ∑ b_val : Bool, g j b_val) = ∑ s : S, ∏ j : Fin d, g j (s j) :=
        Fintype.prod_sum g
      rw [← hps, Finset.prod_eq_single i]
      · dsimp only [g]
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, α_plus, α_minus]; simp; ring
      · intro j _ hji
        dsimp only [g]
        rw [Fintype.sum_bool]
        simp only [hji, ↓reduceIte, α_plus, α_minus]; simp; ring
      · simp
    conv_lhs => rw [← b.sum_repr' x, map_sum]
    have hrhs : ∑ s : S, wt s • (((b.repr.trans (diagSign s)).trans b.repr.symm) x) =
        ∑ i : Fin d, ⟪b i, x⟫ • ∑ s : S, wt s •
          (((b.repr.trans (diagSign s)).trans b.repr.symm) (b i)) := by
      conv_lhs =>
        arg 2; ext s
        rw [← b.sum_repr' x, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearIsometryEquiv.map_smul, smul_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hbasis i, map_smul]
  let equivS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun k ↦ wt (equivS k), fun k ↦ R (equivS k),
    fun k ↦ hwt_nn (equivS k), ?_, fun x ↦ ?_⟩
  · exact Equiv.sum_comp equivS wt |>.trans hwt_sum
  · have hWx : W x = U₀ (M x) := by
      have h := LinearMap.congr_fun hU₀ x
      simpa [Wlin, M] using h.symm
    rw [hWx, hM_sum x, map_sum]
    have hsum_eq : ∑ s : S, U₀ (wt s • ((b.repr.trans (diagSign s)).trans b.repr.symm) x) =
        ∑ s : S, wt s • R s x :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [LinearIsometryEquiv.map_smul]; rfl
    rw [hsum_eq]
    exact (Equiv.sum_comp equivS (fun s ↦ wt s • R s x)).symm

/-- **Jourdain–Pagès radial linear transformation theorem** (Section 1.3): let
`Z : Ω → EuclideanSpace ℝ κ` be a radial `L¹` random vector, and let `A, B : Matrix ι κ ℝ` satisfy
`A * Aᵀ ≤ B * Bᵀ` in the Loewner order. Then `A Z ≲_cx B Z` (`ConvexOrderRV`). -/
theorem IsRadialRV.convexOrderRV_of_mul_transpose_le {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Z : Ω → EuclideanSpace ℝ κ} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    {A B : Matrix ι κ ℝ} (hAB : A * A.transpose ≤ B * B.transpose) :
    ConvexOrderRV ℙ (fun ω ↦ A.toEuclideanLin (Z ω)) ℙ (fun ω ↦ B.toEuclideanLin (Z ω)) := by
  classical
  let LA : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  let LB : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι := B.toEuclideanLin.toContinuousLinearMap
  have hAZ : Integrable (fun ω ↦ A.toEuclideanLin (Z ω)) ℙ := LA.integrable_comp hZ_int
  have hBZ : Integrable (fun ω ↦ B.toEuclideanLin (Z ω)) ℙ := LB.integrable_comp hZ_int
  have hnorm_adj (y : EuclideanSpace ℝ ι) : ‖LA.adjoint y‖ ≤ ‖LB.adjoint y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq (LA.adjoint y), ← real_inner_self_eq_norm_sq (LB.adjoint y),
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have hA_quad : ⟪y, LA (LA.adjoint y)⟫ = y.ofLp ⬝ᵥ ((A * A.transpose).mulVec y.ofLp) := by
      have hadj : (LA.adjoint y).ofLp = A.transpose.mulVec y.ofLp := by
        have h1 : LA.adjoint y = A.transpose.toEuclideanLin y := by
          apply ext_inner_left ℝ; intro z
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪A.toEuclideanLin z, y⟫ = ⟪z, A.transpose.toEuclideanLin y⟫
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [h1]
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A.transpose y
      have hLA : (LA (LA.adjoint y)).ofLp = A.mulVec (A.transpose.mulVec y.ofLp) := by
        have h2 : (A.toEuclideanLin (LA.adjoint y)).ofLp = A.mulVec (LA.adjoint y).ofLp := by
          simpa only [Matrix.toLin'_apply] using
            Matrix.ofLp_toLpLin (p := 2) (q := 2) A (LA.adjoint y)
        change (A.toEuclideanLin (LA.adjoint y)).ofLp = _
        rw [h2, hadj]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial,
        hLA, Matrix.mulVec_mulVec]
    have hB_quad : ⟪y, LB (LB.adjoint y)⟫ = y.ofLp ⬝ᵥ ((B * B.transpose).mulVec y.ofLp) := by
      have hadj : (LB.adjoint y).ofLp = B.transpose.mulVec y.ofLp := by
        have h1 : LB.adjoint y = B.transpose.toEuclideanLin y := by
          apply ext_inner_left ℝ; intro z
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪B.toEuclideanLin z, y⟫ = ⟪z, B.transpose.toEuclideanLin y⟫
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial B,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [h1]
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B.transpose y
      have hLB : (LB (LB.adjoint y)).ofLp = B.mulVec (B.transpose.mulVec y.ofLp) := by
        have h2 : (B.toEuclideanLin (LB.adjoint y)).ofLp = B.mulVec (LB.adjoint y).ofLp := by
          simpa only [Matrix.toLin'_apply] using
            Matrix.ofLp_toLpLin (p := 2) (q := 2) B (LB.adjoint y)
        change (B.toEuclideanLin (LB.adjoint y)).ofLp = _
        rw [h2, hadj]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial,
        hLB, Matrix.mulVec_mulVec]
    have hle : ⟪y, LA (LA.adjoint y)⟫ ≤ ⟪y, LB (LB.adjoint y)⟫ := by
      rw [hA_quad, hB_quad]
      have hpsd : (B * B.transpose - A * A.transpose).PosSemidef := Matrix.le_iff.mp hAB
      have hnn := hpsd.dotProduct_mulVec_nonneg y.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
      exact hnn
    simpa only [real_inner_comm] using hle
  let V : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := LA.adjoint.factorThru LB.adjoint
  have hV_norm : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.norm_factorThru_le zero_le_one fun y ↦ by rw [one_mul]; exact hnorm_adj y
  have hV_comp : V ∘L LB.adjoint = LA.adjoint :=
    ContinuousLinearMap.factorThru_comp ⟨1, fun y ↦ by rw [one_mul]; exact hnorm_adj y⟩
  let W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := V.adjoint
  have hW_norm : ‖W‖ ≤ 1 := by simpa [W] using hV_norm
  have hLA_eq : LA = LB ∘L W := by
    have hadj := congrArg ContinuousLinearMap.adjoint hV_comp
    simpa [W, ContinuousLinearMap.adjoint_comp] using hadj.symm
  obtain ⟨m, w, U, hw_nn, hw_sum, hW_eq⟩ :=
    exists_convex_hull_linearIsometryEquiv_of_opNorm_le_one hW_norm
  rw [convexOrderRV_iff_forall_lipschitz hAZ hBZ]
  intro K φ hφ_conv hφ_lip
  let ψ : EuclideanSpace ℝ κ → ℝ := fun z ↦ φ (LB z)
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [ψ]
    rw [map_add, map_smul, map_smul]
    exact hφ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hL_lip : LipschitzWith ‖LB‖₊ LB :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact LB.le_opNorm (x - y)
  have hψ_lip : LipschitzWith (K * ‖LB‖₊) ψ := hφ_lip.comp hL_lip
  have hpt_le : (fun ω ↦ ψ (W (Z ω))) ≤ fun ω ↦ ∑ k : Fin m, w k * ψ (U k (Z ω)) := fun ω ↦ by
    change ψ (W (Z ω)) ≤ ∑ k : Fin m, w k * ψ (U k (Z ω))
    rw [hW_eq (Z ω)]
    simpa only [smul_eq_mul] using
      hψ_conv.map_sum_le (fun k _ ↦ hw_nn k) hw_sum (fun k _ ↦ mem_univ (U k (Z ω)))
  have hint_UZ (k : Fin m) : Integrable (fun ω ↦ ψ (U k (Z ω))) ℙ :=
    integrable_comp_lipschitz
      ((U k).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hZ_int) hψ_lip
  have hint_WZ : Integrable (fun ω ↦ ψ (W (Z ω))) ℙ :=
    integrable_comp_lipschitz (W.integrable_comp hZ_int) hψ_lip
  have hU_int_eq (k : Fin m) : ∫ ω, ψ (U k (Z ω)) ∂ℙ = ∫ ω, ψ (Z ω) ∂ℙ := by
    have hL : ∫ x, ψ (U k x) ∂(ℙ.map Z) = ∫ ω, ψ (U k (Z ω)) ∂ℙ :=
      integral_map hZ_int.aemeasurable
        (hψ_lip.continuous.comp (U k).continuous).aestronglyMeasurable
    have hM : ∫ y, ψ y ∂((ℙ.map Z).map (U k)) = ∫ x, ψ (U k x) ∂(ℙ.map Z) :=
      integral_map (U k).continuous.measurable.aemeasurable hψ_lip.continuous.aestronglyMeasurable
    have hR : ∫ x, ψ x ∂(ℙ.map Z) = ∫ ω, ψ (Z ω) ∂ℙ :=
      integral_map hZ_int.aemeasurable hψ_lip.continuous.aestronglyMeasurable
    rw [← hL, ← hM, hZ_rad (U k), hR]
  have heq_AZ : (fun ω ↦ φ (A.toEuclideanLin (Z ω))) = fun ω ↦ ψ (W (Z ω)) := funext fun ω ↦ by
    change φ (LA (Z ω)) = φ (LB (W (Z ω)))
    rw [hLA_eq, ContinuousLinearMap.comp_apply]
  rw [heq_AZ]
  have hsum_int :
      (∫ ω, ∑ k : Fin m, w k * ψ (U k (Z ω)) ∂ℙ) =
        ∑ k : Fin m, ∫ ω, w k * ψ (U k (Z ω)) ∂ℙ :=
    integral_finsetSum Finset.univ fun k _ ↦ (hint_UZ k).const_mul (w k)
  have hsum_integrable : Integrable (fun ω ↦ ∑ k : Fin m, w k * ψ (U k (Z ω))) ℙ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hint_UZ k).const_mul (w k)
  calc ∫ ω, ψ (W (Z ω)) ∂ℙ
      ≤ ∫ ω, (∑ k : Fin m, w k * ψ (U k (Z ω))) ∂ℙ :=
          integral_mono hint_WZ hsum_integrable hpt_le
    _ = ∑ k : Fin m, w k * ∫ ω, ψ (U k (Z ω)) ∂ℙ := by
          rw [hsum_int]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = (∑ k : Fin m, w k) * ∫ ω, ψ (Z ω) ∂ℙ := by
          simp_rw [hU_int_eq, ← Finset.sum_mul]
    _ = ∫ ω, φ (B.toEuclideanLin (Z ω)) ∂ℙ := by
          rw [hw_sum, one_mul]; rfl

/-- Directional first absolute moment of a linear image of a radial `L¹` random vector: for any
radial `Z : Ω → EuclideanSpace ℝ κ` in `L¹` with `j₀ : κ`,
`𝔼[|⟪ξ, A Z⟫|] = ‖Aᵀ ξ‖ * 𝔼[|Z j₀|]`. -/
theorem IsRadialRV.integral_abs_inner_toEuclideanLin {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ℙ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ κ} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    (A : Matrix ι κ ℝ) (ξ : EuclideanSpace ℝ ι) (j₀ : κ) :
    ∫ ω, |⟪ξ, A.toEuclideanLin (Z ω)⟫| ∂ℙ =
      ‖A.transpose.toEuclideanLin ξ‖ * ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
  let v : EuclideanSpace ℝ κ := A.transpose.toEuclideanLin ξ
  have hinner_eq (z : EuclideanSpace ℝ κ) : ⟪ξ, A.toEuclideanLin z⟫ = ⟪v, z⟫ := by
    dsimp only [v]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp_rw [hinner_eq]
  let w : EuclideanSpace ℝ κ := ‖v‖ • EuclideanSpace.single j₀ 1
  have hnorm_vw : ‖v‖ = ‖w‖ := by
    have hs : ‖EuclideanSpace.single j₀ (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := κ)).1 j₀
    simp [w, norm_smul, hs]
  let O : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hOv : O v = w := Submodule.reflection_sub hnorm_vw
  have hO_inner (z : EuclideanSpace ℝ κ) : |⟪v, z⟫| = ‖v‖ * |(O z).ofLp j₀| := by
    rw [← O.inner_map_map, hOv]
    simp [w, real_inner_smul_left, EuclideanSpace.inner_single_left, abs_mul]
  have hrad_int : ∫ ω, |(O (Z ω)).ofLp j₀| ∂ℙ = ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
    let g : EuclideanSpace ℝ κ → ℝ := fun z ↦ |z.ofLp j₀|
    have hg_cont : Continuous g := by fun_prop
    have hL : ∫ x, g (O x) ∂(ℙ.map Z) = ∫ ω, |(O (Z ω)).ofLp j₀| ∂ℙ :=
      integral_map hZ_int.aemeasurable (hg_cont.comp O.continuous).aestronglyMeasurable
    have hM : ∫ y, g y ∂((ℙ.map Z).map O) = ∫ x, g (O x) ∂(ℙ.map Z) :=
      integral_map O.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable
    have hR : ∫ x, g x ∂(ℙ.map Z) = ∫ ω, |(Z ω).ofLp j₀| ∂ℙ :=
      integral_map hZ_int.aemeasurable hg_cont.aestronglyMeasurable
    rw [← hL, ← hM, hZ_rad O, hR]
  simp_rw [hO_inner, integral_const_mul, hrad_int]
  rfl

private lemma integral_abs_coord_pos_of_radial_ne_zero {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ]
    {ℙ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ κ} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    (hZ_ne : ¬ (Z =ᵐ[ℙ] 0)) (j₀ : κ) :
    0 < ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
  classical
  have hcoord_eq (j : κ) : ∫ ω, |(Z ω).ofLp j| ∂ℙ = ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
    let σ : Equiv.Perm κ := Equiv.swap j j₀
    let O : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    have hO_coord (z : EuclideanSpace ℝ κ) : (O z).ofLp j₀ = z.ofLp j := by
      simp [O, σ, LinearIsometryEquiv.piLpCongrLeft]
    let g : EuclideanSpace ℝ κ → ℝ := fun z ↦ |z.ofLp j₀|
    have hg_cont : Continuous g := by fun_prop
    have hmap : ∫ ω, g (O (Z ω)) ∂ℙ = ∫ ω, g (Z ω) ∂ℙ := by
      have hL : ∫ x, g (O x) ∂(ℙ.map Z) = ∫ ω, g (O (Z ω)) ∂ℙ :=
        integral_map hZ_int.aemeasurable (hg_cont.comp O.continuous).aestronglyMeasurable
      have hM : ∫ y, g y ∂((ℙ.map Z).map O) = ∫ x, g (O x) ∂(ℙ.map Z) :=
        integral_map O.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable
      have hR : ∫ x, g x ∂(ℙ.map Z) = ∫ ω, g (Z ω) ∂ℙ :=
        integral_map hZ_int.aemeasurable hg_cont.aestronglyMeasurable
      rw [← hL, ← hM, hZ_rad O, hR]
    simpa only [g, hO_coord] using hmap
  by_contra hle
  push Not at hle
  have hzero (j : κ) : ∫ ω, |(Z ω).ofLp j| ∂ℙ = 0 :=
    le_antisymm ((hcoord_eq j).trans_le hle) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae_coord (j : κ) : ∀ᵐ ω ∂ℙ, (Z ω).ofLp j = 0 := by
    have hint_j : Integrable (fun ω ↦ |(Z ω).ofLp j|) ℙ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hZ_int).abs
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_j).mp (hzero j)).mono
      fun ω hω ↦ abs_eq_zero.mp hω
  have hae_all : ∀ᵐ ω ∂ℙ, ∀ j : κ, (Z ω).ofLp j = 0 := ae_all_iff.mpr hae_coord
  exact hZ_ne (hae_all.mono fun ω hω ↦ by ext j; exact hω j)

/-- Quadratic norm formula `‖Aᵀ ξ‖² = ξᵀ (A Aᵀ) ξ` on `EuclideanSpace ℝ`. -/
lemma norm_sq_transpose_toEuclideanLin {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (ξ : EuclideanSpace ℝ ι) :
    ‖A.transpose.toEuclideanLin ξ‖ ^ 2 =
      star ξ.ofLp ⬝ᵥ ((A * A.transpose).mulVec ξ.ofLp) := by
  classical
  rw [← real_inner_self_eq_norm_sq (A.transpose.toEuclideanLin ξ)]
  have hinner : ⟪A.transpose.toEuclideanLin ξ, A.transpose.toEuclideanLin ξ⟫ =
      ⟪ξ, A.toEuclideanLin (A.transpose.toEuclideanLin ξ)⟫ := by
    have hconj : A.transpose.toEuclideanLin ξ = (LinearMap.adjoint A.toEuclideanLin) ξ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hconj]
    have h2 : ⟪(LinearMap.adjoint A.toEuclideanLin) ξ, (LinearMap.adjoint A.toEuclideanLin) ξ⟫ =
        ⟪A.toEuclideanLin ((LinearMap.adjoint A.toEuclideanLin) ξ), ξ⟫ := by
      rw [real_inner_comm ((LinearMap.adjoint A.toEuclideanLin) ξ),
        LinearMap.adjoint_inner_right, real_inner_comm]
    rw [h2, ← hconj, real_inner_comm]
  have h1 : (A.toEuclideanLin (A.transpose.toEuclideanLin ξ)).ofLp =
      (A * A.transpose).mulVec ξ.ofLp := by
    have ha : (A.transpose.toEuclideanLin ξ).ofLp = A.transpose.mulVec ξ.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A.transpose ξ
    have hb : (A.toEuclideanLin (A.transpose.toEuclideanLin ξ)).ofLp =
        A.mulVec (A.transpose.toEuclideanLin ξ).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) A (A.transpose.toEuclideanLin ξ)
    rw [hb, ha, Matrix.mulVec_mulVec]
  rw [hinner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, h1, dotProduct_comm]

/-- **Equivalence of `ConvexOrderRV`, `ProjectedConvexOrderRV`, and `A * Aᵀ ≤ B * Bᵀ` for linear
images of a non-zero radial `L¹` random vector** (Remark 3): no second-moment assumption on `Z` is
required! -/
theorem IsRadialRV.tfae_convexOrderRV_toEuclideanLin {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Z : Ω → EuclideanSpace ℝ κ} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    (hZ_ne : ¬ (Z =ᵐ[ℙ] 0)) (A B : Matrix ι κ ℝ) :
    List.TFAE [
      ConvexOrderRV ℙ (fun ω ↦ A.toEuclideanLin (Z ω)) ℙ (fun ω ↦ B.toEuclideanLin (Z ω)),
      ProjectedConvexOrderRV ℙ (fun ω ↦ A.toEuclideanLin (Z ω)) ℙ (fun ω ↦ B.toEuclideanLin (Z ω)),
      A * A.transpose ≤ B * B.transpose] := by
  classical
  have hκ : Nonempty κ := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hZ_ne (ae_of_all ℙ fun ω ↦ Subsingleton.elim _ _)
  obtain ⟨j₀⟩ := hκ
  have hpos_c : 0 < ∫ ω, |(Z ω).ofLp j₀| ∂ℙ :=
    integral_abs_coord_pos_of_radial_ne_zero hZ_int hZ_rad hZ_ne j₀
  tfae_have 1 → 2 := ConvexOrderRV.projectedConvexOrderRV
  tfae_have 2 → 3 := by
    intro hproj
    rw [Matrix.le_iff]
    have hHerm : (B * B.transpose - A * A.transpose).IsHermitian := by
      have hB : (B * B.transpose).IsHermitian := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
      have hA : (A * A.transpose).IsHermitian := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
      exact hB.sub hA
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hξ_cx := hproj.convexOrderRV_inner ξ
    have hξA : Integrable (fun ω ↦ ⟪ξ, A.toEuclideanLin (Z ω)⟫) ℙ := hξ_cx.integrable_left
    have hξB : Integrable (fun ω ↦ ⟪ξ, B.toEuclideanLin (Z ω)⟫) ℙ := hξ_cx.integrable_right
    have habs_le : ∫ ω, |⟪ξ, A.toEuclideanLin (Z ω)⟫| ∂ℙ ≤
        ∫ ω, |⟪ξ, B.toEuclideanLin (Z ω)⟫| ∂ℙ := by
      have h14 := (tfae_convexOrderRV_real hξA hξB).out 1 4
      simpa [sub_zero] using h14.mp hξ_cx 0
    rw [hZ_rad.integral_abs_inner_toEuclideanLin hZ_int A ξ j₀,
      hZ_rad.integral_abs_inner_toEuclideanLin hZ_int B ξ j₀] at habs_le
    have hnorm_le : ‖A.transpose.toEuclideanLin ξ‖ ≤ ‖B.transpose.toEuclideanLin ξ‖ :=
      le_of_mul_le_mul_right habs_le hpos_c
    have hsq_le : ‖A.transpose.toEuclideanLin ξ‖ ^ 2 ≤ ‖B.transpose.toEuclideanLin ξ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [norm_sq_transpose_toEuclideanLin A ξ, norm_sq_transpose_toEuclideanLin B ξ] at hsq_le
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hsq_le
  tfae_have 3 → 1 := hZ_rad.convexOrderRV_of_mul_transpose_le hZ_int
  tfae_finish

/-- **Covariance comparison for centred multivariate Gaussian random vectors**
(Eq. (3)): for positive-semidefinite matrices `M₁, M₂ : Matrix ι ι ℝ` and
random vectors `X ~ N(0, M₁)` and `Y ~ N(0, M₂)`, the following are equivalent:
1. `ConvexOrderRV ℙ₁ X ℙ₂ Y` (`X ≲_cx Y`);
2. `ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y` (`X ≲_{proj-cx} Y`);
3. `M₁ ≤ M₂` in the Loewner order (`(M₂ - M₁).PosSemidef`). -/
theorem tfae_convexOrderRV_multivariateGaussian {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ ι}
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 M₁) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0 M₂) ℙ₂) :
    List.TFAE [
      ConvexOrderRV ℙ₁ X ℙ₂ Y,
      ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y,
      M₁ ≤ M₂] := by
  let S₁ : Matrix ι ι ℝ := CFC.sqrt M₁
  let S₂ : Matrix ι ι ℝ := CFC.sqrt M₂
  have hS₁_sym : S₁.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M₁)).isHermitian.isSymm
  have hS₂_sym : S₂.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M₂)).isHermitian.isSymm
  have hS₁_sq : S₁ * S₁.transpose = M₁ := by
    rw [hS₁_sym.eq, ← sq, CFC.sq_sqrt M₁ hM₁.nonneg]
  have hS₂_sq : S₂ * S₂.transpose = M₂ := by
    rw [hS₂_sym.eq, ← sq, CFC.sq_sqrt M₂ hM₂.nonneg]
  let PG : Measure (EuclideanSpace ℝ ι) := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hZ_int : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) PG :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hZ_rad : IsRadialRV PG id := by
    rw [isRadialRV_iff, Measure.map_id]
    exact isRadialMeasure_stdGaussian (EuclideanSpace ℝ ι)
  have hidX : ProbabilityTheory.IdentDistrib X (fun z ↦ S₁.toEuclideanLin z) ℙ₁ PG := by
    refine ⟨hX.aemeasurable, S₁.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable, ?_⟩
    rw [hX.map_eq, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    rfl
  have hidY : ProbabilityTheory.IdentDistrib Y (fun z ↦ S₂.toEuclideanLin z) ℙ₂ PG := by
    refine ⟨hY.aemeasurable, S₂.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable, ?_⟩
    rw [hY.map_eq, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    rfl
  tfae_have 1 → 2 := ConvexOrderRV.projectedConvexOrderRV
  tfae_have 2 → 3 := by
    intro hproj
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM₂.isHermitian.sub hM₁.isHermitian) fun x ↦ ?_
    let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hξ_cx := hproj.convexOrderRV_inner ξ
    have hmapX : ℙ₁.map (fun ω ↦ ⟪ξ, X ω⟫) =
        ProbabilityTheory.gaussianReal 0 (⟪ξ, M₁.toEuclideanLin ξ⟫).toNNReal := by
      have hm : (ℙ₁.map X).map (innerSL ℝ ξ) = ℙ₁.map (innerSL ℝ ξ ∘ X) :=
        AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
          hX.aemeasurable
      change ℙ₁.map (innerSL ℝ ξ ∘ X) = _
      rw [← hm, hX.map_eq]
      exact (TauCeti.Probability.map_inner_multivariateGaussian 0 ξ hM₁).trans (by
        rw [inner_zero_right])
    have hmapY : ℙ₂.map (fun ω ↦ ⟪ξ, Y ω⟫) =
        ProbabilityTheory.gaussianReal 0 (⟪ξ, M₂.toEuclideanLin ξ⟫).toNNReal := by
      have hm : (ℙ₂.map Y).map (innerSL ℝ ξ) = ℙ₂.map (innerSL ℝ ξ ∘ Y) :=
        AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
          hY.aemeasurable
      change ℙ₂.map (innerSL ℝ ξ ∘ Y) = _
      rw [← hm, hY.map_eq]
      exact (TauCeti.Probability.map_inner_multivariateGaussian 0 ξ hM₂).trans (by
        rw [inner_zero_right])
    have hξX_int : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := hξ_cx.integrable_left
    have hξY_int : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := hξ_cx.integrable_right
    have habs_le : ∫ ω, |⟪ξ, X ω⟫| ∂ℙ₁ ≤ ∫ ω, |⟪ξ, Y ω⟫| ∂ℙ₂ := by
      have h14 := (tfae_convexOrderRV_real hξX_int hξY_int).out 1 4
      simpa [sub_zero] using h14.mp hξ_cx 0
    have hint_absX : ∫ ω, |⟪ξ, X ω⟫| ∂ℙ₁ =
        Real.sqrt (2 * ((⟪ξ, M₁.toEuclideanLin ξ⟫).toNNReal : ℝ) / Real.pi) := by
      rw [← integral_map hξX_int.aemeasurable continuous_abs.aestronglyMeasurable, hmapX,
        TauCeti.Probability.integral_abs_gaussianReal]
    have hint_absY : ∫ ω, |⟪ξ, Y ω⟫| ∂ℙ₂ =
        Real.sqrt (2 * ((⟪ξ, M₂.toEuclideanLin ξ⟫).toNNReal : ℝ) / Real.pi) := by
      rw [← integral_map hξY_int.aemeasurable continuous_abs.aestronglyMeasurable, hmapY,
        TauCeti.Probability.integral_abs_gaussianReal]
    rw [hint_absX, hint_absY] at habs_le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) habs_le 2
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hquad₁_eq : ⟪ξ, M₁.toEuclideanLin ξ⟫ = star x ⬝ᵥ (M₁.mulVec x) := by
      have h1 : (M₁.toEuclideanLin ξ).ofLp = M₁.mulVec x := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M₁ ξ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial, h1]
    have hquad₂_eq : ⟪ξ, M₂.toEuclideanLin ξ⟫ = star x ⬝ᵥ (M₂.mulVec x) := by
      have h2 : (M₂.toEuclideanLin ξ).ofLp = M₂.mulVec x := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M₂ ξ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial, h2]
    have hnn₁ : 0 ≤ ⟪ξ, M₁.toEuclideanLin ξ⟫ := hquad₁_eq.symm ▸ hM₁.dotProduct_mulVec_nonneg x
    have hnn₂ : 0 ≤ ⟪ξ, M₂.toEuclideanLin ξ⟫ := hquad₂_eq.symm ▸ hM₂.dotProduct_mulVec_nonneg x
    rw [Real.coe_toNNReal _ hnn₁, Real.coe_toNNReal _ hnn₂,
      div_le_div_iff_of_pos_right Real.pi_pos] at hsq
    have hquad_le : star x ⬝ᵥ (M₁.mulVec x) ≤ star x ⬝ᵥ (M₂.mulVec x) := by
      linarith [hquad₁_eq, hquad₂_eq]
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hquad_le
  tfae_have 3 → 1 := by
    intro hle
    rw [IdentDistrib.convexOrderRV_iff hidX hidY]
    apply hZ_rad.convexOrderRV_of_mul_transpose_le hZ_int
    rwa [hS₁_sq, hS₂_sq]
  tfae_finish

/-- Convenience corollary: `ConvexOrderRV` for centred multivariate Gaussian vectors holds if and
only if `M₁ ≤ M₂`. -/
theorem convexOrderRV_multivariateGaussian_iff_le {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ ι}
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 M₁) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0 M₂) ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔ M₁ ≤ M₂ :=
  (tfae_convexOrderRV_multivariateGaussian hM₁ hM₂ hX hY).out 1 3

/-- Convenience corollary: `ProjectedConvexOrderRV` for centred multivariate Gaussian vectors holds
if and only if `M₁ ≤ M₂`. -/
theorem projectedConvexOrderRV_multivariateGaussian_iff_le {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ ι}
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 M₁) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0 M₂) ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔ M₁ ≤ M₂ :=
  (tfae_convexOrderRV_multivariateGaussian hM₁ hM₂ hX hY).out 2 3

end RadialAndGaussian

end Papers.arxiv_2610_07404
