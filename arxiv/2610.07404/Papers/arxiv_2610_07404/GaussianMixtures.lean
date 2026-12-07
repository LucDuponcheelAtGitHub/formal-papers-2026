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

public import Papers.arxiv_2610_07404.MixtureCoupling
public import Papers.arxiv_2610_07404.ProjectedOrders

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Convex Order for Two-Component Centred Gaussian and Radial Mixtures

This module formalizes Sections 1.4 and 3 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`), connecting the
matrix-analytic Cholesky and block coupling theorems of `MixtureCoupling` with the stochastic
order framework of `Orders` and `ProjectedOrders`:

1. **Two-component Gaussian and radial mixtures**: `gaussianMixture2` and `radialMixture2`, their
   probability-measure properties, integrability, and expectation formulas.
2. **Comparison between a single Gaussian and a two-component Gaussian mixture (Section 1.4)**:
   - `tfae_gaussianMixture2_le_gaussian`: equivalence of `ConvexOrderRV`, `ProjectedConvexOrderRV`,
     and simultaneous Loewner dominance `Sigma₁ ≤ Sigma ∧ Sigma₂ ≤ Sigma` when the mixture is on
     the left.
   - `projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff` (Eq. (4)): exact
     directional square-root characterization of `ProjectedConvexOrderRV` when the Gaussian is on
     the left.
   - `convexOrderRV_gaussian_le_gaussianMixture2_of_block_posSemidef` (Eq. (5)):
     sufficiency of the Jourdain–Pagès $2d \times 2d$ block positive semidefinite coupling for
     `ConvexOrderRV`.
3. **Equivalence in dimension two and arbitrary dimension (Section 3)**:
   - `square_root_regularisation` (Lemma 7) and `lipschitz_tests_iff_convexOrderRV` (Lemma 8).
   - `dimension_two_normalised` (Proposition 9) and `dimension_two_gaussian_mixture` (Theorem 3).
   - `tfae_two_components_arbitrary_dimension` and `two_components_arbitrary_dimension`
     (Theorem 4 and Remark 11): full five-way equivalence between `ConvexOrderRV`,
     `ProjectedConvexOrderRV`, the directional square-root inequality, the orthogonal square-root
     coupling, and the Jourdain–Pagès block PSD coupling.
   - `tfae_two_components_common_radial` (Remark 12): extension to two-component mixtures driven
     by an arbitrary non-zero radial `L¹` random vector.
   - A concrete non-degenerate anisotropic $2 \times 2$ witness with incomparable component
     covariances `¬ (Sigma₁ ≤ Sigma₂)` and `¬ (Sigma₂ ≤ Sigma₁)`.

## Main declarations

* `Papers.«arxiv-2610.07404».gaussianMixture2`, `Papers.«arxiv-2610.07404».radialMixture2`:
  two-component centred Gaussian and radial mixture measures.
* `Papers.«arxiv-2610.07404».tfae_gaussianMixture2_le_gaussian`: three-way equivalence when a
  two-component Gaussian mixture is dominated by a single Gaussian.
* `Papers.«arxiv-2610.07404».projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff`: directional
  square-root characterization (Eq. (4)).
* `Papers.«arxiv-2610.07404».convexOrderRV_gaussian_le_gaussianMixture2_of_block_posSemidef`:
  sufficiency of the block PSD coupling (Eq. (5)).
* `Papers.«arxiv-2610.07404».dimension_two_normalised`,
  `Papers.«arxiv-2610.07404».dimension_two_gaussian_mixture`: equivalence in dimension $d = 2$.
* `Papers.«arxiv-2610.07404».two_components_arbitrary_dimension`,
  `Papers.«arxiv-2610.07404».tfae_two_components_arbitrary_dimension`: equivalence and five-way
  characterization in arbitrary dimension.
* `Papers.«arxiv-2610.07404».tfae_two_components_common_radial`: common radial generator
  equivalence.

## Source correspondence

* Section 1.4 (lines 305–368): `gaussianMixture2`, `tfae_gaussianMixture2_le_gaussian`,
  `projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff`,
  `convexOrderRV_gaussian_le_gaussianMixture2_of_block_posSemidef`.
* Section 3, Lemma 7 & Lemma 8 (lines 1911–2024): `square_root_regularisation`,
  `lipschitz_tests_iff_convexOrderRV`.
* Section 3, Proposition 9 & Theorem 3 (lines 1829–1903, 2029–2112): `dimension_two_normalised`,
  `dimension_two_gaussian_mixture`.
* Section 3, Theorem 4 & Remark 11 (lines 2218–2294): `two_components_arbitrary_dimension`,
  `tfae_two_components_arbitrary_dimension`.
* Section 3, Remark 12 (lines 2296–2312): `radialMixture2`, `tfae_two_components_common_radial`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2610_07404

/-! ### 1. Two-component centred Gaussian and radial mixture measures -/

section Mixtures

/-- Two-component centred multivariate Gaussian mixture
$$p\,\mathcal{N}(0, \Sigma_1) + (1 - p)\,\mathcal{N}(0, \Sigma_2)$$
on `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianMixture2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (Sigma₁ Sigma₂ : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal p • ProbabilityTheory.multivariateGaussian 0 Sigma₁ +
    ENNReal.ofReal (1 - p) • ProbabilityTheory.multivariateGaussian 0 Sigma₂

/-- Definitional unfolding of `gaussianMixture2`. -/
lemma gaussianMixture2_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (Sigma₁ Sigma₂ : Matrix ι ι ℝ) :
    gaussianMixture2 p Sigma₁ Sigma₂ =
      ENNReal.ofReal p • ProbabilityTheory.multivariateGaussian 0 Sigma₁ +
        ENNReal.ofReal (1 - p) • ProbabilityTheory.multivariateGaussian 0 Sigma₂ := by
  rfl

@[simp, grind =]
lemma gaussianMixture2_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (Sigma₁ Sigma₂ : Matrix ι ι ℝ) (s : Set (EuclideanSpace ℝ ι)) :
    gaussianMixture2 p Sigma₁ Sigma₂ s =
      ENNReal.ofReal p * ProbabilityTheory.multivariateGaussian 0 Sigma₁ s +
        ENNReal.ofReal (1 - p) * ProbabilityTheory.multivariateGaussian 0 Sigma₂ s := by
  simp [gaussianMixture2]

/-- `gaussianMixture2 p Sigma₁ Sigma₂` is a probability measure whenever `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_gaussianMixture2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (Sigma₁ Sigma₂ : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianMixture2 p Sigma₁ Sigma₂) := by
  refine ⟨?_⟩
  rw [gaussianMixture2_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Two-component linear-image mixture
$$p\,\mathcal{L}(A_1 Z) + (1 - p)\,\mathcal{L}(A_2 Z)$$
induced by a radial law `μZ` on `EuclideanSpace ℝ κ`. -/
noncomputable def radialMixture2 {ι κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : ℝ) (μZ : Measure (EuclideanSpace ℝ κ)) (A₁ A₂ : Matrix ι κ ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal p • μZ.map A₁.toEuclideanLin +
    ENNReal.ofReal (1 - p) • μZ.map A₂.toEuclideanLin

/-- Definitional unfolding of `radialMixture2`. -/
lemma radialMixture2_def {ι κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : ℝ) (μZ : Measure (EuclideanSpace ℝ κ)) (A₁ A₂ : Matrix ι κ ℝ) :
    radialMixture2 p μZ A₁ A₂ =
      ENNReal.ofReal p • μZ.map A₁.toEuclideanLin +
        ENNReal.ofReal (1 - p) • μZ.map A₂.toEuclideanLin := by
  rfl

@[simp, grind =]
lemma radialMixture2_apply {ι κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : ℝ) (μZ : Measure (EuclideanSpace ℝ κ)) (A₁ A₂ : Matrix ι κ ℝ)
    (s : Set (EuclideanSpace ℝ ι)) :
    radialMixture2 p μZ A₁ A₂ s =
      ENNReal.ofReal p * μZ.map A₁.toEuclideanLin s +
        ENNReal.ofReal (1 - p) * μZ.map A₂.toEuclideanLin s := by
  simp [radialMixture2]

/-- `radialMixture2 p μZ A₁ A₂` is a probability measure whenever `μZ` is a probability measure
and `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_radialMixture2 {ι κ : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {μZ : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μZ] (A₁ A₂ : Matrix ι κ ℝ) :
    IsProbabilityMeasure (radialMixture2 p μZ A₁ A₂) := by
  classical
  let _ := Fintype.ofFinite ι
  have hm₁ : Measurable (A₁.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    A₁.toEuclideanLin.toContinuousLinearMap.measurable
  have hm₂ : Measurable (A₂.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    A₂.toEuclideanLin.toContinuousLinearMap.measurable
  refine ⟨?_⟩
  simp [radialMixture2_apply, Measure.map_apply hm₁ MeasurableSet.univ,
    Measure.map_apply hm₂ MeasurableSet.univ, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

private lemma integrable_mixture2 {E : Type*} [MeasurableSpace E]
    {p : ℝ} {μ₁ μ₂ : Measure E} {f : E → ℝ}
    (hf₁ : Integrable f μ₁) (hf₂ : Integrable f μ₂) :
    Integrable f (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) :=
  (hf₁.smul_measure ENNReal.ofReal_ne_top).add_measure (hf₂.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_mixture2 {E : Type*} [MeasurableSpace E]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {μ₁ μ₂ : Measure E} {f : E → ℝ}
    (hf₁ : Integrable f μ₁) (hf₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) =
      p * ∫ x, f x ∂μ₁ + (1 - p) * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul, smul_eq_mul]

private lemma integrable_id_gaussianMixture2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (Sigma₁ Sigma₂ : Matrix ι ι ℝ) :
    Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (gaussianMixture2 p Sigma₁ Sigma₂) := by
  rw [gaussianMixture2_def]
  exact (ProbabilityTheory.IsGaussian.integrable_id.smul_measure
    ENNReal.ofReal_ne_top).add_measure
    (ProbabilityTheory.IsGaussian.integrable_id.smul_measure ENNReal.ofReal_ne_top)

private lemma integrable_comp_lipschitz_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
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

private lemma convexOrderRV_convexCombination_le_mixture2 {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {Z₁ Z₂ : Ω₁ → E} (hZ₁ : Integrable Z₁ ℙ₁) (hZ₂ : Integrable Z₂ ℙ₁)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    (hY : ProbabilityTheory.HasLaw Y
      (ENNReal.ofReal p • ℙ₁.map Z₁ + ENNReal.ofReal (1 - p) • ℙ₁.map Z₂) ℙ₂) :
    ConvexOrderRV ℙ₁ (fun ω ↦ p • Z₁ ω + (1 - p) • Z₂ ω) ℙ₂ Y := by
  have hcomb_int : Integrable (fun ω ↦ p • Z₁ ω + (1 - p) • Z₂ ω) ℙ₁ :=
    (hZ₁.smul p).add (hZ₂.smul (1 - p))
  have hμ₁_prob : IsProbabilityMeasure (ℙ₁.map Z₁) :=
    (Measure.isProbabilityMeasure_map_iff hZ₁.aemeasurable).mpr inferInstance
  have hμ₂_prob : IsProbabilityMeasure (ℙ₁.map Z₂) :=
    (Measure.isProbabilityMeasure_map_iff hZ₂.aemeasurable).mpr inferInstance
  have hY_int : Integrable Y ℙ₂ := by
    have hμ₁_id : Integrable (id : E → E) (ℙ₁.map Z₁) :=
      (integrable_map_measure hZ₁.aestronglyMeasurable.aestronglyMeasurable_id_map
        hZ₁.aemeasurable).mpr hZ₁
    have hμ₂_id : Integrable (id : E → E) (ℙ₁.map Z₂) :=
      (integrable_map_measure hZ₂.aestronglyMeasurable.aestronglyMeasurable_id_map
        hZ₂.aemeasurable).mpr hZ₂
    have hmix_id : Integrable (id : E → E)
        (ENNReal.ofReal p • ℙ₁.map Z₁ + ENNReal.ofReal (1 - p) • ℙ₁.map Z₂) :=
      (hμ₁_id.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hμ₂_id.smul_measure ENNReal.ofReal_ne_top)
    rw [← hY.map_eq] at hmix_id
    exact (integrable_map_measure hY.aemeasurable.aestronglyMeasurable.aestronglyMeasurable_id_map
      hY.aemeasurable).mp hmix_id
  rw [convexOrderRV_iff_forall_lipschitz hcomb_int hY_int]
  intro K φ hφ_conv hφ_lip
  have hφZ₁ : Integrable (fun ω ↦ φ (Z₁ ω)) ℙ₁ :=
    integrable_comp_lipschitz_of_integrable hZ₁ hφ_lip
  have hφZ₂ : Integrable (fun ω ↦ φ (Z₂ ω)) ℙ₁ :=
    integrable_comp_lipschitz_of_integrable hZ₂ hφ_lip
  have hφcomb : Integrable (fun ω ↦ φ (p • Z₁ ω + (1 - p) • Z₂ ω)) ℙ₁ :=
    integrable_comp_lipschitz_of_integrable hcomb_int hφ_lip
  have hpt : (fun ω ↦ φ (p • Z₁ ω + (1 - p) • Z₂ ω)) ≤
      fun ω ↦ p * φ (Z₁ ω) + (1 - p) * φ (Z₂ ω) := fun ω ↦ by
    simpa only [smul_eq_mul] using
      hφ_conv.2 (mem_univ (Z₁ ω)) (mem_univ (Z₂ ω)) hp.1 (sub_nonneg.mpr hp.2)
        (add_sub_cancel p 1)
  have hφ_map₁ : Integrable φ (ℙ₁.map Z₁) :=
    (integrable_map_measure hφ_lip.continuous.aestronglyMeasurable hZ₁.aemeasurable).mpr hφZ₁
  have hφ_map₂ : Integrable φ (ℙ₁.map Z₂) :=
    (integrable_map_measure hφ_lip.continuous.aestronglyMeasurable hZ₂.aemeasurable).mpr hφZ₂
  calc ∫ ω, φ (p • Z₁ ω + (1 - p) • Z₂ ω) ∂ℙ₁
      ≤ ∫ ω, (p * φ (Z₁ ω) + (1 - p) * φ (Z₂ ω)) ∂ℙ₁ :=
          integral_mono hφcomb ((hφZ₁.const_mul p).add (hφZ₂.const_mul (1 - p))) hpt
    _ = p * ∫ ω, φ (Z₁ ω) ∂ℙ₁ + (1 - p) * ∫ ω, φ (Z₂ ω) ∂ℙ₁ := by
          rw [integral_add (hφZ₁.const_mul p) (hφZ₂.const_mul (1 - p)), integral_const_mul,
            integral_const_mul]
    _ = p * ∫ x, φ x ∂(ℙ₁.map Z₁) + (1 - p) * ∫ x, φ x ∂(ℙ₁.map Z₂) := by
          rw [integral_map hZ₁.aemeasurable hφ_lip.continuous.aestronglyMeasurable,
            integral_map hZ₂.aemeasurable hφ_lip.continuous.aestronglyMeasurable]
    _ = ∫ y, φ y ∂(ENNReal.ofReal p • ℙ₁.map Z₁ + ENNReal.ofReal (1 - p) • ℙ₁.map Z₂) :=
          (integral_mixture2 hp hφ_map₁ hφ_map₂).symm
    _ = ∫ y, φ y ∂(ℙ₂.map Y) := by rw [hY.map_eq]
    _ = ∫ ω, φ (Y ω) ∂ℙ₂ :=
          integral_map hY.aemeasurable hφ_lip.continuous.aestronglyMeasurable

end Mixtures

/-! ### 2. Section 1.4: Gaussian vs. two-component Gaussian mixture in both directions -/

section SectionOneFour

private lemma loewner_le_of_projectedConvexOrderRV_gaussianMixture2_left
    {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} {Y : Ω₂ → EuclideanSpace ℝ ι}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₂)
    (hproj : ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y) :
    Sigma₁ ≤ Sigma := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hSigma.isHermitian.sub hSigma₁.isHermitian) fun x ↦ ?_
  let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  set v₁ : ℝ := ⟪ξ, Sigma₁.toEuclideanLin ξ⟫
  set v₂ : ℝ := ⟪ξ, Sigma₂.toEuclideanLin ξ⟫
  set v : ℝ := ⟪ξ, Sigma.toEuclideanLin ξ⟫
  have hv₁_nn : 0 ≤ v₁ := inner_toEuclideanLin_nonneg hSigma₁ ξ
  have hv₂_nn : 0 ≤ v₂ := inner_toEuclideanLin_nonneg hSigma₂ ξ
  have hv_nn : 0 ≤ v := inner_toEuclideanLin_nonneg hSigma ξ
  have hquad_eq : ∀ A : Matrix ι ι ℝ, ⟪ξ, A.toEuclideanLin ξ⟫ = star x ⬝ᵥ (A.mulVec x) := by
    intro A
    have h1 : (A.toEuclideanLin ξ).ofLp = A.mulVec x := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A ξ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial, h1]
  have hmgf_bound (t : ℝ) :
      p * Real.exp (t ^ 2 / 2 * v₁) + (1 - p) * Real.exp (t ^ 2 / 2 * v₂) ≤
        Real.exp (t ^ 2 / 2 * v) := by
    let φ : ℝ → ℝ := fun u ↦ Real.exp (t * u)
    have hφ_conv : ConvexOn ℝ Set.univ φ :=
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ t)
    let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ φ ⟪ξ, z⟫
    have hg_meas : Measurable g := by
      dsimp only [g, φ]
      fun_prop
    have hint_g : ∀ (S : Matrix ι ι ℝ) (hS : S.PosSemidef),
        Integrable g (ProbabilityTheory.multivariateGaussian 0 S) := by
      intro S _
      have hmem : t ∈ ProbabilityTheory.integrableExpSet (fun z ↦ ⟪ξ, z⟫)
          (ProbabilityTheory.multivariateGaussian 0 S) := by
        rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian]
        exact mem_univ t
      exact hmem
    have hint_mgf : ∀ (S : Matrix ι ι ℝ) (hS : S.PosSemidef),
        ∫ z : EuclideanSpace ℝ ι, g z ∂(ProbabilityTheory.multivariateGaussian 0 S) =
          Real.exp (t ^ 2 / 2 * ⟪ξ, S.toEuclideanLin ξ⟫) := by
      intro S hS
      have hm := TauCeti.Probability.mgf_inner_multivariateGaussian 0 ξ hS t
      change ∫ z, Real.exp (t * ⟪ξ, z⟫) ∂(ProbabilityTheory.multivariateGaussian 0 S) = _ at hm
      rw [inner_zero_right, mul_zero, zero_add] at hm
      exact hm
    have hint_X : Integrable (fun ω ↦ φ ⟪ξ, X ω⟫) ℙ₁ := by
      have hm : Integrable g (gaussianMixture2 p Sigma₁ Sigma₂) := by
        rw [gaussianMixture2_def]
        exact integrable_mixture2 (hint_g Sigma₁ hSigma₁) (hint_g Sigma₂ hSigma₂)
      rw [← hX.map_eq] at hm
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hX.aemeasurable).mp hm
    have hint_Y : Integrable (fun ω ↦ φ ⟪ξ, Y ω⟫) ℙ₂ := by
      have hm := hint_g Sigma hSigma
      rw [← hY.map_eq] at hm
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hY.aemeasurable).mp hm
    have hle_int := (hproj.convexOrderRV_inner ξ).integral_convexOn_le hφ_conv hint_X hint_Y
    have hLHS : ∫ ω, φ ⟪ξ, X ω⟫ ∂ℙ₁ =
        p * Real.exp (t ^ 2 / 2 * v₁) + (1 - p) * Real.exp (t ^ 2 / 2 * v₂) := by
      change ∫ ω, g (X ω) ∂ℙ₁ = _
      rw [← integral_map hX.aemeasurable hg_meas.aestronglyMeasurable, hX.map_eq,
        gaussianMixture2_def, integral_mixture2 ⟨hp.1.le, hp.2.le⟩ (hint_g Sigma₁ hSigma₁)
          (hint_g Sigma₂ hSigma₂), hint_mgf Sigma₁ hSigma₁, hint_mgf Sigma₂ hSigma₂]
    have hRHS : ∫ ω, φ ⟪ξ, Y ω⟫ ∂ℙ₂ = Real.exp (t ^ 2 / 2 * v) := by
      change ∫ ω, g (Y ω) ∂ℙ₂ = _
      rw [← integral_map hY.aemeasurable hg_meas.aestronglyMeasurable, hY.map_eq,
        hint_mgf Sigma hSigma]
    rwa [hLHS, hRHS] at hle_int
  have hv₁_le_v : v₁ ≤ v := by
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < v₁ - v := sub_pos.mpr hlt
    let C : ℝ := max (-Real.log p) 0 + 1
    have hC_pos : 0 < C := by positivity
    let t : ℝ := Real.sqrt (2 * C / (v₁ - v))
    have ht_sq : t ^ 2 / 2 * (v₁ - v) = C := by
      have harg_nn : 0 ≤ 2 * C / (v₁ - v) := by positivity
      dsimp only [t]
      rw [Real.sq_sqrt harg_nn]
      field_simp [hdiff_pos.ne']
    have hb := hmgf_bound t
    have hdrop : p * Real.exp (t ^ 2 / 2 * v₁) ≤ Real.exp (t ^ 2 / 2 * v) := by
      have h2_nn : 0 ≤ (1 - p) * Real.exp (t ^ 2 / 2 * v₂) :=
        mul_nonneg (sub_nonneg.mpr hp.2.le) (Real.exp_pos _).le
      linarith
    have hlog := Real.log_le_log (mul_pos hp.1 (Real.exp_pos _)) hdrop
    rw [Real.log_mul hp.1.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    have hC_ge : -Real.log p + 1 ≤ C := by
      dsimp only [C]
      linarith [le_max_left (-Real.log p) 0]
    linarith
  dsimp only [v₁, v] at hv₁_le_v
  rw [hquad_eq Sigma₁, hquad_eq Sigma] at hv₁_le_v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact hv₁_le_v

/-- **Mixture dominated by a single Gaussian (Section 1.4)**: for $p \in (0, 1)$, positive
semidefinite matrices $\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$,
$X \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$, and
$Y \sim \mathcal{N}(0, \Sigma)$, the following are equivalent:
1. `ConvexOrderRV ℙ₁ X ℙ₂ Y` ($X \lesssim_{\mathrm{cx}} Y$);
2. `ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y` ($X \lesssim_{\mathrm{proj\text{-}cx}} Y$);
3. `Sigma₁ ≤ Sigma ∧ Sigma₂ ≤ Sigma` in the Loewner order. -/
theorem tfae_gaussianMixture2_le_gaussian {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ ι}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₂) :
    List.TFAE [
      ConvexOrderRV ℙ₁ X ℙ₂ Y,
      ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y,
      Sigma₁ ≤ Sigma ∧ Sigma₂ ≤ Sigma] := by
  tfae_have 1 → 2 := ConvexOrderRV.projectedConvexOrderRV
  tfae_have 2 → 3 := by
    intro hproj
    refine ⟨loewner_le_of_projectedConvexOrderRV_gaussianMixture2_left hp hSigma hSigma₁ hSigma₂
      hX hY hproj, ?_⟩
    have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
    have hX' : ProbabilityTheory.HasLaw X (gaussianMixture2 (1 - p) Sigma₂ Sigma₁) ℙ₁ := by
      refine ⟨hX.aemeasurable, ?_⟩
      rw [hX.map_eq, gaussianMixture2_def, gaussianMixture2_def, sub_sub_cancel, add_comm]
    exact loewner_le_of_projectedConvexOrderRV_gaussianMixture2_left hp' hSigma hSigma₂ hSigma₁
      hX' hY hproj
  tfae_have 3 → 1 := by
    rintro ⟨hle₁, hle₂⟩
    let μ₁ : Measure (EuclideanSpace ℝ ι) := ProbabilityTheory.multivariateGaussian 0 Sigma₁
    let μ₂ : Measure (EuclideanSpace ℝ ι) := ProbabilityTheory.multivariateGaussian 0 Sigma₂
    have hX_int : Integrable X ℙ₁ := by
      have hid := integrable_id_gaussianMixture2 p Sigma₁ Sigma₂
      rw [← hX.map_eq] at hid
      exact (integrable_map_measure hX.aemeasurable.aestronglyMeasurable.aestronglyMeasurable_id_map
        hX.aemeasurable).mp hid
    have hY_int : Integrable Y ℙ₂ := by
      have hid : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (ProbabilityTheory.multivariateGaussian 0 Sigma) :=
        ProbabilityTheory.IsGaussian.integrable_id
      rw [← hY.map_eq] at hid
      exact (integrable_map_measure hY.aemeasurable.aestronglyMeasurable.aestronglyMeasurable_id_map
        hY.aemeasurable).mp hid
    have hcx₁ : ConvexOrderRV μ₁ id ℙ₂ Y :=
      (convexOrderRV_multivariateGaussian_iff_le hSigma₁ hSigma
        ⟨aemeasurable_id, Measure.map_id⟩ hY).mpr hle₁
    have hcx₂ : ConvexOrderRV μ₂ id ℙ₂ Y :=
      (convexOrderRV_multivariateGaussian_iff_le hSigma₂ hSigma
        ⟨aemeasurable_id, Measure.map_id⟩ hY).mpr hle₂
    rw [convexOrderRV_iff_forall_lipschitz hX_int hY_int]
    intro K φ hφ_conv hφ_lip
    have hφ₁ : Integrable φ μ₁ := integrable_comp_lipschitz_of_integrable
      ProbabilityTheory.IsGaussian.integrable_id hφ_lip
    have hφ₂ : Integrable φ μ₂ := integrable_comp_lipschitz_of_integrable
      ProbabilityTheory.IsGaussian.integrable_id hφ_lip
    have hφY : Integrable (fun ω ↦ φ (Y ω)) ℙ₂ :=
      integrable_comp_lipschitz_of_integrable hY_int hφ_lip
    have hle1 : ∫ x, φ x ∂μ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ :=
      hcx₁.integral_convexOn_le hφ_conv hφ₁ hφY
    have hle2 : ∫ x, φ x ∂μ₂ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ :=
      hcx₂.integral_convexOn_le hφ_conv hφ₂ hφY
    rw [← integral_map hX.aemeasurable hφ_lip.continuous.aestronglyMeasurable, hX.map_eq,
      gaussianMixture2_def, integral_mixture2 ⟨hp.1.le, hp.2.le⟩ hφ₁ hφ₂]
    nlinarith [hp.1, sub_pos.mpr hp.2]
  tfae_finish

private lemma isSymmetricMeasure_gaussianReal_zero (v : ℝ≥0) :
    IsSymmetricMeasure (ProbabilityTheory.gaussianReal 0 v) := by
  rw [isSymmetricMeasure_iff]
  have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul (0 : ℝ) v 0 (-1)
  have heq : (fun x : ℝ ↦ (0 : ℝ) + (-1 : ℝ) * x) = fun x : ℝ ↦ -x := funext fun x ↦ by ring
  rw [heq, zero_add, mul_zero] at h
  refine h.trans (congrArg (ProbabilityTheory.gaussianReal 0) ?_)
  ext
  simp

private lemma map_gaussianReal_one_smul (s : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun g : ℝ ↦ s * g) =
      ProbabilityTheory.gaussianReal 0 (s ^ 2).toNNReal := by
  have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul (0 : ℝ) 1 0 s
  have heq : (fun x : ℝ ↦ (0 : ℝ) + s * x) = fun g : ℝ ↦ s * g := funext fun g ↦ zero_add _
  rw [heq, zero_add, mul_zero] at h
  refine h.trans (congrArg (ProbabilityTheory.gaussianReal 0) ?_)
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg s)]

/-- **Directional square-root necessity for projected convex order (Eq. (4))**:
for $p \in (0, 1)$, positive semidefinite matrices $\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$,
$X \sim \mathcal{N}(0, \Sigma)$, and
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$,
$$X \lesssim_{\mathrm{proj\text{-}cx}} Y \quad \Longleftrightarrow \quad
  \forall \xi \in \mathbb{R}^d,\ \sqrt{\langle \xi, \Sigma \xi \rangle} \le
  p \sqrt{\langle \xi, \Sigma_1 \xi \rangle} +
  (1 - p) \sqrt{\langle \xi, \Sigma_2 \xi \rangle}.$$ -/
theorem projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ ι}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ ι}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ ξ : EuclideanSpace ℝ ι,
        Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
          p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
            (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫ := by
  have hX_int : Integrable X ℙ₁ := by
    have hid : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (ProbabilityTheory.multivariateGaussian 0 Sigma) :=
      ProbabilityTheory.IsGaussian.integrable_id
    rw [← hX.map_eq] at hid
    exact (integrable_map_measure hX.aemeasurable.aestronglyMeasurable.aestronglyMeasurable_id_map
      hX.aemeasurable).mp hid
  have hY_int : Integrable Y ℙ₂ := by
    have hid := integrable_id_gaussianMixture2 p Sigma₁ Sigma₂
    rw [← hY.map_eq] at hid
    exact (integrable_map_measure hY.aemeasurable.aestronglyMeasurable.aestronglyMeasurable_id_map
      hY.aemeasurable).mp hid
  rw [projectedConvexOrderRV_iff, and_iff_right hX_int, and_iff_right hY_int]
  refine forall_congr' fun ξ ↦ ?_
  have hmapX : ℙ₁.map (fun ω ↦ ⟪ξ, X ω⟫) =
      ProbabilityTheory.gaussianReal 0 (⟪ξ, Sigma.toEuclideanLin ξ⟫).toNNReal := by
    have hm : (ℙ₁.map X).map (innerSL ℝ ξ) = ℙ₁.map (innerSL ℝ ξ ∘ X) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hX.aemeasurable
    change ℙ₁.map (innerSL ℝ ξ ∘ X) = _
    rw [← hm, hX.map_eq]
    exact (TauCeti.Probability.map_inner_multivariateGaussian 0 ξ hSigma).trans (by
      rw [inner_zero_right])
  have hmapY : ℙ₂.map (fun ω ↦ ⟪ξ, Y ω⟫) =
      ENNReal.ofReal p •
        ProbabilityTheory.gaussianReal 0 (⟪ξ, Sigma₁.toEuclideanLin ξ⟫).toNNReal +
      ENNReal.ofReal (1 - p) •
        ProbabilityTheory.gaussianReal 0 (⟪ξ, Sigma₂.toEuclideanLin ξ⟫).toNNReal := by
    have hm : (ℙ₂.map Y).map (innerSL ℝ ξ) = ℙ₂.map (innerSL ℝ ξ ∘ Y) :=
      AEMeasurable.map_map_of_aemeasurable (innerSL ℝ ξ).continuous.measurable.aemeasurable
        hY.aemeasurable
    change ℙ₂.map (innerSL ℝ ξ ∘ Y) = _
    rw [← hm, hY.map_eq, gaussianMixture2_def,
      Measure.map_add _ _ (innerSL ℝ ξ).continuous.measurable,
      Measure.map_smul, Measure.map_smul]
    · have h1 := (TauCeti.Probability.map_inner_multivariateGaussian 0 ξ hSigma₁).trans (by
        rw [inner_zero_right])
      have h2 := (TauCeti.Probability.map_inner_multivariateGaussian 0 ξ hSigma₂).trans (by
        rw [inner_zero_right])
      exact congrArg₂ (· + ·) (congrArg (ENNReal.ofReal p • ·) h1)
        (congrArg (ENNReal.ofReal (1 - p) • ·) h2)
    · exact (innerSL ℝ ξ).continuous.measurable.aemeasurable
    · exact (innerSL ℝ ξ).continuous.measurable.aemeasurable
  have hsymX : IsSymmetricRV ℙ₁ (fun ω ↦ ⟪ξ, X ω⟫) := by
    rw [isSymmetricRV_iff, hmapX]
    exact isSymmetricMeasure_iff.mp (isSymmetricMeasure_gaussianReal_zero _)
  have hsymY : IsSymmetricRV ℙ₂ (fun ω ↦ ⟪ξ, Y ω⟫) := by
    rw [isSymmetricRV_iff, hmapY,
      Measure.map_add _ _ continuous_neg.measurable,
      Measure.map_smul, Measure.map_smul]
    · rw [isSymmetricMeasure_iff.mp (isSymmetricMeasure_gaussianReal_zero _),
        isSymmetricMeasure_iff.mp (isSymmetricMeasure_gaussianReal_zero _)]
    · exact continuous_neg.measurable.aemeasurable
    · exact continuous_neg.measurable.aemeasurable
  have hξX_int : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := (innerSL ℝ ξ).integrable_comp hX_int
  have hξY_int : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := (innerSL ℝ ξ).integrable_comp hY_int
  rw [convexOrderRV_iff_increasingConvexOrderRV_abs hξX_int hsymX hξY_int hsymY,
    increasingConvexOrderRV_iff_stopLoss hξX_int.abs hξY_int.abs]
  set v : ℝ := ⟪ξ, Sigma.toEuclideanLin ξ⟫
  set v₁ : ℝ := ⟪ξ, Sigma₁.toEuclideanLin ξ⟫
  set v₂ : ℝ := ⟪ξ, Sigma₂.toEuclideanLin ξ⟫
  have hv_nn : 0 ≤ v := inner_toEuclideanLin_nonneg hSigma ξ
  have hv₁_nn : 0 ≤ v₁ := inner_toEuclideanLin_nonneg hSigma₁ ξ
  have hv₂_nn : 0 ≤ v₂ := inner_toEuclideanLin_nonneg hSigma₂ ξ
  refine ⟨fun hcall ↦ ?_, fun hdir t ↦ ?_⟩
  · have h0 := hcall 0
    simp only [sub_zero, abs_nonneg, max_eq_left] at h0
    have hintX : ∫ ω, |⟪ξ, X ω⟫| ∂ℙ₁ = Real.sqrt (2 * v / Real.pi) := by
      rw [← integral_map hξX_int.aemeasurable continuous_abs.aestronglyMeasurable, hmapX,
        TauCeti.Probability.integral_abs_gaussianReal, Real.coe_toNNReal v hv_nn]
    have hintY : ∫ ω, |⟪ξ, Y ω⟫| ∂ℙ₂ =
        p * Real.sqrt (2 * v₁ / Real.pi) + (1 - p) * Real.sqrt (2 * v₂ / Real.pi) := by
      have hi1 : Integrable (fun u : ℝ ↦ |u|)
          (ProbabilityTheory.gaussianReal 0 v₁.toNNReal) :=
        ProbabilityTheory.IsGaussian.integrable_id.abs
      have hi2 : Integrable (fun u : ℝ ↦ |u|)
          (ProbabilityTheory.gaussianReal 0 v₂.toNNReal) :=
        ProbabilityTheory.IsGaussian.integrable_id.abs
      rw [← integral_map hξY_int.aemeasurable continuous_abs.aestronglyMeasurable, hmapY,
        integral_mixture2 ⟨hp.1.le, hp.2.le⟩ hi1 hi2,
        TauCeti.Probability.integral_abs_gaussianReal,
        TauCeti.Probability.integral_abs_gaussianReal,
        Real.coe_toNNReal v₁ hv₁_nn, Real.coe_toNNReal v₂ hv₂_nn]
    rw [hintX, hintY] at h0
    have hfac : ∀ u : ℝ, 0 ≤ u → Real.sqrt (2 * u / Real.pi) =
        Real.sqrt (2 / Real.pi) * Real.sqrt u := by
      intro u hu
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hfac v hv_nn, hfac v₁ hv₁_nn, hfac v₂ hv₂_nn] at h0
    have hc_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hmul : Real.sqrt (2 / Real.pi) * Real.sqrt v ≤
        Real.sqrt (2 / Real.pi) * (p * Real.sqrt v₁ + (1 - p) * Real.sqrt v₂) := by
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos
  · let s : ℝ := Real.sqrt v
    let s₁ : ℝ := Real.sqrt v₁
    let s₂ : ℝ := Real.sqrt v₂
    let PG : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    have hPG_id : Integrable (id : ℝ → ℝ) PG := ProbabilityTheory.IsGaussian.integrable_id
    have hlawX : ℙ₁.map (fun ω ↦ ⟪ξ, X ω⟫) = PG.map (fun g ↦ s * g) := by
      rw [hmapX, map_gaussianReal_one_smul s]
      congr 2
      exact (Real.sq_sqrt hv_nn).symm
    have hlawY₁ : ProbabilityTheory.gaussianReal 0 v₁.toNNReal = PG.map (fun g ↦ s₁ * g) := by
      rw [map_gaussianReal_one_smul s₁]
      congr 2
      exact (Real.sq_sqrt hv₁_nn).symm
    have hlawY₂ : ProbabilityTheory.gaussianReal 0 v₂.toNNReal = PG.map (fun g ↦ s₂ * g) := by
      rw [map_gaussianReal_one_smul s₂]
      congr 2
      exact (Real.sq_sqrt hv₂_nn).symm
    let ψ : ℝ → ℝ := fun u ↦ max (|u| - t) 0
    have hψ_meas : Measurable ψ := by fun_prop
    have hint_scale : ∀ a : ℝ, Integrable (fun g : ℝ ↦ ψ (a * g)) PG := by
      intro a
      exact ((hPG_id.const_mul a).abs.sub (integrable_const t)).pos_part
    have hpt : (fun g : ℝ ↦ ψ (s * g)) ≤
        fun g : ℝ ↦ p * ψ (s₁ * g) + (1 - p) * ψ (s₂ * g) := by
      intro g
      dsimp only [ψ]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₁),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₂)]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
      have harg_le : s * |g| ≤ (p * s₁ + (1 - p) * s₂) * |g| :=
        mul_le_mul_of_nonneg_right hdir (abs_nonneg g)
      have hmono : max (s * |g| - t) 0 ≤ max ((p * s₁ + (1 - p) * s₂) * |g| - t) 0 :=
        max_le_max_right 0 (sub_le_sub_right harg_le t)
      have hsplit : (p * s₁ + (1 - p) * s₂) * |g| - t =
          p * (s₁ * |g| - t) + (1 - p) * (s₂ * |g| - t) := by ring
      have hconv : max (p * (s₁ * |g| - t) + (1 - p) * (s₂ * |g| - t)) 0 ≤
          p * max (s₁ * |g| - t) 0 + (1 - p) * max (s₂ * |g| - t) 0 :=
        max_le
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.1.le)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) h1p))
          (add_nonneg (mul_nonneg hp.1.le (le_max_right _ _))
            (mul_nonneg h1p (le_max_right _ _)))
      rw [hsplit] at hmono
      exact hmono.trans hconv
    have hmul_aem : ∀ a : ℝ, AEMeasurable (fun g : ℝ ↦ a * g) PG := fun a ↦
      (by fun_prop : Measurable fun g : ℝ ↦ a * g).aemeasurable
    have hLHS : ∫ ω, ψ ⟪ξ, X ω⟫ ∂ℙ₁ = ∫ g, ψ (s * g) ∂PG := by
      rw [← integral_map hξX_int.aemeasurable hψ_meas.aestronglyMeasurable, hlawX,
        integral_map (hmul_aem s) hψ_meas.aestronglyMeasurable]
    have hRHS : ∫ ω, ψ ⟪ξ, Y ω⟫ ∂ℙ₂ =
        p * ∫ g, ψ (s₁ * g) ∂PG + (1 - p) * ∫ g, ψ (s₂ * g) ∂PG := by
      have hi1 : Integrable ψ (ProbabilityTheory.gaussianReal 0 v₁.toNNReal) := by
        rw [hlawY₁]
        exact (integrable_map_measure hψ_meas.aestronglyMeasurable (hmul_aem s₁)).mpr
          (hint_scale s₁)
      have hi2 : Integrable ψ (ProbabilityTheory.gaussianReal 0 v₂.toNNReal) := by
        rw [hlawY₂]
        exact (integrable_map_measure hψ_meas.aestronglyMeasurable (hmul_aem s₂)).mpr
          (hint_scale s₂)
      rw [← integral_map hξY_int.aemeasurable hψ_meas.aestronglyMeasurable, hmapY,
        integral_mixture2 ⟨hp.1.le, hp.2.le⟩ hi1 hi2, hlawY₁, hlawY₂,
        integral_map (hmul_aem s₁) hψ_meas.aestronglyMeasurable,
        integral_map (hmul_aem s₂) hψ_meas.aestronglyMeasurable]
    change ∫ ω, ψ ⟪ξ, X ω⟫ ∂ℙ₁ ≤ ∫ ω, ψ ⟪ξ, Y ω⟫ ∂ℙ₂
    rw [hLHS, hRHS, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_scale s₁).const_mul p) ((hint_scale s₂).const_mul (1 - p))]
    exact integral_mono (hint_scale s)
      (((hint_scale s₁).const_mul p).add ((hint_scale s₂).const_mul (1 - p))) hpt

/-- **Sufficient Jourdain–Pagès block coupling condition (Eq. (5))**:
if $p \in [0, 1]$, $\Sigma \in \mathcal{S}_d^+$, and there exists $C \in \mathcal{M}_d(\mathbb{R})$
such that
$$\Gamma = \begin{pmatrix} \Sigma_1 & C \\ C^\top & \Sigma_2 \end{pmatrix} \in \mathcal{S}_{2d}^+
  \quad\text{and}\quad \Sigma \le P \Gamma P^\top$$
with $P = (p I_d \ \ (1 - p) I_d)$, then $X \sim \mathcal{N}(0, \Sigma)$ is dominated in
multivariate convex order by
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$. -/
theorem convexOrderRV_gaussian_le_gaussianMixture2_of_block_posSemidef {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ}
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂)
    (hblock : ∃ C : Matrix (Fin d) (Fin d) ℝ,
      (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef ∧
        Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
          (mixtureWeightMatrix d p)ᵀ) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y := by
  obtain ⟨C, hΓ, hle⟩ := hblock
  let Γ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂
  let μΓ : Measure (EuclideanSpace ℝ (Fin d ⊕ Fin d)) :=
    ProbabilityTheory.multivariateGaussian 0 Γ
  let Z₁ : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl i)
  let Z₂ : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inr i)
  have hZ₁_law : μΓ.map Z₁ = ProbabilityTheory.multivariateGaussian 0 Sigma₁ := by
    have h1 := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hΓ (Sum.inl : Fin d → Fin d ⊕ Fin d)
    have hsub : Γ.submatrix Sum.inl Sum.inl = Sigma₁ := by ext i j; rfl
    have hzero : (WithLp.toLp 2 fun k : Fin d ↦
        (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (Sum.inl k)) = 0 := by ext i; rfl
    rwa [hsub, hzero] at h1
  have hZ₂_law : μΓ.map Z₂ = ProbabilityTheory.multivariateGaussian 0 Sigma₂ := by
    have h2 := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hΓ (Sum.inr : Fin d → Fin d ⊕ Fin d)
    have hsub : Γ.submatrix Sum.inr Sum.inr = Sigma₂ := by ext i j; rfl
    have hzero : (WithLp.toLp 2 fun k : Fin d ↦
        (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (Sum.inr k)) = 0 := by ext i; rfl
    rwa [hsub, hzero] at h2
  have hZ₁_int : Integrable Z₁ μΓ := by
    have hmeas : Measurable Z₁ := by fun_prop
    have hid : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.multivariateGaussian 0 Sigma₁) :=
      ProbabilityTheory.IsGaussian.integrable_id
    rw [← hZ₁_law] at hid
    exact (integrable_map_measure hid.aestronglyMeasurable hmeas.aemeasurable).mp hid
  have hZ₂_int : Integrable Z₂ μΓ := by
    have hmeas : Measurable Z₂ := by fun_prop
    have hid : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.multivariateGaussian 0 Sigma₂) :=
      ProbabilityTheory.IsGaussian.integrable_id
    rw [← hZ₂_law] at hid
    exact (integrable_map_measure hid.aestronglyMeasurable hmeas.aemeasurable).mp hid
  have hcomb_eq : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ p • Z₁ z + (1 - p) • Z₂ z) =
      fun z ↦ (mixtureWeightMatrix d p).toEuclideanLin z + 0 := by
    ext z i
    simp [Z₁, Z₂, mixtureWeightMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
  have hcomb_law : μΓ.map (fun z ↦ p • Z₁ z + (1 - p) • Z₂ z) =
      ProbabilityTheory.multivariateGaussian 0
        (mixtureWeightMatrix d p * Γ * (mixtureWeightMatrix d p)ᵀ) := by
    rw [hcomb_eq]
    have hm := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hΓ (mixtureWeightMatrix d p) 0
    simpa only [map_zero, add_zero] using hm
  have hPΓP_psd : (mixtureWeightMatrix d p * Γ * (mixtureWeightMatrix d p)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.mul_mul_conjTranspose_same (mixtureWeightMatrix d p)
  have hstep1 : ConvexOrderRV ℙ₁ X μΓ (fun z ↦ p • Z₁ z + (1 - p) • Z₂ z) := by
    have hmeas : Measurable
        (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ p • Z₁ z + (1 - p) • Z₂ z) := by fun_prop
    exact (convexOrderRV_multivariateGaussian_iff_le hSigma hPΓP_psd hX
      ⟨hmeas.aemeasurable, hcomb_law⟩).mpr hle
  have hY_mix : ProbabilityTheory.HasLaw Y
      (ENNReal.ofReal p • μΓ.map Z₁ + ENNReal.ofReal (1 - p) • μΓ.map Z₂) ℙ₂ := by
    refine ⟨hY.aemeasurable, ?_⟩
    rw [hY.map_eq, hZ₁_law, hZ₂_law, gaussianMixture2_def]
  have hstep2 := convexOrderRV_convexCombination_le_mixture2 hZ₁_int hZ₂_int ⟨hp0, hp1⟩ hY_mix
  exact hstep1.trans hstep2

end SectionOneFour

/-! ### 3. Section 3: Regularization, Lipschitz tests, dimension two, and arbitrary dimension -/

section SectionThree

/-- **Preservation under regularisation** (Lemma 7):
if $a, b, c \ge 0$ and $p \in [0, 1]$ satisfy $\sqrt{a} \le p \sqrt{b} + (1 - p) \sqrt{c}$, then
$\sqrt{a + \eta} \le p \sqrt{b + \eta} + (1 - p) \sqrt{c + \eta}$ for every $\eta \ge 0$. -/
theorem square_root_regularisation {a b c p η : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Real.sqrt a ≤ p * Real.sqrt b + (1 - p) * Real.sqrt c) (hη : 0 ≤ η) :
    Real.sqrt (a + η) ≤ p * Real.sqrt (b + η) + (1 - p) * Real.sqrt (c + η) :=
  sqrt_add_le_convex_combination ha hb hc hp0 hp1 h hη

/-- **Lipschitz convex test functions** (Lemma 8): for `L¹` random
vectors `X` and `Y` in a finite-dimensional real inner product Borel space `E`, `X ≲_cx Y` holds if
and only if `𝔼[φ(X)] ≤ 𝔼[φ(Y)]` for every Lipschitz convex function `φ : E → ℝ`. -/
theorem lipschitz_tests_iff_convexOrderRV {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E} (hX : Integrable X ℙ₁)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E} (hY : Integrable Y ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔
      ∀ (K : ℝ≥0) (φ : E → ℝ), ConvexOn ℝ Set.univ φ → LipschitzWith K φ →
        ∫ ω, φ (X ω) ∂ℙ₁ ≤ ∫ ω, φ (Y ω) ∂ℙ₂ :=
  convexOrderRV_iff_forall_lipschitz hX hY

/-- **Five-way characterization for two-component Gaussian mixtures in arbitrary dimension**
(Theorem 4 and Remark 11): for any $d \in \mathbb{N}$,
$p \in (0, 1)$, and positive semidefinite matrices
$\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$, the following are equivalent for
$X \sim \mathcal{N}(0, \Sigma)$ and
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$:
1. `ConvexOrderRV ℙ₁ X ℙ₂ Y` ($X \lesssim_{\mathrm{cx}} Y$);
2. `ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y` ($X \lesssim_{\mathrm{proj\text{-}cx}} Y$);
3. Directional square-root dominance
   $\sqrt{\langle \xi, \Sigma \xi \rangle} \le p \sqrt{\langle \xi, \Sigma_1 \xi \rangle} +
     (1 - p) \sqrt{\langle \xi, \Sigma_2 \xi \rangle}$
   for all $\xi \in \mathbb{R}^d$;
4. Orthogonal square-root coupling: there exists $O \in \mathcal{O}_d$ such that
   $M_1 = \Sigma_1^{1/2}$ and $M_2 = \Sigma_2^{1/2} O$ satisfy $M_1 M_1^\top = \Sigma_1$,
   $M_2 M_2^\top = \Sigma_2$, and
   $\Sigma \le (p M_1 + (1 - p) M_2)(p M_1 + (1 - p) M_2)^\top$;
5. Jourdain–Pagès $2d \times 2d$ block PSD coupling: there exists $C \in \mathcal{M}_d(\mathbb{R})$
   with $\Gamma = \begin{pmatrix} \Sigma_1 & C \\ C^\top & \Sigma_2 \end{pmatrix} \in
     \mathcal{S}_{2d}^+$ and $\Sigma \le P \Gamma P^\top$. -/
theorem tfae_two_components_arbitrary_dimension {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ}
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂) :
    List.TFAE [
      ConvexOrderRV ℙ₁ X ℙ₂ Y,
      ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
          p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
            (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫,
      ∃ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        let M₁ := CFC.sqrt Sigma₁
        let M₂ := CFC.sqrt Sigma₂ * O
        M₁ * M₁ᵀ = Sigma₁ ∧ M₂ * M₂ᵀ = Sigma₂ ∧
          Sigma ≤ (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ,
      ∃ C : Matrix (Fin d) (Fin d) ℝ,
        (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef ∧
          Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
            (mixtureWeightMatrix d p)ᵀ] := by
  tfae_have 1 → 2 := ConvexOrderRV.projectedConvexOrderRV
  tfae_have 2 ↔ 3 :=
    projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff hp hSigma hSigma₁ hSigma₂ hX hY
  tfae_have 3 → 4 :=
    exists_orthogonal_sqrt_factorization_of_directional_le hp hSigma hSigma₁ hSigma₂
  tfae_have 3 ↔ 5 :=
    directional_sqrt_le_iff_exists_block_posSemidef hp hSigma hSigma₁ hSigma₂
  tfae_have 4 → 3 := by
    rintro ⟨O, hO, _, _, hle⟩
    have h5 : ∃ C : Matrix (Fin d) (Fin d) ℝ,
        (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef ∧
          Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
            (mixtureWeightMatrix d p)ᵀ := by
      let M₁ := CFC.sqrt Sigma₁
      let M₂ := CFC.sqrt Sigma₂ * O
      have hM₁_gram : M₁ * M₁ᵀ = Sigma₁ := hSigma₁.sqrt_mul_transpose_sqrt
      have hM₂_gram : M₂ * M₂ᵀ = Sigma₂ := by
        dsimp only [M₂]
        rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (CFC.sqrt Sigma₂) O Oᵀ,
          (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hO, Matrix.mul_one]
        exact hSigma₂.sqrt_mul_transpose_sqrt
      refine ⟨M₁ * M₂ᵀ, ?_, ?_⟩
      · have hfac : Matrix.fromBlocks Sigma₁ (M₁ * M₂ᵀ) (M₁ * M₂ᵀ)ᵀ Sigma₂ =
            Matrix.fromRows M₁ M₂ * (Matrix.fromRows M₁ M₂)ᵀ := by
          have htr : (M₁ * M₂ᵀ)ᵀ = M₂ * M₁ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hM₁_gram, hM₂_gram, htr]
        rw [hfac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_self_mul_conjTranspose (Matrix.fromRows M₁ M₂)
      · have hP_eq : mixtureWeightMatrix d p *
              Matrix.fromBlocks Sigma₁ (M₁ * M₂ᵀ) (M₁ * M₂ᵀ)ᵀ Sigma₂ *
                (mixtureWeightMatrix d p)ᵀ =
            (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ := by
          rw [mixtureWeightMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
            Matrix.fromCols_mul_fromRows]
          simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, hM₁_gram, hM₂_gram]
        rwa [hP_eq]
    exact (directional_sqrt_le_iff_exists_block_posSemidef hp hSigma hSigma₁ hSigma₂).mpr h5
  tfae_have 5 → 1 :=
    convexOrderRV_gaussian_le_gaussianMixture2_of_block_posSemidef hp.1.le hp.2.le hSigma hX hY
  tfae_finish

/-- **Two-component Gaussian mixtures in arbitrary dimension**
(Theorem 4): for any $d \in \mathbb{N}$,
$p \in (0, 1)$, and positive semidefinite matrices
$\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$,
$X \sim \mathcal{N}(0, \Sigma)$ and
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$ satisfy
$X \lesssim_{\mathrm{cx}} Y \iff X \lesssim_{\mathrm{proj\text{-}cx}} Y$. -/
theorem two_components_arbitrary_dimension {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ}
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y :=
  (tfae_two_components_arbitrary_dimension hp hSigma hSigma₁ hSigma₂ hX hY).out 1 2

/-- **The normalised positive definite case in dimension two**
(Proposition 9): for
$\Sigma_1, \Sigma_2 \in \mathcal{S}_2^{++}$ and $p \in (0, 1)$,
$X \sim \mathcal{N}(0, I_2)$ and
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$ satisfy
$X \lesssim_{\mathrm{proj\text{-}cx}} Y \iff X \lesssim_{\mathrm{cx}} Y$. -/
theorem dimension_two_normalised {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma₁ Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma₁ : Sigma₁.PosDef) (hSigma₂ : Sigma₂.PosDef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 1) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ConvexOrderRV ℙ₁ X ℙ₂ Y :=
  (two_components_arbitrary_dimension hp Matrix.PosDef.one.posSemidef hSigma₁.posSemidef
    hSigma₂.posSemidef hX hY).symm

/-- **Comparison with a two-component Gaussian mixture in dimension two**
(Theorem 3): for $\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_2^+$
and $p \in (0, 1)$, $X \sim \mathcal{N}(0, \Sigma)$ and
$Y \sim p \mathcal{N}(0, \Sigma_1) + (1 - p) \mathcal{N}(0, \Sigma_2)$ satisfy
$X \lesssim_{\mathrm{proj\text{-}cx}} Y \iff X \lesssim_{\mathrm{cx}} Y$. -/
theorem dimension_two_gaussian_mixture {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 Sigma) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y (gaussianMixture2 p Sigma₁ Sigma₂) ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y ↔ ConvexOrderRV ℙ₁ X ℙ₂ Y :=
  (two_components_arbitrary_dimension hp hSigma hSigma₁ hSigma₂ hX hY).symm

private lemma integral_abs_coord_pos_of_radial_ne_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ℙ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    (hZ_ne : ¬ (Z =ᵐ[ℙ] 0)) (j₀ : Fin d) :
    0 < ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
  have hcoord_eq (j : Fin d) : ∫ ω, |(Z ω).ofLp j| ∂ℙ = ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
    let σ : Equiv.Perm (Fin d) := Equiv.swap j j₀
    let O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    have hO_coord (z : EuclideanSpace ℝ (Fin d)) : (O z).ofLp j₀ = z.ofLp j := by
      simp [O, σ, LinearIsometryEquiv.piLpCongrLeft]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ |z.ofLp j₀|
    have hg_cont : Continuous g := by fun_prop
    have hmap : ∫ ω, g (O (Z ω)) ∂ℙ = ∫ ω, g (Z ω) ∂ℙ := by
      have hL : ∫ x, g (O x) ∂(ℙ.map Z) = ∫ ω, g (O (Z ω)) ∂ℙ :=
        integral_map hZ_int.aemeasurable (hg_cont.comp O.continuous).aestronglyMeasurable
      have hM : ∫ y, g y ∂((ℙ.map Z).map O) = ∫ x, g (O x) ∂(ℙ.map Z) :=
        integral_map O.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable
      have hR : ∫ x, g x ∂(ℙ.map Z) = ∫ ω, g (Z ω) ∂ℙ :=
        integral_map hZ_int.aemeasurable hg_cont.aestronglyMeasurable
      rw [← hL, ← hM, (isRadialRV_iff.mp hZ_rad) O, hR]
    simpa only [g, hO_coord] using hmap
  by_contra hle
  push Not at hle
  have hzero (j : Fin d) : ∫ ω, |(Z ω).ofLp j| ∂ℙ = 0 :=
    le_antisymm ((hcoord_eq j).trans_le hle) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae_coord (j : Fin d) : ∀ᵐ ω ∂ℙ, (Z ω).ofLp j = 0 := by
    have hint_j : Integrable (fun ω ↦ |(Z ω).ofLp j|) ℙ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hZ_int).abs
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_j).mp (hzero j)).mono
      fun ω hω ↦ abs_eq_zero.mp hω
  have hae_all : ∀ᵐ ω ∂ℙ, ∀ j : Fin d, (Z ω).ofLp j = 0 := ae_all_iff.mpr hae_coord
  exact hZ_ne (hae_all.mono fun ω hω ↦ by ext j; exact hω j)

private noncomputable def orthogonalGroupToLinearIsometryEquiv {d : ℕ}
    (O : Matrix (Fin d) (Fin d) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := O.toEuclideanLin
      invFun := Oᵀ.toEuclideanLin
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ by
        have hOO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO
        have hcomp : Oᵀ.toEuclideanLin (O.toEuclideanLin x) = (Oᵀ * O).toEuclideanLin x := by
          change Matrix.toLpLin 2 2 Oᵀ (Matrix.toLpLin 2 2 O x) = Matrix.toLpLin 2 2 (Oᵀ * O) x
          rw [Matrix.toLpLin_mul 2 2 2 Oᵀ O, LinearMap.comp_apply]
        rw [hcomp, hOO]
        ext i; simp
      right_inv := fun x ↦ by
        have hOO : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hO
        have hcomp : O.toEuclideanLin (Oᵀ.toEuclideanLin x) = (O * Oᵀ).toEuclideanLin x := by
          change Matrix.toLpLin 2 2 O (Matrix.toLpLin 2 2 Oᵀ x) = Matrix.toLpLin 2 2 (O * Oᵀ) x
          rw [Matrix.toLpLin_mul 2 2 2 O Oᵀ, LinearMap.comp_apply]
        rw [hcomp, hOO]
        ext i; simp }
  norm_map' := fun x ↦ by
    change ‖O.toEuclideanLin x‖ = ‖x‖
    have hsq : ‖O.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hOO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (O.toEuclideanLin x) =
          O.toEuclideanLin x := by ext i; simp
      have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin O (1 : Matrix (Fin d) (Fin d) ℝ) x
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hOO] at h2
      rw [h1] at h2
      have h3 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by ext i; simp
      rwa [h3] at h2
    nlinarith [norm_nonneg (O.toEuclideanLin x), norm_nonneg x]

/-- **Common radial generator equivalence (Remark 12)**: for any non-zero radial `L¹` random vector
$Z$ in $\mathbb{R}^d$, $p \in (0, 1)$, and positive semidefinite scatter matrices
$\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$, comparing
$X \stackrel{\mathcal{D}}{=} \Sigma^{1/2} Z$ with
$Y \sim p\,\mathcal{L}(\Sigma_1^{1/2} Z) + (1 - p)\,\mathcal{L}(\Sigma_2^{1/2} Z)$,
multivariate convex order, one-dimensional projected convex order, and the directional
square-root inequality remain equivalent. -/
theorem tfae_two_components_common_radial {Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ}
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ_int : Integrable Z ℙ) (hZ_rad : IsRadialRV ℙ Z)
    (hZ_ne : ¬ (Z =ᵐ[ℙ] 0))
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : ProbabilityTheory.HasLaw X ((ℙ.map Z).map (CFC.sqrt Sigma).toEuclideanLin) ℙ₁)
    (hY : ProbabilityTheory.HasLaw Y
      (radialMixture2 p (ℙ.map Z) (CFC.sqrt Sigma₁) (CFC.sqrt Sigma₂)) ℙ₂) :
    List.TFAE [
      ConvexOrderRV ℙ₁ X ℙ₂ Y,
      ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
          p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
            (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫] := by
  have hd : Nonempty (Fin d) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hZ_ne (ae_of_all ℙ fun ω ↦ Subsingleton.elim _ _)
  obtain ⟨j₀⟩ := hd
  have hc₀_pos : 0 < ∫ ω, |(Z ω).ofLp j₀| ∂ℙ :=
    integral_abs_coord_pos_of_radial_ne_zero hZ_int hZ_rad hZ_ne j₀
  have hsqrt_norm : ∀ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
      (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(CFC.sqrt A)ᵀ.toEuclideanLin ξ‖ = Real.sqrt ⟪ξ, A.toEuclideanLin ξ⟫ := by
    intro A hA ξ
    have hsq : ‖(CFC.sqrt A)ᵀ.toEuclideanLin ξ‖ ^ 2 = ⟪ξ, A.toEuclideanLin ξ⟫ := by
      rw [norm_sq_transpose_toEuclideanLin (CFC.sqrt A) ξ, hA.sqrt_mul_transpose_sqrt,
        inner_toEuclideanLin_eq_dotProduct, star_trivial]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hlaw_lin : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (ℙ.map Z).map A.toEuclideanLin = ℙ.map (fun ω ↦ A.toEuclideanLin (Z ω)) := by
    intro A
    exact AEMeasurable.map_map_of_aemeasurable
      A.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hZ_int.aemeasurable
  have hae_lin : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      AEMeasurable (fun ω ↦ A.toEuclideanLin (Z ω)) ℙ := fun A ↦
    A.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable hZ_int.aemeasurable
  tfae_have 1 → 2 := ConvexOrderRV.projectedConvexOrderRV
  tfae_have 2 → 3 := by
    intro hproj ξ
    have hξ_cx := hproj.convexOrderRV_inner ξ
    have hξX_int : Integrable (fun ω ↦ ⟪ξ, X ω⟫) ℙ₁ := hξ_cx.integrable_left
    have hξY_int : Integrable (fun ω ↦ ⟪ξ, Y ω⟫) ℙ₂ := hξ_cx.integrable_right
    have habs_le : ∫ ω, |⟪ξ, X ω⟫| ∂ℙ₁ ≤ ∫ ω, |⟪ξ, Y ω⟫| ∂ℙ₂ := by
      have h14 := (tfae_convexOrderRV_real hξX_int hξY_int).out 1 4
      simpa only [sub_zero] using h14.mp hξ_cx 0
    let gξ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |⟪ξ, x⟫|
    have hgξ_meas : Measurable gξ := by
      dsimp only [gξ]
      fun_prop
    have hint_lin : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        Integrable gξ ((ℙ.map Z).map A.toEuclideanLin) := by
      intro A
      rw [hlaw_lin A]
      have hint_AZ : Integrable (fun ω ↦ gξ (A.toEuclideanLin (Z ω))) ℙ :=
        ((innerSL ℝ ξ).integrable_comp (A.toEuclideanLin.toContinuousLinearMap.integrable_comp
          hZ_int)).abs
      exact (integrable_map_measure hgξ_meas.aestronglyMeasurable (hae_lin A)).mpr hint_AZ
    have hLHS : ∫ ω, |⟪ξ, X ω⟫| ∂ℙ₁ =
        Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ * ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
      change ∫ ω, gξ (X ω) ∂ℙ₁ = _
      rw [← integral_map hX.aemeasurable hgξ_meas.aestronglyMeasurable, hX.map_eq,
        hlaw_lin (CFC.sqrt Sigma),
        integral_map (hae_lin (CFC.sqrt Sigma)) hgξ_meas.aestronglyMeasurable,
        hZ_rad.integral_abs_inner_toEuclideanLin hZ_int (CFC.sqrt Sigma) ξ j₀,
        hsqrt_norm hSigma ξ]
    have hRHS : ∫ ω, |⟪ξ, Y ω⟫| ∂ℙ₂ =
        (p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫) * ∫ ω, |(Z ω).ofLp j₀| ∂ℙ := by
      change ∫ ω, gξ (Y ω) ∂ℙ₂ = _
      rw [← integral_map hY.aemeasurable hgξ_meas.aestronglyMeasurable, hY.map_eq,
        radialMixture2_def, integral_mixture2 ⟨hp.1.le, hp.2.le⟩
          (hint_lin (CFC.sqrt Sigma₁)) (hint_lin (CFC.sqrt Sigma₂)),
        hlaw_lin (CFC.sqrt Sigma₁), hlaw_lin (CFC.sqrt Sigma₂),
        integral_map (hae_lin (CFC.sqrt Sigma₁)) hgξ_meas.aestronglyMeasurable,
        integral_map (hae_lin (CFC.sqrt Sigma₂)) hgξ_meas.aestronglyMeasurable,
        hZ_rad.integral_abs_inner_toEuclideanLin hZ_int (CFC.sqrt Sigma₁) ξ j₀,
        hZ_rad.integral_abs_inner_toEuclideanLin hZ_int (CFC.sqrt Sigma₂) ξ j₀,
        hsqrt_norm hSigma₁ ξ, hsqrt_norm hSigma₂ ξ]
      ring
    rw [hLHS, hRHS] at habs_le
    exact le_of_mul_le_mul_right habs_le hc₀_pos
  tfae_have 3 → 1 := by
    intro hdir
    obtain ⟨O, hO, _, _, hSigma_le⟩ :=
      exists_orthogonal_sqrt_factorization_of_directional_le hp hSigma hSigma₁ hSigma₂ hdir
    let M₁ : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Sigma₁
    let M₂ : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Sigma₂ * O
    let M : Matrix (Fin d) (Fin d) ℝ := p • M₁ + (1 - p) • M₂
    have hM_mul_tr : CFC.sqrt Sigma * (CFC.sqrt Sigma)ᵀ ≤ M * Mᵀ := by
      rwa [hSigma.sqrt_mul_transpose_sqrt]
    have hstep1_raw := hZ_rad.convexOrderRV_of_mul_transpose_le hZ_int hM_mul_tr
    have hidX : ProbabilityTheory.IdentDistrib X
        (fun ω ↦ (CFC.sqrt Sigma).toEuclideanLin (Z ω)) ℙ₁ ℙ := by
      refine ⟨hX.aemeasurable, hae_lin (CFC.sqrt Sigma), ?_⟩
      rw [hX.map_eq, hlaw_lin (CFC.sqrt Sigma)]
    have hid_refl : ProbabilityTheory.IdentDistrib
        (fun ω ↦ M.toEuclideanLin (Z ω)) (fun ω ↦ M.toEuclideanLin (Z ω)) ℙ ℙ :=
      ProbabilityTheory.IdentDistrib.refl (hae_lin M)
    have hstep1 : ConvexOrderRV ℙ₁ X ℙ (fun ω ↦ M.toEuclideanLin (Z ω)) :=
      (IdentDistrib.convexOrderRV_iff hidX hid_refl).mpr hstep1_raw
    let Z₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ M₁.toEuclideanLin (Z ω)
    let Z₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ M₂.toEuclideanLin (Z ω)
    have hZ₁_int : Integrable Z₁ ℙ :=
      M₁.toEuclideanLin.toContinuousLinearMap.integrable_comp hZ_int
    have hZ₂_int : Integrable Z₂ ℙ :=
      M₂.toEuclideanLin.toContinuousLinearMap.integrable_comp hZ_int
    have hZ₂_law : ℙ.map Z₂ = (ℙ.map Z).map (CFC.sqrt Sigma₂).toEuclideanLin := by
      let O_iso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        orthogonalGroupToLinearIsometryEquiv O hO
      have hM₂_comp : Z₂ = (CFC.sqrt Sigma₂).toEuclideanLin ∘ (O_iso ∘ Z) := by
        ext ω i
        change (Matrix.toLpLin 2 2 (CFC.sqrt Sigma₂ * O) (Z ω)).ofLp i =
          (Matrix.toLpLin 2 2 (CFC.sqrt Sigma₂) (Matrix.toLpLin 2 2 O (Z ω))).ofLp i
        rw [Matrix.toLpLin_mul 2 2 2 (CFC.sqrt Sigma₂) O, LinearMap.comp_apply]
      have hOZ_map : ℙ.map (O_iso ∘ Z) = ℙ.map Z := by
        rw [← AEMeasurable.map_map_of_aemeasurable O_iso.continuous.measurable.aemeasurable
          hZ_int.aemeasurable]
        exact (isRadialRV_iff.mp hZ_rad) O_iso
      have hS₂_meas : Measurable (CFC.sqrt Sigma₂).toEuclideanLin :=
        (CFC.sqrt Sigma₂).toEuclideanLin.toContinuousLinearMap.measurable
      rw [hM₂_comp, ← AEMeasurable.map_map_of_aemeasurable hS₂_meas.aemeasurable
        (O_iso.continuous.measurable.comp_aemeasurable hZ_int.aemeasurable), hOZ_map]
    have hY_mix : ProbabilityTheory.HasLaw Y
        (ENNReal.ofReal p • ℙ.map Z₁ + ENNReal.ofReal (1 - p) • ℙ.map Z₂) ℙ₂ := by
      refine ⟨hY.aemeasurable, ?_⟩
      rw [hY.map_eq, radialMixture2_def, ← hlaw_lin M₁, hZ₂_law]
    have hcomb_eq : (fun ω ↦ M.toEuclideanLin (Z ω)) = fun ω ↦ p • Z₁ ω + (1 - p) • Z₂ ω := by
      ext ω i
      simp [M, Z₁, Z₂]
    have hstep2 : ConvexOrderRV ℙ (fun ω ↦ M.toEuclideanLin (Z ω)) ℙ₂ Y := by
      rw [hcomb_eq]
      exact convexOrderRV_convexCombination_le_mixture2 hZ₁_int hZ₂_int ⟨hp.1.le, hp.2.le⟩ hY_mix
    exact hstep1.trans hstep2
  tfae_finish

end SectionThree

/-! ### 4. Concrete non-degenerate anisotropic $2 \times 2$ non-vacuity witness -/

section NonVacuityWitness

/-- Concrete anisotropic positive-definite covariance matrix $\Sigma_1 = \mathrm{diag}(4, 1/4)$. -/
noncomputable def witnessAnisotropicSigma₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(4 : ℝ), (1 / 4 : ℝ)]

/-- Concrete anisotropic positive-definite covariance matrix $\Sigma_2 = \mathrm{diag}(1/4, 4)$. -/
noncomputable def witnessAnisotropicSigma₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 / 4 : ℝ), (4 : ℝ)]

/-- **Non-vacuity witness**: for $p = 1/2$, $\Sigma = I_2$, $\Sigma_1 = \mathrm{diag}(4, 1/4)$, and
$\Sigma_2 = \mathrm{diag}(1/4, 4)$, all three matrices are positive definite, $\Sigma_1$ and
$\Sigma_2$ are incomparable in the Loewner order (`¬ (Sigma₁ ≤ Sigma₂)` and
`¬ (Sigma₂ ≤ Sigma₁)`), and the directional square-root inequality holds on all of
$\mathbb{R}^2$, yielding both `ProjectedConvexOrderRV` and `ConvexOrderRV` between
$\mathcal{N}(0, I_2)$ and
$\frac{1}{2}\mathcal{N}(0, \Sigma_1) + \frac{1}{2}\mathcal{N}(0, \Sigma_2)$. -/
theorem witnessAnisotropic_nonvacuous :
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      witnessAnisotropicSigma₁.PosDef ∧
      witnessAnisotropicSigma₂.PosDef ∧
      ¬ (witnessAnisotropicSigma₁ ≤ witnessAnisotropicSigma₂) ∧
      ¬ (witnessAnisotropicSigma₂ ≤ witnessAnisotropicSigma₁) ∧
      ProjectedConvexOrderRV
        (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) id
        (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) id ∧
      ConvexOrderRV
        (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) id
        (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) id := by
  have hp : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hS₁ : witnessAnisotropicSigma₁.PosDef := by
    rw [witnessAnisotropicSigma₁, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hS₂ : witnessAnisotropicSigma₂.PosDef := by
    rw [witnessAnisotropicSigma₂, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hnot₁₂ : ¬ (witnessAnisotropicSigma₁ ≤ witnessAnisotropicSigma₂) := by
    intro hle
    have h00 := (Matrix.le_iff.mp hle).diag_nonneg (i := (0 : Fin 2))
    simp [witnessAnisotropicSigma₁, witnessAnisotropicSigma₂] at h00
    norm_num at h00
  have hnot₂₁ : ¬ (witnessAnisotropicSigma₂ ≤ witnessAnisotropicSigma₁) := by
    intro hle
    have h11 := (Matrix.le_iff.mp hle).diag_nonneg (i := (1 : Fin 2))
    simp [witnessAnisotropicSigma₁, witnessAnisotropicSigma₂] at h11
    norm_num at h11
  have : IsProbabilityMeasure
      (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) :=
    isProbabilityMeasure_gaussianMixture2 ⟨hp.1.le, hp.2.le⟩ _ _
  have hX : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hY : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂)
      (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hdir : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Real.sqrt ⟪ξ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ξ⟫ ≤
        (1 / 2 : ℝ) * Real.sqrt ⟪ξ, witnessAnisotropicSigma₁.toEuclideanLin ξ⟫ +
          (1 - (1 / 2 : ℝ)) * Real.sqrt ⟪ξ, witnessAnisotropicSigma₂.toEuclideanLin ξ⟫ := by
    intro ξ
    set a : ℝ := ξ.ofLp 0 ^ 2
    set b : ℝ := ξ.ofLp 1 ^ 2
    have ha : 0 ≤ a := sq_nonneg _
    have hb : 0 ≤ b := sq_nonneg _
    have hq0 : ⟪ξ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ξ⟫ = a + b := by
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ξ = ξ := by ext i; simp
      rw [hone, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a, b, Real.norm_eq_abs, sq]
    have hq1 : ⟪ξ, witnessAnisotropicSigma₁.toEuclideanLin ξ⟫ = 4 * a + (1 / 4) * b := by
      simp [a, b, witnessAnisotropicSigma₁, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq]
      ring
    have hq2 : ⟪ξ, witnessAnisotropicSigma₂.toEuclideanLin ξ⟫ = (1 / 4) * a + 4 * b := by
      simp [a, b, witnessAnisotropicSigma₂, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq]
      ring
    rw [hq0, hq1, hq2]
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (4 * a + 1 / 4 * b) +
        (1 - 1 / 2) * Real.sqrt (1 / 4 * a + 4 * b) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hprod_nn : 0 ≤ (4 * a + 1 / 4 * b) * (1 / 4 * a + 4 * b) := by positivity
    have hsqrt_ge : a + b ≤ Real.sqrt ((4 * a + 1 / 4 * b) * (1 / 4 * a + 4 * b)) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a + b)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hsq1 : Real.sqrt (4 * a + 1 / 4 * b) ^ 2 = 4 * a + 1 / 4 * b :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 / 4 * a + 4 * b) ^ 2 = 1 / 4 * a + 4 * b :=
      Real.sq_sqrt (by positivity)
    have hprod_sqrt : Real.sqrt (4 * a + 1 / 4 * b) * Real.sqrt (1 / 4 * a + 4 * b) =
        Real.sqrt ((4 * a + 1 / 4 * b) * (1 / 4 * a + 4 * b)) :=
      (Real.sqrt_mul (by positivity) _).symm
    nlinarith
  have hproj : ProjectedConvexOrderRV
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) id
      (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) id :=
    (projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff hp Matrix.PosDef.one.posSemidef
      hS₁.posSemidef hS₂.posSemidef hX hY).mpr hdir
  have hcx : ConvexOrderRV
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) id
      (gaussianMixture2 (1 / 2) witnessAnisotropicSigma₁ witnessAnisotropicSigma₂) id :=
    (dimension_two_normalised hp hS₁ hS₂ hX hY).mp hproj
  exact ⟨hp, Matrix.PosDef.one, hS₁, hS₂, hnot₁₂, hnot₂₁, hproj, hcx⟩

end NonVacuityWitness

end Papers.arxiv_2610_07404
