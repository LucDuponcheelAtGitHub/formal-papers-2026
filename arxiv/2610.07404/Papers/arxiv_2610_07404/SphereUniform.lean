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

public import Papers.arxiv_2610_07404.ProjectedOrders
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Uniform Distribution on the Unit Sphere and First-Coordinate Beta Laws

This module formalizes the spherical uniform measure and its marginal Beta laws used in
Section 2.3 of Olivier Guéant, *Convex Order Beyond Dimension One: Projection Tests,
Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`):

1. **Canonical uniform distribution on $\mathbb{S}^{d-1}$**: `uniformSphereMeasure d` on
   `EuclideanSpace ℝ (Fin d)` for $d \ge 1$, constructed by radially normalizing the standard
   Gaussian measure `stdGaussian (EuclideanSpace ℝ (Fin d))`, together with probability-measure,
   unit-sphere support, orthogonal-invariance (`IsRadialMeasure`), and normalized spherical
   surface-measure (`volume.toSphere`) identifications, as well as the first-coordinate law
   `firstCoordSphereLaw`.
2. **Gamma-to-Beta ratio theorem**: `gammaMeasure_div_add_eq_betaMeasure`, showing that
   $X / (X + Y) \sim \mathrm{Beta}(a, b)$ for independent $X \sim \mathrm{Gamma}(a, r)$ and
   $Y \sim \mathrm{Gamma}(b, r)$.
3. **Angular Beta laws (Remark 8)**: `firstCoordSphereLaw_map_sq` ($V_d^2 \sim \mathrm{Beta}(1/2,
   (d-1)/2)$) and explicit Lebesgue densities for $V_d$, $|V_d|$, $V_2$, and $|V_2|$.
4. **Dimension-reduction factorization (Lemma 5)**: `firstCoordSphereLaw_abs_factorization`,
   showing $|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ for $d > 2$ with $B_d \ge 0$ independent of
   $V_2$ and $B_d^2 \sim \mathrm{Beta}(1, (d-2)/2)$.

## Main declarations

* `Papers.«arxiv-2610.07404».uniformSphereMeasure`: canonical uniform probability measure on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` for $d \ge 1$.
* `Papers.«arxiv-2610.07404».uniformSphereMeasure_eq_inv_mul_toSphere`: identification with
  normalized spherical surface measure `(volume.toSphere univ)⁻¹ • volume.toSphere`.
* `Papers.«arxiv-2610.07404».firstCoordSphereLaw`: distribution of the first coordinate
  $V_d = e_1' U_d$ of a uniform unit vector $U_d$.
* `Papers.«arxiv-2610.07404».gammaMeasure_div_add_eq_betaMeasure`: ratio identity for independent
  Gamma laws with common rate parameter.
* `Papers.«arxiv-2610.07404».firstCoordSphereLaw_map_sq`,
  `Papers.«arxiv-2610.07404».firstCoordSphereLaw_density`,
  `Papers.«arxiv-2610.07404».firstCoordSphereLaw_abs_density`,
  `Papers.«arxiv-2610.07404».firstCoordSphereLaw_two_density`,
  `Papers.«arxiv-2610.07404».firstCoordSphereLaw_abs_two_density`: Beta square law and explicit
  angular densities of $V_d$ and $|V_d|$ (Remark 8).
* `Papers.«arxiv-2610.07404».firstCoordSphereLaw_abs_factorization`: multiplicative
  dimension-reduction factorization $|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ for $d > 2$
  (Lemma 5).

## Source correspondence

* Section 2.3.1, Remark 8: `uniformSphereMeasure`,
  `firstCoordSphereLaw`, `gammaMeasure_div_add_eq_betaMeasure`, `firstCoordSphereLaw_map_sq`,
  `firstCoordSphereLaw_density`, `firstCoordSphereLaw_abs_density`,
  `firstCoordSphereLaw_two_density`, `firstCoordSphereLaw_abs_two_density`.
* Section 2.3.3, Lemma 5: `firstCoordSphereLaw_abs_factorization`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Canonical uniform measure on the unit sphere and first-coordinate law -/

section UniformSphere

/-- **Canonical uniform probability measure on the unit sphere**
$\mathbb{S}^{d-1} \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for $d \ge 1$, constructed
as the pushforward of `stdGaussian (EuclideanSpace ℝ (Fin d))` under radial normalization
$z \mapsto \|z\|^{-1} z$, and `0` for $d = 0$. -/
def uniformSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if 1 ≤ d then
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖⁻¹ • z)
  else 0

/-- Definitional unfolding of `uniformSphereMeasure`. -/
lemma uniformSphereMeasure_def (d : ℕ) :
    uniformSphereMeasure d =
      if 1 ≤ d then
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖⁻¹ • z)
      else 0 := by rfl

/-- In dimension zero, `uniformSphereMeasure 0` is the zero measure. -/
@[simp]
lemma uniformSphereMeasure_zero : uniformSphereMeasure 0 = 0 := by
  simp [uniformSphereMeasure_def]

/-- For `1 ≤ d`, `uniformSphereMeasure d` is the normalized standard Gaussian pushforward. -/
lemma uniformSphereMeasure_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    uniformSphereMeasure d =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖⁻¹ • z) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hd)

private lemma measurable_radialNormalize (d : ℕ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖⁻¹ • z) :=
  continuous_norm.measurable.inv.smul measurable_id

/-- For `1 ≤ d`, `uniformSphereMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (uniformSphereMeasure d) := by
  rw [uniformSphereMeasure_of_one_le hd]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_radialNormalize d).aemeasurable).mpr
    inferInstance

private lemma stdGaussian_coord_eq_zero {d : ℕ} (i : Fin d) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
      {z : EuclideanSpace ℝ (Fin d) | z.ofLp i = 0} = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | z.ofLp i = 0} :=
    (isClosed_eq hcont continuous_const).measurableSet
  rw [withDensity_apply _ hm]
  suffices hvol : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {z : EuclideanSpace ℝ (Fin d) | z.ofLp i = 0} = 0 by
    exact setLIntegral_measure_zero _ _ hvol
  have hpi : (volume : Measure (Fin d → ℝ)) ((Function.eval i) ⁻¹' {(0 : ℝ)}) = 0 := by
    have heq : ((Function.eval i) ⁻¹' {(0 : ℝ)} : Set (Fin d → ℝ)) =
        Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i {(0 : ℝ)}) := by
      ext x
      simp only [Set.mem_preimage, Function.eval, Set.mem_singleton_iff, Set.mem_univ_pi]
      refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
      by_cases hji : j = i
      · subst hji; simp [h]
      · simp [hji]
    rw [heq, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hm.nullMeasurableSet]
  exact hpi

private lemma ae_ne_zero_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)), z ≠ 0 := by
  simp only [ae_iff, ne_eq, not_not]
  have hsub : {(0 : EuclideanSpace ℝ (Fin d))} ⊆
      {z : EuclideanSpace ℝ (Fin d) | z.ofLp ⟨0, hd⟩ = 0} := by
    intro z hz
    simp [Set.mem_singleton_iff.mp hz]
  exact measure_mono_null hsub (stdGaussian_coord_eq_zero ⟨0, hd⟩)

/-- For `1 ≤ d`, `uniformSphereMeasure d` is supported on the unit sphere `Metric.sphere 0 1`. -/
theorem ae_mem_sphere_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ u ∂uniformSphereMeasure d, u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [uniformSphereMeasure_of_one_le hd,
    ae_map_iff (p := (· ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (measurable_radialNormalize d).aemeasurable Metric.isClosed_sphere.measurableSet]
  filter_upwards [ae_ne_zero_stdGaussian hd] with z hz
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]

/-- For `1 ≤ d`, almost every vector under `uniformSphereMeasure d` has Euclidean norm `1`. -/
theorem ae_norm_eq_one_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ u ∂uniformSphereMeasure d, ‖u‖ = 1 := by
  filter_upwards [ae_mem_sphere_uniformSphereMeasure hd] with u hu
  simpa [Metric.mem_sphere] using hu

/-- `uniformSphereMeasure d` is orthogonally invariant (`IsRadialMeasure`) in every dimension. -/
theorem isRadialMeasure_uniformSphereMeasure (d : ℕ) :
    IsRadialMeasure (uniformSphereMeasure d) := by
  rw [isRadialMeasure_iff]
  intro O
  by_cases hd : 1 ≤ d
  · rw [uniformSphereMeasure_of_one_le hd,
      Measure.map_map O.continuous.measurable (measurable_radialNormalize d)]
    have hcomm : (⇑O ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖⁻¹ • z) =
        ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖⁻¹ • z) ∘ ⇑O) := by
      ext z
      simp [O.map_smul, O.norm_map]
    rw [hcomm, ← Measure.map_map (measurable_radialNormalize d) O.continuous.measurable,
      isRadialMeasure_iff.mp (isRadialMeasure_stdGaussian (EuclideanSpace ℝ (Fin d))) O]
  · have hd0 : d = 0 := by omega
    subst hd0
    simp

/-- For `1 ≤ d`, `uniformSphereMeasure d` coincides with the pushforward of normalized spherical
surface measure `((volume.toSphere univ)⁻¹ • volume.toSphere)` onto `EuclideanSpace ℝ (Fin d)`. -/
theorem uniformSphereMeasure_eq_inv_mul_toSphere {d : ℕ} (hd : 1 ≤ d) :
    uniformSphereMeasure d =
      ((((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).map Subtype.val) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), 0, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ (x.ofLp : Fin d → ℝ) ⟨0, hd⟩) h
      simp at h0⟩⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))
  have hg_meas : Measurable g := by unfold g; fun_prop
  let radialWeight : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) *
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2))
  have hrw_meas : Measurable radialWeight := by unfold radialWeight; fun_prop
  let radInt : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), radialWeight r
  have hformula : ∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s →
      uniformSphereMeasure d s =
        radInt * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map Subtype.val) s := by
    intro s hs
    have hind_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ s.indicator 1 (‖z‖⁻¹ • z)) :=
      ((measurable_one (α := ℝ≥0∞)).indicator hs).comp (measurable_radialNormalize d)
    have h1 : uniformSphereMeasure d s =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), s.indicator 1 (‖z‖⁻¹ • z)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [uniformSphereMeasure_of_one_le hd, ← lintegral_indicator_one hs,
        lintegral_map (measurable_one.indicator hs) (measurable_radialNormalize d)]
    have h2 : ∫⁻ z : EuclideanSpace ℝ (Fin d), s.indicator 1 (‖z‖⁻¹ • z)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), g z * s.indicator 1 (‖z‖⁻¹ • z) ∂volume := by
      rw [TauCeti.Probability.stdGaussian_eq_withDensity]
      simp only [Fintype.card_fin]
      exact lintegral_withDensity_eq_lintegral_mul volume hg_meas hind_meas
    have h3 : ∫⁻ z : EuclideanSpace ℝ (Fin d), g z * s.indicator 1 (‖z‖⁻¹ • z) ∂volume =
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ r in Ioi (0 : ℝ), radialWeight r * s.indicator 1 (u : EuclideanSpace ℝ (Fin d)))
            ∂volume.toSphere := by
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (f := fun z ↦ g z * s.indicator 1 (‖z‖⁻¹ • z)) (hg_meas.mul hind_meas)]
      refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hrpos : 0 < r := hr
      have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hrpos.le]
      have hdir : ‖r • (u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (u : EuclideanSpace ℝ (Fin d))) =
          (u : EuclideanSpace ℝ (Fin d)) := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
      rw [hdir]
      simp only [g, radialWeight, hnorm, mul_assoc]
    have h4 : (∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ r in Ioi (0 : ℝ), radialWeight r * s.indicator 1 (u : EuclideanSpace ℝ (Fin d)))
            ∂volume.toSphere) =
        radInt * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map Subtype.val) s := by
      have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ r in Ioi (0 : ℝ), radialWeight r * s.indicator 1 (u : EuclideanSpace ℝ (Fin d))) =
            radInt * s.indicator 1 (u : EuclideanSpace ℝ (Fin d)) := fun u ↦
        lintegral_mul_const _ hrw_meas
      simp_rw [hinner]
      rw [lintegral_const_mul
        (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          s.indicator 1 (u : EuclideanSpace ℝ (Fin d)))
        radInt (((measurable_one (α := ℝ≥0∞)).indicator hs).comp measurable_subtype_coe),
        ← lintegral_indicator_one hs,
        lintegral_map ((measurable_one (α := ℝ≥0∞)).indicator hs) measurable_subtype_coe]
    rw [h1, h2, h3, h4]
  have huniv : (1 : ℝ≥0∞) =
      radInt * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ := by
    have := isProbabilityMeasure_uniformSphereMeasure hd
    have h := hformula MeasurableSet.univ
    have hsub : Measurable (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) :=
      measurable_subtype_coe
    rw [measure_univ, Measure.map_apply hsub MeasurableSet.univ, Set.preimage_univ] at h
    exact h
  have hsp_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hsp_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  have hrad : radInt = ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹ := by
    calc radInt = radInt * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hsp_ne_zero hsp_ne_top, mul_one]
      _ = (radInt * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ) *
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹ := by rw [mul_assoc]
      _ = ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹ := by
          rw [← huniv, one_mul]
  ext s hs
  rw [hformula hs, hrad, Measure.map_smul, smul_apply, smul_eq_mul]
  exact measurable_subtype_coe.aemeasurable

/-- **First-coordinate law $V_d = e_1' U_d$** of a random vector $U_d$ uniformly distributed on the
unit sphere $\mathbb{S}^{d-1}$ for $d \ge 1$. -/
def firstCoordSphereLaw (d : ℕ) (hd : 1 ≤ d) : Measure ℝ :=
  (uniformSphereMeasure d).map
    (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨0, hd⟩)

/-- Definitional unfolding of `firstCoordSphereLaw`. -/
lemma firstCoordSphereLaw_def (d : ℕ) (hd : 1 ≤ d) :
    firstCoordSphereLaw d hd =
      (uniformSphereMeasure d).map
        (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨0, hd⟩) := by rfl

private lemma measurable_firstCoord {d : ℕ} (hd : 1 ≤ d) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨0, hd⟩) :=
  ((continuous_apply (⟨0, hd⟩ : Fin d)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable

/-- `firstCoordSphereLaw d hd` is a probability measure for `1 ≤ d`. -/
theorem isProbabilityMeasure_firstCoordSphereLaw {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (firstCoordSphereLaw d hd) := by
  have := isProbabilityMeasure_uniformSphereMeasure hd
  rw [firstCoordSphereLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_firstCoord hd).aemeasurable).mpr
    inferInstance

/-- `firstCoordSphereLaw d hd` is origin-symmetric (`IsSymmetricMeasure`) for `1 ≤ d`. -/
theorem isSymmetricMeasure_firstCoordSphereLaw {d : ℕ} (hd : 1 ≤ d) :
    IsSymmetricMeasure (firstCoordSphereLaw d hd) := by
  rw [isSymmetricMeasure_iff, firstCoordSphereLaw_def,
    Measure.map_map continuous_neg.measurable (measurable_firstCoord hd)]
  have hcomp :
      ((fun x : ℝ ↦ -x) ∘ fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨0, hd⟩) =
        ((fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨0, hd⟩) ∘
          ⇑(LinearIsometryEquiv.neg ℝ :
            EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) := by
    ext u
    simp
  rw [hcomp, ← Measure.map_map (measurable_firstCoord hd)
    (LinearIsometryEquiv.neg ℝ).continuous.measurable,
    isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d)
      (LinearIsometryEquiv.neg ℝ)]

/-- For `2 ≤ d`, almost every sample `v` from `firstCoordSphereLaw d _` satisfies `|v| < 1`. -/
theorem ae_abs_lt_one_firstCoordSphereLaw {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ v ∂firstCoordSphereLaw d (by omega), |v| < 1 := by
  have hd1 : 1 ≤ d := by omega
  rw [firstCoordSphereLaw_def,
    ae_map_iff (p := fun v : ℝ ↦ |v| < 1) (measurable_firstCoord hd1).aemeasurable
      (isOpen_lt continuous_abs continuous_const).measurableSet]
  have hcont1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp : Fin d → ℝ) ⟨1, hd⟩) :=
    (continuous_apply (⟨1, hd⟩ : Fin d)).comp (PiLp.continuous_ofLp 2 _)
  have hae2 : ∀ᵐ u ∂uniformSphereMeasure d, (u.ofLp : Fin d → ℝ) ⟨1, hd⟩ ≠ 0 := by
    rw [uniformSphereMeasure_of_one_le hd1,
      ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp : Fin d → ℝ) ⟨1, hd⟩ ≠ 0)
        (measurable_radialNormalize d).aemeasurable
        (isClosed_eq hcont1 continuous_const).measurableSet.compl]
    filter_upwards [ae_ne_zero_stdGaussian hd1,
      (ae_iff.mpr (by simpa [ne_eq, not_not] using stdGaussian_coord_eq_zero ⟨1, hd⟩) :
        ∀ᵐ z ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)),
          (z.ofLp : Fin d → ℝ) ⟨1, hd⟩ ≠ 0)] with z hz0 hz1
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    simp [PiLp.smul_apply, smul_eq_mul, inv_ne_zero hnorm, hz1]
  filter_upwards [ae_norm_eq_one_uniformSphereMeasure hd1, hae2] with u hu h1
  have hsum : ∑ i : Fin d, (u.ofLp i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have h01 : (⟨0, hd1⟩ : Fin d) ≠ ⟨1, hd⟩ := by simp [Fin.ext_iff]
  have hle : (u.ofLp ⟨0, hd1⟩) ^ 2 + (u.ofLp ⟨1, hd⟩) ^ 2 ≤ ∑ i : Fin d, (u.ofLp i) ^ 2 := by
    have hsub : ({⟨0, hd1⟩, ⟨1, hd⟩} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    calc (u.ofLp ⟨0, hd1⟩) ^ 2 + (u.ofLp ⟨1, hd⟩) ^ 2
        = ∑ i ∈ ({⟨0, hd1⟩, ⟨1, hd⟩} : Finset (Fin d)), (u.ofLp i) ^ 2 := by
            rw [Finset.sum_pair h01]
      _ ≤ ∑ i : Fin d, (u.ofLp i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg _
  have hsq_lt : (u.ofLp ⟨0, hd1⟩) ^ 2 < 1 := by
    have hpos : 0 < (u.ofLp ⟨1, hd⟩) ^ 2 := sq_pos_of_ne_zero h1
    linarith
  nlinarith [sq_abs (u.ofLp ⟨0, hd1⟩), abs_nonneg (u.ofLp ⟨0, hd1⟩)]

/-- For `2 ≤ d`, almost every sample `v` from `firstCoordSphereLaw d _` satisfies `0 < |v|`. -/
theorem ae_abs_pos_firstCoordSphereLaw {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ v ∂firstCoordSphereLaw d (by omega), 0 < |v| := by
  have hd1 : 1 ≤ d := by omega
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp : Fin d → ℝ) ⟨0, hd1⟩) :=
    (continuous_apply (⟨0, hd1⟩ : Fin d)).comp (PiLp.continuous_ofLp 2 _)
  rw [firstCoordSphereLaw_def,
    ae_map_iff (p := fun v : ℝ ↦ 0 < |v|) (measurable_firstCoord hd1).aemeasurable
      (isOpen_lt continuous_const continuous_abs).measurableSet]
  rw [uniformSphereMeasure_of_one_le hd1,
    ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ 0 < |(u.ofLp : Fin d → ℝ) ⟨0, hd1⟩|)
      (measurable_radialNormalize d).aemeasurable
      (isOpen_lt continuous_const (continuous_abs.comp hcont0)).measurableSet]
  filter_upwards [ae_ne_zero_stdGaussian hd1,
    (ae_iff.mpr (by simpa [ne_eq, not_not] using stdGaussian_coord_eq_zero ⟨0, hd1⟩) :
      ∀ᵐ z ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)),
        (z.ofLp : Fin d → ℝ) ⟨0, hd1⟩ ≠ 0)] with z hz0 hz_coord
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz0)) (abs_pos.mpr hz_coord)

end UniformSphere

/-! ### 2. Gamma-to-Beta ratio theorem -/

section GammaToBeta

private lemma mul_gammaPDFReal_mul_gammaPDFReal_eq {a b r s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    s * (ProbabilityTheory.gammaPDFReal a r (s * t) *
        ProbabilityTheory.gammaPDFReal b r (s * (1 - t))) =
      ProbabilityTheory.gammaPDFReal (a + b) r s * ProbabilityTheory.betaPDFReal a b t := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mul_nonneg hs.le ht.1.le),
    TauCeti.Probability.gammaPDFReal_of_nonneg (mul_nonneg hs.le ht1.le),
    TauCeti.Probability.gammaPDFReal_of_nonneg hs.le,
    ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht.1, ht.2⟩),
    ProbabilityTheory.beta, Real.mul_rpow hs.le ht.1.le, Real.mul_rpow hs.le ht1.le,
    Real.rpow_sub_one hs.ne' a, Real.rpow_sub_one hs.ne' b,
    Real.rpow_sub_one hs.ne' (a + b), Real.rpow_add hs a b, Real.rpow_add hr a b]
  have hexp : Real.exp (-(r * (s * t))) * Real.exp (-(r * (s * (1 - t)))) =
      Real.exp (-(r * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hs0 : s ≠ 0 := hs.ne'
  calc s * ((r ^ a / Real.Gamma a * (s ^ a / s * t ^ (a - 1)) * Real.exp (-(r * (s * t)))) *
          (r ^ b / Real.Gamma b * (s ^ b / s * (1 - t) ^ (b - 1)) *
            Real.exp (-(r * (s * (1 - t))))))
      = (s / s) * (Real.exp (-(r * (s * t))) * Real.exp (-(r * (s * (1 - t))))) *
          (r ^ a * r ^ b) * (s ^ a * s ^ b / s) *
          (t ^ (a - 1) * (1 - t) ^ (b - 1)) / (Real.Gamma a * Real.Gamma b) := by ring
    _ = 1 * Real.exp (-(r * s)) * (r ^ a * r ^ b) * (s ^ a * s ^ b / s) *
          (t ^ (a - 1) * (1 - t) ^ (b - 1)) / (Real.Gamma a * Real.Gamma b) := by
          rw [div_self hs0, hexp]
    _ = r ^ a * r ^ b / Real.Gamma (a + b) * (s ^ a * s ^ b / s) * Real.exp (-(r * s)) *
          (1 / (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
            t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
          field_simp [hGa, hGb, hGab]

/-- **Gamma-to-Beta ratio identity**: if `X ~ Gamma(a, r)` and `Y ~ Gamma(b, r)` are independent
with `a, b, r > 0`, then `X / (X + Y) ~ Beta(a, b)`. -/
theorem gammaMeasure_div_add_eq_betaMeasure {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((ProbabilityTheory.gammaMeasure a r).prod (ProbabilityTheory.gammaMeasure b r)).map
        (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) =
      ProbabilityTheory.betaMeasure a b := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 * q.2, q.1 * (1 - q.2))
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod measurableSet_Ioo
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun q ↦
    (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((1 - q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ - q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf' : ∀ q : ℝ × ℝ, HasFDerivAt φ (f' q) q := fun q ↦ by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have hm := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
      rw [add_comm] at hm
      exact hm
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2))
        ((1 - q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ - q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have hsub := (hasFDerivAt_const (1 : ℝ) q).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
      have hm := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul hsub
      convert hm using 1
      ext <;> simp [sub_eq_add_neg, add_comm]
    exact HasFDerivAt.prodMk h1 h2
  have hdet : ∀ q : ℝ × ℝ, (f' q).det = -q.1 := fun q ↦ by
    rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
    simp [f']
    ring
  have himage : φ '' D = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, y⟩
    simp only [D, φ, mem_image, mem_prod, mem_Ioi, mem_Ioo, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht0, ht1⟩, rfl, rfl⟩
      exact ⟨mul_pos hs ht0, mul_pos hs (sub_pos.mpr ht1)⟩
    · rintro ⟨hx, hy⟩
      have hxy : 0 < x + y := add_pos hx hy
      refine ⟨(x + y, x / (x + y)),
        ⟨hxy, div_pos hx hxy, (div_lt_one hxy).mpr (by linarith)⟩, ?_, ?_⟩
      · exact mul_div_cancel₀ x hxy.ne'
      · rw [one_sub_div hxy.ne', mul_div_cancel₀ _ hxy.ne', add_sub_cancel_left]
  have hinj : InjOn φ D := by
    rintro ⟨s₁, t₁⟩ ⟨hs₁, _⟩ ⟨s₂, t₂⟩ ⟨hs₂, _⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have hs : s₁ = s₂ := by linarith [h.1, h.2]
    subst hs
    exact Prod.ext rfl (mul_left_cancel₀ (mem_Ioi.mp hs₁).ne' h.1)
  have hmeas_div : Measurable (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) :=
    measurable_fst.div (measurable_fst.add measurable_snd)
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [← Module.Basis.addHaar_finTwoProd]
    exact inferInstance
  ext A hA
  have hindA : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) :=
    (measurable_one (α := ℝ≥0∞)).indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map hindA hmeas_div]
  have hprod_eq :
      (∫⁻ p : ℝ × ℝ, A.indicator 1 (p.1 / (p.1 + p.2))
        ∂((ProbabilityTheory.gammaMeasure a r).prod (ProbabilityTheory.gammaMeasure b r))) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        (ProbabilityTheory.gammaPDF a r p.1 * ProbabilityTheory.gammaPDF b r p.2) *
          A.indicator 1 (p.1 / (p.1 + p.2)) ∂volume := by
    rw [lintegral_prod (f := fun p : ℝ × ℝ ↦ A.indicator 1 (p.1 / (p.1 + p.2)))
        (hindA.comp hmeas_div).aemeasurable,
      TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r,
      lintegral_withDensity_eq_lintegral_mul
        (g := fun x ↦ ∫⁻ y : ℝ, A.indicator 1 (x / (x + y)) ∂ProbabilityTheory.gammaMeasure b r)
        (volume.restrict (Ioi (0 : ℝ))) (TauCeti.Probability.measurable_gammaPDF a r)
        (Measurable.lintegral_prod_right' (hindA.comp hmeas_div))]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ, A.indicator 1 (x / (x + y)) ∂ProbabilityTheory.gammaMeasure b r) =
          ∫⁻ y in Ioi (0 : ℝ),
            ProbabilityTheory.gammaPDF b r y * A.indicator 1 (x / (x + y)) := fun x ↦ by
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi b r,
        lintegral_withDensity_eq_lintegral_mul
          (g := fun y ↦ A.indicator 1 (x / (x + y)))
          (volume.restrict (Ioi (0 : ℝ))) (TauCeti.Probability.measurable_gammaPDF b r)
          (hindA.comp (measurable_const.div (measurable_const.add measurable_id)))]
      rfl
    have hstep1 :
        (∫⁻ x : ℝ, (ProbabilityTheory.gammaPDF a r *
            fun x' ↦ ∫⁻ y : ℝ, A.indicator 1 (x' / (x' + y)) ∂ProbabilityTheory.gammaMeasure b r) x
          ∂volume.restrict (Ioi (0 : ℝ))) =
        ∫⁻ x in Ioi (0 : ℝ),
          ∫⁻ y in Ioi (0 : ℝ),
            (ProbabilityTheory.gammaPDF a r x * ProbabilityTheory.gammaPDF b r y) *
              A.indicator 1 (x / (x + y)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [Pi.mul_apply]
      rw [hinner x]
      have hg_meas : Measurable (fun y ↦ ProbabilityTheory.gammaPDF b r y *
          A.indicator 1 (x / (x + y))) :=
        (TauCeti.Probability.measurable_gammaPDF b r).mul
          (hindA.comp (measurable_const.div (measurable_const.add measurable_id)))
      rw [← lintegral_const_mul (ProbabilityTheory.gammaPDF a r x) hg_meas]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [mul_assoc]
    have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    have hf_prod : Measurable (fun p : ℝ × ℝ ↦
        (ProbabilityTheory.gammaPDF a r p.1 * ProbabilityTheory.gammaPDF b r p.2) *
          A.indicator 1 (p.1 / (p.1 + p.2))) :=
      (((TauCeti.Probability.measurable_gammaPDF a r).comp measurable_fst).mul
        ((TauCeti.Probability.measurable_gammaPDF b r).comp measurable_snd)).mul
        (hindA.comp hmeas_div)
    rw [hstep1, hvol, ← Measure.prod_restrict, lintegral_prod _ hf_prod.aemeasurable]
  rw [hprod_eq, ← himage,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
      hD_meas (fun q _ ↦ (hf' q).hasFDerivWithinAt) hinj]
  have hcongr : ∀ q ∈ D,
      ENNReal.ofReal |(f' q).det| *
          ((ProbabilityTheory.gammaPDF a r (φ q).1 *
            ProbabilityTheory.gammaPDF b r (φ q).2) *
            A.indicator 1 ((φ q).1 / ((φ q).1 + (φ q).2))) =
        ProbabilityTheory.gammaPDF (a + b) r q.1 *
          (ProbabilityTheory.betaPDF a b q.2 * A.indicator 1 q.2) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hspos : 0 < s := hs
    have hdiv : (s * t) / (s * t + s * (1 - t)) = t := by
      have hsum : s * t + s * (1 - t) = s := by ring
      rw [hsum, mul_div_cancel_left₀ t hspos.ne']
    rw [hdet (s, t), abs_neg, abs_of_pos hspos]
    dsimp only [φ]
    rw [hdiv, ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDF,
      ProbabilityTheory.gammaPDF, ProbabilityTheory.betaPDF,
      ← mul_assoc (ENNReal.ofReal s),
      ← ENNReal.ofReal_mul (ProbabilityTheory.gammaPDFReal_nonneg ha hr _),
      ← ENNReal.ofReal_mul hspos.le,
      mul_gammaPDFReal_mul_gammaPDFReal_eq ha hb hr hspos ht,
      ENNReal.ofReal_mul (ProbabilityTheory.gammaPDFReal_nonneg (add_pos ha hb) hr s),
      mul_assoc]
  rw [setLIntegral_congr_fun hD_meas hcongr]
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have hbeta_meas : Measurable (ProbabilityTheory.betaPDF a b) :=
    (ProbabilityTheory.measurable_betaPDFReal a b).ennreal_ofReal
  have hprod2_meas : Measurable (fun q : ℝ × ℝ ↦
      ProbabilityTheory.gammaPDF (a + b) r q.1 *
        (ProbabilityTheory.betaPDF a b q.2 * A.indicator 1 q.2)) :=
    ((TauCeti.Probability.measurable_gammaPDF (a + b) r).comp measurable_fst).mul
      ((hbeta_meas.comp measurable_snd).mul (hindA.comp measurable_snd))
  dsimp only [D]
  rw [hvol, ← Measure.prod_restrict, lintegral_prod _ hprod2_meas.aemeasurable]
  have hinner2 : ∀ s : ℝ,
      (∫⁻ t in Ioo (0 : ℝ) 1,
        ProbabilityTheory.gammaPDF (a + b) r s *
          (ProbabilityTheory.betaPDF a b t * A.indicator 1 t)) =
      ProbabilityTheory.gammaPDF (a + b) r s *
        (∫⁻ t in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDF a b t * A.indicator 1 t) := fun s ↦
    lintegral_const_mul _ (hbeta_meas.mul hindA)
  simp_rw [hinner2]
  rw [lintegral_mul_const _ (TauCeti.Probability.measurable_gammaPDF (a + b) r)]
  have hgamma_tot : (∫⁻ s in Ioi (0 : ℝ), ProbabilityTheory.gammaPDF (a + b) r s) = 1 := by
    have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
    have hmul : (∫⁻ s in Ioi (0 : ℝ), ProbabilityTheory.gammaPDF (a + b) r s) =
        ∫⁻ s in Ioi (0 : ℝ), (ProbabilityTheory.gammaPDF (a + b) r * (1 : ℝ → ℝ≥0∞)) s := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp
    rw [hmul, ← lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
      (TauCeti.Probability.measurable_gammaPDF (a + b) r) measurable_one,
      ← TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (a + b) r]
    simp
  have hbeta_part :
      (∫⁻ t in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDF a b t * A.indicator 1 t) =
        ProbabilityTheory.betaMeasure a b A := by
    have hmul : (∫⁻ t in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDF a b t * A.indicator 1 t) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ((ProbabilityTheory.betaPDF a b : ℝ → ℝ≥0∞) * A.indicator (1 : ℝ → ℝ≥0∞)) t := rfl
    rw [hmul, ← lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo (0 : ℝ) 1))
      hbeta_meas hindA,
      ← TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b,
      lintegral_indicator_one hA]
  rw [hgamma_tot, one_mul, hbeta_part]
  exact (lintegral_indicator_one hA).symm

end GammaToBeta

/-! ### 3. Angular Beta laws and densities (Remark 8) -/

section AngularBeta

/-- **Remark 8, square law**: for `2 ≤ d`, the square $V_d^2$ of the
first coordinate of a uniform point on $\mathbb{S}^{d-1}$ has law `Beta(1/2, (d - 1)/2)`. -/
theorem firstCoordSphereLaw_map_sq {d : ℕ} (hd : 2 ≤ d) :
    (firstCoordSphereLaw d (by omega)).map (fun v ↦ v ^ 2) =
      ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  have hd1 : 1 ≤ d := by omega
  let ℙ_pi : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure ℙ_pi := Measure.pi.instIsProbabilityMeasure _
  let i₀ : Fin d := ⟨0, hd1⟩
  let T : Finset (Fin d) := Finset.univ.erase i₀
  have hgauss_eq :
      (firstCoordSphereLaw d hd1).map (fun v ↦ v ^ 2) =
        ℙ_pi.map (fun x : Fin d → ℝ ↦
          (x i₀) ^ 2 / ((x i₀) ^ 2 + ∑ i ∈ T, (x i) ^ 2)) := by
    rw [firstCoordSphereLaw_def, uniformSphereMeasure_of_one_le hd1,
      Measure.map_map (by fun_prop) (measurable_firstCoord hd1),
      Measure.map_map (by fun_prop) (measurable_radialNormalize d),
      ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis
        (EuclideanSpace.basisFun (Fin d) ℝ),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
    have hvec : ∑ i : Fin d, x i • EuclideanSpace.basisFun (Fin d) ℝ i = WithLp.toLp 2 x := by
      ext j
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hvec]
    have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = (x i₀) ^ 2 + ∑ i ∈ T, (x i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.add_sum_erase Finset.univ (fun i ↦ (x i) ^ 2) (Finset.mem_univ i₀)).symm
    calc (‖WithLp.toLp 2 x‖⁻¹ * x i₀) ^ 2
        = (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * (x i₀) ^ 2 := by ring
      _ = (x i₀) ^ 2 / ‖WithLp.toLp 2 x‖ ^ 2 := by rw [div_eq_inv_mul]
      _ = (x i₀) ^ 2 / ((x i₀) ^ 2 + ∑ i ∈ T, (x i) ^ 2) := by rw [hnorm_sq]
  have hindep_sq : ProbabilityTheory.iIndepFun (fun i (x : Fin d → ℝ) ↦ (x i) ^ 2) ℙ_pi :=
    (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ t ↦ t ^ 2) (fun _ ↦ by fun_prop)
  have hindep_pair :
      ProbabilityTheory.IndepFun (fun x : Fin d → ℝ ↦ (x i₀) ^ 2)
        (fun x : Fin d → ℝ ↦ ∑ i ∈ T, (x i) ^ 2) ℙ_pi := by
    have hdisj : Disjoint ({i₀} : Finset (Fin d)) T :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)
    have hfin := hindep_sq.indepFun_finset {i₀} T hdisj (fun _ ↦ by fun_prop)
    have h1 : (fun x : Fin d → ℝ ↦ (x i₀) ^ 2) =
        (fun f : ({i₀} : Finset (Fin d)) → ℝ ↦ ∑ i : ({i₀} : Finset (Fin d)), f i) ∘
          (fun x (i : ({i₀} : Finset (Fin d))) ↦ (x i.1) ^ 2) := by
      ext x
      simp
    have h2 : (fun x : Fin d → ℝ ↦ ∑ i ∈ T, (x i) ^ 2) =
        (fun f : T → ℝ ↦ ∑ i : T, f i) ∘ (fun x (i : T) ↦ (x i.1) ^ 2) := by
      ext x
      exact (Finset.sum_coe_sort T (fun i ↦ (x i) ^ 2)).symm
    rw [h1, h2]
    exact hfin.comp (by fun_prop) (by fun_prop)
  have hlaw1 : ℙ_pi.map (fun x : Fin d → ℝ ↦ (x i₀) ^ 2) =
      ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2) := by
    have hcoord : ℙ_pi.map (fun x : Fin d → ℝ ↦ x i₀) = ProbabilityTheory.gaussianReal 0 1 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦
        ProbabilityTheory.gaussianReal 0 1) i₀).map_eq
    have hmap : ℙ_pi.map (fun x : Fin d → ℝ ↦ (x i₀) ^ 2) =
        (ℙ_pi.map (fun x : Fin d → ℝ ↦ x i₀)).map (fun t : ℝ ↦ t ^ 2) :=
      (Measure.map_map (g := fun t : ℝ ↦ t ^ 2) (f := fun x : Fin d → ℝ ↦ x i₀)
        (measurable_id.pow_const 2) (measurable_pi_apply i₀)).symm
    rw [hmap, hcoord, TauCeti.Probability.gaussianReal_map_sq,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  have hT_card : (Fintype.card T : ℝ) = (d : ℝ) - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hlaw2 : ℙ_pi.map (fun x : Fin d → ℝ ↦ ∑ i ∈ T, (x i) ^ 2) =
      ProbabilityTheory.gammaMeasure (((d : ℝ) - 1) / 2) (1 / 2) := by
    have hindep_T : ProbabilityTheory.iIndepFun (fun (j : T) (x : Fin d → ℝ) ↦ x j.1) ℙ_pi :=
      (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).precomp
        Subtype.val_injective
    have hlaw_T : ∀ j : T,
        ProbabilityTheory.HasLaw (fun x : Fin d → ℝ ↦ x j.1)
          (ProbabilityTheory.gaussianReal 0 1) ℙ_pi := fun j ↦
      ⟨(measurable_pi_apply j.1).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦
          ProbabilityTheory.gaussianReal 0 1) j.1).map_eq⟩
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep_T hlaw_T
    have hsum_eq : (fun x : Fin d → ℝ ↦ ∑ j : T, (x j.1) ^ 2) =
        fun x : Fin d → ℝ ↦ ∑ i ∈ T, (x i) ^ 2 := funext fun x ↦
      Finset.sum_coe_sort T (fun i ↦ (x i) ^ 2)
    rw [← hsum_eq, hsum_law.map_eq, hT_card,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_sub_pos]
  have hjoint :
      ℙ_pi.map (fun x : Fin d → ℝ ↦ ((x i₀) ^ 2, ∑ i ∈ T, (x i) ^ 2)) =
        (ProbabilityTheory.gammaMeasure (1 / 2) (1 / 2)).prod
          (ProbabilityTheory.gammaMeasure (((d : ℝ) - 1) / 2) (1 / 2)) := by
    rw [← hlaw1, ← hlaw2]
    have hsum_meas : Measurable (fun x : Fin d → ℝ ↦ ∑ i ∈ T, (x i) ^ 2) :=
      Finset.measurable_sum T fun i _ ↦ (measurable_pi_apply i).pow_const 2
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply i₀).pow_const 2).aemeasurable hsum_meas.aemeasurable).mp hindep_pair
  rw [hgauss_eq]
  have hcomp_div :
      (fun x : Fin d → ℝ ↦ (x i₀) ^ 2 / ((x i₀) ^ 2 + ∑ i ∈ T, (x i) ^ 2)) =
        (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) ∘
          (fun x : Fin d → ℝ ↦ ((x i₀) ^ 2, ∑ i ∈ T, (x i) ^ 2)) := rfl
  rw [hcomp_div, ← Measure.map_map (by fun_prop) (by fun_prop), hjoint]
  exact gammaMeasure_div_add_eq_betaMeasure (by norm_num) (by linarith) (by norm_num)

/-- **Remark 8, general dimension `d ≥ 2`**: the first coordinate
$V_d = e_1' U_d$ has Lebesgue density
$$v \mapsto \frac{\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d-1)/2)}
(1 - v^2)^{(d-3)/2} \mathbf{1}_{|v|<1}.$$ -/
theorem firstCoordSphereLaw_density {d : ℕ} (hd : 2 ≤ d) :
    firstCoordSphereLaw d (by omega) =
      volume.withDensity fun v : ℝ ↦
        ENNReal.ofReal (if |v| < 1 then
          Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
            (1 - v ^ 2) ^ (((d : ℝ) - 3) / 2)
        else 0) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    dsimp only [a]; linarith
  have hsym : (firstCoordSphereLaw d (by omega)).map (fun x ↦ -x) =
      firstCoordSphereLaw d (by omega) :=
    isSymmetricMeasure_iff.mp (isSymmetricMeasure_firstCoordSphereLaw (by omega))
  have hlaw : firstCoordSphereLaw d (by omega) =
      (ProbabilityTheory.betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) :=
    TauCeti.Probability.eq_map_betaMeasure_of_map_sq_of_map_neg ha
      (firstCoordSphereLaw_map_sq hd) hsym
  rw [hlaw, ProbabilityTheory.betaMeasure,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  ext v
  rw [TauCeti.Probability.affineDensity_apply, sub_neg_eq_add]
  have h2 : |(2 : ℝ)|⁻¹ = 1 / 2 := by norm_num
  rw [h2, ProbabilityTheory.betaPDF, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  by_cases hv : |v| < 1
  · have hv_mem : v ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hv
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv),
      TauCeti.Probability.betaPDFReal_self_add_one_div_two a hv_mem,
      ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    have ha1 : a - 1 = ((d : ℝ) - 3) / 2 := by dsimp only [a]; ring
    have ha_half : 1 / 2 + a = (d : ℝ) / 2 := by dsimp only [a]; ring
    rw [ha1, ha_half]
    dsimp only [a]
    field_simp
  · have hv_not : ¬ (0 < (v + 1) / 2 ∧ (v + 1) / 2 < 1) := by
      rintro ⟨h1, h2'⟩
      exact hv (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv h),
      ProbabilityTheory.betaPDFReal,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hv_not h), mul_zero]

/-- **Remark 8, general dimension `d ≥ 2` folded law**: $|V_d|$ has
Lebesgue density
$$v \mapsto \frac{2\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d-1)/2)}
(1 - v^2)^{(d-3)/2} \mathbf{1}_{0<v<1}.$$ -/
theorem firstCoordSphereLaw_abs_density {d : ℕ} (hd : 2 ≤ d) :
    (firstCoordSphereLaw d (by omega)).map abs =
      volume.withDensity fun v : ℝ ↦
        ENNReal.ofReal (if 0 < v ∧ v < 1 then
          2 * Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
            (1 - v ^ 2) ^ (((d : ℝ) - 3) / 2)
        else 0) := by
  let f : ℝ → ℝ := fun v ↦
    if |v| < 1 then
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
        (1 - v ^ 2) ^ (((d : ℝ) - 3) / 2)
    else 0
  have hf_nonneg : ∀ v : ℝ, 0 ≤ f v := fun v ↦ by
    dsimp only [f]
    split_ifs with hv
    · have h1v : 0 < 1 - v ^ 2 := by nlinarith [sq_abs v, abs_lt.mp hv]
      have hd_pos : 0 < (d : ℝ) / 2 := by positivity
      have hd1_pos : 0 < ((d : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
        linarith
      exact mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos hd_pos).le
        (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos hd1_pos).le))
        (Real.rpow_nonneg h1v.le _)
    · exact le_rfl
  have hf_meas : Measurable (fun v : ℝ ↦ ENNReal.ofReal (f v)) :=
    (Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet
      (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))
      measurable_const).ennreal_ofReal
  rw [firstCoordSphereLaw_density hd, TauCeti.Probability.map_abs_withDensity hf_meas]
  congr 1
  ext v
  by_cases hv0 : 0 < v
  · rw [indicator_of_mem (mem_Ioi.mpr hv0), ← ENNReal.ofReal_add (hf_nonneg v) (hf_nonneg (-v))]
    congr 1
    by_cases hv1 : v < 1
    · have habs : |v| < 1 := abs_lt.mpr ⟨by linarith, hv1⟩
      have habs_neg : |-v| < 1 := by simpa using habs
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hv0, hv1⟩)]
      simp only [f, ite_eq_left_iff.mpr fun h ↦ False.elim (h habs),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h habs_neg), neg_sq]
      ring
    · have habs : ¬ |v| < 1 := fun h ↦ hv1 (abs_lt.mp h).2
      have habs_neg : ¬ |-v| < 1 := by simpa using habs
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv1 h.2)]
      simp only [f, ite_eq_right_iff.mpr fun h ↦ False.elim (habs h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (habs_neg h), add_zero]
  · rw [indicator_of_notMem (mem_Ioi.not.mpr hv0),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hv0 h.1), ENNReal.ofReal_zero]

/-- **Remark 8, dimension `d = 2`**: $V_2$ has the arcsine density
$v \mapsto (\pi \sqrt{1 - v^2})^{-1} \mathbf{1}_{|v|<1}$. -/
theorem firstCoordSphereLaw_two_density :
    firstCoordSphereLaw 2 (by omega) =
      volume.withDensity fun v : ℝ ↦
        ENNReal.ofReal (if |v| < 1 then 1 / (Real.pi * Real.sqrt (1 - v ^ 2)) else 0) := by
  rw [firstCoordSphereLaw_density (by omega : 2 ≤ 2)]
  congr 1
  ext v
  congr 1
  by_cases hv : |v| < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)]
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [sq_abs v, abs_lt.mp hv]
    have hnum : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hden : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    have hexp : (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2) := by norm_num
    rw [hnum, hden, hexp, Real.Gamma_one, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_pos.le, Real.rpow_neg h1v, ← Real.sqrt_eq_rpow]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hv h)]

/-- **Remark 8, dimension `d = 2` folded law**: $|V_2|$ has density
$v \mapsto 2 (\pi \sqrt{1 - v^2})^{-1} \mathbf{1}_{0<v<1}$. -/
theorem firstCoordSphereLaw_abs_two_density :
    (firstCoordSphereLaw 2 (by omega)).map abs =
      volume.withDensity fun v : ℝ ↦
        ENNReal.ofReal (if 0 < v ∧ v < 1 then 2 / (Real.pi * Real.sqrt (1 - v ^ 2)) else 0) := by
  rw [firstCoordSphereLaw_abs_density (by omega : 2 ≤ 2)]
  congr 1
  ext v
  congr 1
  by_cases hv : 0 < v ∧ v < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)]
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hnum : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hden : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    have hexp : (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2) := by norm_num
    rw [hnum, hden, hexp, Real.Gamma_one, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_pos.le, Real.rpow_neg h1v, ← Real.sqrt_eq_rpow]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hv h)]

end AngularBeta

/-! ### 4. Dimension-reduction factorization (Lemma 5) -/

section RadialAngularFactor

private lemma stdGaussian_map_sphereDirection_prod_norm_sq {d : ℕ} (hd : 1 ≤ d) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ (‖z‖⁻¹ • z, ‖z‖ ^ 2)) =
      (uniformSphereMeasure d).prod
        (ProbabilityTheory.gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hdir := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  have hmap_prod :
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.chiMeasure
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) 1)).map
          (Prod.map (Subtype.val :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
            (fun r : ℝ ↦ r ^ 2)) =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val).prod
        ((TauCeti.Probability.chiMeasure (d : ℝ) 1).map (fun r : ℝ ↦ r ^ 2)) := by
    have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
    rw [finrank_euclideanSpace_fin]
    exact (Measure.map_prod_map
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.chiMeasure (d : ℝ) 1)
      measurable_subtype_coe (measurable_id.pow_const 2)).symm
  have hchi_sq :
      (TauCeti.Probability.chiMeasure (d : ℝ) 1).map (fun r : ℝ ↦ r ^ 2) =
        ProbabilityTheory.gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [TauCeti.Probability.chiMeasure_map_sq zero_lt_one, one_pow]
    have hone : (fun x : ℝ ↦ 1 * x) = id := funext one_mul
    rw [hone, Measure.map_id, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos]
  have hunif_coe :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val =
        uniformSphereMeasure d := by
    rw [uniformSphereMeasure_of_one_le hd, ← TauCeti.Probability.stdGaussian_map_sphereDirection e,
      Measure.map_map measurable_subtype_coe (TauCeti.measurable_sphereDirection e)]
    refine Measure.map_congr ?_
    filter_upwards [ae_ne_zero_stdGaussian hd] with z hz
    simp only [Function.comp_apply, TauCeti.coe_sphereDirection_of_ne_zero e hz,
      NormedSpace.normalize]
  have hcomp_meas : Measurable (Prod.map (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
      (fun r : ℝ ↦ r ^ 2)) :=
    measurable_subtype_coe.prodMap (measurable_id.pow_const 2)
  have hcomp_eq :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖⁻¹ • z, ‖z‖ ^ 2)) =ᵐ[
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))]
      ((Prod.map (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
          (fun r : ℝ ↦ r ^ 2)) ∘
        fun z : EuclideanSpace ℝ (Fin d) ↦ (TauCeti.sphereDirection e z, ‖z‖)) := by
    filter_upwards [ae_ne_zero_stdGaussian hd] with z hz
    simp only [Function.comp_apply, Prod.map_apply,
      TauCeti.coe_sphereDirection_of_ne_zero e hz, NormedSpace.normalize]
  rw [Measure.map_congr hcomp_eq,
    ← Measure.map_map hcomp_meas ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm),
    hdir, hmap_prod, hchi_sq, hunif_coe]

/-- **Lemma 5**: for every dimension `d > 2`, the folded first
coordinate $|V_d|$ has the same distribution as $B_d |V_2|$, where $B_d \ge 0$ is independent
of $V_2$ and $B_d^2 \sim \mathrm{Beta}(1, (d-2)/2)$. -/
theorem firstCoordSphereLaw_abs_factorization {d : ℕ} (hd : 2 < d) :
    (firstCoordSphereLaw d (by omega)).map abs =
      ((ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)).prod
          ((firstCoordSphereLaw 2 (by omega)).map abs)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) := by
  have hd1 : 1 ≤ d := by omega
  let ℙ_pi : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure ℙ_pi := Measure.pi.instIsProbabilityMeasure _
  let p : Fin d → Prop := fun i ↦ i.1 < 2
  let S₀ : Type := {i : Fin d // p i}
  let S₁ : Type := {i : Fin d // ¬ p i}
  let e₀ : S₀ ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩
      left_inv := fun ⟨⟨k, hk⟩, h⟩ ↦ rfl
      right_inv := fun ⟨k, hk⟩ ↦ rfl }
  let e₁ : S₁ ≃ Fin (d - 2) :=
    { toFun := fun i ↦ ⟨i.1.1 - 2, by have := i.2; dsimp only [p] at this; omega⟩
      invFun := fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by dsimp only [p]; omega⟩
      left_inv := fun ⟨⟨k, hk⟩, h⟩ ↦ by
        dsimp only [p] at h
        ext; simp; omega
      right_inv := fun ⟨k, hk⟩ ↦ by ext; simp }
  let ℙ₀ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
  let ℙ₁ : Measure (Fin (d - 2) → ℝ) :=
    Measure.pi (fun _ : Fin (d - 2) ↦ ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure ℙ₀ := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure ℙ₁ := Measure.pi.instIsProbabilityMeasure _
  let splitEquiv : (Fin d → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin (d - 2) → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) p).trans
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₀.symm).symm.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₁.symm).symm)
  have hsplit_mp : MeasurePreserving splitEquiv ℙ_pi (ℙ₀.prod ℙ₁) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) p
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₀.symm).symm
        (Measure.pi fun _ : S₀ ↦ ProbabilityTheory.gaussianReal 0 1) ℙ₀ :=
      (measurePreserving_piCongrLeft
        (fun _ : S₀ ↦ ProbabilityTheory.gaussianReal 0 1) e₀.symm).symm
    have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₁.symm).symm
        (Measure.pi fun _ : S₁ ↦ ProbabilityTheory.gaussianReal 0 1) ℙ₁ :=
      (measurePreserving_piCongrLeft
        (fun _ : S₁ ↦ ProbabilityTheory.gaussianReal 0 1) e₁.symm).symm
    exact (h2.prod h3).comp h1
  have h_lhs :
      (firstCoordSphereLaw d hd1).map abs =
        ℙ_pi.map (fun x : Fin d → ℝ ↦
          |(x ⟨0, hd1⟩)| / Real.sqrt (∑ i : Fin d, (x i) ^ 2)) := by
    rw [firstCoordSphereLaw_def, uniformSphereMeasure_of_one_le hd1,
      Measure.map_map continuous_abs.measurable (measurable_firstCoord hd1),
      Measure.map_map (by fun_prop) (measurable_radialNormalize d),
      ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis
        (EuclideanSpace.basisFun (Fin d) ℝ),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    have hvec : ∑ i : Fin d, x i • EuclideanSpace.basisFun (Fin d) ℝ i = WithLp.toLp 2 x := by
      ext j
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    simp only [Function.comp_apply, hvec, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    rw [div_eq_inv_mul, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h_pair0 :
      ℙ₀.map (fun y : Fin 2 → ℝ ↦ (|y 0| / Real.sqrt (y 0 ^ 2 + y 1 ^ 2), y 0 ^ 2 + y 1 ^ 2)) =
        ((firstCoordSphereLaw 2 (by omega)).map abs).prod
          (ProbabilityTheory.gammaMeasure 1 (1 / 2)) := by
    have h2 :
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ (|(z.ofLp : Fin 2 → ℝ) 0| / ‖z‖, ‖z‖ ^ 2)) =
          ((firstCoordSphereLaw 2 (by omega)).map abs).prod
            (ProbabilityTheory.gammaMeasure 1 (1 / 2)) := by
      have hstd2 := stdGaussian_map_sphereDirection_prod_norm_sq (d := 2) (by omega)
      have hcoord_abs : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          |(u.ofLp : Fin 2 → ℝ) 0|) :=
        continuous_abs.measurable.comp (measurable_firstCoord (by omega : 1 ≤ 2))
      have hprod_map := congrArg (Measure.map
          (Prod.map (fun u : EuclideanSpace ℝ (Fin 2) ↦ |(u.ofLp : Fin 2 → ℝ) 0|) id)) hstd2
      have h2div : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      have hpm :
          ((uniformSphereMeasure 2).prod
              (ProbabilityTheory.gammaMeasure ((2 : ℕ) / 2 : ℝ) (1 / 2))).map
              (Prod.map (fun u : EuclideanSpace ℝ (Fin 2) ↦ |(u.ofLp : Fin 2 → ℝ) 0|) id) =
            ((uniformSphereMeasure 2).map
                (fun u : EuclideanSpace ℝ (Fin 2) ↦ |(u.ofLp : Fin 2 → ℝ) 0|)).prod
              ((ProbabilityTheory.gammaMeasure ((2 : ℕ) / 2 : ℝ) (1 / 2)).map id) :=
        (Measure.map_prod_map (uniformSphereMeasure 2)
          (ProbabilityTheory.gammaMeasure ((2 : ℕ) / 2 : ℝ) (1 / 2))
          hcoord_abs measurable_id).symm
      have hcomp_abs : (fun u : EuclideanSpace ℝ (Fin 2) ↦ |(u.ofLp : Fin 2 → ℝ) 0|) =
          abs ∘ fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp : Fin 2 → ℝ) ⟨0, by omega⟩ := rfl
      rw [Measure.map_map (hcoord_abs.prodMap measurable_id) (by fun_prop), hpm, Measure.map_id,
        hcomp_abs,
        ← Measure.map_map continuous_abs.measurable (measurable_firstCoord (by omega : 1 ≤ 2)),
        ← firstCoordSphereLaw_def, h2div] at hprod_map
      refine Eq.trans ?_ hprod_map
      congr 1
      funext z
      simp [Function.comp_apply, Prod.map_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
        abs_norm, div_eq_inv_mul]
    rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ),
      Measure.map_map (by fun_prop) (by fun_prop)] at h2
    refine Eq.trans ?_ h2
    congr 1
    funext y
    have hvec : ∑ i : Fin 2, y i • EuclideanSpace.basisFun (Fin 2) ℝ i = WithLp.toLp 2 y := by
      ext j
      fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
    have hnorm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hnorm : ‖WithLp.toLp 2 y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [Function.comp_apply, hvec, hnorm]
    rw [Real.sq_sqrt (by positivity)]
  have hd_sub2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
    linarith
  have h_sum1 :
      ℙ₁.map (fun w : Fin (d - 2) → ℝ ↦ ∑ j : Fin (d - 2), (w j) ^ 2) =
        ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2) := by
    have hindep : ProbabilityTheory.iIndepFun (fun j (w : Fin (d - 2) → ℝ) ↦ w j) ℙ₁ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hlaw : ∀ j : Fin (d - 2),
        ProbabilityTheory.HasLaw (fun w : Fin (d - 2) → ℝ ↦ w j)
          (ProbabilityTheory.gaussianReal 0 1) ℙ₁ := fun j ↦
      ⟨(measurable_pi_apply j).aemeasurable,
        (MeasureTheory.measurePreserving_eval _ j).map_eq⟩
    have hχ := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
    have hcard : (Fintype.card (Fin (d - 2)) : ℝ) = (d : ℝ) - 2 := by
      rw [Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_two]
    rw [hχ.map_eq, hcard, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_sub2_pos]
  let f₀ : (Fin 2 → ℝ) → ℝ × ℝ := fun y ↦
    (|y 0| / Real.sqrt (y 0 ^ 2 + y 1 ^ 2), y 0 ^ 2 + y 1 ^ 2)
  let f₁ : (Fin (d - 2) → ℝ) → ℝ := fun w ↦ ∑ j : Fin (d - 2), (w j) ^ 2
  have hf₀_meas : Measurable f₀ := by fun_prop
  have hf₁_meas : Measurable f₁ := by fun_prop
  have h_triple :
      (ℙ₀.prod ℙ₁).map (Prod.map f₀ f₁) =
        (((firstCoordSphereLaw 2 (by omega)).map abs).prod
          (ProbabilityTheory.gammaMeasure 1 (1 / 2))).prod
            (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2)) := by
    rw [← Measure.map_prod_map ℙ₀ ℙ₁ hf₀_meas hf₁_meas, h_pair0, h_sum1]
  have h_beta_ratio :
      ((((firstCoordSphereLaw 2 (by omega)).map abs).prod
          (ProbabilityTheory.gammaMeasure 1 (1 / 2))).prod
            (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2))).map
          (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2 / (z.1.2 + z.2), z.1.1)) =
        (ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)).prod
          ((firstCoordSphereLaw 2 (by omega)).map abs) := by
    have : IsProbabilityMeasure ((firstCoordSphereLaw 2 (by omega)).map abs) := by
      have := isProbabilityMeasure_firstCoordSphereLaw (by omega : 1 ≤ 2)
      exact (Measure.isProbabilityMeasure_map_iff continuous_abs.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 (1 / 2)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
    let ν := (firstCoordSphereLaw 2 (by omega)).map abs
    have htau := ν.map_prod_prod_gammaMeasure_div_add
      (hp := (by norm_num : (0 : ℝ) < 1)) (hq := (by linarith : (0 : ℝ) < ((d : ℝ) - 2) / 2))
      (hr := (by norm_num : (0 : ℝ) < 1 / 2))
    have hswap_map :
        (ν.prod (ProbabilityTheory.gammaMeasure 1 (1 / 2))).prod
            (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2)) =
          ((ν.prod (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2))).prod
            (ProbabilityTheory.gammaMeasure 1 (1 / 2))).map
              (fun w : (ℝ × ℝ) × ℝ ↦ ((w.1.1, w.2), w.1.2)) := by
      have hassoc1 := Measure.prodAssoc_prod
        (μ := ν) (ν := ProbabilityTheory.gammaMeasure 1 (1 / 2))
        (τ := ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2))
      have hassoc2 := Measure.prodAssoc_prod
        (μ := ν) (ν := ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2))
        (τ := ProbabilityTheory.gammaMeasure 1 (1 / 2))
      have hsw2 : (ν.prod (ProbabilityTheory.gammaMeasure 1 (1 / 2))).prod
          (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2)) =
        ((ν.prod (ProbabilityTheory.gammaMeasure (((d : ℝ) - 2) / 2) (1 / 2))).prod
          (ProbabilityTheory.gammaMeasure 1 (1 / 2))).map
            (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘
              ⇑MeasurableEquiv.prodAssoc) := by
        rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable),
          ← Measure.map_map (measurable_id.prodMap measurable_swap)
            MeasurableEquiv.prodAssoc.measurable,
          hassoc2, ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
          Measure.prod_swap, ← hassoc1,
          Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            MeasurableEquiv.prodAssoc.measurable]
        simp [Measure.map_id]
      refine hsw2.trans ?_
      congr 1
    rw [hswap_map, Measure.map_map (by fun_prop) (by fun_prop)]
    exact htau
  have hcomp_eq :
      (fun x : Fin d → ℝ ↦ |(x ⟨0, hd1⟩)| / Real.sqrt (∑ i : Fin d, (x i) ^ 2)) =ᵐ[ℙ_pi]
        ((fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) ∘
          (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2 / (z.1.2 + z.2), z.1.1)) ∘
          Prod.map f₀ f₁ ∘ splitEquiv) := by
    have hae : ∀ᵐ x ∂ℙ_pi, x ⟨0, hd1⟩ ≠ 0 ∨ x ⟨1, by omega⟩ ≠ 0 := by
      have hx0 : ℙ_pi {x : Fin d → ℝ | x ⟨0, hd1⟩ = 0} = 0 := by
        have hm := (MeasureTheory.measurePreserving_eval
          (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) ⟨0, hd1⟩).measure_preimage
          (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet
        have hg : ProbabilityTheory.gaussianReal 0 1 {(0 : ℝ)} = 0 := by
          let : NullSingletonClass (ProbabilityTheory.gaussianReal (0 : ℝ) 1) :=
            ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
          exact measure_singleton 0
        rwa [hg] at hm
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hx0
      simp only [Set.mem_ofPred_eq, not_or, not_not] at hx ⊢
      exact hx.1
    filter_upwards [hae] with x hx
    have hsplit_fst0 : (splitEquiv x).1 0 = x ⟨0, hd1⟩ := rfl
    have hsplit_fst1 : (splitEquiv x).1 1 = x ⟨1, by omega⟩ := rfl
    have hsplit_sum :
        ((splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2) +
          ∑ j : Fin (d - 2), ((splitEquiv x).2 j) ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      have h2sum : (splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2 =
          ∑ i ∈ (Finset.univ.filter p), (x i) ^ 2 := by
        have hf : Finset.univ.filter p = {⟨0, hd1⟩, ⟨1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, p]
          omega
        rw [hf, Finset.sum_pair (by simp [Fin.ext_iff]), hsplit_fst0, hsplit_fst1]
      have hrest : ∑ j : Fin (d - 2), ((splitEquiv x).2 j) ^ 2 =
          ∑ i ∈ (Finset.univ.filter (fun i : Fin d ↦ ¬ p i)), (x i) ^ 2 := by
        have heq := Fintype.sum_equiv e₁.symm
          (fun j : Fin (d - 2) ↦ ((splitEquiv x).2 j) ^ 2)
          (fun i : S₁ ↦ (x i.1) ^ 2) (fun _ ↦ rfl)
        rw [heq, Finset.sum_subtype (Finset.univ.filter (fun i : Fin d ↦ ¬ p i))
          (fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)]
      rw [h2sum, hrest, Finset.sum_filter_add_sum_filter_not]
    have hs_pos : 0 < (splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2 := by
      rw [hsplit_fst0, hsplit_fst1]
      rcases hx with h0 | h1
      · positivity
      · positivity
    change |x ⟨0, hd1⟩| / Real.sqrt (∑ i : Fin d, (x i) ^ 2) =
      Real.sqrt (((splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2) /
          (((splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2) +
            ∑ j : Fin (d - 2), (splitEquiv x).2 j ^ 2)) *
        (|(splitEquiv x).1 0| / Real.sqrt ((splitEquiv x).1 0 ^ 2 + (splitEquiv x).1 1 ^ 2))
    rw [hsplit_sum, hsplit_fst0]
    have h2_pos : 0 < x ⟨0, hd1⟩ ^ 2 + (splitEquiv x).1 1 ^ 2 := by
      rwa [← hsplit_fst0]
    rw [Real.sqrt_div h2_pos.le]
    have hsq2_ne : Real.sqrt (x ⟨0, hd1⟩ ^ 2 + (splitEquiv x).1 1 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr h2_pos).ne'
    field_simp [hsq2_ne]
  rw [h_lhs, Measure.map_congr hcomp_eq,
    ← Measure.map_map (by fun_prop)
      ((by fun_prop : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2 / (z.1.2 + z.2), z.1.1))).comp
        ((hf₀_meas.prodMap hf₁_meas).comp splitEquiv.measurable)),
    ← Measure.map_map (by fun_prop)
      ((hf₀_meas.prodMap hf₁_meas).comp splitEquiv.measurable),
    ← Measure.map_map (hf₀_meas.prodMap hf₁_meas) splitEquiv.measurable,
    hsplit_mp.map_eq, h_triple, h_beta_ratio]

end RadialAngularFactor

end Papers.arxiv_2610_07404
