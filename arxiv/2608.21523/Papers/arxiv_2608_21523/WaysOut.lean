module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21523.Defs
public import Papers.arxiv_2608_21523.CosineNetworkMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two Ways Forward: Relaxing Pointwise Variance or Rotation Invariance

This module formalizes Section 5 (`\label{sec:Ways out}`) of Thomas R. Harvey,
*What Neural Network Field Theory Can and Cannot Realise on a Computer* (`arXiv:2608.21523v2`),
under standard Lean axioms:

* **Section 5.1 (Escape one — giving up finite variance at a point):**
  * The centered one-dimensional Gaussian measure `centeredGaussianMeasure K0` with variance
    `K0 > 0` and its exact moment-generating function `centeredGaussianMeasure_mgf`.
  * Normal-ordered vertex operators `normalOrderedVertex α K0 f = exp(α f - α² K0 / 2)`:
    unit expectation (`normalOrderedVertex_expectation`), second moment `exp(α² K0)`
    (`normalOrderedVertex_secondMoment`), estimator variance `exp(α² K0) - 1`
    (`normalOrderedVertex_variance`), power-law UV divergence `Λ^(c α²) - 1` in `d = 2`
    (`vertexVariance_twoDim_cutoff`), and exponential UV divergence `exp(c α² Λ^(d - 2)) - 1`
    in `d ≥ 3` (`vertexVariance_higherDim_cutoff`).
  * Finiteness bound (`smearedObservable_secondMoment_le`) for spatially smeared observables
    `∫ x, φ x * f ω x` whenever `|S₂(x, y)|` is dominated off the diagonal by an integrable
    kernel envelope `B`.
* **Section 5.2 (Escape two — giving up exact rotation invariance):**
  * The `d`-dimensional product cosine network (`cauchyDensityMeasure`,
    `productCosineNetworkMeasure`, `productCosineNetworkField`), realizing the anisotropic
    kernel `∏_{i=1}^d exp(-m |x_i - y_i|)` at every finite width `N ≥ 1`
    (`productCosineNetwork_twoPointFn_eq`).
  * Verification that this ensemble satisfies pointwise finite variance `(R1)`
    (`productCosineNetwork_isPointwiseEnsemble`), continuity `(R3)`
    (`productCosineNetwork_continuous_kernel`), translation and coordinate-reflection symmetries
    (`productCosineNetwork_translation_invariant`,
    `productCosineNetwork_axisReflection_invariant`), and two-point reflection positivity `(R4)`
    across every coordinate hyperplane (`productCosineNetwork_twoPointReflectionPositive`),
    while violating `O(d)` rotation invariance `(R2)` in all dimensions `d ≥ 2`
    (`productCosineNetwork_not_rotationInvariant`).

## Main declarations

* `Papers.arxiv_2608_21523.centeredGaussianMeasure` and
  `Papers.arxiv_2608_21523.centeredGaussianMeasure_mgf`: centered 1D Gaussian measure of
  variance `K0` and its moment-generating function.
* `Papers.arxiv_2608_21523.normalOrderedVertex` and
  `Papers.arxiv_2608_21523.normalOrderedVertex_variance`: normal-ordered vertex operator
  `:e^{α f}:` and its single-draw estimator variance `exp(α² K0) - 1`.
* `Papers.arxiv_2608_21523.vertexVariance_twoDim_cutoff` and
  `Papers.arxiv_2608_21523.vertexVariance_higherDim_cutoff`: UV cutoff scaling in `d = 2` and
  `d ≥ 3`.
* `Papers.arxiv_2608_21523.smearedObservable_secondMoment_le`: Fubini second-moment bound for
  safe smeared observables.
* `Papers.arxiv_2608_21523.productCosineNetworkMeasure`,
  `Papers.arxiv_2608_21523.productCosineNetworkField`, and
  `Papers.arxiv_2608_21523.productCosineNetwork_twoPointFn_eq`: `d`-dimensional product cosine
  network ensemble and its anisotropic two-point kernel.
* `Papers.arxiv_2608_21523.productCosineNetwork_twoPointReflectionPositive` and
  `Papers.arxiv_2608_21523.productCosineNetwork_not_rotationInvariant`: verification of `(R4)`
  and failure of `(R2)` in `d ≥ 2`.

## Source correspondence

* Section 5 (`\label{sec:Ways out}`), Subsection 5.1 (`Escape one: give up finite variance at a
  point`) and Subsection 5.2 (`Escape two: give up exact rotation invariance`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ENNReal Real RealInnerProductSpace

namespace Papers.arxiv_2608_21523

section EscapeOnePointwiseVariance

/-- The centered one-dimensional Gaussian measure of variance `K0 > 0`:
`dμ(x) = (2 π K0)^(-1/2) exp(-x² / (2 K0)) dx`. -/
def centeredGaussianMeasure (K0 : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.sqrt (2 * Real.pi * K0)⁻¹) •
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0))))

/-- Exact moment-generating function of `centeredGaussianMeasure K0`:
`∫ x, exp(t x) dμ(x) = exp(t² K0 / 2)` for `K0 > 0`. -/
theorem centeredGaussianMeasure_mgf {K0 : ℝ} (hK0 : 0 < K0) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(centeredGaussianMeasure K0) = Real.exp (t ^ 2 * K0 / 2) := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0)))) := by
    fun_prop
  have hlt : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0))) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [centeredGaussianMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hident : ∀ x : ℝ,
      (ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0)))).toReal • Real.exp (t * x) =
        Real.exp (t ^ 2 * K0 / 2) * Real.exp (-(2 * K0)⁻¹ * (x - t * K0) ^ 2) := by
    intro x
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hK0ne : K0 ≠ 0 := hK0.ne'
    field_simp [hK0ne]
    ring
  simp_rw [hident, sub_eq_add_neg]
  rw [integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun x : ℝ => Real.exp (-(2 * K0)⁻¹ * x ^ 2))
      (-(t * K0)),
    integral_gaussian (2 * K0)⁻¹]
  have hdiv : Real.pi / (2 * K0)⁻¹ = 2 * Real.pi * K0 := by rw [div_inv_eq_mul]; ring
  rw [hdiv, smul_eq_mul, mul_left_comm, mul_assoc, ← Real.sqrt_mul (by positivity),
    inv_mul_cancel₀ (by positivity), Real.sqrt_one, mul_one]

/-- `centeredGaussianMeasure K0` is a probability measure whenever `K0 > 0`. -/
theorem isProbabilityMeasure_centeredGaussianMeasure {K0 : ℝ} (hK0 : 0 < K0) :
    IsProbabilityMeasure (centeredGaussianMeasure K0) where
  measure_univ := by
    have h0 := centeredGaussianMeasure_mgf hK0 0
    simp only [zero_mul, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, integral_const, Measure.real, smul_eq_mul, mul_one] at h0
    have htop : centeredGaussianMeasure K0 Set.univ ≠ ⊤ := by
      intro htop; rw [htop] at h0; simp at h0
    exact (ENNReal.ofReal_toReal htop).symm.trans
      ((congrArg ENNReal.ofReal h0).trans ENNReal.ofReal_one)

private theorem integrable_centeredGaussian_exp_mul {K0 : ℝ} (hK0 : 0 < K0) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (centeredGaussianMeasure K0) := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0)))) := by
    fun_prop
  have hlt : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * K0))) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [centeredGaussianMeasure, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul' hmeas hlt]
  refine (((integrable_exp_neg_mul_sq (show 0 < (2 * K0)⁻¹ by positivity)).comp_sub_right
    (t * K0)).const_mul (Real.exp (t ^ 2 * K0 / 2))).congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_def]
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hK0ne : K0 ≠ 0 := hK0.ne'
  field_simp [hK0ne]
  ring

/-- The normal-ordered vertex operator `:e^{α f}: = exp(α f - α² K0 / 2)` for a scalar field
value `f` with variance `K0`. -/
def normalOrderedVertex (α K0 f : ℝ) : ℝ :=
  Real.exp (α * f - α ^ 2 * K0 / 2)

/-- Normal ordering normalizes the expectation to `1`:
`𝔼[:e^{α f}:] = 1` under `centeredGaussianMeasure K0` (`K0 > 0`). -/
theorem normalOrderedVertex_expectation {K0 : ℝ} (hK0 : 0 < K0) (α : ℝ) :
    ∫ f, normalOrderedVertex α K0 f ∂(centeredGaussianMeasure K0) = 1 := by
  have hrew : ∀ f : ℝ,
      normalOrderedVertex α K0 f = Real.exp (-(α ^ 2 * K0 / 2)) * Real.exp (α * f) := fun f => by
    rw [normalOrderedVertex, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [integral_const_mul, centeredGaussianMeasure_mgf hK0 α, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

/-- Second moment of a single draw of the normal-ordered vertex operator:
`𝔼[(:e^{α f}:)²] = exp(α² K0)`. -/
theorem normalOrderedVertex_secondMoment {K0 : ℝ} (hK0 : 0 < K0) (α : ℝ) :
    ∫ f, (normalOrderedVertex α K0 f) ^ 2 ∂(centeredGaussianMeasure K0) =
      Real.exp (α ^ 2 * K0) := by
  have hrew : ∀ f : ℝ,
      (normalOrderedVertex α K0 f) ^ 2 =
        Real.exp (-(α ^ 2 * K0)) * Real.exp ((2 * α) * f) := fun f => by
    rw [sq, normalOrderedVertex, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [integral_const_mul, centeredGaussianMeasure_mgf hK0 (2 * α), ← Real.exp_add]
  congr 1; ring

/-- Single-draw estimator variance of the normal-ordered vertex operator `:e^{α f}:`:
`Var(:e^{α f}:) = exp(α² K0) - 1`. -/
theorem normalOrderedVertex_variance {K0 : ℝ} (hK0 : 0 < K0) (α : ℝ) :
    ∫ f, (normalOrderedVertex α K0 f - 1) ^ 2 ∂(centeredGaussianMeasure K0) =
      Real.exp (α ^ 2 * K0) - 1 := by
  have : IsProbabilityMeasure (centeredGaussianMeasure K0) :=
    isProbabilityMeasure_centeredGaussianMeasure hK0
  have hint1 : Integrable (fun f => normalOrderedVertex α K0 f) (centeredGaussianMeasure K0) := by
    have hrew : (fun f => normalOrderedVertex α K0 f) =
        fun f => Real.exp (-(α ^ 2 * K0 / 2)) * Real.exp (α * f) := by
      ext f; rw [normalOrderedVertex, ← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (integrable_centeredGaussian_exp_mul hK0 α).const_mul _
  have hint2 :
      Integrable (fun f => (normalOrderedVertex α K0 f) ^ 2) (centeredGaussianMeasure K0) := by
    have hrew : (fun f => (normalOrderedVertex α K0 f) ^ 2) =
        fun f => Real.exp (-(α ^ 2 * K0)) * Real.exp ((2 * α) * f) := by
      ext f; rw [sq, normalOrderedVertex, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (integrable_centeredGaussian_exp_mul hK0 (2 * α)).const_mul _
  have hint12 :
      Integrable (fun f => (normalOrderedVertex α K0 f) ^ 2 - 2 * normalOrderedVertex α K0 f)
        (centeredGaussianMeasure K0) := hint2.sub (hint1.const_mul 2)
  have hexp : ∀ f : ℝ,
      (normalOrderedVertex α K0 f - 1) ^ 2 =
        (normalOrderedVertex α K0 f) ^ 2 - 2 * normalOrderedVertex α K0 f + 1 := fun f => by ring
  simp_rw [hexp]
  rw [integral_add hint12 (integrable_const 1), integral_sub hint2 (hint1.const_mul 2),
    integral_const_mul, normalOrderedVertex_secondMoment hK0 α,
    normalOrderedVertex_expectation hK0 α, integral_const, probReal_univ, one_smul]
  ring

/-- In `d = 2` with logarithmic UV cutoff scaling `K0 = c log Λ` (`Λ > 1`, `c > 0`), the
estimator variance of `:e^{α f}:` grows as a power law `Λ^(c α²) - 1`. -/
theorem vertexVariance_twoDim_cutoff {Λ c : ℝ} (hΛ : 1 < Λ) (hc : 0 < c) (α : ℝ) :
    let K0 := c * Real.log Λ
    ∫ f, (normalOrderedVertex α K0 f - 1) ^ 2 ∂(centeredGaussianMeasure K0) =
      Λ ^ (c * α ^ 2) - 1 := by
  dsimp only
  have hK0 : 0 < c * Real.log Λ := mul_pos hc (Real.log_pos hΛ)
  rw [normalOrderedVertex_variance hK0 α, Real.rpow_def_of_pos (zero_lt_one.trans hΛ)]
  congr 2; ring

/-- In `d ≥ 3` with power-law UV cutoff scaling `K0 = c Λ^(d - 2)` (`Λ > 0`, `c > 0`), the
estimator variance of `:e^{α f}:` grows exponentially as `exp(c α² Λ^(d - 2)) - 1`. -/
theorem vertexVariance_higherDim_cutoff {d : ℕ} {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c)
    (α : ℝ) :
    let K0 := c * Λ ^ (d - 2)
    ∫ f, (normalOrderedVertex α K0 f - 1) ^ 2 ∂(centeredGaussianMeasure K0) =
      Real.exp (c * α ^ 2 * Λ ^ (d - 2)) - 1 := by
  dsimp only
  rw [normalOrderedVertex_variance (mul_pos hc (pow_pos hΛ _)) α]
  congr 2; ring

/-- **Safe smeared observables:** If `|f(x) f(y)|` has integrable expectation
bounded almost everywhere off the diagonal by a kernel envelope `B(x, y)` such that
`∫ |φ(x)| |φ(y)| B(x, y) dx dy < ∞`, then the smeared observable `O[φ] = ∫ x, φ(x) f(x) dx`
has finite second moment bounded by `∫ |φ(x)| |φ(y)| B(x, y) dx dy`, even when the coincident
two-point function `S₂(x, x)` diverges. -/
theorem smearedObservable_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume))
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hf_int : ∀ᵐ xy ∂(volume.prod volume), Integrable (fun ω => f ω xy.1 * f ω xy.2) μ)
    (hB_bound : ∀ᵐ xy ∂(volume.prod volume), ∫ ω, |f ω xy.1 * f ω xy.2| ∂μ ≤ B xy)
    (hB_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      |φ xy.1| * |φ xy.2| * B xy) (volume.prod volume)) :
    ∫ ω, (∫ x, φ x * f ω x) ^ 2 ∂μ ≤
      ∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |φ xy.1| * |φ xy.2| * B xy ∂(volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let G : Ω → E × E → ℝ := fun ω xy => (φ xy.1 * f ω xy.1) * (φ xy.2 * f ω xy.2)
  have hqmp1 : QuasiMeasurePreserving (fun p : Ω × (E × E) => (p.1, p.2.1))
      (μ.prod (volume.prod volume)) (μ.prod volume) :=
    QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id μ) Measure.quasiMeasurePreserving_fst
  have hqmp2 : QuasiMeasurePreserving (fun p : Ω × (E × E) => (p.1, p.2.2))
      (μ.prod (volume.prod volume)) (μ.prod volume) :=
    QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id μ) Measure.quasiMeasurePreserving_snd
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod (volume.prod volume)) :=
    ((hφ_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)).mul
      (hf_meas.comp_quasiMeasurePreserving hqmp1)).mul
      ((hφ_meas.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).mul
        (hf_meas.comp_quasiMeasurePreserving hqmp2))
  have hG_fin : HasFiniteIntegral (Function.uncurry G) (μ.prod (volume.prod volume)) := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hG_meas.eNorm]
    have hae_inner : ∀ᵐ xy : E × E ∂(volume.prod volume),
        (∫⁻ ω, ‖G ω xy‖ₑ ∂μ) ≤ ‖|φ xy.1| * |φ xy.2| * B xy‖ₑ := by
      filter_upwards [hf_int, hB_bound] with xy hxy_int hxy_B
      have hB_nonneg : 0 ≤ B xy := (integral_nonneg fun _ => abs_nonneg _).trans hxy_B
      have hphi_nonneg : 0 ≤ |φ xy.1| * |φ xy.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have heq_w : ∀ ω : Ω, ‖G ω xy‖ₑ =
          ENNReal.ofReal (|φ xy.1| * |φ xy.2|) * ENNReal.ofReal |f ω xy.1 * f ω xy.2| := by
        intro ω; simp only [G, Real.eNorm_eq_ofReal_abs, abs_mul]
        rw [← ENNReal.ofReal_mul hphi_nonneg]; congr 1; ring
      simp_rw [heq_w]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hxy_int.abs (ae_of_all _ fun _ => abs_nonneg _),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hphi_nonneg hB_nonneg),
        ENNReal.ofReal_mul hphi_nonneg]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hxy_B) bot_le
    exact (lintegral_mono_ae hae_inner).trans_lt hB_int.2
  have hG_int : Integrable (Function.uncurry G) (μ.prod (volume.prod volume)) := ⟨hG_meas, hG_fin⟩
  have hω_ae : ∀ᵐ ω ∂μ, (∫ x, φ x * f ω x) ^ 2 = ∫ xy : E × E, G ω xy ∂(volume.prod volume) := by
    filter_upwards [hG_int.prod_right_ae] with ω _
    rw [sq, integral_prod_mul (fun x => φ x * f ω x) (fun y => φ y * f ω y)]
  rw [integral_congr_ae hω_ae, integral_integral_swap hG_int]
  refine integral_mono_ae hG_int.integral_prod_right hB_int ?_
  filter_upwards [hf_int, hB_bound] with xy _ hxy_B
  have hphi_nonneg : 0 ≤ |φ xy.1| * |φ xy.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hfac : (∫ ω, G ω xy ∂μ) = (φ xy.1 * φ xy.2) * ∫ ω, f ω xy.1 * f ω xy.2 ∂μ := by
    have hrew : ∀ ω : Ω, G ω xy = (φ xy.1 * φ xy.2) * (f ω xy.1 * f ω xy.2) := fun ω => by
      dsimp only [G]; ring
    simp_rw [hrew]; exact integral_const_mul _ _
  rw [hfac]
  calc (φ xy.1 * φ xy.2) * ∫ ω, f ω xy.1 * f ω xy.2 ∂μ
      ≤ |(φ xy.1 * φ xy.2) * ∫ ω, f ω xy.1 * f ω xy.2 ∂μ| := le_abs_self _
    _ = |φ xy.1| * |φ xy.2| * |∫ ω, f ω xy.1 * f ω xy.2 ∂μ| := by rw [abs_mul, abs_mul]
    _ ≤ |φ xy.1| * |φ xy.2| * ∫ ω, |f ω xy.1 * f ω xy.2| ∂μ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hphi_nonneg
    _ ≤ |φ xy.1| * |φ xy.2| * B xy := mul_le_mul_of_nonneg_left hxy_B hphi_nonneg

end EscapeOnePointwiseVariance

section EscapeTwoRotationInvariance

/-- The one-dimensional Cauchy probability distribution `dρ(w) = m / (π (w² + m²)) dw`
realizing the free-field exponential kernel `exp(-m |t|)` in `d = 1`. -/
def cauchyDensityMeasure (m : ℝ) : Measure ℝ :=
  volume.withDensity (fun w => ENNReal.ofReal (m / (Real.pi * (w ^ 2 + m ^ 2))))

private theorem integral_cos_cauchyDensity {m : ℝ} (hm : 0 < m) (t : ℝ) :
    ∫ w : ℝ, Real.cos (w * t) ∂(cauchyDensityMeasure m) = Real.exp (-m * |t|) := by
  have hmeas : Measurable (fun w : ℝ => ENNReal.ofReal (m / (Real.pi * (w ^ 2 + m ^ 2)))) := by
    fun_prop
  have hlt : ∀ᵐ w : ℝ ∂volume, ENNReal.ofReal (m / (Real.pi * (w ^ 2 + m ^ 2))) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [cauchyDensityMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hrew : ∀ w : ℝ,
      (ENNReal.ofReal (m / (Real.pi * (w ^ 2 + m ^ 2)))).toReal • Real.cos (w * t) =
        (m / (Real.pi * (w ^ 2 + m ^ 2))) * Real.cos (w * t) := fun w => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [hrew]
  exact cauchyWeight_integral_cos hm t

/-- `cauchyDensityMeasure m` is a probability measure for every mass `m > 0`. -/
theorem isProbabilityMeasure_cauchyDensityMeasure {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (cauchyDensityMeasure m) where
  measure_univ := by
    have h1 : ∫ w : ℝ, (1 : ℝ) ∂(cauchyDensityMeasure m) = 1 := by
      simpa using integral_cos_cauchyDensity hm 0
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    have htop : cauchyDensityMeasure m Set.univ ≠ ⊤ := by
      intro htop; rw [htop] at h1; simp at h1
    exact (ENNReal.ofReal_toReal htop).symm.trans
      ((congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_one)

/-- The `d`-dimensional product cosine network measure, formed by `d` independent width-`N`
cosine networks with Cauchy weight distribution `cauchyDensityMeasure m`. -/
def productCosineNetworkMeasure (d N : ℕ) (m : ℝ) :
    Measure (Fin d → Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin d => cosineNetworkMeasure N (cauchyDensityMeasure m)

/-- `productCosineNetworkMeasure d N m` is a probability measure whenever `m > 0`. -/
theorem isProbabilityMeasure_productCosineNetworkMeasure (d N : ℕ) {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (productCosineNetworkMeasure d N m) := by
  have : IsProbabilityMeasure (cauchyDensityMeasure m) :=
    isProbabilityMeasure_cauchyDensityMeasure hm
  unfold productCosineNetworkMeasure
  infer_instance

/-- The `d`-dimensional product cosine network field
`f(x) = ∏_{i=1}^d f_N^{(i)}(x_i)` obtained by multiplying `d` independent one-dimensional
cosine networks, one per coordinate. -/
def productCosineNetworkField (d N : ℕ) (θ : Fin d → Fin N → ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, cosineNetworkField N 1 (θ i) (x i)

private theorem continuous_cosineNetworkField_one (N : ℕ) (z : ℝ) :
    Continuous (fun θi : Fin N → ℝ × ℝ => cosineNetworkField N 1 θi z) := by
  change Continuous (fun θi : Fin N → ℝ × ℝ =>
    (Real.sqrt (N : ℝ))⁻¹ * ∑ j : Fin N, Real.sqrt (2 * 1) * Real.cos ((θi j).1 * z + (θi j).2))
  fun_prop

private theorem abs_cosineNetworkField_one_le (N : ℕ) (θi : Fin N → ℝ × ℝ) (z : ℝ) :
    |cosineNetworkField N 1 θi z| ≤ (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * Real.sqrt 2) := by
  change |(Real.sqrt (N : ℝ))⁻¹ * ∑ j : Fin N, cosineNetworkFeature 1 (θi j) z| ≤ _
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc |∑ j : Fin N, cosineNetworkFeature 1 (θi j) z|
      ≤ ∑ j : Fin N, |cosineNetworkFeature 1 (θi j) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, Real.sqrt 2 := Finset.sum_le_sum fun j _ => by
        simpa using abs_cosineNetworkFeature_le 1 (θi j) z
    _ = (N : ℝ) * Real.sqrt 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem integrable_cosineNetworkField_mul_self (N : ℕ) {m : ℝ} (hm : 0 < m)
    (z₁ z₂ : ℝ) :
    Integrable
      (fun θi : Fin N → ℝ × ℝ => cosineNetworkField N 1 θi z₁ * cosineNetworkField N 1 θi z₂)
      (cosineNetworkMeasure N (cauchyDensityMeasure m)) := by
  have : IsProbabilityMeasure (cauchyDensityMeasure m) :=
    isProbabilityMeasure_cauchyDensityMeasure hm
  let C := (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * Real.sqrt 2)
  refine Integrable.of_bound
    ((continuous_cosineNetworkField_one N z₁).mul
      (continuous_cosineNetworkField_one N z₂)).aestronglyMeasurable
    (C * C) (ae_of_all _ fun θi => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_cosineNetworkField_one_le N θi z₁)
    (abs_cosineNetworkField_one_le N θi z₂) (abs_nonneg _) (by positivity)

private theorem prod_le_const_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfc a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfc i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfc a (Finset.mem_insert_self a s)))

/-- **Anisotropic product cosine network two-point kernel:** At every finite width `N ≥ 1`, the
`d`-dimensional product cosine network realizes the exact anisotropic exponential kernel
`S₂(x, y) = ∏_{i=1}^d exp(-m |x_i - y_i|)`. -/
theorem productCosineNetwork_twoPointFn_eq {d N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) x y =
      ∏ i : Fin d, Real.exp (-m * |x i - y i|) := by
  have : IsProbabilityMeasure (cauchyDensityMeasure m) :=
    isProbabilityMeasure_cauchyDensityMeasure hm
  rw [twoPointFn_def]
  have hprod_fn : ∀ θ : Fin d → Fin N → ℝ × ℝ,
      productCosineNetworkField d N θ x * productCosineNetworkField d N θ y =
        ∏ i : Fin d,
          (cosineNetworkField N 1 (θ i) (x i) * cosineNetworkField N 1 (θ i) (y i)) := fun θ => by
    simp only [productCosineNetworkField, Finset.prod_mul_distrib]
  simp_rw [hprod_fn]
  have hint_i : ∀ i : Fin d, Integrable
      (fun θi : Fin N → ℝ × ℝ => cosineNetworkField N 1 θi (x i) * cosineNetworkField N 1 θi (y i))
      (cosineNetworkMeasure N (cauchyDensityMeasure m)) :=
    fun i => integrable_cosineNetworkField_mul_self N hm (x i) (y i)
  rw [productCosineNetworkMeasure,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun i θi => cosineNetworkField N 1 θi (x i) * cosineNetworkField N 1 θi (y i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cosineNetwork_twoPointFn_eq (cauchyDensityMeasure m) hN zero_le_one (x i) (y i),
    one_mul, integral_cos_cauchyDensity hm]

private theorem continuous_finset_prod_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∏ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]; exact h1.mul h2

/-- The `d`-dimensional product cosine network satisfies `(R1)` (finite variance at every
spatial point). -/
theorem productCosineNetwork_isPointwiseEnsemble (d N : ℕ) {m : ℝ} (hm : 0 < m) :
    IsPointwiseEnsemble (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) := by
  have : IsProbabilityMeasure (productCosineNetworkMeasure d N m) :=
    isProbabilityMeasure_productCosineNetworkMeasure d N hm
  intro x
  have hcont : Continuous (fun θ : Fin d → Fin N → ℝ × ℝ =>
      productCosineNetworkField d N θ x) :=
    continuous_finset_prod_real Finset.univ
      (fun i (θ : Fin d → Fin N → ℝ × ℝ) => cosineNetworkField N 1 (θ i) (x i))
      fun i _ => (continuous_cosineNetworkField_one N (x i)).comp (continuous_apply i)
  let C1 := (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * Real.sqrt 2)
  refine MemLp.of_bound hcont.aestronglyMeasurable (C1 ^ d) (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, productCosineNetworkField, Finset.abs_prod]
  simpa using prod_le_const_of_nonneg Finset.univ
    (fun i : Fin d => |cosineNetworkField N 1 (θ i) (x i)|) C1
    (fun _ _ => abs_nonneg _) (fun i _ => abs_cosineNetworkField_one_le N (θ i) (x i))

/-- The two-point function of the `d`-dimensional product cosine network is jointly continuous
(satisfying `(R3)`). -/
theorem productCosineNetwork_continuous_kernel {d N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) p.1 p.2) =
      fun p => ∏ i : Fin d, Real.exp (-m * |p.1 i - p.2 i|) := by
    ext p; exact productCosineNetwork_twoPointFn_eq hN hm p.1 p.2
  rw [heq]
  exact continuous_finset_prod_real Finset.univ
    (fun i (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      Real.exp (-m * |p.1 i - p.2 i|))
    fun i _ => by fun_prop

/-- Translation invariance `S₂(x + a, y + a) = S₂(x, y)` of the product cosine network. -/
theorem productCosineNetwork_translation_invariant {d N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (a x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N)
      (x + a) (y + a) =
      twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) x y := by
  rw [productCosineNetwork_twoPointFn_eq hN hm, productCosineNetwork_twoPointFn_eq hN hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, add_sub_add_right_eq_sub]

/-- Invariance of the product cosine network under reflection across any coordinate
hyperplane `{x | x k = 0}`. -/
theorem productCosineNetwork_axisReflection_invariant {d N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (k : Fin d) (x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N)
      (WithLp.toLp 2 (Function.update x.ofLp k (-x.ofLp k)))
      (WithLp.toLp 2 (Function.update y.ofLp k (-y.ofLp k))) =
      twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N) x y := by
  rw [productCosineNetwork_twoPointFn_eq hN hm, productCosineNetwork_twoPointFn_eq hN hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hik : i = k
  · subst hik; simp only [Function.update_self]
    rw [show -x.ofLp i - -y.ofLp i = -(x.ofLp i - y.ofLp i) by ring, abs_neg]
  · simp [hik]

/-- Two-point reflection positivity `(R4)` of the product cosine network across every
coordinate hyperplane `{x | x k = 0}`. -/
theorem productCosineNetwork_axisReflectionPositive {d N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (k : Fin d) (n : ℕ) (c : Fin n → ℂ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ a, 0 < x a k) :
    0 ≤ (∑ a, ∑ b, conj (c a) * c b *
      (twoPointFn (productCosineNetworkMeasure d N m) (productCosineNetworkField d N)
        (WithLp.toLp 2 (Function.update (x a).ofLp k (-(x a).ofLp k))) (x b) : ℂ)).re := by
  have : IsProbabilityMeasure (productCosineNetworkMeasure d N m) :=
    isProbabilityMeasure_productCosineNetworkMeasure d N hm
  let μ := productCosineNetworkMeasure d N m
  let dcoeff : Fin n → ℂ := fun a => c a * (Real.exp (-m * x a k) : ℂ)
  let g : Fin n → (Fin d → Fin N → ℝ × ℝ) → ℝ := fun a θ =>
    ∏ i ∈ Finset.univ.erase k, cosineNetworkField N 1 (θ i) (x a i)
  have hg_cont : ∀ a, Continuous (g a) := fun a =>
    continuous_finset_prod_real (Finset.univ.erase k)
      (fun i (θ : Fin d → Fin N → ℝ × ℝ) => cosineNetworkField N 1 (θ i) (x a i))
      fun i _ => (continuous_cosineNetworkField_one N (x a i)).comp (continuous_apply i)
  let C1 := (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * Real.sqrt 2)
  let C := C1 ^ (Finset.univ.erase k).card
  have hg_bound : ∀ a θ, |g a θ| ≤ C := fun a θ => by
    dsimp only [g, C]; rw [Finset.abs_prod]
    exact prod_le_const_of_nonneg (Finset.univ.erase k)
      (fun i => |cosineNetworkField N 1 (θ i) (x a i)|) C1
      (fun _ _ => abs_nonneg _) (fun i _ => abs_cosineNetworkField_one_le N (θ i) (x a i))
  have hfactor : ∀ a b : Fin n,
      twoPointFn μ (productCosineNetworkField d N)
        (WithLp.toLp 2 (Function.update (x a).ofLp k (-(x a).ofLp k))) (x b) =
        Real.exp (-m * x a k) * Real.exp (-m * x b k) * ∫ θ, g a θ * g b θ ∂μ := by
    intro a b
    rw [productCosineNetwork_twoPointFn_eq hN hm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term :
        Real.exp (-m * |(WithLp.toLp 2 (Function.update (x a).ofLp k (-(x a).ofLp k))) k -
          x b k|) = Real.exp (-m * x a k) * Real.exp (-m * x b k) := by
      simp only [Function.update_self]
      rw [abs_of_neg (by linarith [hx a, hx b] : -(x a).ofLp k - (x b).ofLp k < 0), ← Real.exp_add]
      congr 1; ring
    rw [hk_term]; congr 1
    have hprod_g : ∀ θ : Fin d → Fin N → ℝ × ℝ,
        g a θ * g b θ = ∏ i ∈ Finset.univ.erase k,
          (cosineNetworkField N 1 (θ i) (x a i) *
            cosineNetworkField N 1 (θ i) (x b i)) := fun θ => by
      simp only [g, Finset.prod_mul_distrib]
    simp_rw [hprod_g]
    let μ₀ := cosineNetworkMeasure N (cauchyDensityMeasure m)
    have : IsProbabilityMeasure (cauchyDensityMeasure m) :=
      isProbabilityMeasure_cauchyDensityMeasure hm
    have : IsProbabilityMeasure μ₀ := inferInstance
    let hfac : Fin d → (Fin N → ℝ × ℝ) → ℝ := fun i θi =>
      if i ∈ Finset.univ.erase k then
        cosineNetworkField N 1 θi (x a i) * cosineNetworkField N 1 θi (x b i)
      else 1
    have hprod_all : ∀ θ : Fin d → Fin N → ℝ × ℝ,
        (∏ i ∈ Finset.univ.erase k,
          (cosineNetworkField N 1 (θ i) (x a i) * cosineNetworkField N 1 (θ i) (x b i))) =
          ∏ i : Fin d, hfac i (θ i) := by
      intro θ
      rw [← Finset.mul_prod_erase Finset.univ (fun i => hfac i (θ i)) (Finset.mem_univ k)]
      have hk1 : hfac k (θ k) = 1 := by simp [hfac]
      rw [hk1, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      dsimp only [hfac]; exact (ite_eq_left_iff.mpr fun hnot => absurd hi hnot).symm
    simp_rw [hprod_all]
    have hint_hfac : ∀ i : Fin d, Integrable (hfac i) μ₀ := fun i => by
      dsimp only [hfac]; split_ifs
      · exact integrable_cosineNetworkField_mul_self N hm (x a i) (x b i)
      · exact integrable_const 1
    dsimp only [μ]; rw [productCosineNetworkMeasure]
    change ∏ i ∈ Finset.univ.erase k,
        Real.exp (-m * |Function.update (x a).ofLp k (-(x a).ofLp k) i - (x b).ofLp i|) =
      ∫ θ : Fin d → Fin N → ℝ × ℝ, ∏ i : Fin d, hfac i (θ i) ∂(Measure.pi fun _ : Fin d => μ₀)
    rw [MeasureTheory.integral_fintype_prod_eq_prod hfac]
    have hrest : ∏ i : Fin d, ∫ θi, hfac i θi ∂μ₀ =
        ∏ i ∈ Finset.univ.erase k, ∫ θi, hfac i θi ∂μ₀ := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => ∫ θi, hfac i θi ∂μ₀) (Finset.mem_univ k)]
      have hk1 : ∫ θi, hfac k θi ∂μ₀ = 1 := by
        have : hfac k = fun _ => 1 := by ext θi; simp [hfac]
        rw [this, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hk1, one_mul]
    rw [hrest]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hi_eq : hfac i = fun θi =>
        cosineNetworkField N 1 θi (x a i) * cosineNetworkField N 1 θi (x b i) := by
      ext θi; dsimp only [hfac]; exact ite_eq_left_iff.mpr fun hnot => absurd hi hnot
    rw [hi_eq]
    change Real.exp (-m * |x a i - x b i|) =
      ∫ θi, cosineNetworkField N 1 θi (x a i) * cosineNetworkField N 1 θi (x b i) ∂μ₀
    dsimp only [μ₀]
    rw [cosineNetwork_twoPointFn_eq (cauchyDensityMeasure m) hN zero_le_one (x a i) (x b i),
      one_mul, integral_cos_cauchyDensity hm]
  have hint_pair : ∀ a b : Fin n,
      Integrable (fun θ => conj (dcoeff a) * dcoeff b * ((g a θ * g b θ : ℝ) : ℂ)) μ := by
    intro a b
    have hcont_ab :
        Continuous (fun θ => conj (dcoeff a) * dcoeff b * ((g a θ * g b θ : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp ((hg_cont a).mul (hg_cont b)))
    refine Integrable.of_bound hcont_ab.aestronglyMeasurable
      (‖conj (dcoeff a) * dcoeff b‖ * (C * C)) (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hg_bound a θ) (hg_bound b θ) (abs_nonneg _) (by positivity)) (norm_nonneg _)
  have hsum_eq :
      (∑ a, ∑ b, conj (c a) * c b *
        (twoPointFn μ (productCosineNetworkField d N)
          (WithLp.toLp 2 (Function.update (x a).ofLp k (-(x a).ofLp k))) (x b) : ℂ)) =
        ∫ θ, (∑ a, ∑ b, conj (dcoeff a) * dcoeff b * ((g a θ * g b θ : ℝ) : ℂ)) ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hint_pair a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun b _ => hint_pair a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hint_real : Integrable (fun θ => g a θ * g b θ) μ :=
      Integrable.of_bound ((hg_cont a).mul (hg_cont b)).aestronglyMeasurable (C * C)
        (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bound a θ) (hg_bound b θ) (abs_nonneg _) (by positivity))
    have hofReal : ((∫ θ, g a θ * g b θ ∂μ : ℝ) : ℂ) = ∫ θ, ((g a θ * g b θ : ℝ) : ℂ) ∂μ := by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_real]; rfl
    rw [hfactor a b, Complex.ofReal_mul, Complex.ofReal_mul, hofReal, integral_const_mul]
    dsimp only [dcoeff]; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hsum_eq, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm
      (integrable_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => hint_pair a b)]
  refine integral_nonneg fun θ => ?_
  simp only [Complex.reCLM_apply]
  have hsq :
      (∑ a, ∑ b, conj (dcoeff a) * dcoeff b * ((g a θ * g b θ : ℝ) : ℂ)) =
        conj (∑ b, dcoeff b * (g b θ : ℂ)) * (∑ b, dcoeff b * (g b θ : ℂ)) := by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hsq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Two-point reflection positivity `(R4)` across `{x | x 0 = 0}` for the `(m' + 1)`-dimensional
product cosine network at every width `N ≥ 1`. -/
theorem productCosineNetwork_twoPointReflectionPositive {m' N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) :
    IsTwoPointReflectionPositive (productCosineNetworkMeasure (m' + 1) N m)
      (productCosineNetworkField (m' + 1) N) := fun n c x hx =>
  productCosineNetwork_axisReflectionPositive (d := m' + 1) hN hm 0 n c x hx

private def diagSwapFun (m' : ℕ) (x : EuclideanSpace ℝ (Fin (m' + 2))) :
    EuclideanSpace ℝ (Fin (m' + 2)) :=
  WithLp.toLp 2 fun i =>
    if i = 0 then (x 0 + x 1) / Real.sqrt 2
    else if i = 1 then (x 0 - x 1) / Real.sqrt 2
    else x i

private theorem diagSwapFun_apply_zero (m' : ℕ) (x : EuclideanSpace ℝ (Fin (m' + 2))) :
    diagSwapFun m' x 0 = (x 0 + x 1) / Real.sqrt 2 := by simp [diagSwapFun]

private theorem diagSwapFun_apply_one (m' : ℕ) (x : EuclideanSpace ℝ (Fin (m' + 2))) :
    diagSwapFun m' x 1 = (x 0 - x 1) / Real.sqrt 2 := by simp [diagSwapFun]

private theorem diagSwapFun_apply_of_ne {m' : ℕ} (x : EuclideanSpace ℝ (Fin (m' + 2)))
    {i : Fin (m' + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    diagSwapFun m' x i = x i := by simp [diagSwapFun, h0, h1]

private theorem diagSwapFun_involutive (m' : ℕ) (x : EuclideanSpace ℝ (Fin (m' + 2))) :
    diagSwapFun m' (diagSwapFun m' x) = x := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i
  by_cases h0 : i = 0
  · subst h0; rw [diagSwapFun_apply_zero, diagSwapFun_apply_zero, diagSwapFun_apply_one]
    field_simp [hne]; rw [hs2]; ring
  · by_cases h1 : i = 1
    · subst h1; rw [diagSwapFun_apply_one, diagSwapFun_apply_zero, diagSwapFun_apply_one]
      field_simp [hne]; rw [hs2]; ring
    · rw [diagSwapFun_apply_of_ne _ h0 h1, diagSwapFun_apply_of_ne _ h0 h1]

/-- Orthogonal `45°` reflection-rotation on `EuclideanSpace ℝ (Fin (m' + 2))` sending
`(x₀, x₁, x₂, …)` to `((x₀ + x₁)/√2, (x₀ - x₁)/√2, x₂, …)`. -/
private def diagSwapIso (m' : ℕ) :
    EuclideanSpace ℝ (Fin (m' + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m' + 2)) where
  toFun := diagSwapFun m'
  invFun := diagSwapFun m'
  left_inv := diagSwapFun_involutive m'
  right_inv := diagSwapFun_involutive m'
  map_add' x y := by
    ext i
    by_cases h0 : i = 0
    · subst h0; simp only [PiLp.add_apply, diagSwapFun_apply_zero]; ring
    · by_cases h1 : i = 1
      · subst h1; simp only [PiLp.add_apply, diagSwapFun_apply_one]; ring
      · simp only [PiLp.add_apply, diagSwapFun_apply_of_ne _ h0 h1]
  map_smul' r x := by
    ext i
    by_cases h0 : i = 0
    · subst h0
      simp only [PiLp.smul_apply, smul_eq_mul, diagSwapFun_apply_zero, RingHom.id_apply]; ring
    · by_cases h1 : i = 1
      · subst h1
        simp only [PiLp.smul_apply, smul_eq_mul, diagSwapFun_apply_one, RingHom.id_apply]; ring
      · simp only [PiLp.smul_apply, smul_eq_mul, diagSwapFun_apply_of_ne _ h0 h1, RingHom.id_apply]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [diagSwapFun_apply_zero, diagSwapFun_apply_one]
    have hrest : ∀ j : Fin m', diagSwapFun m' x j.succ.succ = x j.succ.succ := fun j =>
      diagSwapFun_apply_of_ne x (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    simp_rw [hrest]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h01 : ((x 0 + x 1) / Real.sqrt 2) ^ 2 + ((x 0 - x 1) / Real.sqrt 2) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 := by rw [div_pow, div_pow, hs2]; ring
    linarith [h01]

/-- **Failure of rotation invariance `(R2)` in `d ≥ 2`:** The `(m' + 2)`-dimensional product
cosine network is not Euclidean-invariant (`exp(-m) ≠ exp(-m √2)` under a `45°` rotation of
the first basis vector), demonstrating that dropping `(R2)` escapes the higher-dimensional no-go
obstruction. -/
theorem productCosineNetwork_not_rotationInvariant {m' N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) :
    ¬ IsEuclideanInvariantTwoPoint (productCosineNetworkMeasure (m' + 2) N m)
      (productCosineNetworkField (m' + 2) N) := by
  intro hinv
  let e0 : EuclideanSpace ℝ (Fin (m' + 2)) := EuclideanSpace.single 0 1
  have heq := hinv (diagSwapIso m').toIsometryEquiv e0 0
  rw [productCosineNetwork_twoPointFn_eq hN hm, productCosineNetwork_twoPointFn_eq hN hm] at heq
  have hrhs :
      (∏ i : Fin (m' + 2), Real.exp (-m * |e0 i - (0 : EuclideanSpace ℝ (Fin (m' + 2))) i|)) =
      Real.exp (-m) := by
    rw [Fin.prod_univ_succ]
    have h0 : e0 0 = 1 := by simp [e0]
    have hrest : ∀ j : Fin (m' + 1), e0 j.succ = 0 := fun j => by simp [e0]
    simp [h0, hrest]
  have hlhs : (∏ i : Fin (m' + 2),
      Real.exp (-m * |(diagSwapIso m').toIsometryEquiv e0 i -
        (diagSwapIso m').toIsometryEquiv 0 i|)) =
      Real.exp (-m * Real.sqrt 2) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h00 : (diagSwapIso m').toIsometryEquiv 0 = 0 := map_zero (diagSwapIso m')
    have hu0 : (diagSwapIso m').toIsometryEquiv e0 0 = 1 / Real.sqrt 2 := by
      change diagSwapFun m' e0 0 = 1 / Real.sqrt 2; rw [diagSwapFun_apply_zero]; simp [e0]
    have hu1 : (diagSwapIso m').toIsometryEquiv e0 1 = 1 / Real.sqrt 2 := by
      change diagSwapFun m' e0 1 = 1 / Real.sqrt 2; rw [diagSwapFun_apply_one]; simp [e0]
    have hrest : ∀ j : Fin m', (diagSwapIso m').toIsometryEquiv e0 j.succ.succ = 0 := fun j => by
      change diagSwapFun m' e0 j.succ.succ = 0
      rw [diagSwapFun_apply_of_ne e0 (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]; simp [e0]
    simp only [h00, PiLp.zero_apply, sub_zero, hu0, Fin.succ_zero_eq_one, hu1, hrest,
      abs_zero, mul_zero, Real.exp_zero, Finset.prod_const_one, mul_one]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), ← Real.exp_add]
    congr 1
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [hs2]; ring
  rw [hlhs, hrhs] at heq
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact (Real.exp_lt_exp.mpr (by nlinarith)).ne heq

end EscapeTwoRotationInvariance

end Papers.arxiv_2608_21523
