module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Kittler, Sara Atito, Muhammad Awais,
   "Information theoretic underpinning of self-supervised learning by clustering",
   arXiv:2605.11870 (v1), https://arxiv.org/abs/2605.11870. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Preliminaries: Gaussian Mixture Posteriors, Softmax Reduction, and KL Distillation

Formalizes Section 3 (Preliminaries) of Kittler, Atito, and Awais (`arXiv:2605.11870v1`),
establishing the Gaussian mixture clustering posterior, its reduction to inner-product softmax on
equal-norm cluster weight vectors with uniform priors, non-negativity and exact minimizer
characterization of the dataset Kullback-Leibler distillation objective, and exact gradients with
respect to cluster mean vectors.

## Main declarations

- `Papers.arxiv_2605_11870.gaussianKernel`: unnormalized isotropic Gaussian cluster weight
  $P(y) \exp(-\lVert z - w_y \rVert^2 / \tau)$.
- `Papers.arxiv_2605_11870.gaussianMixtureDensity` and
  `Papers.arxiv_2605_11870.gaussianMixtureDensity_eq_one`: normalized Gaussian mixture density
  $p(z) = \beta^{-1} \sum_y P(y)\exp(-\lVert z - w_y \rVert^2 / \tau)$ integrating to $1$ on
  `EuclideanSpace ℝ (Fin d)` for $\beta = (\sqrt{\pi \tau})^d$.
- `Papers.arxiv_2605_11870.gaussianPosterior`: normalized Gaussian mixture cluster posterior
  $P(y \mid z)$ (Eq. (1)).
- `Papers.arxiv_2605_11870.softmaxPosterior`: inner-product softmax cluster posterior
  (`Finset.univ.softmax (fun j ↦ ⟪z, w_j⟫_ℝ / τ) y`, Eq. (6)).
- `Papers.arxiv_2605_11870.gaussianPosterior_eq_softmaxPosterior`: exact equivalence between
  `gaussianPosterior` at temperature $2\tau$ and `softmaxPosterior` at temperature $\tau$ for
  equal-norm weight vectors and uniform positive priors.
- `Papers.arxiv_2605_11870.datasetKLDiv`: dataset KL-divergence distillation objective
  $J_{\mathrm{KL}}(Q \parallel P)$ (Eq. (2)), its entropy/cross-entropy decomposition,
  non-negativity, and unique minimizer $Q = P$ (Eq. (7)).
- `Papers.arxiv_2605_11870.hasGradientAt_gaussianPosterior` and
  `Papers.arxiv_2605_11870.hasGradientAt_neg_mul_log_gaussianPosterior`: exact gradients of
  $P(y \mid z)$ and $-Q(y \mid z)\log P(y \mid z)$ with respect to $w_y$ (Eqs. (3)–(5)).

## Source correspondence

- `sec/S3Preliminaries.tex:5-6` ($p(\mathbf{z})$): `gaussianMixtureDensity`,
  `gaussianMixtureDensity_nonneg`, `integrable_gaussianMixtureDensity`,
  `gaussianMixtureDensity_eq_one`
- `sec/S3Preliminaries.tex:10-11` (Eq. (1)): `gaussianPosterior`,
  `gaussianPosterior_eq_div_gaussianMixtureDensity`
- `sec/S3Preliminaries.tex:19-31` (Eq. (2)): `datasetKLDiv`,
  `datasetKLDiv_eq_sum_log_sub_sum_log`, `datasetKLDiv_nonneg`
- `sec/S3Preliminaries.tex:38-51` (Eqs. (3)–(5)):
  `hasGradientAt_gaussianPosterior`, `hasGradientAt_neg_mul_log_gaussianPosterior`,
  `hasGradientAt_pointKLDiv_gaussianPosterior`
- `sec/S3Preliminaries.tex:60-62` (Eq. (6)): `softmaxPosterior`,
  `gaussianPosterior_eq_softmaxPosterior`
- `sec/S3Preliminaries.tex:67-68` (Eq. (7)): `datasetKLDiv_eq_zero_iff`

## Formalization notes

Equations (4) and (5) (`sec/S3Preliminaries.tex:43-51`) carry an opposite sign
(and omit the factor `2` from $\nabla_{w_y}\lVert z - w_y \rVert^2 = -2(z - w_y)$). See
`README.md#formalization-notes` and `Papers/arxiv_2605_11870/Errata.lean`.
In `gaussianPosterior_eq_softmaxPosterior`, the Gaussian-to-softmax factor of `2` from expanding
$\lVert z - w_y \rVert^2$ is kept explicit by evaluating `gaussianPosterior` at temperature `2 * τ`
to match `softmaxPosterior` at temperature `τ` (whereas Eq. (6) implicitly absorbs `2` into `τ`).
-/

namespace Papers.arxiv_2605_11870

open Finset Real InnerProductSpace
open scoped RealInnerProductSpace

public section

section GaussianKernel

variable {E : Type*} [NormedAddCommGroup E] {κ : Type*}

/-- Unnormalized isotropic Gaussian cluster weight `prior y * exp (-‖z - w y‖ ^ 2 / τ)` for
temperature `τ`, cluster mean `w y`, cluster prior `prior y`, and representation vector `z`. -/
noncomputable def gaussianKernel (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) : ℝ :=
  prior y * Real.exp (-(‖z - w y‖ ^ 2 / τ))

lemma gaussianKernel_def (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) :
    gaussianKernel τ w prior z y = prior y * Real.exp (-(‖z - w y‖ ^ 2 / τ)) := by
  exact rfl

@[simp]
lemma gaussianKernel_apply (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) :
    gaussianKernel τ w prior z y = prior y * Real.exp (-(‖z - w y‖ ^ 2 / τ)) := by
  exact rfl

lemma gaussianKernel_nonneg {prior : κ → ℝ} (hprior : ∀ y, 0 ≤ prior y)
    (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 ≤ gaussianKernel τ w prior z y :=
  mul_nonneg (hprior y) (Real.exp_nonneg _)

lemma gaussianKernel_pos {prior : κ → ℝ} (hprior : ∀ y, 0 < prior y)
    (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 < gaussianKernel τ w prior z y :=
  mul_pos (hprior y) (Real.exp_pos _)

end GaussianKernel

section GaussianPosterior

variable {E : Type*} [NormedAddCommGroup E] {κ : Type*} [Fintype κ]

/-- Gaussian mixture density `p(z) = (1 / β) * ∑ y, gaussianKernel τ w prior z y`, where `β` is a
constant scaling parameter (independent of `z`, equal to `√(π * τ) ^ d` on
`EuclideanSpace ℝ (Fin d)`) ensuring that `p(z)` satisfies the axiomatic properties of a
probability density (`0 ≤ p z` and `∫ z, p z = 1`). -/
noncomputable def gaussianMixtureDensity (β τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) : ℝ :=
  β⁻¹ * ∑ y : κ, gaussianKernel τ w prior z y

@[simp]
lemma gaussianMixtureDensity_apply (β τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) :
    gaussianMixtureDensity β τ w prior z = β⁻¹ * ∑ y : κ, gaussianKernel τ w prior z y := by
  exact rfl

lemma gaussianMixtureDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) {prior : κ → ℝ}
    (hprior : ∀ y, 0 ≤ prior y) (τ : ℝ) (w : κ → E) (z : E) :
    0 ≤ gaussianMixtureDensity β τ w prior z :=
  mul_nonneg (inv_nonneg.mpr hβ)
    (Finset.sum_nonneg fun y _ ↦ gaussianKernel_nonneg hprior τ w z y)

section DensityIntegral

open MeasureTheory

private lemma exp_neg_norm_sq_div_comp {d : ℕ} (τ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x : Fin d → ℝ) :
    Real.exp (-(‖WithLp.toLp 2 x - v‖ ^ 2 / τ)) =
      ∏ i : Fin d, Real.exp (-((x i - WithLp.ofLp v i) ^ 2 / τ)) := by
  have hnorm : ‖WithLp.toLp 2 x - v‖ ^ 2 =
      ∑ i : Fin d, (x i - WithLp.ofLp v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]

private lemma integrable_exp_neg_norm_sq_div {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖z - v‖ ^ 2 / τ))) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have h1d : ∀ i : Fin d,
      Integrable (fun t : ℝ ↦ Real.exp (-((t - WithLp.ofLp v i) ^ 2 / τ))) := by
    intro i
    have hbase : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / τ))) := by
      have h0 := integrable_exp_neg_mul_sq (one_div_pos.mpr hτ)
      simpa only [neg_mul, one_div, inv_mul_eq_div] using h0
    exact hbase.comp_sub_right (WithLp.ofLp v i)
  have hprod : Integrable (fun x : Fin d → ℝ ↦ Real.exp (-(‖e x - v‖ ^ 2 / τ))) := by
    have hpi := Integrable.fintype_prod h1d
    refine hpi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (exp_neg_norm_sq_div_comp τ v x).symm
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hprod

private lemma integral_exp_neg_norm_sq_div {d : ℕ} (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(‖z - v‖ ^ 2 / τ)) =
      Real.sqrt (Real.pi * τ) ^ d := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.integral_comp']
  have hfun : (fun x : Fin d → ℝ ↦ Real.exp (-(‖e x - v‖ ^ 2 / τ))) =
      fun x ↦ ∏ i : Fin d, Real.exp (-((x i - WithLp.ofLp v i) ^ 2 / τ)) :=
    funext (exp_neg_norm_sq_div_comp τ v)
  rw [hfun, integral_fin_nat_prod_volume_eq_prod (E := fun _ ↦ ℝ)
    (fun i t ↦ Real.exp (-((t - WithLp.ofLp v i) ^ 2 / τ)))]
  have h1d : ∀ i : Fin d,
      ∫ t : ℝ, Real.exp (-((t - WithLp.ofLp v i) ^ 2 / τ)) = Real.sqrt (Real.pi * τ) := by
    intro i
    rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(t ^ 2 / τ))) (WithLp.ofLp v i)]
    have hgauss : ∫ t : ℝ, Real.exp (-(1 / τ) * t ^ 2) = Real.sqrt (Real.pi / (1 / τ)) :=
      integral_gaussian (1 / τ)
    simpa only [neg_mul, one_div, inv_mul_eq_div, div_inv_eq_mul] using hgauss
  simp [h1d]

/-- Integrability of the Gaussian mixture density `gaussianMixtureDensity β τ w prior` over
`EuclideanSpace ℝ (Fin d)` for positive temperature `0 < τ`. -/
theorem integrable_gaussianMixtureDensity {d : ℕ} (β : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (w : κ → EuclideanSpace ℝ (Fin d)) (prior : κ → ℝ) :
    Integrable (gaussianMixtureDensity β τ w prior) := by
  have hsum : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∑ y : κ, gaussianKernel τ w prior z y) :=
    integrable_finsetSum Finset.univ fun y _ ↦
      (integrable_exp_neg_norm_sq_div hτ (w y)).const_mul (prior y)
  change Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
    β⁻¹ * ∑ y : κ, gaussianKernel τ w prior z y)
  exact hsum.const_mul β⁻¹

/-- Normalization property of the Gaussian mixture density (`sec/S3Preliminaries.tex:5-6`): on
`EuclideanSpace ℝ (Fin d)`, for `0 < τ` and cluster priors summing to `1`, choosing the constant
scaling parameter `β = √(π * τ) ^ d` ensures `∫ z, gaussianMixtureDensity β τ w prior z = 1`. -/
theorem gaussianMixtureDensity_eq_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (w : κ → EuclideanSpace ℝ (Fin d)) {prior : κ → ℝ} (hprior_sum : ∑ y : κ, prior y = 1) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      gaussianMixtureDensity (Real.sqrt (Real.pi * τ) ^ d) τ w prior z = 1 := by
  have hβ_pos : 0 < Real.sqrt (Real.pi * τ) ^ d :=
    pow_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)) d
  have hker : ∀ y ∈ (Finset.univ : Finset κ),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel τ w prior z y) := fun y _ ↦
    (integrable_exp_neg_norm_sq_div hτ (w y)).const_mul (prior y)
  simp only [gaussianMixtureDensity, integral_const_mul]
  rw [integral_finsetSum Finset.univ hker]
  have hterm : ∀ y : κ, ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel τ w prior z y =
      prior y * Real.sqrt (Real.pi * τ) ^ d := by
    intro y
    simp only [gaussianKernel_apply, integral_const_mul, integral_exp_neg_norm_sq_div τ (w y)]
  simp only [hterm, ← Finset.sum_mul, hprior_sum, one_mul, inv_mul_cancel₀ hβ_pos.ne']

example :
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[-1, 0]]
    let prior : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    (∀ z, 0 ≤ gaussianMixtureDensity (Real.sqrt (Real.pi * 1) ^ 2) 1 w prior z) ∧
      Integrable (gaussianMixtureDensity (Real.sqrt (Real.pi * 1) ^ 2) 1 w prior) ∧
      ∫ z : EuclideanSpace ℝ (Fin 2),
        gaussianMixtureDensity (Real.sqrt (Real.pi * 1) ^ 2) 1 w prior z = 1 := by
  refine ⟨fun z ↦ gaussianMixtureDensity_nonneg (by positivity) (fun _ ↦ by norm_num) 1 _ z,
    integrable_gaussianMixtureDensity _ one_pos _ _,
    gaussianMixtureDensity_eq_one one_pos _ (by simp)⟩

end DensityIntegral

/-- Student cluster assignment posterior under an isotropic Gaussian mixture model:
`P(y | z) = gaussianKernel τ w prior z y / ∑ j, gaussianKernel τ w prior z j`. -/
noncomputable def gaussianPosterior (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) : ℝ :=
  gaussianKernel τ w prior z y / ∑ j : κ, gaussianKernel τ w prior z j

lemma gaussianPosterior_def (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) :
    gaussianPosterior τ w prior z y =
      gaussianKernel τ w prior z y / ∑ j : κ, gaussianKernel τ w prior z j := by
  exact rfl

@[simp]
lemma gaussianPosterior_apply (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) :
    gaussianPosterior τ w prior z y =
      gaussianKernel τ w prior z y / ∑ j : κ, gaussianKernel τ w prior z j := by
  exact rfl

/-- Bayes' rule linking `gaussianMixtureDensity` and `gaussianPosterior`: for any nonzero scaling
constant `β ≠ 0`, `β⁻¹` cancels between the scaled cluster density and the mixture density `p(z)`.
-/
theorem gaussianPosterior_eq_div_gaussianMixtureDensity {β : ℝ} (hβ : β ≠ 0) (τ : ℝ)
    (w : κ → E) (prior : κ → ℝ) (z : E) (y : κ) :
    gaussianPosterior τ w prior z y =
      (β⁻¹ * gaussianKernel τ w prior z y) / gaussianMixtureDensity β τ w prior z := by
  rw [gaussianMixtureDensity_apply, gaussianPosterior_apply,
    mul_div_mul_left _ _ (inv_ne_zero hβ)]

lemma gaussianPosterior_nonneg {prior : κ → ℝ} (hprior : ∀ y, 0 ≤ prior y)
    (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 ≤ gaussianPosterior τ w prior z y :=
  div_nonneg (gaussianKernel_nonneg hprior τ w z y)
    (Finset.sum_nonneg fun j _ ↦ gaussianKernel_nonneg hprior τ w z j)

lemma gaussianPosterior_pos [Nonempty κ] {prior : κ → ℝ} (hprior : ∀ y, 0 < prior y)
    (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 < gaussianPosterior τ w prior z y :=
  div_pos (gaussianKernel_pos hprior τ w z y)
    (Finset.sum_pos (fun j _ ↦ gaussianKernel_pos hprior τ w z j) Finset.univ_nonempty)

theorem sum_gaussianPosterior [Nonempty κ] {prior : κ → ℝ} (hprior : ∀ y, 0 < prior y)
    (τ : ℝ) (w : κ → E) (z : E) :
    ∑ y : κ, gaussianPosterior τ w prior z y = 1 := by
  have hsum : 0 < ∑ j : κ, gaussianKernel τ w prior z j :=
    Finset.sum_pos (fun j _ ↦ gaussianKernel_pos hprior τ w z j) Finset.univ_nonempty
  simp only [gaussianPosterior_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

theorem isSimplexWeightOn_gaussianPosterior [Nonempty κ] {prior : κ → ℝ}
    (hprior : ∀ y, 0 < prior y) (τ : ℝ) (w : κ → E) (z : E) :
    (Finset.univ : Finset κ).IsSimplexWeightOn (gaussianPosterior τ w prior z) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun y _ ↦ gaussianPosterior_nonneg (fun j ↦ (hprior j).le) τ w z y,
    sum_gaussianPosterior hprior τ w z⟩

/-- Log-prior-shifted softmax representation of `gaussianPosterior` when `0 < prior y` for all
`y`. -/
theorem gaussianPosterior_eq_softmax {prior : κ → ℝ} (hprior : ∀ y, 0 < prior y)
    (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    gaussianPosterior τ w prior z y =
      Finset.univ.softmax (fun j ↦ Real.log (prior j) - ‖z - w j‖ ^ 2 / τ) y := by
  have hkern : ∀ j : κ,
      gaussianKernel τ w prior z j = Real.exp (Real.log (prior j) - ‖z - w j‖ ^ 2 / τ) := by
    intro j
    rw [gaussianKernel_apply, sub_eq_add_neg (Real.log (prior j)), Real.exp_add,
      Real.exp_log (hprior j)]
  simp only [gaussianPosterior_apply, Finset.softmax_apply, hkern]

end GaussianPosterior

section SoftmaxReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Type*} [Fintype κ]

/-- Inner-product softmax cluster assignment posterior
`Finset.univ.softmax (fun j ↦ ⟪z, w j⟫ / τ) y` for cluster weight vectors `w : κ → E`,
temperature `τ`, and representation vector `z`. -/
noncomputable def softmaxPosterior (τ : ℝ) (w : κ → E) (z : E) (y : κ) : ℝ :=
  Finset.univ.softmax (fun j ↦ ⟪z, w j⟫_ℝ / τ) y

lemma softmaxPosterior_def (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    softmaxPosterior τ w z y = Finset.univ.softmax (fun j ↦ ⟪z, w j⟫_ℝ / τ) y := by
  exact rfl

@[simp]
lemma softmaxPosterior_apply (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    softmaxPosterior τ w z y = Finset.univ.softmax (fun j ↦ ⟪z, w j⟫_ℝ / τ) y := by
  exact rfl

lemma softmaxPosterior_nonneg (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 ≤ softmaxPosterior τ w z y :=
  Finset.softmax_nonneg _ _ _

lemma softmaxPosterior_pos [Nonempty κ] (τ : ℝ) (w : κ → E) (z : E) (y : κ) :
    0 < softmaxPosterior τ w z y :=
  Finset.softmax_pos Finset.univ_nonempty _ _

theorem sum_softmaxPosterior [Nonempty κ] (τ : ℝ) (w : κ → E) (z : E) :
    ∑ y : κ, softmaxPosterior τ w z y = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

theorem isSimplexWeightOn_softmaxPosterior [Nonempty κ] (τ : ℝ) (w : κ → E) (z : E) :
    (Finset.univ : Finset κ).IsSimplexWeightOn (softmaxPosterior τ w z) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- When all cluster weight vectors share a common Euclidean norm `r` (such as unit vectors on a
hypersphere, `r = 1`) and cluster priors are uniform (`prior j = p₀ > 0`), the isotropic Gaussian
mixture posterior at temperature `2 * τ` coincides identically with `softmaxPosterior` at
temperature `τ`. -/
theorem gaussianPosterior_eq_softmaxPosterior {τ r p₀ : ℝ} (hτ : τ ≠ 0) (hp₀ : 0 < p₀)
    {w : κ → E} (hw : ∀ j : κ, ‖w j‖ = r) (z : E) (y : κ) :
    gaussianPosterior (2 * τ) w (fun _ ↦ p₀) z y = softmaxPosterior τ w z y := by
  rw [gaussianPosterior_eq_softmax (fun _ ↦ hp₀), softmaxPosterior_apply]
  have hlog : ∀ j : κ, Real.log p₀ - ‖z - w j‖ ^ 2 / (2 * τ) =
      ⟪z, w j⟫_ℝ / τ + (Real.log p₀ - (‖z‖ ^ 2 + r ^ 2) / (2 * τ)) := by
    intro j
    have hnorm : ‖z - w j‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, w j⟫_ℝ + r ^ 2 := by
      rw [norm_sub_sq_real, hw j]
    rw [hnorm]
    field_simp [hτ]
    ring
  have hfun : (fun j : κ ↦ Real.log p₀ - ‖z - w j‖ ^ 2 / (2 * τ)) =
      fun j : κ ↦ ⟪z, w j⟫_ℝ / τ + (Real.log p₀ - (‖z‖ ^ 2 + r ^ 2) / (2 * τ)) :=
    funext hlog
  rw [hfun, Finset.softmax_add_const]

end SoftmaxReduction

section DistillationKL

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dataset Kullback-Leibler divergence objective
`J_{KL}(Q ‖ P) = ∑ i, ∑ y, Q i y * Real.log (Q i y / P i y)` summed over training samples `i : ι`
and clusters `y : κ`. -/
noncomputable def datasetKLDiv (Q P : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, InformationTheory.discreteKLDiv (Q i) (P i)

lemma datasetKLDiv_def (Q P : ι → κ → ℝ) :
    datasetKLDiv Q P = ∑ i : ι, InformationTheory.discreteKLDiv (Q i) (P i) := by
  exact rfl

@[simp]
lemma datasetKLDiv_apply (Q P : ι → κ → ℝ) :
    datasetKLDiv Q P = ∑ i : ι, InformationTheory.discreteKLDiv (Q i) (P i) := by
  exact rfl

lemma datasetKLDiv_eq_sum_mul_log_div (Q P : ι → κ → ℝ) :
    datasetKLDiv Q P = ∑ i : ι, ∑ y : κ, Q i y * Real.log (Q i y / P i y) := by
  simp only [datasetKLDiv_apply, InformationTheory.discreteKLDiv_eq_sum]

/-- Entropy plus cross-entropy decomposition of `datasetKLDiv`:
`J_{KL}(Q ‖ P) = ∑ i, ∑ y, Q i y * log (Q i y) - ∑ i, ∑ y, Q i y * log (P i y)` when the support
of `Q i` is contained in that of `P i` for every sample `i`. -/
theorem datasetKLDiv_eq_sum_log_sub_sum_log {Q P : ι → κ → ℝ}
    (hsupp : ∀ i y, P i y = 0 → Q i y = 0) :
    datasetKLDiv Q P =
      (∑ i : ι, ∑ y : κ, Q i y * Real.log (Q i y)) -
        (∑ i : ι, ∑ y : κ, Q i y * Real.log (P i y)) := by
  rw [datasetKLDiv_eq_sum_mul_log_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hQy : Q i y = 0
  · simp [hQy]
  · have hPy : P i y ≠ 0 := fun h ↦ hQy (hsupp i y h)
    rw [Real.log_div hQy hPy]
    ring

/-- Non-negativity of the dataset KL-divergence distillation objective (`J_{KL}(Q ‖ P) ≥ 0`) when
each `Q i` and `P i` is a simplex weight distribution and `P i y = 0 → Q i y = 0`. -/
theorem datasetKLDiv_nonneg {Q P : ι → κ → ℝ}
    (hQ : ∀ i, (Finset.univ : Finset κ).IsSimplexWeightOn (Q i))
    (hP : ∀ i, (Finset.univ : Finset κ).IsSimplexWeightOn (P i))
    (hsupp : ∀ i y, P i y = 0 → Q i y = 0) :
    0 ≤ datasetKLDiv Q P := by
  simp only [Finset.isSimplexWeightOn_iff] at hQ hP
  rw [datasetKLDiv_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact InformationTheory.discreteKLDiv_nonneg
    (fun y ↦ (hQ i).1 y (Finset.mem_univ y))
    (fun y ↦ (hP i).1 y (Finset.mem_univ y))
    (hQ i).2 (hP i).2 (hsupp i)

/-- Exact minimizer characterization for dataset KL-divergence distillation: for simplex weight
distributions with `P i y = 0 → Q i y = 0`, `J_{KL}(Q ‖ P) = 0` if and only if
`Q i y = P i y` for every sample `i` and cluster `y`. -/
theorem datasetKLDiv_eq_zero_iff {Q P : ι → κ → ℝ}
    (hQ : ∀ i, (Finset.univ : Finset κ).IsSimplexWeightOn (Q i))
    (hP : ∀ i, (Finset.univ : Finset κ).IsSimplexWeightOn (P i))
    (hsupp : ∀ i y, P i y = 0 → Q i y = 0) :
    datasetKLDiv Q P = 0 ↔ ∀ i y, Q i y = P i y := by
  simp only [Finset.isSimplexWeightOn_iff] at hQ hP
  have hterm : ∀ i : ι, 0 ≤ InformationTheory.discreteKLDiv (Q i) (P i) := fun i ↦
    InformationTheory.discreteKLDiv_nonneg
      (fun y ↦ (hQ i).1 y (Finset.mem_univ y))
      (fun y ↦ (hP i).1 y (Finset.mem_univ y))
      (hQ i).2 (hP i).2 (hsupp i)
  rw [datasetKLDiv_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm i)]
  refine ⟨fun h i y ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have hkl : InformationTheory.discreteKLDiv (Q i) (P i) =
        ∑ c : κ, P i c * InformationTheory.klFun (Q i c / P i c) := by
      rw [InformationTheory.discreteKLDiv_eq_sum]
      have hdiff : ∑ c : κ, P i c * InformationTheory.klFun (Q i c / P i c) =
          ∑ c : κ, (Q i c * Real.log (Q i c / P i c) + P i c - Q i c) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [InformationTheory.klFun_apply]
        by_cases hPc : P i c = 0
        · have hQc := hsupp i c hPc
          simp [hPc, hQc]
        · field_simp [hPc]
      rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, (hP i).2, (hQ i).2]
      ring
    rw [hkl] at hi
    have hnonneg : ∀ c ∈ (Finset.univ : Finset κ),
        0 ≤ P i c * InformationTheory.klFun (Q i c / P i c) := by
      intro c _
      have hPc0 := (hP i).1 c (Finset.mem_univ c)
      have hQc0 := (hQ i).1 c (Finset.mem_univ c)
      exact mul_nonneg hPc0 (InformationTheory.klFun_nonneg (div_nonneg hQc0 hPc0))
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hi y (Finset.mem_univ y)
    by_cases hPy : P i y = 0
    · rw [hPy, hsupp i y hPy]
    · have hPy_pos : 0 < P i y := lt_of_le_of_ne ((hP i).1 y (Finset.mem_univ y)) (Ne.symm hPy)
      have hkf : InformationTheory.klFun (Q i y / P i y) = 0 :=
        (mul_eq_zero.mp hy0).resolve_left hPy
      have hdiv1 : Q i y / P i y = 1 :=
        (InformationTheory.klFun_eq_zero_iff (div_nonneg ((hQ i).1 y (Finset.mem_univ y))
          hPy_pos.le)).mp hkf
      exact (div_eq_one_iff_eq hPy).mp hdiv1
  · have heq : Q i = P i := funext (h i)
    rw [heq, InformationTheory.discreteKLDiv_self]

end DistillationKL

section Gradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma hasGradientAt_neg_norm_sq_div (τ : ℝ) (z w₀ : E) :
    HasGradientAt (fun u : E ↦ -(‖z - u‖ ^ 2 / τ)) (((2 : ℝ) / τ) • (z - w₀)) w₀ := by
  have hnorm : (fun u : E ↦ ‖z - u‖ ^ 2) = fun u : E ↦ ‖u - z‖ ^ 2 := by
    ext u
    rw [norm_sub_rev]
  let g : E → ℝ := fun u ↦ ‖z - u‖ ^ 2
  have hg1 : HasGradientAt g ((2 : ℝ) • (w₀ - z)) w₀ := by
    dsimp only [g]
    rw [hnorm]
    exact TauCeti.hasGradientAt_norm_sq_sub z w₀
  let f : ℝ → ℝ := fun x ↦ -(x * τ⁻¹)
  have hf : HasDerivAt f (-(1 * τ⁻¹)) (g w₀) :=
    ((hasDerivAt_id (g w₀)).mul_const τ⁻¹).neg
  have hg2 := hf.comp_hasGradientAt hg1
  have hfun : f ∘ g = fun u : E ↦ -(‖z - u‖ ^ 2 / τ) := by
    ext u
    simp [f, g, div_eq_mul_inv]
  have hvec : (-(1 * τ⁻¹)) • ((2 : ℝ) • (w₀ - z)) = ((2 : ℝ) / τ) • (z - w₀) := by
    rw [smul_smul, ← neg_sub, smul_neg, neg_mul, neg_smul, neg_neg]
    congr 1
    ring
  rw [hfun, hvec] at hg2
  exact hg2

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma sum_gaussianKernel_update (τ : ℝ) (w : κ → E) (prior : κ → ℝ) (z : E)
    (y : κ) (u : E) :
    ∑ j : κ, gaussianKernel τ (Function.update w y u) prior z j =
      prior y * Real.exp (-(‖z - u‖ ^ 2 / τ)) +
        ∑ j ∈ Finset.univ.erase y, gaussianKernel τ w prior z j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  simp only [gaussianKernel_apply, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Exact gradient of the Gaussian mixture posterior
`u ↦ gaussianPosterior τ (Function.update w y u) prior z y` with respect to cluster mean `w y`:
`∇_{w_y} P(y | z) = (2 / τ) * P(y | z) * (1 - P(y | z)) • (z - w_y)`. -/
theorem hasGradientAt_gaussianPosterior (τ : ℝ) {prior : κ → ℝ}
    (hprior : ∀ j, 0 < prior j) (w : κ → E) (z : E) (y : κ) :
    HasGradientAt (fun u : E ↦ gaussianPosterior τ (Function.update w y u) prior z y)
      (((2 : ℝ) / τ * gaussianPosterior τ w prior z y *
        (1 - gaussianPosterior τ w prior z y)) • (z - w y)) (w y) := by
  let C : ℝ := ∑ j ∈ Finset.univ.erase y, gaussianKernel τ w prior z j
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun j _ ↦ gaussianKernel_nonneg (fun k ↦ (hprior k).le) τ w z j
  let g : E → ℝ := fun u ↦ -(‖z - u‖ ^ 2 / τ)
  have hg : HasGradientAt g (((2 : ℝ) / τ) • (z - w y)) (w y) :=
    hasGradientAt_neg_norm_sq_div τ z (w y)
  let f : ℝ → ℝ := fun t ↦ (prior y * Real.exp t) / (prior y * Real.exp t + C)
  have hden_pos : ∀ t : ℝ, 0 < prior y * Real.exp t + C := fun t ↦
    add_pos_of_pos_of_nonneg (mul_pos (hprior y) (Real.exp_pos t)) hC_nonneg
  have hf_num : HasDerivAt (fun t : ℝ ↦ prior y * Real.exp t)
      (prior y * Real.exp (g (w y))) (g (w y)) :=
    (Real.hasDerivAt_exp (g (w y))).const_mul (prior y)
  have hf_den : HasDerivAt (fun t : ℝ ↦ prior y * Real.exp t + C)
      (prior y * Real.exp (g (w y))) (g (w y)) :=
    hf_num.add_const C
  have hf : HasDerivAt f
      (((prior y * Real.exp (g (w y))) * (prior y * Real.exp (g (w y)) + C) -
          (prior y * Real.exp (g (w y))) * (prior y * Real.exp (g (w y)))) /
        (prior y * Real.exp (g (w y)) + C) ^ 2) (g (w y)) :=
    hf_num.div hf_den (hden_pos (g (w y))).ne'
  have hcomp := hf.comp_hasGradientAt hg
  have hfun_eq : f ∘ g = fun u : E ↦ gaussianPosterior τ (Function.update w y u) prior z y := by
    ext u
    rw [Function.comp_apply, gaussianPosterior_apply, sum_gaussianKernel_update]
    simp only [f, g, C, gaussianKernel_apply, Function.update_self]
  have hS : ∑ j : κ, gaussianKernel τ w prior z j = prior y * Real.exp (g (w y)) + C := by
    have h0 := sum_gaussianKernel_update τ w prior z y (w y)
    rw [Function.update_eq_self] at h0
    exact h0
  have hS_ne : prior y * Real.exp (g (w y)) + C ≠ 0 := (hden_pos (g (w y))).ne'
  have hp : gaussianPosterior τ w prior z y =
      (prior y * Real.exp (g (w y))) / (prior y * Real.exp (g (w y)) + C) := by
    rw [gaussianPosterior_apply, hS, gaussianKernel_apply]
  have hvec_eq :
      (((prior y * Real.exp (g (w y))) * (prior y * Real.exp (g (w y)) + C) -
          (prior y * Real.exp (g (w y))) * (prior y * Real.exp (g (w y)))) /
        (prior y * Real.exp (g (w y)) + C) ^ 2) • (((2 : ℝ) / τ) • (z - w y)) =
      (((2 : ℝ) / τ * gaussianPosterior τ w prior z y *
        (1 - gaussianPosterior τ w prior z y)) • (z - w y)) := by
    rw [hp, smul_smul]
    congr 1
    field_simp [hS_ne]
  rw [hfun_eq, hvec_eq] at hcomp
  exact hcomp

/-- Exact gradient of the `y`-th cross-entropy summand `-Q(y | z) * log P(y | z)` with respect to
cluster mean `w y`:
`∇_{w_y} (-Q(y | z) * log P(y | z)) = -(2 / τ * Q(y | z) * (1 - P(y | z))) • (z - w_y)`. -/
theorem hasGradientAt_neg_mul_log_gaussianPosterior (τ : ℝ) {prior : κ → ℝ}
    (hprior : ∀ j, 0 < prior j) (w : κ → E) (z : E) (y : κ) (qy : ℝ) :
    HasGradientAt (fun u : E ↦
      -(qy * Real.log (gaussianPosterior τ (Function.update w y u) prior z y)))
      ((-(2 / τ * qy * (1 - gaussianPosterior τ w prior z y))) • (z - w y)) (w y) := by
  have hp_pos : 0 < gaussianPosterior τ w prior z y := by
    have : Nonempty κ := ⟨y⟩
    exact gaussianPosterior_pos hprior τ w z y
  let g : E → ℝ := fun u ↦ gaussianPosterior τ (Function.update w y u) prior z y
  have hP : HasGradientAt g
      (((2 : ℝ) / τ * gaussianPosterior τ w prior z y *
        (1 - gaussianPosterior τ w prior z y)) • (z - w y)) (w y) :=
    hasGradientAt_gaussianPosterior τ hprior w z y
  let f : ℝ → ℝ := fun x ↦ -(qy * Real.log x)
  have hlog : HasDerivAt f (-(qy * (g (w y))⁻¹)) (g (w y)) := by
    have hg0 : g (w y) = gaussianPosterior τ w prior z y := by
      simp [g, Function.update_eq_self]
    rw [hg0]
    exact ((Real.hasDerivAt_log hp_pos.ne').const_mul qy).neg
  have hcomp := hlog.comp_hasGradientAt hP
  have hfun_eq : f ∘ g = fun u : E ↦
      -(qy * Real.log (gaussianPosterior τ (Function.update w y u) prior z y)) := rfl
  have hg0 : g (w y) = gaussianPosterior τ w prior z y := by
    simp [g, Function.update_eq_self]
  have hvec_eq : (-(qy * (g (w y))⁻¹)) •
      (((2 : ℝ) / τ * gaussianPosterior τ w prior z y *
        (1 - gaussianPosterior τ w prior z y)) • (z - w y)) =
      ((-(2 / τ * qy * (1 - gaussianPosterior τ w prior z y))) • (z - w y)) := by
    rw [hg0, smul_smul]
    congr 1
    field_simp [hp_pos.ne']
  rw [hfun_eq, hvec_eq] at hcomp
  exact hcomp

/-- Exact gradient of the single-sample KL divergence `∑ j, Q j * log (Q j / P(j | z))` with
respect to cluster mean `w y` when `∑ j, Q j = 1`:
`∇_{w_y} D_{KL}(Q ‖ P(· | z)) = (2 / τ * (P(y | z) - Q y)) • (z - w_y)`. -/
theorem hasGradientAt_pointKLDiv_gaussianPosterior (τ : ℝ) {prior : κ → ℝ}
    (hprior : ∀ j, 0 < prior j) (w : κ → E) (z : E) (y : κ) {Q : κ → ℝ}
    (hQsum : ∑ j : κ, Q j = 1) :
    HasGradientAt (fun u : E ↦
      InformationTheory.discreteKLDiv Q (gaussianPosterior τ (Function.update w y u) prior z))
      (((2 : ℝ) / τ * (gaussianPosterior τ w prior z y - Q y)) • (z - w y)) (w y) := by
  have hne : Nonempty κ := ⟨y⟩
  let C : ℝ := ∑ j ∈ Finset.univ.erase y, gaussianKernel τ w prior z j
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun j _ ↦ gaussianKernel_nonneg (fun k ↦ (hprior k).le) τ w z j
  let g : E → ℝ := fun u ↦ -(‖z - u‖ ^ 2 / τ)
  have hg : HasGradientAt g (((2 : ℝ) / τ) • (z - w y)) (w y) :=
    hasGradientAt_neg_norm_sq_div τ z (w y)
  let Z : ℝ → ℝ := fun t ↦ prior y * Real.exp t + C
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦
    add_pos_of_pos_of_nonneg (mul_pos (hprior y) (Real.exp_pos t)) hC_nonneg
  have hZ_deriv : HasDerivAt Z (prior y * Real.exp (g (w y))) (g (w y)) :=
    ((Real.hasDerivAt_exp (g (w y))).const_mul (prior y)).add_const C
  let f : ℝ → ℝ := fun t ↦
    (∑ j : κ, Q j * Real.log (Q j)) -
      (Q y * (Real.log (prior y) + t) +
        (∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
        Real.log (Z t))
  have hf_lin : HasDerivAt (fun t : ℝ ↦
      Q y * (Real.log (prior y) + t) +
        ∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j))
      (Q y) (g (w y)) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Q y * (Real.log (prior y) + t)) (Q y) (g (w y)) := by
      simpa using ((hasDerivAt_id (g (w y))).const_add (Real.log (prior y))).const_mul (Q y)
    exact h1.add_const _
  have hf : HasDerivAt f
      (0 - (Q y - (prior y * Real.exp (g (w y))) / Z (g (w y)))) (g (w y)) :=
    (hasDerivAt_const (g (w y)) _).sub
      (hf_lin.sub (hZ_deriv.log (hZ_pos (g (w y))).ne'))
  have hcomp := hf.comp_hasGradientAt hg
  have hfun_eq : f ∘ g = fun u : E ↦
      InformationTheory.discreteKLDiv Q (gaussianPosterior τ (Function.update w y u) prior z) := by
    ext u
    rw [Function.comp_apply, InformationTheory.discreteKLDiv_eq_sum]
    have hlog_split : ∑ j : κ, Q j * Real.log (Q j /
        gaussianPosterior τ (Function.update w y u) prior z j) =
        (∑ j : κ, Q j * Real.log (Q j)) -
          ∑ j : κ, Q j * Real.log (gaussianPosterior τ (Function.update w y u) prior z j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hQj : Q j = 0
      · simp [hQj]
      · have hPj : gaussianPosterior τ (Function.update w y u) prior z j ≠ 0 :=
          (gaussianPosterior_pos hprior τ _ z j).ne'
        rw [Real.log_div hQj hPj]
        ring
    rw [hlog_split]
    have hsum_upd : ∑ j : κ, gaussianKernel τ (Function.update w y u) prior z j = Z (g u) := by
      rw [sum_gaussianKernel_update]
    have hy_term : Q y * Real.log (gaussianPosterior τ (Function.update w y u) prior z y) =
        Q y * (Real.log (prior y) + g u - Real.log (Z (g u))) := by
      rw [gaussianPosterior_apply, hsum_upd, gaussianKernel_apply, Function.update_self]
      have hnum_pos : 0 < prior y * Real.exp (g u) := mul_pos (hprior y) (Real.exp_pos (g u))
      rw [Real.log_div hnum_pos.ne' (hZ_pos (g u)).ne',
        Real.log_mul (hprior y).ne' (Real.exp_pos (g u)).ne', Real.log_exp]
    have herase_term : ∑ j ∈ Finset.univ.erase y,
        Q j * Real.log (gaussianPosterior τ (Function.update w y u) prior z j) =
        (∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
          (∑ j ∈ Finset.univ.erase y, Q j) * Real.log (Z (g u)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [gaussianPosterior_apply, hsum_upd, gaussianKernel_apply,
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hnum_pos : 0 < gaussianKernel τ w prior z j := gaussianKernel_pos hprior τ w z j
      rw [gaussianKernel_apply] at hnum_pos
      rw [Real.log_div hnum_pos.ne' (hZ_pos (g u)).ne', gaussianKernel_apply]
      ring
    have hQerase : Q y + ∑ j ∈ Finset.univ.erase y, Q j = 1 := by
      rw [Finset.add_sum_erase Finset.univ Q (Finset.mem_univ y), hQsum]
    have hce : ∑ j : κ, Q j * Real.log (gaussianPosterior τ (Function.update w y u) prior z j) =
        Q y * (Real.log (prior y) + g u) +
          (∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
          Real.log (Z (g u)) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ Q j * Real.log (gaussianPosterior τ (Function.update w y u) prior z j))
        (Finset.mem_univ y), hy_term, herase_term]
      calc
        Q y * (Real.log (prior y) + g u - Real.log (Z (g u))) +
            ((∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
              (∑ j ∈ Finset.univ.erase y, Q j) * Real.log (Z (g u)))
          = Q y * (Real.log (prior y) + g u) +
              (∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
              (Q y + ∑ j ∈ Finset.univ.erase y, Q j) * Real.log (Z (g u)) := by ring
        _ = Q y * (Real.log (prior y) + g u) +
              (∑ j ∈ Finset.univ.erase y, Q j * Real.log (gaussianKernel τ w prior z j)) -
              Real.log (Z (g u)) := by rw [hQerase, one_mul]
    rw [hce]
  have hS : ∑ j : κ, gaussianKernel τ w prior z j = Z (g (w y)) := by
    have h0 := sum_gaussianKernel_update τ w prior z y (w y)
    rw [Function.update_eq_self] at h0
    exact h0
  have hp : gaussianPosterior τ w prior z y =
      (prior y * Real.exp (g (w y))) / Z (g (w y)) := by
    rw [gaussianPosterior_apply, hS, gaussianKernel_apply]
  have hvec_eq : (0 - (Q y - (prior y * Real.exp (g (w y))) / Z (g (w y)))) •
      (((2 : ℝ) / τ) • (z - w y)) =
      (((2 : ℝ) / τ * (gaussianPosterior τ w prior z y - Q y)) • (z - w y)) := by
    rw [hp, smul_smul]
    congr 1
    ring
  rw [hfun_eq, hvec_eq] at hcomp
  exact hcomp

end Gradients

end

end Papers.arxiv_2605_11870
