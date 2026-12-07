module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.TruncatedGaussianComparison
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Perturbed Negative Log-Likelihood, Gradient, and Hessian

Formalization of the perturbed negative log-likelihood objective $\widetilde{\mathcal{L}}_S$, its
first and second Fréchet derivatives under the observed covariate measure
$\mathcal{D}_{\mathrm{obs}}$, and global convexity from Section 3 and Appendix E of *Linear
Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), under standard
Lean axioms:

1. **Perturbed negative log-likelihood and local derivatives**:
   - `localPerturbedNLL`, `perturbedNLL`, `gradLocalPerturbedNLL`, `gradPerturbedNLL`,
     `hessianLocalPerturbedNLL`, `hessianPerturbedNLL`.
2. **Differentiation under the integral and convexity (`lem:gradientHessian`)**:
   - `hasGradientAt_perturbedNLL`, `hasFDerivAt_gradPerturbedNLL`,
     `gradPerturbedNLL_eq_integral_smul`, `inner_hessianPerturbedNLL_apply`,
     `convexOn_perturbedNLL`.

## Main declarations

- `Papers.«arxiv-2602.12534».localPerturbedNLL`
- `Papers.«arxiv-2602.12534».perturbedNLL`
- `Papers.«arxiv-2602.12534».gradLocalPerturbedNLL`
- `Papers.«arxiv-2602.12534».gradPerturbedNLL`
- `Papers.«arxiv-2602.12534».hessianLocalPerturbedNLL`
- `Papers.«arxiv-2602.12534».hessianPerturbedNLL`
- `Papers.«arxiv-2602.12534».hasGradientAt_perturbedNLL`
- `Papers.«arxiv-2602.12534».hasFDerivAt_gradPerturbedNLL`
- `Papers.«arxiv-2602.12534».gradPerturbedNLL_eq_integral_smul`
- `Papers.«arxiv-2602.12534».inner_hessianPerturbedNLL_apply`
- `Papers.«arxiv-2602.12534».convexOn_perturbedNLL`

## Source correspondence

- `eq:perturbedLogLikelihood`: `localPerturbedNLL`, `perturbedNLL`
- `lem:gradientHessian`: `hasGradientAt_perturbedNLL`, `hasFDerivAt_gradPerturbedNLL`,
  `gradPerturbedNLL_eq_integral_smul`, `inner_hessianPerturbedNLL_apply`, `convexOn_perturbedNLL`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Perturbed negative log-likelihood definitions and 1D CGF helpers -/

section PerturbedNLLDefs
variable {d : ℕ}

/-- Local perturbed negative log-likelihood at covariate `x` for guess `w` and survival set `S`. -/
def localPerturbedNLL (wStar w x : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) : ℝ :=
  -∫ y, Real.log (truncatedNormalPDFReal ⟪w, x⟫_ℝ 1 S y)
      ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))
theorem localPerturbedNLL_def (wStar w x : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    localPerturbedNLL wStar w x SStar S = -∫ y, Real.log (truncatedNormalPDFReal ⟪w, x⟫_ℝ 1 S y)
      ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar)) := rfl

/-- Perturbed negative log-likelihood objective $\widetilde{\mathcal{L}}_S(w)$. -/
def perturbedNLL (D : Measure (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, localPerturbedNLL wStar w x SStar S ∂(obsFeatureMeasure D wStar SStar)
theorem perturbedNLL_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    perturbedNLL D wStar SStar S w =
      ∫ x, localPerturbedNLL wStar w x SStar S ∂(obsFeatureMeasure D wStar SStar) := rfl

/-- Local gradient of `localPerturbedNLL` with respect to `w` at covariate `x`. -/
def gradLocalPerturbedNLL (wStar w x : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ((∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) -
    ∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))) • x
theorem gradLocalPerturbedNLL_def (wStar w x : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) :
    gradLocalPerturbedNLL wStar w x SStar S = ((∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) -
      ∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))) • x := rfl

/-- Gradient of the perturbed negative log-likelihood $\nabla \widetilde{\mathcal{L}}_S(w)$. -/
def gradPerturbedNLL (D : Measure (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, gradLocalPerturbedNLL wStar w x SStar S ∂(obsFeatureMeasure D wStar SStar)
theorem gradPerturbedNLL_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradPerturbedNLL D wStar SStar S w =
      ∫ x, gradLocalPerturbedNLL wStar w x SStar S ∂(obsFeatureMeasure D wStar SStar) := rfl

/-- Local Hessian operator of `localPerturbedNLL` with respect to `w` at covariate `x`. -/
def hessianLocalPerturbedNLL (w x : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) • ((innerSL ℝ x).smulRight x)
theorem hessianLocalPerturbedNLL_def (w x : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    hessianLocalPerturbedNLL w x S =
      variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) • ((innerSL ℝ x).smulRight x) := rfl
@[simp] theorem hessianLocalPerturbedNLL_apply (w x v : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    hessianLocalPerturbedNLL w x S v =
      (variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) * ⟪x, v⟫_ℝ) • x := by
  simp [hessianLocalPerturbedNLL_def, smul_smul]

/-- Hessian continuous linear operator $\nabla^2 \widetilde{\mathcal{L}}_S(w)$. -/
def hessianPerturbedNLL (D : Measure (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ x, hessianLocalPerturbedNLL w x S ∂(obsFeatureMeasure D wStar SStar)
theorem hessianPerturbedNLL_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    hessianPerturbedNLL D wStar SStar S w =
      ∫ x, hessianLocalPerturbedNLL w x S ∂(obsFeatureMeasure D wStar SStar) := rfl
end PerturbedNLLDefs

section GaussianAndMomentHelpers
/-- Positivity of standard Gaussian mass on `S` transfers to any shifted unit-variance Gaussian. -/
theorem gaussianReal_real_pos_of_zero_one_pos {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (μ : ℝ) : 0 < (gaussianReal μ 1).real S :=
  (by positivity : 0 < ((gaussianReal 0 1).real S) ^ 2 * Real.exp (-(μ - 0) ^ 2)).trans_le
    (gaussianReal_real_ge_sq_mul_exp μ 0 hS)

/-- Positive real Gaussian mass implies nonvanishing `ℝ≥0∞` Gaussian measure. -/
theorem gaussianReal_ne_zero_of_real_pos {μ : ℝ} {S : Set ℝ}
    (hS : 0 < (gaussianReal μ 1).real S) : gaussianReal μ 1 S ≠ 0 :=
  fun h0 ↦ by simp [measureReal_def, h0] at hS

/-- `truncatedNormalMeasure μ 1 S` is a probability measure whenever `(gaussianReal μ 1).real S` is
strictly positive. -/
theorem isProbabilityMeasure_truncatedNormalMeasure_of_pos (μ : ℝ) {S : Set ℝ}
    (hS : 0 < (gaussianReal μ 1).real S) : IsProbabilityMeasure (truncatedNormalMeasure μ 1 S) :=
  isProbabilityMeasure_truncatedNormalMeasure (gaussianReal_ne_zero_of_real_pos hS)

/-- `obsFeatureMeasure` is always a finite measure when `D` is a probability measure. -/
lemma isFiniteMeasure_obsFeatureMeasure {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hSStar : MeasurableSet SStar) : IsFiniteMeasure (obsFeatureMeasure D wStar SStar) := by
  by_cases hZ : 0 < expectedSurvivalProb D wStar SStar
  · have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ; infer_instance
  · exact ⟨by simp [obsFeatureMeasure_def, le_antisymm (not_lt.mp hZ)
      (expectedSurvivalProb_nonneg D wStar SStar)]⟩

/-- `truncatedNormalMeasure μ 1 T` is supported almost everywhere on `T`. -/
lemma ae_mem_truncatedNormalMeasure (μ : ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    ∀ᵐ y ∂(truncatedNormalMeasure μ 1 T), y ∈ T := by
  rw [MeasureTheory.ae_iff, truncatedNormalMeasure_def, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply' hT, show {a : ℝ | a ∉ T} ∩ T = ∅ by ext; simp, measure_empty, smul_zero]

/-- Decomposition of `‖x‖ ^ 2` along the standard basis of `EuclideanSpace ℝ (Fin d)`. -/
lemma norm_sq_eq_sum_inner_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 :=
  (EuclideanSpace.norm_sq_eq x).trans (Finset.sum_congr rfl fun i _ ↦ by
    simp [EuclideanSpace.inner_single_right])

section MomentLemmas
variable {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))} {Λ M : ℝ}
lemma HasFeatureMomentBounds.integrable_norm_sq (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) D := by
  simp_rw [norm_sq_eq_sum_inner_sq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hmom.2.2.1 _).integrable_sq

lemma HasFeatureMomentBounds.integral_norm_sq_le (hmom : HasFeatureMomentBounds D Λ M) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂D ≤ (d : ℝ) * Λ ^ 2 := by
  simp_rw [norm_sq_eq_sum_inner_sq, integral_finsetSum Finset.univ fun i _ ↦
    (hmom.2.2.1 _).integrable_sq]
  exact (Finset.sum_le_sum fun i _ ↦
    (hmom.2.2.2.2 _ (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1)).1).trans_eq (by simp)

lemma HasFeatureMomentBounds.integrable_inner_pow_four (hmom : HasFeatureMomentBounds D Λ M)
    (v : EuclideanSpace ℝ (Fin d)) : Integrable (fun x ↦ ⟪x, v⟫_ℝ ^ 4) D :=
  ((hmom.2.2.2.1 v).integrable_norm_rpow (by norm_num) (by norm_num)).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, Real.norm_eq_abs,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])

lemma HasFeatureMomentBounds.integrable_norm_pow_four (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) D := by
  refine ((integrable_finsetSum Finset.univ fun i _ ↦
    hmom.integrable_inner_pow_four (EuclideanSpace.single i (1 : ℝ))).const_mul (d : ℝ)).mono'
    (continuous_norm.pow 4).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4), show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring,
    norm_sq_eq_sum_inner_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ))
    (fun i ↦ ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans_eq (congrArg ((d : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring))

lemma HasFeatureMomentBounds.integrable_norm [IsProbabilityMeasure D]
    (hmom : HasFeatureMomentBounds D Λ M) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) D :=
  ((integrable_const (1 : ℝ)).add hmom.integrable_norm_sq).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖‖x‖‖ ≤ 1 + ‖x‖ ^ 2; rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1)])

lemma HasFeatureMomentBounds.integrable_id [IsProbabilityMeasure D]
    (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) D :=
  hmom.integrable_norm.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
end MomentLemmas
end GaussianAndMomentHelpers

section CGFOneDimCalculus
private lemma cgf_truncatedNormalMeasure_zero_one_sub {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (t s : ℝ) :
    cgf id (truncatedNormalMeasure 0 1 S) (t + s) - cgf id (truncatedNormalMeasure 0 1 S) t =
      cgf id (truncatedNormalMeasure t 1 S) s := by
  rw [cgf_id_truncatedNormalMeasure (gaussianReal_ne_zero_of_real_pos hS0) (t + s),
    cgf_id_truncatedNormalMeasure (gaussianReal_ne_zero_of_real_pos hS0) t,
    cgf_id_truncatedNormalMeasure
      (gaussianReal_ne_zero_of_real_pos (gaussianReal_real_pos_of_zero_one_pos hS hS0 t)) s]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]; ring

private lemma hasDerivAt_shift_sub_const {f : ℝ → ℝ} {t : ℝ} (c : ℝ)
    (hd : DifferentiableAt ℝ f t) : HasDerivAt (fun s : ℝ ↦ f (t + s) - c) (deriv f t) 0 := by
  simpa [Function.comp_def] using ((by simpa using hd.hasDerivAt :
    HasDerivAt f (deriv f t) (t + 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add t)).sub_const c

private lemma hasDerivAt_cgf_truncatedNormalMeasure_zero_one {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (t : ℝ) :
    HasDerivAt (cgf id (truncatedNormalMeasure 0 1 S))
      (∫ z, z ∂(truncatedNormalMeasure t 1 S)) t := by
  set ν₀ := truncatedNormalMeasure 0 1 S; set νₜ := truncatedNormalMeasure t 1 S
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos t
    (gaussianReal_real_pos_of_zero_one_pos hS hS0 t)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id νₜ) := by simp [νₜ]
  have hd₀ := (analyticAt_cgf (by simp [ν₀] :
    t ∈ interior (integrableExpSet id ν₀))).differentiableAt
  have hds := hasDerivAt_shift_sub_const (cgf id ν₀ t) hd₀
  rw [funext (cgf_truncatedNormalMeasure_zero_one_sub hS hS0 t)] at hds
  have heq := hds.unique (analyticAt_cgf h0).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero h0, probReal_univ, div_one] at heq; exact (by simpa using heq) ▸ hd₀.hasDerivAt

private lemma hasDerivAt_integral_id_truncatedNormalMeasure {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ z, z ∂(truncatedNormalMeasure u 1 S))
      (variance id (truncatedNormalMeasure t 1 S)) t := by
  set ν₀ := truncatedNormalMeasure 0 1 S; set νₜ := truncatedNormalMeasure t 1 S
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos t
    (gaussianReal_real_pos_of_zero_one_pos hS hS0 t)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id νₜ) := by simp [νₜ]
  rw [show (fun u ↦ ∫ z, z ∂(truncatedNormalMeasure u 1 S)) = deriv (cgf id ν₀) from
    funext fun u ↦ (hasDerivAt_cgf_truncatedNormalMeasure_zero_one hS hS0 u).deriv.symm]
  have ha := (analyticAt_cgf (by simp [ν₀] : t ∈ interior (integrableExpSet id ν₀))).deriv
  have hds : HasDerivAt (fun s : ℝ ↦ deriv (cgf id ν₀) (t + s)) (deriv (deriv (cgf id ν₀)) t) 0 :=
    by simpa only [sub_zero] using hasDerivAt_shift_sub_const 0 ha.differentiableAt
  have hsh : (fun s : ℝ ↦ deriv (cgf id ν₀) (t + s)) = deriv (cgf id νₜ) := funext fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ cgf id ν₀ (t + r) - cgf id ν₀ t)
        (deriv (cgf id ν₀) (t + s)) s := by
      simpa [Function.comp_def] using ((analyticAt_cgf (by simp [ν₀] :
        t + s ∈ interior (integrableExpSet id ν₀))).differentiableAt.hasDerivAt.comp s
        ((hasDerivAt_id s).const_add t)).sub_const (cgf id ν₀ t)
    rw [funext (cgf_truncatedNormalMeasure_zero_one_sub hS hS0 t)] at h1
    exact h1.unique (analyticAt_cgf (by simp [νₜ] :
      s ∈ interior (integrableExpSet id νₜ))).differentiableAt.hasDerivAt
  rw [hsh] at hds; have heq := hds.unique (analyticAt_cgf h0).deriv.differentiableAt.hasDerivAt
  have hvar : deriv (deriv (cgf id νₜ)) 0 = variance id νₜ := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_two_cgf_eq_integral h0,
      deriv_cgf_zero h0, probReal_univ, div_one, show mgf id νₜ 0 = 1 by simp [mgf], div_one]
    simp_rw [zero_mul, Real.exp_zero, mul_one]
    rw [variance_eq_integral (memLp_id_truncatedNormalMeasure t 1 S 2).aemeasurable]
  rw [← hvar, ← heq]; exact ha.differentiableAt.hasDerivAt

/-- Continuity of the mean of `truncatedNormalMeasure t 1 S` as a function of the location `t`. -/
lemma continuous_integral_id_truncatedNormalMeasure {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) :
    Continuous (fun t ↦ ∫ z, z ∂(truncatedNormalMeasure t 1 S)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_integral_id_truncatedNormalMeasure hS hS0 t).continuousAt

private lemma continuous_variance_id_truncatedNormalMeasure {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) :
    Continuous (fun t ↦ variance id (truncatedNormalMeasure t 1 S)) := by
  set ν₀ := truncatedNormalMeasure 0 1 S
  rw [show (fun t ↦ variance id (truncatedNormalMeasure t 1 S)) = deriv (deriv (cgf id ν₀)) from
    funext fun t ↦ by
      have h1 := (hasDerivAt_integral_id_truncatedNormalMeasure hS hS0 t).deriv.symm
      rwa [show (fun u ↦ ∫ z, z ∂(truncatedNormalMeasure u 1 S)) = deriv (cgf id ν₀) from
        funext fun u ↦ (hasDerivAt_cgf_truncatedNormalMeasure_zero_one hS hS0 u).deriv.symm] at h1]
  exact continuous_iff_continuousAt.mpr fun t ↦ ((analyticAt_cgf (by simp [ν₀] :
    t ∈ interior (integrableExpSet id ν₀))).deriv.deriv).continuousAt

private lemma continuous_integral_sq_truncatedNormalMeasure {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) :
    Continuous (fun t ↦ ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure t 1 S)) := by
  rw [show (fun t ↦ ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure t 1 S)) = fun t ↦
      variance id (truncatedNormalMeasure t 1 S) + (∫ z, z ∂(truncatedNormalMeasure t 1 S)) ^ 2
      from funext fun t ↦ by
    have := isProbabilityMeasure_truncatedNormalMeasure_of_pos t
      (gaussianReal_real_pos_of_zero_one_pos hS hS0 t)
    have hvar := variance_eq_sub (memLp_id_truncatedNormalMeasure t 1 S 2)
    simp only [Pi.pow_apply, id_eq] at hvar; linarith]
  exact (continuous_variance_id_truncatedNormalMeasure hS hS0).add
    ((continuous_integral_id_truncatedNormalMeasure hS hS0).pow 2)

private lemma localPerturbedNLL_eq_cgf {d : ℕ} {SStar S : Set ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (wStar w x : EuclideanSpace ℝ (Fin d)) :
    localPerturbedNLL wStar w x SStar S = Real.log (Real.sqrt (2 * π)) +
      (1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))) -
      ⟪w, x⟫_ℝ * (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))) +
      cgf id (truncatedNormalMeasure 0 1 S) ⟪w, x⟫_ℝ + Real.log ((gaussianReal 0 1).real S) := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  set μ := ⟪w, x⟫_ℝ; set νStar := truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar)
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos _
    (gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS ⟪wStar, x⟫_ℝ)
  have hpS_pos := gaussianReal_real_pos_of_zero_one_pos hS hS0 μ
  have hae_log : ∀ᵐ y ∂νStar, Real.log (truncatedNormalPDFReal μ 1 S y) =
      -(Real.log (Real.sqrt (2 * π)) + (1 / 2 : ℝ) * y ^ 2 - μ * y +
        (μ ^ 2 / 2 + Real.log ((gaussianReal μ 1).real S))) :=
    (ae_mem_truncatedNormalMeasure _ (hS.inter hSStar)).mono fun y hy ↦ by
      rw [truncatedNormalPDFReal_of_mem hy.1,
        Real.log_div (gaussianPDFReal_pos μ 1 y one_ne_zero).ne' hpS_pos.ne',
        gaussianPDFReal_def, NNReal.coe_one, mul_one,
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]; ring
  have hmem2 := memLp_id_truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar) 2
  have h1 : Integrable (fun _ : ℝ ↦ Real.log (Real.sqrt (2 * π))) νStar := integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) νStar := hmem2.integrable_sq.const_mul _
  have h3 : Integrable (fun y : ℝ ↦ μ * y) νStar := (hmem2.integrable one_le_two).const_mul μ
  have h12 : Integrable (fun y : ℝ ↦ Real.log (Real.sqrt (2 * π)) + (1 / 2 : ℝ) * y ^ 2) νStar :=
    h1.add h2
  have h123 : Integrable (fun y : ℝ ↦ Real.log (Real.sqrt (2 * π)) +
      (1 / 2 : ℝ) * y ^ 2 - μ * y) νStar := h12.sub h3
  rw [localPerturbedNLL_def, integral_congr_ae hae_log, integral_neg, neg_neg,
    integral_add h123 (integrable_const _), integral_sub h12 h3, integral_add h1 h2,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul, integral_const_mul]
  have hcgf := cgf_id_truncatedNormalMeasure (gaussianReal_ne_zero_of_real_pos hS0) μ
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul] at hcgf; linarith
end CGFOneDimCalculus

/-! ### Section 2: Gradient and Hessian of the perturbed NLL (`lem:gradientHessian`) -/

section GradientAndHessian
variable {d : ℕ}

private lemma hasFDerivAt_inner_right (w x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ) (innerSL ℝ x) w :=
  (funext fun u ↦ (by rw [innerSL_apply_apply, real_inner_comm] :
    ⟪u, x⟫_ℝ = innerSL ℝ x u)).symm ▸ (innerSL ℝ x).hasFDerivAt (x := w)

private lemma continuous_localPerturbedNLL {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ localPerturbedNLL wStar w x SStar S) := by
  simp_rw [localPerturbedNLL_eq_cgf hS hSStar hSS]
  have hcW : Continuous (fun x ↦ ⟪wStar, x⟫_ℝ) := by fun_prop
  have hcw : Continuous (fun x ↦ ⟪w, x⟫_ℝ) := by fun_prop
  have h1 := (continuous_integral_sq_truncatedNormalMeasure (hS.inter hSStar) hSS).comp hcW
  have h2 := (continuous_integral_id_truncatedNormalMeasure (hS.inter hSStar) hSS).comp hcW
  have h3 := (continuous_iff_continuousAt.mpr fun t ↦ (analyticAt_cgf (by simp : t ∈ interior
    (integrableExpSet id (truncatedNormalMeasure 0 1 S)))).continuousAt).comp hcw
  exact (((continuous_const.add (continuous_const.mul h1)).sub (hcw.mul h2)).add h3).add
    continuous_const

private lemma continuous_gradLocalPerturbedNLL {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ gradLocalPerturbedNLL wStar w x SStar S) :=
  (((continuous_integral_id_truncatedNormalMeasure hS (hSS.trans_le (measureReal_mono
    inter_subset_left (measure_ne_top _ _)))).comp (by fun_prop : Continuous fun x ↦ ⟪w, x⟫_ℝ)).sub
    ((continuous_integral_id_truncatedNormalMeasure (hS.inter hSStar) hSS).comp
      (by fun_prop : Continuous fun x ↦ ⟪wStar, x⟫_ℝ))).smul continuous_id

private lemma continuous_hessianLocalPerturbedNLL {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ hessianLocalPerturbedNLL w x S) :=
  ((continuous_variance_id_truncatedNormalMeasure hS (hSS.trans_le (measureReal_mono
    inter_subset_left (measure_ne_top _ _)))).comp (by fun_prop : Continuous fun x ↦ ⟪w, x⟫_ℝ)).smul
    (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.comp (innerSL ℝ).continuous).clm_apply continuous_id)

private lemma hasFDerivAt_localPerturbedNLL {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (wStar w x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ localPerturbedNLL wStar u x SStar S)
      (innerSL ℝ (gradLocalPerturbedNLL wStar w x SStar S)) w := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  simp_rw [localPerturbedNLL_eq_cgf hS hSStar hSS]; have hi := hasFDerivAt_inner_right w x
  have hc := (hasDerivAt_cgf_truncatedNormalMeasure_zero_one hS hS0 ⟪w, x⟫_ℝ).comp_hasFDerivAt
    (h₂ := cgf id (truncatedNormalMeasure 0 1 S)) w hi
  have hm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, x⟫_ℝ * (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))))
      ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))) • innerSL ℝ x) w := by
    simpa [smul_eq_mul, mul_comm] using
      hi.mul_const (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar)))
  refine ((((hasFDerivAt_const _ w).sub hm).add hc).add_const _).congr_fderiv ?_
  ext v; simp [gradLocalPerturbedNLL_def]; ring

private lemma hasFDerivAt_gradLocalPerturbedNLL {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (wStar w x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ gradLocalPerturbedNLL wStar u x SStar S)
      (hessianLocalPerturbedNLL w x S) w := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have hm := (hasDerivAt_integral_id_truncatedNormalMeasure hS hS0 ⟪w, x⟫_ℝ).comp_hasFDerivAt
    (h₂ := fun t ↦ ∫ z, z ∂(truncatedNormalMeasure t 1 S)) w (hasFDerivAt_inner_right w x)
  exact ((hm.sub_const _).smul_const x).congr_fderiv
    (by ext v; simp [hessianLocalPerturbedNLL_apply])

private lemma log_inv_gaussianReal_le {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (w x : EuclideanSpace ℝ (Fin d)) :
    Real.log (1 / (gaussianReal ⟪w, x⟫_ℝ 1).real S) ≤
      2 * Real.log (1 / (gaussianReal 0 1).real S) + ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
  have hge := gaussianReal_real_ge_sq_mul_exp ⟪w, x⟫_ℝ 0 hS; rw [sub_zero] at hge
  have hp : 0 < ((gaussianReal 0 1).real S) ^ 2 * Real.exp (-⟪w, x⟫_ℝ ^ 2) := by positivity
  have h1 := Real.log_le_log (one_div_pos.mpr (hp.trans_le hge)) (one_div_le_one_div_of_le hp hge)
  rw [show 1 / (((gaussianReal 0 1).real S) ^ 2 * Real.exp (-⟪w, x⟫_ℝ ^ 2)) =
    (1 / (gaussianReal 0 1).real S) ^ 2 * Real.exp (⟪w, x⟫_ℝ ^ 2) by
      rw [Real.exp_neg]; field_simp [hS0.ne'],
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, ← sq_abs ⟪w, x⟫_ℝ] at h1
  linarith [pow_le_pow_left₀ (abs_nonneg ⟪w, x⟫_ℝ) (abs_real_inner_le_norm w x) 2,
    show (‖w‖ * ‖x‖) ^ 2 = ‖w‖ ^ 2 * ‖x‖ ^ 2 by ring]

private lemma abs_integral_id_truncatedNormalMeasure_linear_le {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : 0 < (gaussianReal 0 1).real S) (w x : EuclideanSpace ℝ (Fin d)) :
    |∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)| ≤
      (1 + Real.sqrt (4 * Real.log (1 / (gaussianReal 0 1).real S))) +
        (1 + Real.sqrt 2) * ‖w‖ * ‖x‖ := by
  have hm := abs_truncatedNormalMeasure_mean_sub_le ⟪w, x⟫_ℝ hS
    (gaussianReal_real_pos_of_zero_one_pos hS hS0 ⟪w, x⟫_ℝ)
  have hlog := log_inv_gaussianReal_le hS hS0 w x
  have hnn := Real.log_nonneg ((one_le_div hS0).mpr measureReal_le_one)
  have hsqrt : Real.sqrt (2 * Real.log (1 / (gaussianReal ⟪w, x⟫_ℝ 1).real S)) ≤
      Real.sqrt (4 * Real.log (1 / (gaussianReal 0 1).real S)) + Real.sqrt 2 * ‖w‖ * ‖x‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt (by positivity), show (Real.sqrt 2 * ‖w‖ * ‖x‖) ^ 2 =
        Real.sqrt 2 ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2 by ring, Real.sq_sqrt zero_le_two]
      linarith [show 0 ≤ 2 * Real.sqrt (4 * Real.log (1 / (gaussianReal 0 1).real S)) *
        (Real.sqrt 2 * ‖w‖ * ‖x‖) by positivity]⟩
  have htri := abs_add_le ((∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) - ⟪w, x⟫_ℝ) ⟪w, x⟫_ℝ
  rw [sub_add_cancel] at htri; linarith [abs_real_inner_le_norm w x]

private lemma abs_localPerturbedNLL_le {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (wStar w : EuclideanSpace ℝ (Fin d)) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x : EuclideanSpace ℝ (Fin d), |localPerturbedNLL wStar w x SStar S| ≤ A + B * ‖x‖ ^ 2 := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  set a₀ := (gaussianReal 0 1).real (S ∩ SStar); set b₀ := (gaussianReal 0 1).real S
  have ha₀_nn : 0 ≤ Real.log (1 / a₀) := Real.log_nonneg ((one_le_div hSS).mpr measureReal_le_one)
  have hb₀_nn : 0 ≤ Real.log (1 / b₀) := Real.log_nonneg ((one_le_div hS0).mpr measureReal_le_one)
  set K₁ := 1 + Real.sqrt (4 * Real.log (1 / a₀)); set K₂ := (1 + Real.sqrt 2) * ‖wStar‖
  refine ⟨|Real.log (Real.sqrt (2 * π))| + 2 * (1 + 2 * Real.log (1 / a₀)) + K₁ ^ 2 +
      ‖w‖ * K₁ + 2 * Real.log (1 / b₀),
    2 * ‖wStar‖ ^ 2 + K₂ ^ 2 + ‖w‖ * K₁ + ‖w‖ * K₂ + (3 / 2 : ℝ) * ‖w‖ ^ 2,
    by positivity, by positivity, fun x ↦ ?_⟩
  set μ := ⟪w, x⟫_ℝ; set νStar := truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar)
  have hSS_pos := gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS ⟪wStar, x⟫_ℝ
  have hS_pos := gaussianReal_real_pos_of_zero_one_pos hS hS0 μ
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hSS_pos
  have hm_bd := abs_integral_id_truncatedNormalMeasure_linear_le (hS.inter hSStar) hSS wStar x
  have hvar := variance_id_truncatedNormalMeasure_le ⟪wStar, x⟫_ℝ (hS.inter hSStar) hSS_pos
  have hlog_SS := log_inv_gaussianReal_le (hS.inter hSStar) hSS wStar x
  have hm_sq : (∫ y, y ∂νStar) ^ 2 ≤ 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * ‖x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hm_bd 2; rw [sq_abs] at h1
    nlinarith [sq_nonneg (K₁ - K₂ * ‖x‖)]
  have hy2_bd : |∫ y : ℝ, y ^ 2 ∂νStar| ≤ 4 * (1 + 2 * Real.log (1 / a₀) + ‖wStar‖ ^ 2 * ‖x‖ ^ 2)
      + (2 * K₁ ^ 2 + 2 * K₂ ^ 2 * ‖x‖ ^ 2) := by
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hv := variance_eq_sub (memLp_id_truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar) 2)
    dsimp only at hvar; simp only [Pi.pow_apply, id_eq] at hv; linarith
  have hcross_bd : |μ * ∫ y, y ∂νStar| ≤ (‖w‖ * K₁) * (1 + ‖x‖ ^ 2) + (‖w‖ * K₂) * ‖x‖ ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul (abs_real_inner_le_norm w x) hm_bd (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖x‖ - 1), show 0 ≤ ‖w‖ * K₁ by positivity]
  have hcgf_bd : |cgf id (truncatedNormalMeasure 0 1 S) μ + Real.log b₀| ≤
      μ ^ 2 / 2 + (2 * Real.log (1 / b₀) + ‖w‖ ^ 2 * ‖x‖ ^ 2) := by
    have hcgf := cgf_id_truncatedNormalMeasure (gaussianReal_ne_zero_of_real_pos hS0) μ
    simp only [NNReal.coe_one, zero_mul, zero_add, one_mul] at hcgf; rw [hcgf, sub_add_cancel]
    have hl : |Real.log ((gaussianReal μ 1).real S)| ≤ 2 * Real.log (1 / b₀) + ‖w‖ ^ 2 * ‖x‖ ^ 2 :=
      by rw [abs_of_nonpos (Real.log_nonpos hS_pos.le measureReal_le_one), ← Real.log_inv,
        ← one_div]; exact log_inv_gaussianReal_le hS hS0 w x
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (by positivity)]; gcongr
  have hμ_sq : μ ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 := (sq_abs μ).symm ▸ (mul_pow ‖w‖ ‖x‖ 2) ▸
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w x) 2
  rw [localPerturbedNLL_eq_cgf hS hSStar hSS wStar w x, add_assoc (Real.log (Real.sqrt (2 * π)) +
    (1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 ∂νStar) - μ * (∫ y, y ∂νStar))]
  have h1 := abs_add_le (Real.log (Real.sqrt (2 * π)) + (1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 ∂νStar) -
    μ * (∫ y, y ∂νStar)) (cgf id (truncatedNormalMeasure 0 1 S) μ + Real.log b₀)
  have h2 := abs_sub (Real.log (Real.sqrt (2 * π)) + (1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 ∂νStar))
    (μ * (∫ y, y ∂νStar))
  have h3 := abs_add_le (Real.log (Real.sqrt (2 * π))) ((1 / 2 : ℝ) * (∫ y : ℝ, y ^ 2 ∂νStar))
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at h3; dsimp only [μ, νStar] at *
  linarith

private lemma norm_gradLocalPerturbedNLL_le_of_ball {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (wStar w₀ : EuclideanSpace ℝ (Fin d)) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ w ∈ Metric.ball w₀ 1, ∀ x : EuclideanSpace ℝ (Fin d),
        ‖gradLocalPerturbedNLL wStar w x SStar S‖ ≤ A + B * ‖x‖ ^ 2 := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  set R : ℝ := ‖w₀‖ + 1; set C₂ : ℝ := (1 + Real.sqrt 2) * (R + ‖wStar‖)
  set C₁ : ℝ := (1 + Real.sqrt (4 * Real.log (1 / (gaussianReal 0 1).real S))) +
    (1 + Real.sqrt (4 * Real.log (1 / (gaussianReal 0 1).real (S ∩ SStar))))
  refine ⟨C₁, C₁ + C₂, by positivity, by positivity, fun w hw x ↦ ?_⟩
  have hw_norm : ‖w‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    simpa [R] using (norm_add_le (w - w₀) w₀).trans (by linarith)
  have hmS := abs_integral_id_truncatedNormalMeasure_linear_le hS hS0 w x
  have hmSS := abs_integral_id_truncatedNormalMeasure_linear_le (hS.inter hSStar) hSS wStar x
  have htri := abs_sub (∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S))
    (∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar)))
  have hmul : (1 + Real.sqrt 2) * ‖w‖ * ‖x‖ ≤ (1 + Real.sqrt 2) * R * ‖x‖ := by gcongr
  have hdiff : |(∫ z, z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) -
      ∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))| ≤ C₁ + C₂ * ‖x‖ := by
    dsimp only [C₁, C₂]; linarith
  rw [gradLocalPerturbedNLL_def, norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hdiff (norm_nonneg x), sq_nonneg (‖x‖ - 1),
    show 0 ≤ C₁ by positivity]

private lemma norm_hessianLocalPerturbedNLL_le_of_ball {SStar S : Set ℝ} (hS : MeasurableSet S)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ w ∈ Metric.ball w₀ 1, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖hessianLocalPerturbedNLL w x S‖ ≤ A * ‖x‖ ^ 2 + B * ‖x‖ ^ 4 := by
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  set R : ℝ := ‖w₀‖ + 1; set A₀ := 4 * (1 + 2 * Real.log (1 / (gaussianReal 0 1).real S))
  have hS_nn : 0 ≤ Real.log (1 / (gaussianReal 0 1).real S) :=
    Real.log_nonneg ((one_le_div hS0).mpr measureReal_le_one)
  refine ⟨A₀, 4 * R ^ 2, by positivity, by positivity, fun w hw x ↦ ?_⟩
  have hw_norm : ‖w‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    simpa [R] using (norm_add_le (w - w₀) w₀).trans (by linarith)
  have h1 := variance_id_truncatedNormalMeasure_le ⟪w, x⟫_ℝ hS
    (gaussianReal_real_pos_of_zero_one_pos hS hS0 ⟪w, x⟫_ℝ)
  have h1b := h1.1.trans h1.2; have h2 := log_inv_gaussianReal_le hS hS0 w x
  have hw2 : ‖w‖ ^ 2 * ‖x‖ ^ 2 ≤ R ^ 2 * ‖x‖ ^ 2 := by gcongr
  have hop_bd : ‖(innerSL ℝ x).smulRight x‖ ≤ ‖x‖ ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
        Real.norm_eq_abs]; nlinarith [abs_real_inner_le_norm x v, norm_nonneg x]
  rw [hessianLocalPerturbedNLL_def, norm_smul, Real.norm_of_nonneg (variance_nonneg _ _)]
  have hvar_bd : variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) ≤ A₀ + 4 * R ^ 2 * ‖x‖ ^ 2 := by
    dsimp [A₀]; linarith
  exact (mul_le_mul hvar_bd hop_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_obs_quad {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmom : HasFeatureMomentBounds D Λ M) (A B : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ A + B * ‖x‖ ^ 2)
      (obsFeatureMeasure D wStar SStar) := by
  have := isFiniteMeasure_obsFeatureMeasure D wStar hSStar
  exact (integrable_const A).add
    ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul B)

private lemma integrable_obs_quartic {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmom : HasFeatureMomentBounds D Λ M) (A B : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ A * ‖x‖ ^ 2 + B * ‖x‖ ^ 4)
      (obsFeatureMeasure D wStar SStar) :=
  ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul A).add
    ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_pow_four).const_mul B)

/-- Integrability of `localPerturbedNLL` under `obsFeatureMeasure` when covariates satisfy
`HasFeatureMomentBounds`. -/
theorem integrable_localPerturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x ↦ localPerturbedNLL wStar w x SStar S) (obsFeatureMeasure D wStar SStar) := by
  obtain ⟨A, B, _, _, hbd⟩ := abs_localPerturbedNLL_le hS hSStar hSS wStar w
  exact (integrable_obs_quad hSStar hmom A B).mono'
    (continuous_localPerturbedNLL hS hSStar hSS wStar w).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)

/-- Integrability of `gradLocalPerturbedNLL` under `obsFeatureMeasure` when covariates satisfy
`HasFeatureMomentBounds`. -/
theorem integrable_gradLocalPerturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x ↦ gradLocalPerturbedNLL wStar w x SStar S)
      (obsFeatureMeasure D wStar SStar) := by
  obtain ⟨A, B, _, _, hbd⟩ := norm_gradLocalPerturbedNLL_le_of_ball hS hSStar hSS wStar w
  exact (integrable_obs_quad hSStar hmom A B).mono'
    (continuous_gradLocalPerturbedNLL hS hSStar hSS wStar w).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hbd w (Metric.mem_ball_self one_pos) x)

/-- Integrability of `hessianLocalPerturbedNLL` under `obsFeatureMeasure` when covariates satisfy
`HasFeatureMomentBounds`. -/
theorem integrable_hessianLocalPerturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x ↦ hessianLocalPerturbedNLL w x S) (obsFeatureMeasure D wStar SStar) := by
  obtain ⟨A, B, _, _, hbd⟩ := norm_hessianLocalPerturbedNLL_le_of_ball hS hSS w
  exact (integrable_obs_quartic hSStar hmom A B).mono'
    (continuous_hessianLocalPerturbedNLL hS hSS w).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hbd w (Metric.mem_ball_self one_pos) x)

/-- **Lemma 3.5 (`lem:gradientHessian`, part 1)**: `perturbedNLL` is differentiable everywhere with
gradient `gradPerturbedNLL`. -/
theorem hasGradientAt_perturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (perturbedNLL D wStar SStar S) (gradPerturbedNLL D wStar SStar S w) w := by
  obtain ⟨A, B, _, _, hbd⟩ := norm_gradLocalPerturbedNLL_le_of_ball hS hSStar hSS wStar w
  have hf_grad : HasFDerivAt (perturbedNLL D wStar SStar S)
      (∫ x, innerSL ℝ (gradLocalPerturbedNLL wStar w x SStar S) ∂(obsFeatureMeasure D wStar SStar))
      w := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u x ↦ localPerturbedNLL wStar u x SStar S)
    (F' := fun u x ↦ innerSL ℝ (gradLocalPerturbedNLL wStar u x SStar S))
    (Metric.ball_mem_nhds w one_pos) (Eventually.of_forall fun u ↦
      (continuous_localPerturbedNLL hS hSStar hSS wStar u).aestronglyMeasurable)
    (integrable_localPerturbedNLL hS hSStar hSS hmom)
    (((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ _).continuous.comp
      (continuous_gradLocalPerturbedNLL hS hSStar hSS wStar w)).aestronglyMeasurable)
    (ae_of_all _ fun x u hu ↦ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      rw [innerSL_apply_apply]; exact abs_real_inner_le_norm _ _).trans (hbd u hu x))
    (integrable_obs_quad hSStar hmom A B)
    (ae_of_all _ fun x u _ ↦ hasFDerivAt_localPerturbedNLL hS hSStar hSS wStar u x)
  have hcomm := (innerSL (𝕜 := ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ]
    StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm
    (integrable_gradLocalPerturbedNLL (D := D) hS hSStar hSS hmom (wStar := wStar) (w := w))
  rw [hcomm] at hf_grad; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hf_grad

/-- **Lemma 3.5 (`lem:gradientHessian`, part 2)**: `gradPerturbedNLL` is Fréchet differentiable
everywhere with derivative `hessianPerturbedNLL`. -/
theorem hasFDerivAt_gradPerturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradPerturbedNLL D wStar SStar S) (hessianPerturbedNLL D wStar SStar S w) w := by
  obtain ⟨A, B, _, _, hbd⟩ := norm_hessianLocalPerturbedNLL_le_of_ball hS hSS w
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u x ↦ gradLocalPerturbedNLL wStar u x SStar S)
    (F' := fun u x ↦ hessianLocalPerturbedNLL u x S) (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun u ↦
      (continuous_gradLocalPerturbedNLL hS hSStar hSS wStar u).aestronglyMeasurable)
    (integrable_gradLocalPerturbedNLL hS hSStar hSS hmom)
    (continuous_hessianLocalPerturbedNLL hS hSS w).aestronglyMeasurable
    (ae_of_all _ fun x u hu ↦ hbd u hu x) (integrable_obs_quartic hSStar hmom A B)
    (ae_of_all _ fun x u _ ↦ hasFDerivAt_gradLocalPerturbedNLL hS hSS wStar u x)

/-- Exact source formula for `gradPerturbedNLL` (`lem:gradientHessian`, eq. 1). -/
theorem gradPerturbedNLL_eq_integral_smul (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar S : Set ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradPerturbedNLL D wStar SStar S w =
      ∫ x, (-(∫ y, y • x ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (SStar ∩ S))) +
          ∫ z, z • x ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S))
        ∂(obsFeatureMeasure D wStar SStar) := by
  rw [gradPerturbedNLL_def]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [gradLocalPerturbedNLL_def, sub_smul, integral_smul_const, integral_smul_const, inter_comm]
  abel

/-- Exact quadratic-form formula for `hessianPerturbedNLL` (`lem:gradientHessian`, eq. 2). -/
theorem inner_hessianPerturbedNLL_apply {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (hmom : HasFeatureMomentBounds D Λ M) (w v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, hessianPerturbedNLL D wStar SStar S w v⟫_ℝ =
      ∫ x, variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) * ⟪x, v⟫_ℝ ^ 2
        ∂(obsFeatureMeasure D wStar SStar) := by
  have hint_h := integrable_hessianLocalPerturbedNLL (D := D) hS hSStar hSS hmom (wStar := wStar)
    (w := w)
  have hcomm := (innerSL ℝ v).integral_comp_comm
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hint_h)
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply, innerSL_apply_apply] at hcomm
  rw [hessianPerturbedNLL_def, ContinuousLinearMap.integral_apply hint_h v, ← hcomm]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [hessianLocalPerturbedNLL_apply, inner_smul_right, real_inner_comm v x]; ring)

/-- Directional derivative of `gradPerturbedNLL` along the segment `s ↦ x + s • (y - x)`. -/
lemma hasDerivAt_perturbedNLL_path {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradPerturbedNLL D wStar SStar S (x + s • (y - x)), y - x⟫_ℝ)
      ⟪y - x, hessianPerturbedNLL D wStar SStar S (x + t • (y - x)) (y - x)⟫_ℝ t := by
  have hp : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hcomp := (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
    ((hasFDerivAt_gradPerturbedNLL (D := D) hS hSStar hSS hmom (wStar := wStar)
      (x + t • (y - x))).comp_hasDerivAt t hp)
  dsimp only [Function.comp_def, innerSL_apply_apply] at hcomp
  convert hcomp using 1; ext s; exact real_inner_comm _ _

/-- `perturbedNLL` is convex on `Set.univ`. -/
theorem convexOn_perturbedNLL {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M) :
    ConvexOn ℝ univ (perturbedNLL D wStar SStar S) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun w _ ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w)]
  intro x _ y _
  let φ : ℝ → ℝ := fun t ↦ ⟪gradPerturbedNLL D wStar SStar S (x + t • (y - x)), y - x⟫_ℝ
  have hφ (t : ℝ) := hasDerivAt_perturbedNLL_path (wStar := wStar) hS hSStar hSS hmom x y t
  have hmvt := mul_sub_le_image_sub_of_le_deriv (fun t ↦ (hφ t).differentiableAt)
    (fun t ↦ by rw [(hφ t).deriv, inner_hessianPerturbedNLL_apply hS hSStar hSS hmom]; exact
      integral_nonneg fun z ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _)) zero_le_one
  have hdiff : φ 1 - φ 0 = ⟪gradPerturbedNLL D wStar SStar S y - gradPerturbedNLL D wStar SStar S x,
    y - x⟫_ℝ := by simp [φ, inner_sub_left]
  linarith [show (0 : ℝ) * (1 - 0) = 0 by ring]
end GradientAndHessian

end Papers.arxiv_2602_12534
end
