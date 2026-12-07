module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gaussian Filter Realizations and Wick Calculus

This module formalizes the Gaussian smooth-filter calculus, covariance realizations, and
condensate overlap formulas used in `arXiv:2608.02743v2`:

## Main declarations

* `Papers.arxiv_2608_02743.stdGaussianMeas`, `gaussianExpectation`, `gaussianLin`: standard
  `k`-dimensional i.i.d. Gaussian measure, expectation, and complex linear observables.
* `Papers.arxiv_2608_02743.gaussianExpectation_cexp_lin`, `gaussianExpectation_lin_mul_cexp`,
  and `gaussianExpectation_lin_mul_lin_mul_cexp`: exact Wick rules (`eqs 2.66, 2.71, 2.84`).
* `Papers.arxiv_2608_02743.exists_mul_transpose_eq_of_isSymm` and
  `Papers.arxiv_2608_02743.exists_gaussianLin_realization_of_isSymm`: complex symmetric
  factorization `A * Aᵀ = S` and Gaussian realization.
* `Papers.arxiv_2608_02743.exists_conjugate_pair_realization_of_real_posSemidef` and
  `Papers.arxiv_2608_02743.exists_conjugate_pair_realization_of_hermitian_posSemidef`:
  conjugate-pair realizations `Y_minus = star ∘ Y_plus` for real and Hermitian PSD kernels.
* `Papers.arxiv_2608_02743.hoaKernel` and `Papers.arxiv_2608_02743.hoaKernel_posSemidef`:
  Hermitian PSD property of the regulated Hannay--Ozorio de Almeida kernel.
* `Papers.arxiv_2608_02743.condensate`, `Papers.arxiv_2608_02743.antiCondensate`, and
  Sec. 4.4 baby-universe condensate overlap formulas (`eqs 4.42-4.44`).

## Source correspondence

* `erratic_draft_revised.tex`: `\label{Faex}`, `\label{Plsa0}` (Wick rules);
  `\label{sp1}`, `\label{sp2}` (regulated HOA kernel);
  `\label{seul0}`, `\label{selc1}`--`\label{selc3}` (condensates).
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Complex Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder

/-! ### Standard Gaussian measure space and linear observables -/

/-- The standard `k`-dimensional i.i.d. normal probability measure on `Fin k → ℝ`. -/
noncomputable def stdGaussianMeas (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)

theorem stdGaussianMeas_def (k : ℕ) :
    stdGaussianMeas k = Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := (rfl)

instance instIsProbabilityMeasureStdGaussianMeas (k : ℕ) :
    IsProbabilityMeasure (stdGaussianMeas k) := by
  rw [stdGaussianMeas_def]; infer_instance

/-- Expectation of a complex observable against `stdGaussianMeas k`. -/
noncomputable def gaussianExpectation (k : ℕ) (f : (Fin k → ℝ) → ℂ) : ℂ :=
  ∫ ω, f ω ∂(stdGaussianMeas k)

theorem gaussianExpectation_def (k : ℕ) (f : (Fin k → ℝ) → ℂ) :
    gaussianExpectation k f = ∫ ω, f ω ∂(stdGaussianMeas k) := (rfl)

@[simp]
theorem gaussianExpectation_const (k : ℕ) (a : ℂ) :
    gaussianExpectation k (fun _ ↦ a) = a := by
  rw [gaussianExpectation_def, integral_const]; simp [measureReal_def]

theorem gaussianExpectation_add {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf : Integrable f (stdGaussianMeas k)) (hg : Integrable g (stdGaussianMeas k)) :
    gaussianExpectation k (fun ω ↦ f ω + g ω) =
      gaussianExpectation k f + gaussianExpectation k g := by
  simp only [gaussianExpectation_def]; exact integral_add hf hg

theorem gaussianExpectation_sub {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf : Integrable f (stdGaussianMeas k)) (hg : Integrable g (stdGaussianMeas k)) :
    gaussianExpectation k (fun ω ↦ f ω - g ω) =
      gaussianExpectation k f - gaussianExpectation k g := by
  simp only [gaussianExpectation_def]; exact integral_sub hf hg

theorem gaussianExpectation_neg (k : ℕ) (f : (Fin k → ℝ) → ℂ) :
    gaussianExpectation k (fun ω ↦ -f ω) = -gaussianExpectation k f := by
  simp only [gaussianExpectation_def]; exact integral_neg f

theorem gaussianExpectation_const_mul (k : ℕ) (a : ℂ) (f : (Fin k → ℝ) → ℂ) :
    gaussianExpectation k (fun ω ↦ a * f ω) = a * gaussianExpectation k f := by
  simp only [gaussianExpectation_def]; exact integral_const_mul a f

theorem gaussianExpectation_mul_const (k : ℕ) (f : (Fin k → ℝ) → ℂ) (a : ℂ) :
    gaussianExpectation k (fun ω ↦ f ω * a) = gaussianExpectation k f * a := by
  simp only [gaussianExpectation_def]; exact integral_mul_const a f

theorem gaussianExpectation_star (k : ℕ) (f : (Fin k → ℝ) → ℂ) :
    gaussianExpectation k (fun ω ↦ star (f ω)) = star (gaussianExpectation k f) := by
  simp only [gaussianExpectation_def]; exact integral_conj

theorem gaussianExpectation_finset_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin k → ℝ) → ℂ) (hf : ∀ i ∈ s, Integrable (f i) (stdGaussianMeas k)) :
    gaussianExpectation k (fun ω ↦ ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, gaussianExpectation k (f i) := by
  simp only [gaussianExpectation_def]
  exact integral_finsetSum s hf

/-- Positivity of `gaussianExpectation` on `star f * f`, matching filter positivity. -/
theorem gaussianExpectation_star_mul_self_nonneg (k : ℕ) (f : (Fin k → ℝ) → ℂ) :
    0 ≤ (gaussianExpectation k (fun ω ↦ star (f ω) * f ω)).re ∧
      (gaussianExpectation k (fun ω ↦ star (f ω) * f ω)).im = 0 := by
  have hcast : (fun ω ↦ star (f ω) * f ω) = fun ω ↦ ((‖f ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_real : ∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂stdGaussianMeas k =
      ((∫ ω, ‖f ω‖ ^ 2 ∂stdGaussianMeas k : ℝ) : ℂ) := integral_ofReal
  rw [gaussianExpectation_def, hcast, hint_real]
  refine ⟨?_, Complex.ofReal_im _⟩
  by_cases hInt : Integrable (fun ω ↦ (‖f ω‖ ^ 2 : ℝ)) (stdGaussianMeas k)
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [integral_undef hInt]; simp

/-- Complex linear combination of the `k` standard Gaussian coordinates. -/
def gaussianLin {k : ℕ} (c : Fin k → ℂ) (ω : Fin k → ℝ) : ℂ :=
  ∑ i, c i * (ω i : ℂ)

theorem gaussianLin_def {k : ℕ} (c : Fin k → ℂ) :
    gaussianLin c = fun ω ↦ ∑ i, c i * (ω i : ℂ) := (rfl)

theorem gaussianLin_apply {k : ℕ} (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    gaussianLin c ω = ∑ i, c i * (ω i : ℂ) := (rfl)

@[simp] theorem gaussianLin_zero {k : ℕ} (ω : Fin k → ℝ) :
    gaussianLin (0 : Fin k → ℂ) ω = 0 := by simp [gaussianLin_apply]

@[simp] theorem gaussianLin_add {k : ℕ} (b c : Fin k → ℂ) (ω : Fin k → ℝ) :
    gaussianLin (b + c) ω = gaussianLin b ω + gaussianLin c ω := by
  simp [gaussianLin_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem gaussianLin_sub {k : ℕ} (b c : Fin k → ℂ) (ω : Fin k → ℝ) :
    gaussianLin (b - c) ω = gaussianLin b ω - gaussianLin c ω := by
  simp [gaussianLin_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem gaussianLin_neg {k : ℕ} (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    gaussianLin (-c) ω = -gaussianLin c ω := by
  simp [gaussianLin_apply, Finset.sum_neg_distrib]

@[simp] theorem gaussianLin_smul {k : ℕ} (a : ℂ) (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    gaussianLin (a • c) ω = a * gaussianLin c ω := by
  simp [gaussianLin_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem star_gaussianLin {k : ℕ} (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    star (gaussianLin c ω) = gaussianLin (star c) ω := by
  simp [gaussianLin_apply]

/-! ### 1D Gaussian exponential moments and multidimensional Wick calculus -/

private lemma integrable_pow_mul_cexp_gaussianReal (n : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * cexp (z * x)) (gaussianReal 0 1) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz n

private lemma integral_cexp_gaussianReal (z : ℂ) :
    ∫ x : ℝ, cexp (z * x) ∂(gaussianReal 0 1) = cexp (z ^ 2 / 2) := by
  simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z

private lemma integral_id_mul_cexp_gaussianReal (z : ℂ) :
    ∫ x : ℝ, (x : ℂ) * cexp (z * x) ∂(gaussianReal 0 1) = z * cexp (z ^ 2 / 2) := by
  have hL : HasDerivAt (fun w : ℂ ↦ ∫ x : ℝ, cexp (w * x) ∂(gaussianReal 0 1))
      (∫ x : ℝ, (x : ℂ) * cexp (z * x) ∂(gaussianReal 0 1)) z := by
    simpa using hasDerivAt_integral_pow_mul_exp (X := id) (μ := gaussianReal 0 1) (z := z)
      (by simp) 0
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
  rw [show (fun w : ℂ ↦ ∫ x : ℝ, cexp (w * x) ∂(gaussianReal 0 1)) =
    fun w ↦ cexp (w ^ 2 / 2) from funext integral_cexp_gaussianReal] at hL
  exact hL.unique (hpow.cexp.congr_deriv (by ring))

private lemma integral_sq_mul_cexp_gaussianReal (z : ℂ) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * cexp (z * x) ∂(gaussianReal 0 1) =
      (1 + z ^ 2) * cexp (z ^ 2 / 2) := by
  have hL : HasDerivAt (fun w : ℂ ↦ ∫ x : ℝ, (x : ℂ) * cexp (w * x) ∂(gaussianReal 0 1))
      (∫ x : ℝ, (x : ℂ) ^ 2 * cexp (z * x) ∂(gaussianReal 0 1)) z := by
    simpa using hasDerivAt_integral_pow_mul_exp (X := id) (μ := gaussianReal 0 1) (z := z)
      (by simp) 1
  have hpow : HasDerivAt (fun w : ℂ ↦ cexp (w ^ 2 / 2)) (z * cexp (z ^ 2 / 2)) z :=
    (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)).cexp.congr_deriv (by ring)
  rw [show (fun w : ℂ ↦ ∫ x : ℝ, (x : ℂ) * cexp (w * x) ∂(gaussianReal 0 1)) =
    fun w ↦ w * cexp (w ^ 2 / 2) from funext integral_id_mul_cexp_gaussianReal] at hL
  exact hL.unique (((hasDerivAt_id z).mul hpow).congr_deriv (by simp only [id_eq]; ring))

private noncomputable def singleFactor {k : ℕ} (c : Fin k → ℂ) (i j : Fin k) (x : ℝ) : ℂ :=
  (if j = i then (x : ℂ) else 1) * cexp (c j * x)

private lemma singleFactor_prod {k : ℕ} (c : Fin k → ℂ) (i : Fin k) (ω : Fin k → ℝ) :
    ∏ j, singleFactor c i j (ω j) = (ω i : ℂ) * ∏ j, cexp (c j * (ω j : ℂ)) := by
  simp only [singleFactor]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

private noncomputable def coordFactor {k : ℕ} (c : Fin k → ℂ) (i m j : Fin k) (x : ℝ) : ℂ :=
  (if j = i then (x : ℂ) else 1) * (if j = m then (x : ℂ) else 1) * cexp (c j * x)

private lemma coordFactor_prod {k : ℕ} (c : Fin k → ℂ) (i m : Fin k) (ω : Fin k → ℝ) :
    ∏ j, coordFactor c i m j (ω j) =
      (ω i : ℂ) * (ω m : ℂ) * ∏ j, cexp (c j * (ω j : ℂ)) := by
  simp only [coordFactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

private lemma integrable_coord_mul_cexp_lin {k : ℕ} (i : Fin k) (a₀ : ℂ) (c : Fin k → ℂ) :
    Integrable (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * cexp (a₀ + gaussianLin c ω))
      (stdGaussianMeas k) := by
  have h : (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ j, singleFactor c i j (ω j) := by
    ext ω; rw [singleFactor_prod, gaussianLin_apply, Complex.exp_add, Complex.exp_sum]; ring
  rw [h, stdGaussianMeas_def]
  refine (Integrable.fintype_prod (f := fun j x ↦ singleFactor c i j x) fun j ↦ ?_).const_mul _
  by_cases hj : j = i
  · subst hj; simpa [singleFactor] using integrable_pow_mul_cexp_gaussianReal 1 (c j)
  · simpa [singleFactor, hj] using integrable_pow_mul_cexp_gaussianReal 0 (c j)

private lemma integrable_two_coord_mul_cexp_lin {k : ℕ} (i m : Fin k) (a₀ : ℂ)
    (c : Fin k → ℂ) :
    Integrable (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω))
      (stdGaussianMeas k) := by
  have h : (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ j, coordFactor c i m j (ω j) := by
    ext ω; rw [coordFactor_prod, gaussianLin_apply, Complex.exp_add, Complex.exp_sum]; ring
  rw [h, stdGaussianMeas_def]
  refine (Integrable.fintype_prod (f := fun j x ↦ coordFactor c i m j x) fun j ↦ ?_).const_mul _
  rcases eq_or_ne j i with rfl | h1 <;> rcases eq_or_ne j m with rfl | h2
  · simpa [coordFactor, ← sq] using integrable_pow_mul_cexp_gaussianReal 2 (c j)
  · simpa [coordFactor, h2] using integrable_pow_mul_cexp_gaussianReal 1 (c j)
  · simpa [coordFactor, h1] using integrable_pow_mul_cexp_gaussianReal 1 (c j)
  · simpa [coordFactor, h1, h2] using integrable_pow_mul_cexp_gaussianReal 0 (c j)

private lemma gaussianExpectation_coord_mul_cexp_lin {k : ℕ} (i : Fin k) (a₀ : ℂ)
    (c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ (ω i : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      c i * cexp (a₀ + (∑ j, c j ^ 2) / 2) := by
  have h : (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ j, singleFactor c i j (ω j) := by
    ext ω; rw [singleFactor_prod, gaussianLin_apply, Complex.exp_add, Complex.exp_sum]; ring
  rw [gaussianExpectation_def, h, integral_const_mul, stdGaussianMeas_def,
    integral_fintype_prod_eq_prod (singleFactor c i)]
  have h1d : ∀ j : Fin k, ∫ x : ℝ, singleFactor c i j x ∂(gaussianReal 0 1) =
      (if j = i then c j else 1) * cexp (c j ^ 2 / 2) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [singleFactor] using integral_id_mul_cexp_gaussianReal (c j)
    · simpa [singleFactor, hj] using integral_cexp_gaussianReal (c j)
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [← Complex.exp_sum, Finset.sum_div, Complex.exp_add]
  ring

private lemma gaussianExpectation_two_coord_mul_cexp_lin {k : ℕ} (i m : Fin k) (a₀ : ℂ)
    (c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ (ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      ((if i = m then (1 : ℂ) else 0) + c i * c m) * cexp (a₀ + (∑ j, c j ^ 2) / 2) := by
  have h : (fun ω : Fin k → ℝ ↦ (ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ j, coordFactor c i m j (ω j) := by
    ext ω; rw [coordFactor_prod, gaussianLin_apply, Complex.exp_add, Complex.exp_sum]; ring
  rw [gaussianExpectation_def, h, integral_const_mul, stdGaussianMeas_def,
    integral_fintype_prod_eq_prod (coordFactor c i m)]
  let w : Fin k → ℂ := fun j ↦
    if j = i ∧ j = m then 1 + c j ^ 2 else if j = i ∨ j = m then c j else 1
  have h1d : ∀ j : Fin k, ∫ x : ℝ, coordFactor c i m j x ∂(gaussianReal 0 1) =
      w j * cexp (c j ^ 2 / 2) := fun j ↦ by
    rcases eq_or_ne j i with rfl | h1 <;> rcases eq_or_ne j m with rfl | h2
    · simpa [coordFactor, w, ← sq] using integral_sq_mul_cexp_gaussianReal (c j)
    · simpa [coordFactor, w, h2] using integral_id_mul_cexp_gaussianReal (c j)
    · simpa [coordFactor, w, h1] using integral_id_mul_cexp_gaussianReal (c j)
    · simpa [coordFactor, w, h1, h2] using integral_cexp_gaussianReal (c j)
  have hprod_w : ∏ j, w j = (if i = m then (1 : ℂ) else 0) + c i * c m := by
    by_cases him : i = m
    · subst him
      have hw : w = fun j ↦ if j = i then 1 + c i ^ 2 else 1 := by
        ext j; by_cases hj : j = i <;> simp [w, hj]
      simp [hw, sq]
    · have hw : w = fun j ↦ (if j = i then c j else 1) * (if j = m then c j else 1) := by
        ext j; rcases eq_or_ne j i with rfl | h1 <;> rcases eq_or_ne j m with rfl | h2 <;>
          simp_all [w]
      rw [hw, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp [him]
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, hprod_w]
  simp [← Complex.exp_sum, Finset.sum_div, Complex.exp_add]
  ring

private lemma split_lin_mul_cexp {k : ℕ} (b₀ a₀ : ℂ) (b c : Fin k → ℂ) (ω : Fin k → ℝ) :
    (b₀ + gaussianLin b ω) * cexp (a₀ + gaussianLin c ω) =
      b₀ * cexp (a₀ + gaussianLin c ω) +
        ∑ i, b i * ((ω i : ℂ) * cexp (a₀ + gaussianLin c ω)) := by
  simp only [add_mul, gaussianLin_apply, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma split_lin_mul_lin_mul_cexp {k : ℕ} (b₀ d₀ a₀ : ℂ) (b d c : Fin k → ℂ)
    (ω : Fin k → ℝ) :
    (b₀ + gaussianLin b ω) * (d₀ + gaussianLin d ω) * cexp (a₀ + gaussianLin c ω) =
      b₀ * ((d₀ + gaussianLin d ω) * cexp (a₀ + gaussianLin c ω)) +
        d₀ * ((0 + gaussianLin b ω) * cexp (a₀ + gaussianLin c ω)) +
        ∑ i, ∑ m, (b i * d m) * ((ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)) := by
  have hcross : ∑ i, ∑ m, (b i * d m) * ((ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)) =
      (gaussianLin b ω * gaussianLin d ω) * cexp (a₀ + gaussianLin c ω) := by
    rw [gaussianLin_apply b, gaussianLin_apply d, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [hcross, zero_add]; ring

/-- Exponential of a complex affine Gaussian is integrable under `stdGaussianMeas k`. -/
theorem integrable_cexp_lin {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) :
    Integrable (fun ω ↦ cexp (a₀ + gaussianLin c ω)) (stdGaussianMeas k) := by
  have h : (fun ω : Fin k → ℝ ↦ cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ j, cexp (c j * (ω j : ℂ)) := by
    ext ω; rw [gaussianLin_apply, Complex.exp_add, Complex.exp_sum]
  rw [h, stdGaussianMeas_def]
  refine (Integrable.fintype_prod (f := fun j (x : ℝ) ↦ cexp (c j * (x : ℂ)))
    fun j ↦ ?_).const_mul _
  simpa using integrable_pow_mul_cexp_gaussianReal 0 (c j)

/-- Linear Gaussian observables are integrable under `stdGaussianMeas k`. -/
theorem integrable_lin {k : ℕ} (b : Fin k → ℂ) :
    Integrable (gaussianLin b) (stdGaussianMeas k) := by
  have h : gaussianLin b = fun ω ↦ ∑ i, b i * ((ω i : ℂ) * cexp (0 + gaussianLin 0 ω)) := by
    ext ω; simp [gaussianLin_apply]
  rw [h]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_cexp_lin i 0 0).const_mul (b i)

/-- Affine Gaussian observables are integrable under `stdGaussianMeas k`. -/
theorem integrable_const_add_lin {k : ℕ} (b₀ : ℂ) (b : Fin k → ℂ) :
    Integrable (fun ω ↦ b₀ + gaussianLin b ω) (stdGaussianMeas k) :=
  (integrable_const b₀).add (integrable_lin b)

/-- Products of two linear Gaussian observables are integrable under `stdGaussianMeas k`. -/
theorem integrable_lin_mul_lin {k : ℕ} (b d : Fin k → ℂ) :
    Integrable (fun ω ↦ gaussianLin b ω * gaussianLin d ω) (stdGaussianMeas k) := by
  have h : (fun ω : Fin k → ℝ ↦ gaussianLin b ω * gaussianLin d ω) =
      fun ω ↦ ∑ i, ∑ m, (b i * d m) * ((ω i : ℂ) * (ω m : ℂ) * cexp (0 + gaussianLin 0 ω)) := by
    ext ω
    simp only [gaussianLin_zero, add_zero, Complex.exp_zero, mul_one]
    rw [gaussianLin_apply, gaussianLin_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [h]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦
    (integrable_two_coord_mul_cexp_lin i m 0 0).const_mul (b i * d m)

/-- Product of an affine Gaussian and an exponential Gaussian is integrable. -/
theorem integrable_lin_mul_cexp {k : ℕ} (b₀ a₀ : ℂ) (b c : Fin k → ℂ) :
    Integrable (fun ω ↦ (b₀ + gaussianLin b ω) * cexp (a₀ + gaussianLin c ω))
      (stdGaussianMeas k) := by
  simp_rw [split_lin_mul_cexp b₀ a₀ b c]
  exact ((integrable_cexp_lin a₀ c).const_mul b₀).add
    (integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_cexp_lin i a₀ c).const_mul (b i))

/-- Product of two affine Gaussians and an exponential Gaussian is integrable. -/
theorem integrable_lin_mul_lin_mul_cexp {k : ℕ} (b₀ d₀ a₀ : ℂ) (b d c : Fin k → ℂ) :
    Integrable (fun ω ↦ (b₀ + gaussianLin b ω) * (d₀ + gaussianLin d ω) *
      cexp (a₀ + gaussianLin c ω)) (stdGaussianMeas k) := by
  simp_rw [split_lin_mul_lin_mul_cexp b₀ d₀ a₀ b d c]
  refine (((integrable_lin_mul_cexp d₀ a₀ d c).const_mul b₀).add
    ((integrable_lin_mul_cexp 0 a₀ b c).const_mul d₀)).add ?_
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦
    (integrable_two_coord_mul_cexp_lin i m a₀ c).const_mul (b i * d m)

/-- Gaussian Wick exponential formula: `F{e^(a₀ + L)} = exp(a₀ + (1/2) F{L²})`. -/
theorem gaussianExpectation_cexp_lin {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ cexp (a₀ + gaussianLin c ω)) =
      cexp (a₀ + (∑ i, c i ^ 2) / 2) := by
  have h : (fun ω : Fin k → ℝ ↦ cexp (a₀ + gaussianLin c ω)) =
      fun ω ↦ cexp a₀ * ∏ i, cexp (c i * (ω i : ℂ)) := by
    ext ω; rw [gaussianLin_apply, Complex.exp_add, Complex.exp_sum]
  rw [gaussianExpectation_def, h, integral_const_mul, stdGaussianMeas_def,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) ↦ cexp (c i * (x : ℂ)))]
  simp_rw [integral_cexp_gaussianReal, ← Complex.exp_sum, ← Complex.exp_add, Finset.sum_div]

/-- Gaussian Wick first-moment exponential formula:
`F{(b₀ + B) e^(a₀ + L)} = (b₀ + F{B L}) F{e^(a₀ + L)}`. -/
theorem gaussianExpectation_lin_mul_cexp {k : ℕ} (b₀ a₀ : ℂ) (b c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ (b₀ + gaussianLin b ω) * cexp (a₀ + gaussianLin c ω)) =
      (b₀ + ∑ i, b i * c i) * cexp (a₀ + (∑ i, c i ^ 2) / 2) := by
  simp_rw [split_lin_mul_cexp b₀ a₀ b c]
  rw [gaussianExpectation_add ((integrable_cexp_lin a₀ c).const_mul b₀)
    (integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_cexp_lin i a₀ c).const_mul (b i)),
    gaussianExpectation_const_mul, gaussianExpectation_cexp_lin,
    gaussianExpectation_finset_sum _ _ fun i _ ↦
      (integrable_coord_mul_cexp_lin i a₀ c).const_mul (b i)]
  simp_rw [gaussianExpectation_const_mul, gaussianExpectation_coord_mul_cexp_lin, ← mul_assoc,
    ← Finset.sum_mul]
  ring

/-- Gaussian Wick second-moment exponential formula:
`F{(b₀ + B)(d₀ + D) e^(a₀ + L)} = (F{BD} + (b₀ + F{BL})(d₀ + F{DL})) F{e^(a₀ + L)}`. -/
theorem gaussianExpectation_lin_mul_lin_mul_cexp {k : ℕ} (b₀ d₀ a₀ : ℂ) (b d c : Fin k → ℂ) :
    gaussianExpectation k
      (fun ω ↦ (b₀ + gaussianLin b ω) * (d₀ + gaussianLin d ω) *
        cexp (a₀ + gaussianLin c ω)) =
      ((∑ i, b i * d i) + (b₀ + ∑ i, b i * c i) * (d₀ + ∑ i, d i * c i)) *
        cexp (a₀ + (∑ i, c i ^ 2) / 2) := by
  simp_rw [split_lin_mul_lin_mul_cexp b₀ d₀ a₀ b d c]
  have hint_inner : ∀ i : Fin k, Integrable
      (fun ω ↦ ∑ m, (b i * d m) * ((ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω)))
      (stdGaussianMeas k) := fun i ↦
    integrable_finsetSum _ fun m _ ↦ (integrable_two_coord_mul_cexp_lin i m a₀ c).const_mul _
  rw [gaussianExpectation_add, gaussianExpectation_add]
  rotate_left
  · exact (integrable_lin_mul_cexp d₀ a₀ d c).const_mul b₀
  · exact (integrable_lin_mul_cexp 0 a₀ b c).const_mul d₀
  · exact ((integrable_lin_mul_cexp d₀ a₀ d c).const_mul b₀).add
      ((integrable_lin_mul_cexp 0 a₀ b c).const_mul d₀)
  · exact integrable_finsetSum _ fun i _ ↦ hint_inner i
  rw [gaussianExpectation_const_mul, gaussianExpectation_lin_mul_cexp,
    gaussianExpectation_const_mul, gaussianExpectation_lin_mul_cexp, zero_add,
    gaussianExpectation_finset_sum _ _ fun i _ ↦ hint_inner i]
  have hterm : ∀ i : Fin k, gaussianExpectation k
      (fun ω ↦ ∑ m, (b i * d m) * ((ω i : ℂ) * (ω m : ℂ) * cexp (a₀ + gaussianLin c ω))) =
      (b i * d i + ∑ m, b i * d m * (c i * c m)) * cexp (a₀ + (∑ j, c j ^ 2) / 2) := by
    intro i
    rw [gaussianExpectation_finset_sum _ _ fun m _ ↦
      (integrable_two_coord_mul_cexp_lin i m a₀ c).const_mul _]
    simp only [gaussianExpectation_const_mul, gaussianExpectation_two_coord_mul_cexp_lin]
    simp only [← mul_assoc, ← Finset.sum_mul, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hprod_sum : ∑ i, ∑ m, b i * d m * (c i * c m) = (∑ i, b i * c i) * (∑ m, d m * c m) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, hprod_sum]
  ring

/-- Every complex linear Gaussian observable has zero expectation under `stdGaussianMeas k`. -/
theorem gaussianExpectation_lin_eq_zero {k : ℕ} (c : Fin k → ℂ) :
    gaussianExpectation k (gaussianLin c) = 0 := by
  simpa using gaussianExpectation_lin_mul_cexp (k := k) 0 0 c 0

/-- Covariance of two complex linear Gaussian observables under `stdGaussianMeas k`. -/
theorem gaussianExpectation_lin_mul_lin {k : ℕ} (b c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ gaussianLin b ω * gaussianLin c ω) = ∑ i, b i * c i := by
  simpa using gaussianExpectation_lin_mul_lin_mul_cexp (k := k) 0 0 0 b c 0

/-- Normal-ordered exponential `:e^(a₀ + L_c):` without self-contractions. -/
noncomputable def normalOrderedExp {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) (ω : Fin k → ℝ) : ℂ :=
  cexp (-((∑ i, c i ^ 2) / 2)) * cexp (a₀ + gaussianLin c ω)

theorem normalOrderedExp_def {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) :
    normalOrderedExp a₀ c =
      fun ω ↦ cexp (-((∑ i, c i ^ 2) / 2)) * cexp (a₀ + gaussianLin c ω) := (rfl)

@[simp]
theorem normalOrderedExp_apply {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    normalOrderedExp a₀ c ω = cexp (-((∑ i, c i ^ 2) / 2)) * cexp (a₀ + gaussianLin c ω) := (rfl)

theorem integrable_normalOrderedExp {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) :
    Integrable (normalOrderedExp a₀ c) (stdGaussianMeas k) :=
  (integrable_cexp_lin a₀ c).const_mul _

/-- Expectation of a single normal-ordered exponential drops self-contractions. -/
theorem gaussianExpectation_normalOrderedExp {k : ℕ} (a₀ : ℂ) (c : Fin k → ℂ) :
    gaussianExpectation k (normalOrderedExp a₀ c) = cexp a₀ := by
  simp_rw [normalOrderedExp_def]
  rw [gaussianExpectation_const_mul, gaussianExpectation_cexp_lin, ← Complex.exp_add]
  congr 1; ring

/-- Expectation of a product of two normal-ordered exponentials keeps only cross-contractions. -/
theorem gaussianExpectation_normalOrderedExp_mul {k : ℕ} (a₀ d₀ : ℂ) (b c : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ normalOrderedExp a₀ b ω * normalOrderedExp d₀ c ω) =
      cexp (a₀ + d₀ + ∑ i, b i * c i) := by
  have h : (fun ω : Fin k → ℝ ↦ normalOrderedExp a₀ b ω * normalOrderedExp d₀ c ω) =
      fun ω ↦ cexp (-((∑ i, b i ^ 2) / 2) - (∑ i, c i ^ 2) / 2) *
        cexp ((a₀ + d₀) + gaussianLin (b + c) ω) := by
    ext ω; simp only [normalOrderedExp_apply, gaussianLin_add, ← Complex.exp_add]; congr 1; ring
  rw [h, gaussianExpectation_const_mul, gaussianExpectation_cexp_lin, ← Complex.exp_add]
  congr 1
  have hsq : ∑ i, (b i + c i) ^ 2 = ∑ i, b i ^ 2 + 2 * ∑ i, b i * c i + ∑ i, c i ^ 2 := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [Pi.add_apply]; rw [hsq]; ring

/-! ### Complex symmetric matrix factorization and Gaussian realization -/

private lemma exists_mul_transpose_eq_of_diag_ne_zero {n : ℕ}
    (ih : ∀ T : Matrix (Fin n) (Fin n) ℂ, T.IsSymm → ∃ B : Matrix (Fin n) (Fin n) ℂ, B * Bᵀ = T)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsSymm)
    {i : Fin (n + 1)} (hii : S i i ≠ 0) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, A * Aᵀ = S := by
  classical
  let q : ℂ := S i i
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a b ↦ q⁻¹ * S a i * S b i
  let S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := S - R
  have hS'_symm : S'.IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, S', R]
    have hab : S b a = S a b := by
      simpa [Matrix.IsSymm, Matrix.ext_iff] using congrFun (congrFun hS a) b
    rw [hab]; ring
  have hS'_col : ∀ a, S' a i = 0 := fun a ↦ by
    simp only [Matrix.sub_apply, Matrix.of_apply, S', R, q]
    rw [mul_right_comm, inv_mul_cancel₀ hii, one_mul, sub_self]
  have hS'_row : ∀ b, S' i b = 0 := fun b ↦
    (congrFun (congrFun hS'_symm i) b).symm.trans (hS'_col b)
  let S_sub : Matrix (Fin n) (Fin n) ℂ := S'.submatrix i.succAbove i.succAbove
  have hS_sub_symm : S_sub.IsSymm := by
    ext a b; simpa [S_sub, Matrix.transpose_apply] using
      congrFun (congrFun hS'_symm (i.succAbove a)) (i.succAbove b)
  obtain ⟨A_sub, hA_sub⟩ := ih S_sub hS_sub_symm
  let u : Fin (n + 1) → ℂ := fun a ↦ (q⁻¹ ^ (2⁻¹ : ℂ)) * S a i
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a r ↦
    Fin.cases (u a) (fun j ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 0 (fun k ↦ A_sub k j) a) r
  refine ⟨A, ?_⟩
  ext a b; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.of_apply, A]
  rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
  have hu : u a * u b = R a b := by
    have hsq : (q⁻¹ ^ (2⁻¹ : ℂ)) ^ 2 = q⁻¹ := by simp
    calc u a * u b = (q⁻¹ ^ (2⁻¹ : ℂ)) ^ 2 * S a i * S b i := by simp only [u]; ring
      _ = q⁻¹ * S a i * S b i := by rw [hsq]
  have htail : ∑ j : Fin n,
      Fin.insertNth (α := fun _ ↦ ℂ) i 0 (fun k ↦ A_sub k j) a *
      Fin.insertNth (α := fun _ ↦ ℂ) i 0 (fun k ↦ A_sub k j) b = S' a b := by
    by_cases ha : a = i
    · subst ha; simp [hS'_row]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = i
      · subst hb; simp [hS'_col]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_succAbove]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, S_sub] using
          congrFun (congrFun hA_sub k) l
  rw [hu, htail]; simp [S']

/-- Every complex symmetric matrix factors as `A * Aᵀ` over `ℂ`. -/
theorem exists_mul_transpose_eq_of_isSymm {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) (hS : S.IsSymm) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, A * Aᵀ = S := by
  classical
  induction m with
  | zero => refine ⟨0, ?_⟩; ext i; exact i.elim0
  | succ n ih =>
    by_cases hzero : S = 0
    · subst hzero; exact ⟨0, by simp⟩
    by_cases hdiag : ∃ i : Fin (n + 1), S i i ≠ 0
    · obtain ⟨i, hii⟩ := hdiag; exact exists_mul_transpose_eq_of_diag_ne_zero ih S hS hii
    push Not at hdiag
    have hne : ∃ i j : Fin (n + 1), S i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hzero (Matrix.ext fun i j ↦ hall i j)
    obtain ⟨i, j, hij⟩ := hne
    have h_ij_ne : i ≠ j := fun heq ↦ hij (heq ▸ hdiag i)
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.single i j 1
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 + N
    let Einv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 - N
    have hNN : N * N = 0 := by
      ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [N, Matrix.single_apply]
      split_ifs <;> simp_all
    have hEinvE : Einv * E = 1 := by simp [E, Einv, mul_add, sub_mul, hNN]
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := E * S * Eᵀ
    have hT_symm : T.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS.eq, ← Matrix.mul_assoc]
    have hT_ii : T i i = 2 * S i j := by
      have hji : S j i = S i j := by
        simpa [Matrix.IsSymm, Matrix.ext_iff] using congrFun (congrFun hS i) j
      have hES : ∀ b, (E * S) i b = S i b + S j b := fun b ↦ by
        rw [Matrix.mul_apply]
        simp only [E, N, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, true_and]
        simp_rw [add_mul, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, Finset.mem_univ]
      have hErow : ∀ x, Eᵀ x i = (if x = i then 1 else 0) + (if x = j then 1 else 0) := fun x ↦ by
        simp [E, N, Matrix.transpose_apply, Matrix.one_apply, Matrix.single_apply, eq_comm]
      rw [show T i i = (E * S * Eᵀ) i i from rfl, Matrix.mul_apply]
      simp_rw [hES, hErow, mul_add, Finset.sum_add_distrib]
      simp [hdiag i, hdiag j, hji, two_mul]
    obtain ⟨B, hB⟩ := exists_mul_transpose_eq_of_diag_ne_zero ih T hT_symm
      (by rw [hT_ii]; exact mul_ne_zero (by norm_num) hij)
    refine ⟨Einv * B, ?_⟩
    calc (Einv * B) * (Einv * B)ᵀ
      _ = Einv * (B * Bᵀ) * Einvᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Einv * (E * S * Eᵀ) * Einvᵀ := by rw [hB]
      _ = (Einv * E) * S * (Einv * E)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S := by rw [hEinvE, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Row-wise `gaussianLin` covariance matrix equals `A * Aᵀ`. -/
theorem gaussianExpectation_row_mul_row {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (i j : Fin m) :
    gaussianExpectation k (fun ω ↦ gaussianLin (A i) ω * gaussianLin (A j) ω) = (A * Aᵀ) i j := by
  rw [gaussianExpectation_lin_mul_lin, Matrix.mul_apply]; simp [Matrix.transpose_apply]

/-- Every complex symmetric matrix is realized as the covariance of linear Gaussians. -/
theorem exists_gaussianLin_realization_of_isSymm {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℂ) (hS : S.IsSymm) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ i j : Fin m,
      gaussianExpectation m (fun ω ↦ gaussianLin (A i) ω * gaussianLin (A j) ω) = S i j := by
  obtain ⟨A, hA⟩ := exists_mul_transpose_eq_of_isSymm S hS
  exact ⟨A, fun i j ↦ by rw [gaussianExpectation_row_mul_row, hA]⟩

/-! ### Conjugate-pair Gaussian realizations for real and Hermitian PSD kernels -/

/-- Every real positive semidefinite matrix factors as `A * Aᵀ` over `ℝ`. -/
theorem exists_real_mul_transpose_eq_of_posSemidef {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A * Aᵀ = C :=
  ⟨CFC.sqrt C, hC.sqrt_mul_transpose_sqrt⟩

private lemma gaussianExpectation_real_row_mul {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ)
    (hA : A * Aᵀ = C) (p q : Fin n) :
    gaussianExpectation n (fun ω ↦
      gaussianLin (fun r ↦ (A p r : ℂ)) ω * gaussianLin (fun r ↦ (A q r : ℂ)) ω) =
      (C p q : ℂ) := by
  rw [gaussianExpectation_lin_mul_lin]
  have hEntry := congrFun (congrFun hA p) q
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hEntry
  simpa [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hEntry

/-- Realizes any real `(2m) × (2m)` PSD covariance matrix by conjugate-pair Gaussian fields
`Y_plus i ω = gaussianLin u_i ω + I * gaussianLin v_i ω` and `Y_minus = star ∘ Y_plus`. -/
theorem exists_conjugate_pair_realization_of_real_posSemidef {m : ℕ}
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hC : C.PosSemidef) :
    ∃ u v : Fin m → Fin (2 * m) → ℝ,
      let Y_plus : Fin m → (Fin (2 * m) → ℝ) → ℂ :=
        fun i ω ↦ gaussianLin (fun r ↦ (u i r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v i r : ℂ)) ω
      let Y_minus : Fin m → (Fin (2 * m) → ℝ) → ℂ := fun i ω ↦ star (Y_plus i ω)
      (∀ i, gaussianExpectation (2 * m) (Y_plus i) = 0 ∧
        gaussianExpectation (2 * m) (Y_minus i) = 0) ∧
      (∀ i j : Fin m,
        gaussianExpectation (2 * m) (fun ω ↦
          gaussianLin (fun r ↦ (u i r : ℂ)) ω *
            gaussianLin (fun r ↦ (u j r : ℂ)) ω) = (C ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℂ) ∧
        gaussianExpectation (2 * m) (fun ω ↦
          gaussianLin (fun r ↦ (v i r : ℂ)) ω *
            gaussianLin (fun r ↦ (v j r : ℂ)) ω) =
          (C ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℂ) ∧
        gaussianExpectation (2 * m) (fun ω ↦
          gaussianLin (fun r ↦ (u i r : ℂ)) ω *
            gaussianLin (fun r ↦ (v j r : ℂ)) ω) =
          (C ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℂ)) ∧
      (∀ i j : Fin m,
        gaussianExpectation (2 * m) (fun ω ↦ Y_plus i ω * Y_plus j ω) =
          ((C ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
              C ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℝ) : ℂ) +
            I * ((C ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ +
              C ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ : ℝ) : ℂ) ∧
        gaussianExpectation (2 * m) (fun ω ↦ Y_plus i ω * Y_minus j ω) =
          ((C ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ +
              C ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℝ) : ℂ) +
            I * ((C ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ -
              C ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℝ) : ℂ)) := by
  obtain ⟨A, hA⟩ := exists_real_mul_transpose_eq_of_posSemidef C hC
  let u : Fin m → Fin (2 * m) → ℝ := fun i r ↦ A ⟨i.1, by omega⟩ r
  let v : Fin m → Fin (2 * m) → ℝ := fun i r ↦ A ⟨m + i.1, by omega⟩ r
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro i; dsimp only
    have hp : (fun ω ↦ gaussianLin (fun r ↦ (u i r : ℂ)) ω +
        I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) =
        gaussianLin (fun r ↦ (u i r : ℂ) + I * (v i r : ℂ)) := by
      ext ω
      rw [show (fun r ↦ (u i r : ℂ) + I * (v i r : ℂ)) =
        (fun r ↦ (u i r : ℂ)) + I • (fun r ↦ (v i r : ℂ)) from rfl,
        gaussianLin_add, gaussianLin_smul]
    have hm : (fun ω ↦ star (gaussianLin (fun r ↦ (u i r : ℂ)) ω +
        I * gaussianLin (fun r ↦ (v i r : ℂ)) ω)) =
        gaussianLin (fun r ↦ (u i r : ℂ) - I * (v i r : ℂ)) := by
      ext ω
      have hsu : star (gaussianLin (fun r ↦ (u i r : ℂ)) ω) =
          gaussianLin (fun r ↦ (u i r : ℂ)) ω := by
        rw [star_gaussianLin]; congr 1; ext r; simp
      have hsv : star (gaussianLin (fun r ↦ (v i r : ℂ)) ω) =
          gaussianLin (fun r ↦ (v i r : ℂ)) ω := by
        rw [star_gaussianLin]; congr 1; ext r; simp
      rw [star_add, star_mul, hsu, hsv, Complex.star_def, conj_I,
        show (fun r ↦ (u i r : ℂ) - I * (v i r : ℂ)) =
          (fun r ↦ (u i r : ℂ)) - I • (fun r ↦ (v i r : ℂ)) from rfl,
        gaussianLin_sub, gaussianLin_smul]
      ring
    rw [hp, hm, gaussianExpectation_lin_eq_zero, gaussianExpectation_lin_eq_zero]; exact ⟨rfl, rfl⟩
  · intro i j
    exact ⟨gaussianExpectation_real_row_mul A C hA ⟨i.1, by omega⟩ ⟨j.1, by omega⟩,
      gaussianExpectation_real_row_mul A C hA ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩,
      gaussianExpectation_real_row_mul A C hA ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩⟩
  · intro i j; dsimp only
    have huu := gaussianExpectation_real_row_mul A C hA ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    have hvv := gaussianExpectation_real_row_mul A C hA ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩
    have huv := gaussianExpectation_real_row_mul A C hA ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩
    have hvu := gaussianExpectation_real_row_mul A C hA ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩
    refine ⟨?_, ?_⟩
    · have hexp : (fun ω : Fin (2 * m) → ℝ ↦
          (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
            (gaussianLin (fun r ↦ (u j r : ℂ)) ω + I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) =
          fun ω ↦ gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω -
            gaussianLin (fun r ↦ (v i r : ℂ)) ω * gaussianLin (fun r ↦ (v j r : ℂ)) ω +
            I * (gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (v j r : ℂ)) ω +
              gaussianLin (fun r ↦ (v i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω) := by
        ext ω
        calc _ = gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω +
              I ^ 2 * (gaussianLin (fun r ↦ (v i r : ℂ)) ω *
                gaussianLin (fun r ↦ (v j r : ℂ)) ω) +
              I * (gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (v j r : ℂ)) ω +
                gaussianLin (fun r ↦ (v i r : ℂ)) ω *
                  gaussianLin (fun r ↦ (u j r : ℂ)) ω) := by ring
          _ = _ := by rw [I_sq]; ring
      rw [hexp, gaussianExpectation_add]
      · rw [gaussianExpectation_sub, gaussianExpectation_const_mul, gaussianExpectation_add]
        · rw [huu, hvv, huv, hvu]; simp
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
      · exact (integrable_lin_mul_lin _ _).sub (integrable_lin_mul_lin _ _)
      · exact ((integrable_lin_mul_lin _ _).add (integrable_lin_mul_lin _ _)).const_mul I
    · have hexp : (fun ω : Fin (2 * m) → ℝ ↦
          (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
            star (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
              I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) =
          fun ω ↦ gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω +
            gaussianLin (fun r ↦ (v i r : ℂ)) ω * gaussianLin (fun r ↦ (v j r : ℂ)) ω +
            I * (gaussianLin (fun r ↦ (v i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω -
              gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (v j r : ℂ)) ω) := by
        ext ω
        have hsu : star (gaussianLin (fun r ↦ (u j r : ℂ)) ω) =
            gaussianLin (fun r ↦ (u j r : ℂ)) ω := by
          rw [star_gaussianLin]; congr 1; ext r; simp
        have hsv : star (gaussianLin (fun r ↦ (v j r : ℂ)) ω) =
            gaussianLin (fun r ↦ (v j r : ℂ)) ω := by
          rw [star_gaussianLin]; congr 1; ext r; simp
        rw [star_add, star_mul, hsu, hsv, Complex.star_def, conj_I]
        calc _ = gaussianLin (fun r ↦ (u i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω -
              I ^ 2 * (gaussianLin (fun r ↦ (v i r : ℂ)) ω *
                gaussianLin (fun r ↦ (v j r : ℂ)) ω) +
              I * (gaussianLin (fun r ↦ (v i r : ℂ)) ω * gaussianLin (fun r ↦ (u j r : ℂ)) ω -
                gaussianLin (fun r ↦ (u i r : ℂ)) ω *
                  gaussianLin (fun r ↦ (v j r : ℂ)) ω) := by ring
          _ = _ := by rw [I_sq]; ring
      rw [hexp, gaussianExpectation_add]
      · rw [gaussianExpectation_add, gaussianExpectation_const_mul, gaussianExpectation_sub]
        · rw [huu, hvv, hvu, huv]; simp
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
        · exact integrable_lin_mul_lin _ _
      · exact (integrable_lin_mul_lin _ _).add (integrable_lin_mul_lin _ _)
      · exact ((integrable_lin_mul_lin _ _).sub (integrable_lin_mul_lin _ _)).const_mul I

/-- Real `(2m) × (2m)` covariance block matrix associated to an `m × m` complex kernel `K`. -/
noncomputable def realCovOfHermitian {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun p q ↦
    if hp : p.1 < m then
      if hq : q.1 < m then (K ⟨p.1, hp⟩ ⟨q.1, hq⟩).re / 2
      else -(K ⟨p.1, hp⟩ ⟨q.1 - m, by omega⟩).im / 2
    else
      if hq : q.1 < m then (K ⟨p.1 - m, by omega⟩ ⟨q.1, hq⟩).im / 2
      else (K ⟨p.1 - m, by omega⟩ ⟨q.1 - m, by omega⟩).re / 2

theorem realCovOfHermitian_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) :
    realCovOfHermitian K = Matrix.of fun p q ↦
      if hp : p.1 < m then
        if hq : q.1 < m then (K ⟨p.1, hp⟩ ⟨q.1, hq⟩).re / 2
        else -(K ⟨p.1, hp⟩ ⟨q.1 - m, by omega⟩).im / 2
      else
        if hq : q.1 < m then (K ⟨p.1 - m, by omega⟩ ⟨q.1, hq⟩).im / 2
        else (K ⟨p.1 - m, by omega⟩ ⟨q.1 - m, by omega⟩).re / 2 := (rfl)

@[simp]
theorem realCovOfHermitian_apply_lo_lo {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    realCovOfHermitian K ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (K i j).re / 2 := by
  rw [realCovOfHermitian_def]; simp [i.2, j.2]

@[simp]
theorem realCovOfHermitian_apply_lo_hi {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    realCovOfHermitian K ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = -(K i j).im / 2 := by
  rw [realCovOfHermitian_def]; simp [i.2]

@[simp]
theorem realCovOfHermitian_apply_hi_lo {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    realCovOfHermitian K ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ = (K i j).im / 2 := by
  rw [realCovOfHermitian_def]; simp [j.2]

@[simp]
theorem realCovOfHermitian_apply_hi_hi {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    realCovOfHermitian K ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ = (K i j).re / 2 := by
  rw [realCovOfHermitian_def]; simp

private lemma sum_fin_two_mul {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin (2 * m) → α) :
    ∑ p : Fin (2 * m), f p =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) + ∑ i : Fin m, f ⟨m + i.1, by omega⟩ := by
  have h1 : ∑ p : Fin (2 * m), f p = ∑ p : Fin (m + m), f ((finCongr (two_mul m)).symm p) :=
    Fintype.sum_equiv (finCongr (two_mul m)) _ _ fun p ↦ by simp
  rw [h1, Fin.sum_univ_add]; rfl

/-- `realCovOfHermitian K` is real positive semidefinite whenever `K` is Hermitian PSD. -/
theorem realCovOfHermitian_posSemidef {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.PosSemidef) : (realCovOfHermitian K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext p q
    simp only [Matrix.transpose_apply, realCovOfHermitian_def, Matrix.of_apply]
    by_cases hp : p.1 < m <;> by_cases hq : q.1 < m <;> simp only [hp, hq, ↓reduceDIte]
    · have h := congrArg Complex.re (congrFun (congrFun hK.1 ⟨q.1, hq⟩) ⟨p.1, hp⟩)
      simpa [Complex.star_def] using h.symm
    · have h := congrArg (fun z : ℂ ↦ z.im / 2)
        (congrFun (congrFun hK.1 ⟨q.1 - m, by omega⟩) ⟨p.1, hp⟩)
      simpa [Complex.star_def] using h.symm
    · have h := congrArg (fun z : ℂ ↦ z.im / 2)
        (congrFun (congrFun hK.1 ⟨p.1 - m, by omega⟩) ⟨q.1, hq⟩)
      simpa [Complex.star_def] using h
    · have h := congrArg Complex.re
        (congrFun (congrFun hK.1 ⟨q.1 - m, by omega⟩) ⟨p.1 - m, by omega⟩)
      simpa [Complex.star_def] using h.symm
  · let w : Fin m → ℂ := fun i ↦ (x ⟨i.1, by omega⟩ : ℂ) + I * (x ⟨m + i.1, by omega⟩ : ℂ)
    have hq : star x ⬝ᵥ (realCovOfHermitian K *ᵥ x) = (star w ⬝ᵥ (K *ᵥ w)).re / 2 := by
      have hR : (star w ⬝ᵥ (K *ᵥ w)).re / 2 =
          ∑ i : Fin m, ∑ j : Fin m, (star (w i) * (K i j * w j)).re / 2 := by
        simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, Complex.re_sum,
          Finset.sum_div]
      rw [hR]
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      simp_rw [sum_fin_two_mul, realCovOfHermitian_apply_lo_lo, realCovOfHermitian_apply_lo_hi,
        realCovOfHermitian_apply_hi_lo, realCovOfHermitian_apply_hi_hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, conj_I,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [hq]
    exact div_nonneg (Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg w)).1 (by norm_num)

/-- Realizes any Hermitian positive semidefinite complex matrix `K` by Gaussian conjugate pairs
with `Y_minus = star ∘ Y_plus`, vanishing same-branch covariances, and `F{Y_+ Y_-} = K`. -/
theorem exists_conjugate_pair_realization_of_hermitian_posSemidef {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosSemidef) :
    ∃ u v : Fin m → Fin (2 * m) → ℝ,
      let Y_plus : Fin m → (Fin (2 * m) → ℝ) → ℂ :=
        fun i ω ↦ gaussianLin (fun r ↦ (u i r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v i r : ℂ)) ω
      let Y_minus : Fin m → (Fin (2 * m) → ℝ) → ℂ := fun i ω ↦ star (Y_plus i ω)
      (∀ i, gaussianExpectation (2 * m) (Y_plus i) = 0 ∧
        gaussianExpectation (2 * m) (Y_minus i) = 0) ∧
      (∀ i j : Fin m,
        gaussianExpectation (2 * m) (fun ω ↦ Y_plus i ω * Y_plus j ω) = 0 ∧
        gaussianExpectation (2 * m) (fun ω ↦ Y_minus i ω * Y_minus j ω) = 0 ∧
        gaussianExpectation (2 * m) (fun ω ↦ Y_plus i ω * Y_minus j ω) = K i j ∧
        gaussianExpectation (2 * m) (fun ω ↦ Y_minus i ω * Y_plus j ω) = K j i) := by
  obtain ⟨u, v, h0, _, hcov⟩ :=
    exists_conjugate_pair_realization_of_real_posSemidef (realCovOfHermitian K)
      (realCovOfHermitian_posSemidef hK)
  refine ⟨u, v, h0, fun i j ↦ ?_⟩
  dsimp only
  obtain ⟨hpp_ij, hpm_ij⟩ := hcov i j
  obtain ⟨_, hpm_ji⟩ := hcov j i
  dsimp only at hpp_ij hpm_ij hpm_ji
  have hpp0 : gaussianExpectation (2 * m) (fun ω ↦
      (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
        (gaussianLin (fun r ↦ (u j r : ℂ)) ω + I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) = 0 := by
    rw [hpp_ij]; simp; ring
  have hmm0 : gaussianExpectation (2 * m) (fun ω ↦
      star (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
        star (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) = 0 := by
    have hconj : (fun ω : Fin (2 * m) → ℝ ↦
        star (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
          star (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
            I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) =
        fun ω ↦ star ((gaussianLin (fun r ↦ (u i r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
            (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
              I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) := by
      ext ω; rw [star_mul, mul_comm]
    rw [hconj, gaussianExpectation_star, hpp0, star_zero]
  have hpm_eq : gaussianExpectation (2 * m) (fun ω ↦
      (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
        star (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) = K i j := by
    rw [hpm_ij]
    simp only [realCovOfHermitian_apply_lo_lo, realCovOfHermitian_apply_hi_hi,
      realCovOfHermitian_apply_hi_lo, realCovOfHermitian_apply_lo_hi]
    apply Complex.ext <;> simp; ring
  have hmp_eq : gaussianExpectation (2 * m) (fun ω ↦
      star (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
        (gaussianLin (fun r ↦ (u j r : ℂ)) ω + I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) =
      K j i := by
    have hcomm : (fun ω : Fin (2 * m) → ℝ ↦
        star (gaussianLin (fun r ↦ (u i r : ℂ)) ω + I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) *
          (gaussianLin (fun r ↦ (u j r : ℂ)) ω + I * gaussianLin (fun r ↦ (v j r : ℂ)) ω)) =
        fun ω ↦ (gaussianLin (fun r ↦ (u j r : ℂ)) ω +
          I * gaussianLin (fun r ↦ (v j r : ℂ)) ω) *
            star (gaussianLin (fun r ↦ (u i r : ℂ)) ω +
              I * gaussianLin (fun r ↦ (v i r : ℂ)) ω) := by
      ext ω; ring
    rw [hcomm, hpm_ji]
    simp only [realCovOfHermitian_apply_lo_lo, realCovOfHermitian_apply_hi_hi,
      realCovOfHermitian_apply_hi_lo, realCovOfHermitian_apply_lo_hi]
    apply Complex.ext <;> simp; ring
  exact ⟨hpp0, hmm0, hpm_eq, hmp_eq⟩

/-! ### Regulated Hannay-Ozorio de Almeida kernel -/

/-- Regulated Hannay--Ozorio de Almeida kernel matrix
`K_η(E_i, E_j) = ∫ T in Ioi T₀, T⁻¹ * exp((-(2η) + i(E_i - E_j)) T / ℏ)`. -/
noncomputable def hoaKernel {m : ℕ} (T₀ η ℏ : ℝ) (E : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
      cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ)

theorem hoaKernel_def {m : ℕ} (T₀ η ℏ : ℝ) (E : Fin m → ℝ) :
    hoaKernel T₀ η ℏ E = Matrix.of fun i j ↦
      ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
        cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ) := (rfl)

@[simp]
theorem hoaKernel_apply {m : ℕ} (T₀ η ℏ : ℝ) (E : Fin m → ℝ) (i j : Fin m) :
    hoaKernel T₀ η ℏ E i j =
      ∫ T in Ioi T₀, (T : ℂ)⁻¹ *
        cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ) := by
  rw [hoaKernel_def, Matrix.of_apply]

/-- The regulated HOA integrand is integrable on `Ioi T₀` whenever `T₀ > 0`, `η > 0`, `ℏ > 0`. -/
theorem hoaKernel_integrableOn {T₀ η ℏ : ℝ} (hT₀ : 0 < T₀) (hη : 0 < η) (hℏ : 0 < ℏ)
    (E₁ E₂ : ℝ) :
    IntegrableOn (fun T : ℝ ↦
      (T : ℂ)⁻¹ * cexp ((-(2 * η : ℂ) + I * ((E₁ - E₂ : ℝ) : ℂ)) * (T : ℂ) / ℏ))
      (Ioi T₀) := by
  have hexp : IntegrableOn (fun T : ℝ ↦ T₀⁻¹ * Real.exp (-(2 * η / ℏ) * T)) (Ioi T₀) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * η / ℏ))
      (neg_lt_zero.mpr (div_pos (mul_pos two_pos hη) hℏ)) T₀).const_mul T₀⁻¹
  refine hexp.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hT₀.trans hT),
    Complex.norm_exp]
  have hsplit : ((-(2 * η : ℂ) + I * ((E₁ - E₂ : ℝ) : ℂ)) * (T : ℂ) / ℏ) =
      ((-(2 * η / ℏ * T) : ℝ) : ℂ) + (((E₁ - E₂) * T / ℏ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hsplit]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [show -(2 * η / ℏ * T) = -(2 * η / ℏ) * T by ring]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hT₀ (le_of_lt hT))
    (Real.exp_pos (-(2 * η / ℏ) * T)).le

/-- The regulated HOA kernel matrix is Hermitian. -/
theorem hoaKernel_isHermitian {m : ℕ} (T₀ η ℏ : ℝ) (E : Fin m → ℝ) :
    (hoaKernel T₀ η ℏ E).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hoaKernel_apply, Complex.star_def, ← integral_conj]
  congr 1; ext T
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  rw [← Complex.exp_conj]; congr 2
  simp only [map_div₀, map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The quadratic form of the regulated HOA kernel is real and nonnegative. -/
theorem hoaKernel_quadratic_re_nonneg {m : ℕ} {T₀ η ℏ : ℝ}
    (hT₀ : 0 < T₀) (hη : 0 < η) (hℏ : 0 < ℏ) (E : Fin m → ℝ) (c : Fin m → ℂ) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * hoaKernel T₀ η ℏ E i j).re ∧
      (∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * hoaKernel T₀ η ℏ E i j).im = 0 := by
  have hint : ∀ i j : Fin m,
      IntegrableOn (fun T : ℝ ↦ star (c i) * c j * ((T : ℂ)⁻¹ *
        cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ))) (Ioi T₀) :=
    fun i j ↦ (hoaKernel_integrableOn hT₀ hη hℏ (E i) (E j)).const_mul _
  have hsum_int : ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * hoaKernel T₀ η ℏ E i j =
      ∫ T in Ioi T₀, ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * ((T : ℂ)⁻¹ *
        cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ)) := by
    simp only [hoaKernel_apply, ← integral_const_mul]
    simp_rw [← integral_finsetSum _ fun j _ ↦ hint _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hreal_fun : (fun T : ℝ ↦ ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * ((T : ℂ)⁻¹ *
      cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ))) =
      fun T : ℝ ↦ ((T⁻¹ * Real.exp (-(2 * η / ℏ) * T) *
        ‖∑ i : Fin m, c i * cexp (-I * (E i : ℂ) * (T : ℂ) / ℏ)‖ ^ 2 : ℝ) : ℂ) := by
    ext T
    let z : ℂ := ∑ i : Fin m, c i * cexp (-I * (E i : ℂ) * (T : ℂ) / ℏ)
    have hstar_z : star z = ∑ i : Fin m, star (c i) * cexp (I * (E i : ℂ) * (T : ℂ) / ℏ) := by
      simp only [z, star_sum, star_mul, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_conj]
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]; ring
    have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    change _ = (T : ℂ)⁻¹ * cexp (↑(-(2 * η / ℏ) * T)) * ((‖z‖ ^ 2 : ℝ) : ℂ)
    rw [hnorm, hstar_z]; simp only [z, Finset.sum_mul]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_split :
        cexp ((-(2 * η : ℂ) + I * ((E i - E j : ℝ) : ℂ)) * (T : ℂ) / ℏ) =
          cexp (↑(-(2 * η / ℏ) * T)) * cexp (I * (E i : ℂ) * (T : ℂ) / ℏ) *
            cexp (-I * (E j : ℂ) * (T : ℂ) / ℏ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]; ring
  have hint_cast :
      ∫ T in Ioi T₀, ((T⁻¹ * Real.exp (-(2 * η / ℏ) * T) *
        ‖∑ i : Fin m, c i * cexp (-I * (E i : ℂ) * (T : ℂ) / ℏ)‖ ^ 2 : ℝ) : ℂ) =
      ((∫ T in Ioi T₀, T⁻¹ * Real.exp (-(2 * η / ℏ) * T) *
        ‖∑ i : Fin m, c i * cexp (-I * (E i : ℂ) * (T : ℂ) / ℏ)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hsum_int, hreal_fun, hint_cast]
  refine ⟨?_, Complex.ofReal_im _⟩
  by_cases hInt : IntegrableOn (fun T : ℝ ↦ T⁻¹ * Real.exp (-(2 * η / ℏ) * T) *
      ‖∑ i : Fin m, c i * cexp (-I * (E i : ℂ) * (T : ℂ) / ℏ)‖ ^ 2) (Ioi T₀)
  · exact setIntegral_nonneg measurableSet_Ioi fun T hT ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hT₀.trans hT).le) (Real.exp_pos _).le) (sq_nonneg _)
  · rw [integral_undef hInt]; simp

/-- The regulated Hannay--Ozorio de Almeida kernel is Hermitian positive semidefinite. -/
theorem hoaKernel_posSemidef {m : ℕ} {T₀ η ℏ : ℝ}
    (hT₀ : 0 < T₀) (hη : 0 < η) (hℏ : 0 < ℏ) (E : Fin m → ℝ) :
    (hoaKernel T₀ η ℏ E).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hoaKernel_isHermitian T₀ η ℏ E) fun c ↦ ?_
  have hsum : star c ⬝ᵥ (hoaKernel T₀ η ℏ E *ᵥ c) =
      ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * hoaKernel T₀ η ℏ E i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum, Complex.nonneg_iff]
  have hquad := hoaKernel_quadratic_re_nonneg hT₀ hη hℏ E c
  exact ⟨hquad.1, hquad.2.symm⟩

/-! ### Baby-universe condensates and anti-condensates (Sec. 4.4) -/

/-- Baby-universe condensate state `exp(X_sm + X_err)` in the Gaussian multiverse model. -/
noncomputable def condensate {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ)
    (ω : Fin k → ℝ) : ℂ :=
  cexp (X_sm + X_err ω)

theorem condensate_def {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) :
    condensate X_sm X_err = fun ω ↦ cexp (X_sm + X_err ω) := (rfl)

@[simp]
theorem condensate_apply {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    condensate X_sm X_err ω = cexp (X_sm + X_err ω) := (rfl)

/-- Baby-universe anti-condensate state `exp(-X_sm - X_err)`. -/
noncomputable def antiCondensate {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ)
    (ω : Fin k → ℝ) : ℂ :=
  cexp (-X_sm - X_err ω)

theorem antiCondensate_def {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) :
    antiCondensate X_sm X_err = fun ω ↦ cexp (-X_sm - X_err ω) := (rfl)

@[simp]
theorem antiCondensate_apply {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    antiCondensate X_sm X_err ω = cexp (-X_sm - X_err ω) := (rfl)

/-- Pointwise inverse relation between condensate and anti-condensate. -/
theorem condensate_mul_antiCondensate {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ)
    (ω : Fin k → ℝ) :
    condensate X_sm X_err ω * antiCondensate X_sm X_err ω = 1 := by
  simp only [condensate_apply, antiCondensate_apply, ← Complex.exp_add]
  ring_nf; exact Complex.exp_zero

/-- Vacuum-condensate overlap `<Ω | Δ(z)> = exp(X_sm) * exp(1/2 g(z, z))` (eq. 4.42). -/
theorem condensate_vacuum_overlap {k : ℕ} (X_sm : ℂ) (c : Fin k → ℂ) :
    gaussianExpectation k (condensate X_sm (gaussianLin c)) =
      cexp X_sm * cexp ((∑ i, c i ^ 2) / 2) := by
  simp_rw [condensate_def]; rw [gaussianExpectation_cexp_lin, Complex.exp_add]

/-- Vacuum-anti-condensate overlap `<Ω | Δ⁻¹(z)> = exp(-X_sm) * exp(1/2 g(z, z))`. -/
theorem antiCondensate_vacuum_overlap {k : ℕ} (X_sm : ℂ) (c : Fin k → ℂ) :
    gaussianExpectation k (antiCondensate X_sm (gaussianLin c)) =
      cexp (-X_sm) * cexp ((∑ i, c i ^ 2) / 2) := by
  have h : antiCondensate X_sm (gaussianLin c) = fun ω ↦ cexp (-X_sm + gaussianLin (-c) ω) := by
    ext ω; simp [antiCondensate_apply, sub_eq_add_neg]
  rw [h, gaussianExpectation_cexp_lin, Complex.exp_add]; simp

/-- Condensate inner-product overlap
`<Δ(z₁) | Δ(z₂)> = exp(X_sm₁* + X_sm₂) * exp(1/2 g*(z₁, z₁) + 1/2 g(z₂, z₂) + g(z₁*, z₂))`
(eq. 4.43). -/
theorem condensate_inner_condensate {k : ℕ} (X_sm₁ X_sm₂ : ℂ) (c₁ c₂ : Fin k → ℂ) :
    gaussianExpectation k
      (fun ω ↦ star (condensate X_sm₁ (gaussianLin c₁) ω) *
        condensate X_sm₂ (gaussianLin c₂) ω) =
      cexp (star X_sm₁ + X_sm₂) *
        cexp (star ((∑ i, c₁ i ^ 2) / 2) + (∑ i, c₂ i ^ 2) / 2 + ∑ i, star (c₁ i) * c₂ i) := by
  have h : (fun ω ↦ star (condensate X_sm₁ (gaussianLin c₁) ω) *
      condensate X_sm₂ (gaussianLin c₂) ω) =
      fun ω ↦ cexp ((star X_sm₁ + X_sm₂) + gaussianLin (star c₁ + c₂) ω) := by
    ext ω
    simp only [condensate_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      map_add, gaussianLin_add]
    rw [← Complex.star_def, star_gaussianLin]; congr 1; ring
  rw [h, gaussianExpectation_cexp_lin, Complex.exp_add]
  congr 2
  have hsq : ∑ i, (star (c₁ i) + c₂ i) ^ 2 =
      star (∑ i, c₁ i ^ 2) + 2 * ∑ i, star (c₁ i) * c₂ i + ∑ i, c₂ i ^ 2 := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, star_sum, star_pow]
  simp_rw [Pi.add_apply, Pi.star_apply]; rw [hsq]
  simp only [Complex.star_def, map_div₀, map_ofNat]; ring

/-- Condensate-anti-condensate overlap
`<Ω | Δ(z₁) Δ⁻¹(z₂)> = exp(X_sm₁ - X_sm₂) * exp(1/2 g(z₁, z₁) + 1/2 g(z₂, z₂) - g(z₁, z₂))`
(eq. 4.44). -/
theorem condensate_mul_antiCondensate_overlap {k : ℕ} (X_sm₁ X_sm₂ : ℂ) (c₁ c₂ : Fin k → ℂ) :
    gaussianExpectation k
      (fun ω ↦ condensate X_sm₁ (gaussianLin c₁) ω *
        antiCondensate X_sm₂ (gaussianLin c₂) ω) =
      cexp (X_sm₁ - X_sm₂) *
        cexp ((∑ i, c₁ i ^ 2) / 2 + (∑ i, c₂ i ^ 2) / 2 - ∑ i, c₁ i * c₂ i) := by
  have h : (fun ω ↦ condensate X_sm₁ (gaussianLin c₁) ω *
      antiCondensate X_sm₂ (gaussianLin c₂) ω) =
      fun ω ↦ cexp ((X_sm₁ - X_sm₂) + gaussianLin (c₁ - c₂) ω) := by
    ext ω; simp only [condensate_apply, antiCondensate_apply, gaussianLin_sub, ← Complex.exp_add]
    congr 1; ring
  rw [h, gaussianExpectation_cexp_lin, Complex.exp_add]
  congr 2
  have hsq : ∑ i, (c₁ i - c₂ i) ^ 2 =
      ∑ i, c₁ i ^ 2 - 2 * ∑ i, c₁ i * c₂ i + ∑ i, c₂ i ^ 2 := by
    simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [Pi.sub_apply]; rw [hsq]; ring

/-! ### Nontriviality and joint non-vacuity checks -/

/-- Non-vacuity check: the zero-diagonal complex symmetric matrix `[[0, 1], [1, 0]]` admits a
Gaussian realization with unit off-diagonal expectation. -/
theorem witness_offDiag_symm_realization :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    S.IsSymm ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      gaussianExpectation 2 (fun ω ↦ gaussianLin (A 0) ω * gaussianLin (A 1) ω) = 1 := by
  intro S
  have hS : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  obtain ⟨A, hA⟩ := exists_gaussianLin_realization_of_isSymm S hS
  exact ⟨hS, A, by simpa [S] using hA 0 1⟩

/-- Non-vacuity check: the regulated HOA kernel at `T₀ = 1, η = 1, ℏ = 1` on `Fin 2` is PSD and
has strictly positive diagonal real part. -/
theorem witness_hoaKernel_nontrivial :
    let E : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    (hoaKernel 1 1 1 E).PosSemidef ∧ 0 < (hoaKernel 1 1 1 E 0 0).re := by
  intro E
  refine ⟨hoaKernel_posSemidef zero_lt_one zero_lt_one zero_lt_one E, ?_⟩
  have hK00 : hoaKernel 1 1 1 E 0 0 =
      ((∫ T in Ioi (1 : ℝ), T⁻¹ * Real.exp (-2 * T) : ℝ) : ℂ) := by
    rw [hoaKernel_apply]
    have hfun : (fun T : ℝ ↦ (T : ℂ)⁻¹ *
        cexp ((-(2 * (1 : ℝ) : ℂ) + I * ((E 0 - E 0 : ℝ) : ℂ)) * (T : ℂ) / (1 : ℝ))) =
        fun T : ℝ ↦ ((T⁻¹ * Real.exp (-2 * T) : ℝ) : ℂ) := by
      ext T; rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
      congr 2; push_cast; ring
    have hint_cast : ∫ T in Ioi (1 : ℝ), ((T⁻¹ * Real.exp (-2 * T) : ℝ) : ℂ) =
        ((∫ T in Ioi (1 : ℝ), T⁻¹ * Real.exp (-2 * T) : ℝ) : ℂ) := integral_ofReal
    rw [hfun, hint_cast]
  rw [hK00, Complex.ofReal_re]
  have hint : IntegrableOn (fun T : ℝ ↦ T⁻¹ * Real.exp (-2 * T)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 1).const_mul 1).mono'
      ((Measurable.aestronglyMeasurable (by fun_prop)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    have hT1 : (1 : ℝ) < T := hT
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr (by linarith)) (Real.exp_pos _)),
      one_mul]
    simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hT1.le)
      (Real.exp_pos (-2 * T)).le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2⁻¹ * Real.exp (-4) : ℝ)) (Ioo 1 2) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hpos_const : 0 < ∫ _ in Ioo (1 : ℝ) 2, (2⁻¹ * Real.exp (-4) : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num; positivity
  have hle_sub : ∫ _ in Ioo (1 : ℝ) 2, (2⁻¹ * Real.exp (-4) : ℝ) ≤
      ∫ T in Ioo (1 : ℝ) 2, T⁻¹ * Real.exp (-2 * T) :=
    setIntegral_mono_on hconst_int (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
      fun T hT ↦ mul_le_mul (inv_anti₀ (by linarith [hT.1]) hT.2.le)
        (Real.exp_le_exp.mpr (by linarith [hT.2])) (Real.exp_pos _).le
        (inv_nonneg.mpr (by linarith [hT.1]))
  have hsub_le : ∫ T in Ioo (1 : ℝ) 2, T⁻¹ * Real.exp (-2 * T) ≤
      ∫ T in Ioi (1 : ℝ), T⁻¹ * Real.exp (-2 * T) :=
    setIntegral_mono_set hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
          exact mul_nonneg (inv_nonneg.mpr (by linarith [show 1 < T from hT]))
            (Real.exp_pos _).le)
      Ioo_subset_Ioi_self.eventuallySubset
  linarith

end Papers.arxiv_2608_02743
