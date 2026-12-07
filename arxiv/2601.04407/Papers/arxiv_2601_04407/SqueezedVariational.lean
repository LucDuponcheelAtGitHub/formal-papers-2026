module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2601_04407.CosineFock
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Squeezed Vacuum Variational Bound and Ground-State Energy Approximation

Formalizes Section 6.8 of `arXiv:2601.04407v3`:
- Genuine `L²(ℝ^M)` squeezed vacuum wavefunctions, harmonic and cosine expectations, and the
  harmonic-oscillator quadratic form domain `IsHarmonicFormDomain`.
- Variational upper bound `multimodeGroundStateEnergy_le_squeezedVarEnergy`, exact free-oscillator
  benchmark `multimodeGroundStateEnergy_free`, existence and stationarity of the optimal squeezing
  parameter, weak-coupling expansion through `O(lam⁴)`, and exact `O(lam⁴)` proximity of the
  squeezed-vacuum minimum to the ground-state energy (`squeezedVarEnergy1_min_groundState_error`).
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open MeasureTheory Filter Topology

private lemma integrable_hermite_mul_hermite (n m : ℕ) :
    Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction n x * TauCeti.hermiteFunction m x) :=
  (TauCeti.memLp_two_hermiteFunction n).integrable_mul (TauCeti.memLp_two_hermiteFunction m)

/-! ## Section 3: Squeezed Vacuum Variational Bound (Proposition 6.12) -/

/-- Normalized single-mode squeezed vacuum wavefunction `e^{r/2} ψ₀(e^r x)` in `L²(ℝ)`. -/
noncomputable def squeezedVacuum (r x : ℝ) : ℝ :=
  Real.exp (r / 2) * TauCeti.hermiteFunction 0 (Real.exp r * x)

private lemma squeezedVacuum_sq (r x : ℝ) :
    (squeezedVacuum r x) ^ 2 = Real.exp r * (TauCeti.hermiteFunction 0 (Real.exp r * x)) ^ 2 := by
  simp only [squeezedVacuum, mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma integrable_sq_squeezedVacuum (r : ℝ) :
    Integrable (fun x : ℝ ↦ (squeezedVacuum r x) ^ 2) := by
  simp_rw [squeezedVacuum_sq]
  exact ((by simpa [sq] using integrable_hermite_mul_hermite 0 0 :
    Integrable (fun u : ℝ ↦ (TauCeti.hermiteFunction 0 u) ^ 2)).comp_mul_left'
      (Real.exp_pos r).ne').const_mul (Real.exp r)

/-- Unit `L²(ℝ)` normalization of `squeezedVacuum r`. -/
theorem integral_sq_squeezedVacuum (r : ℝ) : ∫ x : ℝ, (squeezedVacuum r x) ^ 2 = 1 := by
  simp_rw [squeezedVacuum_sq]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ (TauCeti.hermiteFunction 0 u) ^ 2) (Real.exp r)]
  simp only [smul_eq_mul, sq, TauCeti.integral_hermiteFunction_mul_hermiteFunction, ↓reduceIte,
    abs_of_pos (inv_pos.mpr (Real.exp_pos r)), mul_one]
  exact mul_inv_cancel₀ (Real.exp_pos r).ne'

private lemma deriv_squeezedVacuum (r x : ℝ) :
    deriv (squeezedVacuum r) x =
      -(Real.exp (3 * r / 2) * (Real.exp r * x) *
        TauCeti.hermiteFunction 0 (Real.exp r * x)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ TauCeti.hermiteFunction 0 (Real.exp r * t))
      (deriv (TauCeti.hermiteFunction 0) (Real.exp r * x) * Real.exp r) x := by
    simpa only [Function.comp_def, mul_one, id_eq, TauCeti.deriv_hermiteFunction] using
      (TauCeti.hasDerivAt_hermiteFunction 0 (Real.exp r * x)).comp x
        ((hasDerivAt_id x).const_mul (Real.exp r))
  have hd0 : deriv (TauCeti.hermiteFunction 0) (Real.exp r * x) =
      -(Real.exp r * x) * TauCeti.hermiteFunction 0 (Real.exp r * x) := by
    have h := TauCeti.mul_add_deriv_hermiteFunction 0 (Real.exp r * x)
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul] at h; linarith
  have hexp : Real.exp (r / 2) * Real.exp r = Real.exp (3 * r / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show squeezedVacuum r = fun t ↦ Real.exp (r / 2) *
      TauCeti.hermiteFunction 0 (Real.exp r * t) from rfl,
    (h1.const_mul (Real.exp (r / 2))).deriv, hd0]
  linear_combination -(Real.exp r * x * TauCeti.hermiteFunction 0 (Real.exp r * x)) * hexp

/-- Exact harmonic oscillator excitation energy `⟨ψ_r | a† a | ψ_r⟩ = sinh² r`. -/
theorem squeezedVacuum_harmonic_energy (r : ℝ) :
    (∫ x : ℝ, ((1 / 2) * (deriv (squeezedVacuum r) x) ^ 2 +
        (1 / 2) * x ^ 2 * (squeezedVacuum r x) ^ 2)) - 1 / 2 =
      (Real.sinh r) ^ 2 := by
  have hu2 : ∀ u : ℝ, u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2 =
      (1 / 2 : ℝ) * (TauCeti.hermiteFunction 1 u * TauCeti.hermiteFunction 1 u) := fun u ↦ by
    rw [TauCeti.hermiteFunction_one]
    linear_combination -(1 / 2 : ℝ) * u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2 *
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hscale : ∫ x : ℝ, (Real.exp r * x) ^ 2 * (TauCeti.hermiteFunction 0 (Real.exp r * x)) ^ 2 =
      Real.exp (-r) / 2 := by
    rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2)
      (Real.exp r)]
    simp_rw [hu2]
    rw [integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
    simp only [↓reduceIte, mul_one, smul_eq_mul]
    rw [abs_of_pos (inv_pos.mpr (Real.exp_pos r)), ← Real.exp_neg]; ring
  have hpoint : ∀ x : ℝ, (1 / 2) * (deriv (squeezedVacuum r) x) ^ 2 +
      (1 / 2) * x ^ 2 * (squeezedVacuum r x) ^ 2 =
      ((1 / 2) * (Real.exp (3 * r) + Real.exp (-r))) *
        ((Real.exp r * x) ^ 2 * (TauCeti.hermiteFunction 0 (Real.exp r * x)) ^ 2) := fun x ↦ by
    rw [deriv_squeezedVacuum, squeezedVacuum_sq]
    have h1 : (Real.exp (3 * r / 2)) ^ 2 = Real.exp (3 * r) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-r) * (Real.exp r) ^ 2 = Real.exp r := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (1 / 2) * (Real.exp r * x) ^ 2 *
      (TauCeti.hermiteFunction 0 (Real.exp r * x)) ^ 2 * h1 -
      (1 / 2) * x ^ 2 * (TauCeti.hermiteFunction 0 (Real.exp r * x)) ^ 2 * h2
  simp_rw [hpoint]; rw [integral_const_mul, hscale, Real.sinh_eq]
  have h1 : Real.exp (3 * r) * Real.exp (-r) = (Real.exp r) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 2 : ℝ) * h2

private lemma integrable_squeezed_exp (r lam : ℝ) :
    Integrable (fun x : ℝ ↦ ((squeezedVacuum r x) ^ 2 : ℂ) *
      Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ))) := by
  refine Integrable.mono' (integrable_sq_squeezedVacuum r) ?_ ?_
  · have hc : Continuous (squeezedVacuum r) := continuous_const.mul
      ((TauCeti.continuous_hermiteFunction 0).comp (continuous_const.mul continuous_id))
    exact (((Complex.continuous_ofReal.comp hc).pow 2).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma squeezedVacuum_exp_expectation (r lam : ℝ) :
    (∫ x : ℝ, ((squeezedVacuum r x) ^ 2 : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ))) =
      ((Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r)) : ℝ) : ℂ) := by
  have hfun : (fun x : ℝ ↦ ((squeezedVacuum r x) ^ 2 : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ (Real.exp r : ℂ) *
        (((TauCeti.hermiteFunction 0 (Real.exp r * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((Real.sqrt 2 * (lam * Real.exp (-r)) * (Real.exp r * x) : ℝ) : ℂ)) *
          ((TauCeti.hermiteFunction 0 (Real.exp r * x) : ℝ) : ℂ)) := by
    ext x
    have he : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.sqrt 2 * (lam * Real.exp (-r)) * (Real.exp r * x) = Real.sqrt 2 * lam * x := by
      linear_combination Real.sqrt 2 * lam * x * he
    rw [← Complex.ofReal_pow, squeezedVacuum_sq, h2]; push_cast; ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ ((TauCeti.hermiteFunction 0 u : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sqrt 2 * (lam * Real.exp (-r)) * u : ℝ) : ℂ)) *
      ((TauCeti.hermiteFunction 0 u : ℝ) : ℂ)) (Real.exp r),
    Complex.real_smul, abs_of_pos (inv_pos.mpr (Real.exp_pos r)), ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_pos r).ne', Complex.ofReal_one, one_mul]
  change displacementMatrixElem (lam * Real.exp (-r)) 0 0 = _
  rw [displacementMatrixElem_zero_zero]; congr 2
  have he2 : (Real.exp (-r)) ^ 2 = Real.exp (-2 * r) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_pow, he2]; ring

/-- Single-mode cosine expectation in the squeezed vacuum state. -/
theorem squeezedVacuum_cosine_expectation (r lam : ℝ) :
    ∫ x : ℝ, (squeezedVacuum r x) ^ 2 * Real.cos (Real.sqrt 2 * lam * x) =
      Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r)) := by
  have hre := Complex.reCLM.integral_comp_comm (integrable_squeezed_exp r lam)
  rw [squeezedVacuum_exp_expectation] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  rw [← hre]; congr 1; ext x
  rw [← Complex.ofReal_pow, mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Multimode normalization of the product squeezed vacuum wavefunction in `L²(ℝ^M)`. -/
theorem multimode_squeezedVacuum_sq_integral {M : ℕ} (r : Fin M → ℝ) :
    ∫ x : Fin M → ℝ, (∏ j, squeezedVacuum (r j) (x j)) ^ 2 = 1 := by
  simp_rw [← Finset.prod_pow]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun j t ↦ squeezedVacuum (r j) t ^ 2)]
  simp [integral_sq_squeezedVacuum]

/-- Multimode cosine expectation in the product squeezed vacuum state (Eq. 1667). -/
theorem multimode_squeezedVacuum_cosine_expectation {M : ℕ} (r lam : Fin M → ℝ) :
    (∫ x : Fin M → ℝ, (∏ j, squeezedVacuum (r j) (x j)) ^ 2 *
        Real.cos (∑ j, Real.sqrt 2 * lam j * x j)) =
      Real.exp (-(1 / 2) * ∑ j, (lam j) ^ 2 * Real.exp (-2 * r j)) := by
  let g : Fin M → ℝ → ℂ := fun j t ↦ ((squeezedVacuum (r j) t) ^ 2 : ℂ) *
    Complex.exp (Complex.I * ((Real.sqrt 2 * lam j * t : ℝ) : ℂ))
  have hint : Integrable (fun x : Fin M → ℝ ↦ ∏ j, g j (x j)) :=
    Integrable.fintype_prod fun j ↦ integrable_squeezed_exp (r j) (lam j)
  have hprod : (∫ x : Fin M → ℝ, ∏ j, g j (x j)) =
      ((Real.exp (-(1 / 2) * ∑ j, (lam j) ^ 2 * Real.exp (-2 * r j)) : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod g,
      Finset.prod_congr rfl fun j _ ↦ squeezedVacuum_exp_expectation (r j) (lam j),
      ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [hprod] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  rw [← hre]; congr 1; ext x
  rw [show ∏ j, g j (x j) = (((∏ j, squeezedVacuum (r j) (x j)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ j, Real.sqrt 2 * lam j * x j : ℝ) : ℂ)) by
      simp only [g, Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_sum,
        Finset.mul_sum, Complex.exp_sum, Complex.ofReal_pow, ← Finset.prod_pow],
    mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Multimode squeezed-vacuum variational energy functional (Eq. 1667). -/
noncomputable def squeezedVarEnergy {M : ℕ} (ℏ EJ : ℝ) (ω lam r : Fin M → ℝ) : ℝ :=
  ∑ n, ℏ * ω n * (Real.sinh (r n)) ^ 2 -
    EJ * Real.exp (-(1 / 2) * ∑ m, (lam m) ^ 2 * Real.exp (-2 * r m))

/-- Multimode Schrödinger energy expectation value of a real wavefunction `ψ` on `ℝ^M`. -/
noncomputable def multimodeEnergyExpectation {M : ℕ} (ℏ EJ : ℝ) (ω lam : Fin M → ℝ)
    (ψ : (Fin M → ℝ) → ℝ) : ℝ :=
  (∑ n : Fin M, ℏ * ω n *
      ((∫ x : Fin M → ℝ, ((1 / 2) * (deriv (fun t ↦ ψ (Function.update x n t)) (x n)) ^ 2 +
        (1 / 2) * (x n) ^ 2 * (ψ x) ^ 2)) - 1 / 2)) -
    EJ * ∫ x : Fin M → ℝ, (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j)

/-- Harmonic-oscillator quadratic form domain on `ℝ^M`: unit-norm `L²(ℝ^M)` wavefunctions that are
coordinatewise differentiable with `L²(ℝ^M)` partial derivatives and position-weighted values. -/
def IsHarmonicFormDomain {M : ℕ} (ψ : (Fin M → ℝ) → ℝ) : Prop :=
  Integrable (fun x ↦ (ψ x) ^ 2) ∧
  (∫ x, (ψ x) ^ 2 = 1) ∧
  (∀ n : Fin M, ∀ x : Fin M → ℝ, Differentiable ℝ (fun t ↦ ψ (Function.update x n t))) ∧
  (∀ n : Fin M, Integrable (fun x ↦ (deriv (fun t ↦ ψ (Function.update x n t)) (x n)) ^ 2)) ∧
  (∀ n : Fin M, Integrable (fun x ↦ (x n) ^ 2 * (ψ x) ^ 2))

/-- Variational ground-state energy infimum over the harmonic-oscillator form domain on `ℝ^M`. -/
noncomputable def multimodeGroundStateEnergy {M : ℕ} (ℏ EJ : ℝ) (ω lam : Fin M → ℝ) : ℝ :=
  sInf { E : ℝ | ∃ ψ : (Fin M → ℝ) → ℝ,
    IsHarmonicFormDomain ψ ∧ E = multimodeEnergyExpectation ℏ EJ ω lam ψ }

private lemma integral_deriv_eq_zero_of_integrable {g g' : ℝ → ℝ}
    (hg : Integrable g) (hg' : Integrable g') (hd : ∀ x, HasDerivAt g (g' x) x) :
    ∫ x, g' x = 0 := by
  have htop := MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _ ↦ hd x) hg'.integrableOn hg.integrableOn
  have hbot := MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _ ↦ hd x) hg'.integrableOn hg.integrableOn
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hg' hbot htop

private lemma harmonic_one_dim_annihilation_eq {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf2 : Integrable (fun t ↦ (f t) ^ 2))
    (hd2 : Integrable (fun t ↦ (deriv f t) ^ 2))
    (hx2 : Integrable (fun t ↦ t ^ 2 * (f t) ^ 2)) :
    (∫ t, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) - (1 / 2) * ∫ t, (f t) ^ 2 =
      ∫ t, ((deriv f t + t * f t) / Real.sqrt 2) ^ 2 := by
  have hg : Integrable (fun t ↦ t * (f t) ^ 2) :=
    Integrable.mono' ((hf2.const_mul (1 / 2)).add (hx2.const_mul (1 / 2)))
      (continuous_id.mul (hf.continuous.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f t))]
        change |t| * (f t) ^ 2 ≤ (1 / 2) * (f t) ^ 2 + (1 / 2) * (t ^ 2 * (f t) ^ 2)
        nlinarith [sq_nonneg (|t| - 1), sq_abs t, sq_nonneg (f t)])
  have hcross : Integrable (fun t ↦ t * f t * deriv f t) :=
    Integrable.mono' ((hx2.const_mul (1 / 2)).add (hd2.const_mul (1 / 2)))
      ((continuous_id.mul hf.continuous).aestronglyMeasurable.mul
        (aestronglyMeasurable_deriv f volume))
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        change |t * f t| * |deriv f t| ≤ (1 / 2) * (t ^ 2 * (f t) ^ 2) + (1 / 2) * (deriv f t) ^ 2
        nlinarith [sq_nonneg (|t * f t| - |deriv f t|), sq_abs (t * f t), sq_abs (deriv f t)])
  have hg' : Integrable (fun t ↦ (f t) ^ 2 + 2 * (t * f t * deriv f t)) :=
    hf2.add (hcross.const_mul 2)
  have hd : ∀ t, HasDerivAt (fun s ↦ s * (f s) ^ 2) ((f t) ^ 2 + 2 * (t * f t * deriv f t)) t := by
    intro t
    have hmul := (hasDerivAt_id t).fun_mul ((hf t).hasDerivAt.fun_pow 2)
    convert hmul using 1
    · ext s; rfl
    · simp only [id_eq]; norm_num; ring
  have h0 : ∫ t, ((f t) ^ 2 + 2 * (t * f t * deriv f t)) = 0 :=
    integral_deriv_eq_zero_of_integrable hg hg' hd
  have hpt : ∀ t, ((deriv f t + t * f t) / Real.sqrt 2) ^ 2 =
      ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2) - (1 / 2) * (f t) ^ 2 +
        (1 / 2) * ((f t) ^ 2 + 2 * (t * f t * deriv f t)) := fun t ↦ by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have h1 : Integrable (fun t ↦ (1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2) :=
    ((hd2.const_mul (1 / 2)).add (hx2.const_mul (1 / 2))).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)
  simp_rw [hpt]
  have h1s : Integrable (fun t ↦ ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2) -
      (1 / 2) * (f t) ^ 2) := h1.sub (hf2.const_mul (1 / 2))
  rw [integral_add h1s (hg'.const_mul (1 / 2)), integral_sub h1 (hf2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, h0, mul_zero, add_zero]

private lemma multimode_harmonic_term_nonneg {M : ℕ} {ψ : (Fin M → ℝ) → ℝ}
    (hψ : IsHarmonicFormDomain ψ) (n : Fin M) :
    0 ≤ (∫ x : Fin M → ℝ, ((1 / 2) * (deriv (fun t ↦ ψ (Function.update x n t)) (x n)) ^ 2 +
      (1 / 2) * (x n) ^ 2 * (ψ x) ^ 2)) - 1 / 2 := by
  cases M with
  | zero => exact Fin.elim0 n
  | succ m =>
    obtain ⟨hψ2, hψn, hdiff, hdx2, hxx2⟩ := hψ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) n
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) n
    have hupd : ∀ (p : ℝ × (Fin m → ℝ)) (s : ℝ),
        Function.update (e.symm p) n s = e.symm (s, p.2) := fun p s ↦ by
      ext i
      by_cases hi : i = n
      · subst hi; simp [e]
      · simp only [Function.update_of_ne hi, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp
    have hcoord : ∀ p : ℝ × (Fin m → ℝ), e.symm p n = p.1 := fun p ↦ by simp [e]
    let F₁ : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
      (1 / 2) * (deriv (fun t ↦ ψ (Function.update x n t)) (x n)) ^ 2 +
        (1 / 2) * (x n) ^ 2 * (ψ x) ^ 2
    have hF1_int : Integrable F₁ :=
      (((hdx2 n).const_mul (1 / 2)).add ((hxx2 n).const_mul (1 / 2))).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [F₁, Pi.add_apply]; ring)
    have hψ2p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ (ψ (e.symm p)) ^ 2) :=
      hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hψ2
    have hdx2p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        (deriv (fun t ↦ ψ (e.symm (t, p.2))) p.1) ^ 2) := by
      have h := hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hdx2 n)
      refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      change (deriv (fun t ↦ ψ (Function.update (e.symm p) n t)) (e.symm p n)) ^ 2 = _
      simp only [hupd, hcoord]
    have hxx2p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ p.1 ^ 2 * (ψ (e.symm p)) ^ 2) := by
      have h := hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hxx2 n)
      refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      change (e.symm p n) ^ 2 * (ψ (e.symm p)) ^ 2 = _
      simp only [hcoord]
    have hF1p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F₁ (e.symm p)) :=
      hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF1_int
    have hI1 : ∫ x, F₁ x = ∫ y : Fin m → ℝ, ∫ t : ℝ, F₁ (e.symm (t, y)) := by
      rw [← hmp.symm.integral_comp' (g := F₁)]
      exact MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦ F₁ (e.symm p))
        (by simpa [Measure.volume_eq_prod] using hF1p)
    have hI2 : (1 / 2 : ℝ) = ∫ y : Fin m → ℝ, (1 / 2) * ∫ t : ℝ, (ψ (e.symm (t, y))) ^ 2 := by
      rw [integral_const_mul, ← MeasureTheory.integral_prod_symm
        (fun p : ℝ × (Fin m → ℝ) ↦ (ψ (e.symm p)) ^ 2)
        (by simpa [Measure.volume_eq_prod] using hψ2p),
        ← Measure.volume_eq_prod, hmp.symm.integral_comp' (g := fun x ↦ (ψ x) ^ 2), hψn, mul_one]
    have hae : ∀ᵐ y : Fin m → ℝ,
        (1 / 2) * ∫ t : ℝ, (ψ (e.symm (t, y))) ^ 2 ≤ ∫ t : ℝ, F₁ (e.symm (t, y)) := by
      filter_upwards [hψ2p.prod_left_ae, hdx2p.prod_left_ae, hxx2p.prod_left_ae] with y hy2 hyd hyx
      have hfd : Differentiable ℝ (fun t ↦ ψ (e.symm (t, y))) := by
        simpa only [hupd (0, y)] using hdiff n (e.symm (0, y))
      have heq := harmonic_one_dim_annihilation_eq hfd hy2 hyd hyx
      have hF1_eq : (fun t ↦ F₁ (e.symm (t, y))) =
          fun t ↦ (1 / 2) * (deriv (fun s ↦ ψ (e.symm (s, y))) t) ^ 2 +
            (1 / 2) * t ^ 2 * (ψ (e.symm (t, y))) ^ 2 := by
        ext t; simp only [F₁, hupd, hcoord]
      rw [hF1_eq]; linarith [integral_nonneg (μ := volume) fun t : ℝ ↦
        sq_nonneg ((deriv (fun s ↦ ψ (e.symm (s, y))) t + t * ψ (e.symm (t, y))) / Real.sqrt 2)]
    have hle : (1 / 2 : ℝ) ≤ ∫ x, F₁ x := by
      rw [hI1, hI2]
      exact integral_mono_ae ((hψ2p.integral_prod_right).const_mul (1 / 2))
        hF1p.integral_prod_right hae
    linarith

private lemma isHarmonicFormDomain_squeezedVacuum {M : ℕ} (r : Fin M → ℝ) :
    IsHarmonicFormDomain (fun x ↦ ∏ j, squeezedVacuum (r j) (x j)) := by
  have hsq : ∀ j, Integrable (fun t ↦ (squeezedVacuum (r j) t) ^ 2) :=
    fun j ↦ integrable_sq_squeezedVacuum (r j)
  have hxsq : ∀ j, Integrable (fun t ↦ t ^ 2 * (squeezedVacuum (r j) t) ^ 2) := fun j ↦ by
    have h1 : Integrable (fun u : ℝ ↦ u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2) := by
      have : (fun u : ℝ ↦ u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2) =
          fun u ↦ (1 / 2 : ℝ) * (TauCeti.hermiteFunction 1 u * TauCeti.hermiteFunction 1 u) := by
        ext u; rw [TauCeti.hermiteFunction_one]
        linear_combination -(1 / 2 : ℝ) * u ^ 2 * (TauCeti.hermiteFunction 0 u) ^ 2 *
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [this]; exact (integrable_hermite_mul_hermite 1 1).const_mul (1 / 2)
    have h2 := (h1.comp_mul_left' (Real.exp_pos (r j)).ne').const_mul (Real.exp (-(r j)))
    refine h2.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [squeezedVacuum_sq]
    have he : Real.exp (-(r j)) * (Real.exp (r j)) ^ 2 = Real.exp (r j) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination t ^ 2 * (TauCeti.hermiteFunction 0 (Real.exp (r j) * t)) ^ 2 * he
  have hdsq : ∀ j, Integrable (fun t ↦ (deriv (squeezedVacuum (r j)) t) ^ 2) := fun j ↦ by
    refine ((hxsq j).const_mul (Real.exp (4 * r j))).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [deriv_squeezedVacuum, squeezedVacuum_sq]
    have he : Real.exp (4 * r j) * Real.exp (r j) = (Real.exp (3 * r j / 2)) ^ 2 *
        (Real.exp (r j)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination t ^ 2 * (TauCeti.hermiteFunction 0 (Real.exp (r j) * t)) ^ 2 * he
  have hdiff1 : ∀ j, Differentiable ℝ (squeezedVacuum (r j)) := fun j t ↦
    ((TauCeti.hasDerivAt_hermiteFunction 0 (Real.exp (r j) * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.exp (r j)))).const_mul (Real.exp (r j / 2))
      |>.differentiableAt
  refine ⟨by simp_rw [← Finset.prod_pow]; exact Integrable.fintype_prod hsq,
    multimode_squeezedVacuum_sq_integral r, ?_, ?_, ?_⟩
  · intro n x
    have hsp : (fun t : ℝ ↦ ∏ j, squeezedVacuum (r j) (Function.update x n t j)) =
        fun t ↦ squeezedVacuum (r n) t *
          ∏ j ∈ Finset.univ.erase n, squeezedVacuum (r j) (x j) := by
      ext t; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [hsp]; exact (hdiff1 n).mul_const _
  · intro n
    let g : Fin M → ℝ → ℝ := fun j t ↦
      if j = n then (deriv (squeezedVacuum (r n)) t) ^ 2 else (squeezedVacuum (r j) t) ^ 2
    have hpt : (fun x : Fin M → ℝ ↦
        (deriv (fun t ↦ ∏ j, squeezedVacuum (r j) (Function.update x n t j)) (x n)) ^ 2) =
        fun x ↦ ∏ j, g j (x j) := by
      ext x
      have hsp : (fun t : ℝ ↦ ∏ j, squeezedVacuum (r j) (Function.update x n t j)) =
          fun t ↦ squeezedVacuum (r n) t *
            ∏ j ∈ Finset.univ.erase n, squeezedVacuum (r j) (x j) := by
        ext t; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hsp, deriv_mul_const_field', mul_pow, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (x j)) (Finset.mem_univ n)]
      simp only [g, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hpt]
    exact Integrable.fintype_prod fun j ↦ by by_cases hj : j = n <;> simp [g, hj, hdsq, hsq]
  · intro n
    let g : Fin M → ℝ → ℝ := fun j t ↦
      if j = n then t ^ 2 * (squeezedVacuum (r n) t) ^ 2 else (squeezedVacuum (r j) t) ^ 2
    have hpt : (fun x : Fin M → ℝ ↦ (x n) ^ 2 * (∏ j, squeezedVacuum (r j) (x j)) ^ 2) =
        fun x ↦ ∏ j, g j (x j) := by
      ext x
      rw [← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (x j)) (Finset.mem_univ n), ← mul_assoc]
      simp only [g, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hpt]
    exact Integrable.fintype_prod fun j ↦ by by_cases hj : j = n <;> simp [g, hj, hxsq, hsq]

/-- Exact energy expectation of the multimode Hamiltonian in the product squeezed vacuum state. -/
theorem squeezedVacuum_energy_expectation {M : ℕ} (ℏ EJ : ℝ) (ω lam r : Fin M → ℝ) :
    multimodeEnergyExpectation ℏ EJ ω lam (fun x ↦ ∏ j, squeezedVacuum (r j) (x j)) =
      squeezedVarEnergy ℏ EJ ω lam r := by
  simp only [multimodeEnergyExpectation, squeezedVarEnergy,
    multimode_squeezedVacuum_cosine_expectation]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1; rw [← squeezedVacuum_harmonic_energy (r n)]; congr 1
  let hkin : Fin M → ℝ → ℝ := fun j t ↦
    if j = n then (1 / 2) * (deriv (squeezedVacuum (r n)) t) ^ 2 +
      (1 / 2) * t ^ 2 * (squeezedVacuum (r n) t) ^ 2
    else (squeezedVacuum (r j) t) ^ 2
  have hpoint : ∀ x : Fin M → ℝ,
      (1 / 2) * (deriv (fun t ↦ ∏ j, squeezedVacuum (r j) (Function.update x n t j)) (x n)) ^ 2 +
        (1 / 2) * (x n) ^ 2 * (∏ j, squeezedVacuum (r j) (x j)) ^ 2 =
      ∏ j, hkin j (x j) := fun x ↦ by
    have hsp : (fun t : ℝ ↦ ∏ j, squeezedVacuum (r j) (Function.update x n t j)) =
        fun t ↦ squeezedVacuum (r n) t *
          ∏ j ∈ Finset.univ.erase n, squeezedVacuum (r j) (x j) := by
      ext t; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [hsp, deriv_mul_const_field',
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ squeezedVacuum (r j) (x j)) (Finset.mem_univ n),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ hkin j (x j)) (Finset.mem_univ n),
      Finset.prod_congr rfl fun j hj ↦ show hkin j (x j) = (squeezedVacuum (r j) (x j)) ^ 2 by
        simp [hkin, Finset.ne_of_mem_erase hj]]
    simp only [hkin, ↓reduceIte, mul_pow, ← Finset.prod_pow]; ring
  simp_rw [hpoint, MeasureTheory.integral_fintype_prod_volume_eq_prod hkin]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    Finset.prod_eq_one fun j hj ↦ by
      simp [hkin, Finset.ne_of_mem_erase hj, integral_sq_squeezedVacuum], mul_one]
  simp only [hkin, ↓reduceIte]

/-- Proposition 6.12 (variational upper bound): `E₀ ≤ E_var(r)` for any squeezing profile `r`. -/
theorem multimodeGroundStateEnergy_le_squeezedVarEnergy {M : ℕ} {ℏ EJ : ℝ}
    {ω lam : Fin M → ℝ} (hℏ : 0 ≤ ℏ) (hω : ∀ n, 0 ≤ ω n) (r : Fin M → ℝ) :
    multimodeGroundStateEnergy ℏ EJ ω lam ≤ squeezedVarEnergy ℏ EJ ω lam r := by
  refine csInf_le ⟨-|EJ|, ?_⟩
    ⟨fun x ↦ ∏ j, squeezedVacuum (r j) (x j), isHarmonicFormDomain_squeezedVacuum r,
      (squeezedVacuum_energy_expectation ℏ EJ ω lam r).symm⟩
  rintro E ⟨ψ, hψ, rfl⟩
  have hsum : 0 ≤ ∑ n : Fin M, ℏ * ω n *
      ((∫ x : Fin M → ℝ, ((1 / 2) * (deriv (fun t ↦ ψ (Function.update x n t)) (x n)) ^ 2 +
        (1 / 2) * (x n) ^ 2 * (ψ x) ^ 2)) - 1 / 2) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg hℏ (hω n))
      (multimode_harmonic_term_nonneg hψ n)
  have hcos : |∫ x : Fin M → ℝ, (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j)| ≤ 1 := by
    by_cases hci : Integrable (fun x : Fin M → ℝ ↦
        (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j))
    · calc |∫ x : Fin M → ℝ, (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j)|
          ≤ ∫ x : Fin M → ℝ, ‖(ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j)‖ := by
            simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
              (fun x : Fin M → ℝ ↦ (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j))
        _ ≤ ∫ x : Fin M → ℝ, (ψ x) ^ 2 :=
            MeasureTheory.integral_mono hci.norm hψ.1 fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
              nlinarith [Real.abs_cos_le_one (∑ j, Real.sqrt 2 * lam j * x j), sq_nonneg (ψ x)]
        _ = 1 := hψ.2.1
    · rw [MeasureTheory.integral_undef hci, abs_zero]; norm_num
  have hEJ : |EJ * ∫ x : Fin M → ℝ, (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j)| ≤
      |EJ| := by rw [abs_mul]; nlinarith [abs_nonneg EJ]
  simp only [multimodeEnergyExpectation]
  linarith [le_abs_self (EJ * ∫ x : Fin M → ℝ,
    (ψ x) ^ 2 * Real.cos (∑ j, Real.sqrt 2 * lam j * x j))]

/-- Free-oscillator benchmark: at `EJ = 0`, the exact form-domain ground-state energy is `0`. -/
theorem multimodeGroundStateEnergy_free {M : ℕ} {ℏ : ℝ} {ω lam : Fin M → ℝ}
    (hℏ : 0 ≤ ℏ) (hω : ∀ n, 0 ≤ ω n) :
    multimodeGroundStateEnergy ℏ 0 ω lam = 0 := by
  refine le_antisymm ?_ (le_csInf
    ⟨0, fun x ↦ ∏ j, squeezedVacuum 0 (x j), isHarmonicFormDomain_squeezedVacuum 0, by
      rw [squeezedVacuum_energy_expectation]; simp [squeezedVarEnergy]⟩ ?_)
  · simpa [squeezedVarEnergy] using
      multimodeGroundStateEnergy_le_squeezedVarEnergy (EJ := 0) (lam := lam) hℏ hω 0
  · rintro E ⟨ψ, hψ, rfl⟩
    simp only [multimodeEnergyExpectation, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg hℏ (hω n))
      (multimode_harmonic_term_nonneg hψ n)

/-- Single-mode squeezed-vacuum variational energy `E_var(r)` (Eq. 1667, `M = 1`). -/
noncomputable def squeezedVarEnergy1 (ℏ ω EJ lam r : ℝ) : ℝ :=
  ℏ * ω * (Real.sinh r) ^ 2 - EJ * Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r))

private lemma hasDerivAt_squeezedVarEnergy1 (ℏ ω EJ lam r : ℝ) :
    HasDerivAt (squeezedVarEnergy1 ℏ ω EJ lam)
      (ℏ * ω * Real.sinh (2 * r) -
        EJ * lam ^ 2 * Real.exp (-2 * r) *
          Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r))) r := by
  have h1 : HasDerivAt (fun t ↦ ℏ * ω * (Real.sinh t) ^ 2) (ℏ * ω * Real.sinh (2 * r)) r := by
    convert ((Real.hasDerivAt_sinh r).fun_pow 2).const_mul (ℏ * ω) using 1
    rw [show 2 * r = r + r by ring, Real.sinh_add]; ring
  have h2 : HasDerivAt (fun t ↦ EJ * Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * t)))
      (EJ * lam ^ 2 * Real.exp (-2 * r) *
        Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r))) r := by
    have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * r)) r := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id' r).const_mul (-2 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) r).exp
    convert (he1.const_mul (-(1 / 2) * lam ^ 2)).exp.const_mul EJ using 1; ring
  exact h1.fun_sub h2

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x)
    (h0 : 0 ≤ f 0) : 0 ≤ f b :=
  h0.trans ((monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx)))
    ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb)

private lemma le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.sinh t - t)
    (f' := fun t ↦ Real.cosh t - 1) hu
    (fun x _ ↦ (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x))
    (fun x _ ↦ by linarith [Real.one_le_cosh x]) (by simp)
  linarith

private lemma sinh_sub_le_sq {M u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    Real.sinh u - u ≤ (Real.sinh M / 2) * u ^ 2 := by
  have hcosh : ∀ t ∈ Set.Icc 0 u, 0 ≤ Real.sinh M * t - (Real.cosh t - 1) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.sinh M * s - (Real.cosh s - 1))
      (f' := fun s ↦ Real.sinh M - Real.sinh s) ht.1
      (fun x _ ↦ by
        simpa using ((hasDerivAt_id' x).const_mul (Real.sinh M)).fun_sub
          ((Real.hasDerivAt_cosh x).fun_sub (hasDerivAt_const x 1)))
      (fun x hx ↦ by linarith [Real.sinh_le_sinh.mpr (hx.2.trans (ht.2.trans huM))]) (by simp)
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (Real.sinh M / 2) * t ^ 2 - (Real.sinh t - t))
    (f' := fun t ↦ Real.sinh M * t - (Real.cosh t - 1)) hu0
    (fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Real.sinh M / 2) * t ^ 2) (Real.sinh M * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (Real.sinh M / 2)) using 1; ring
      exact h1.fun_sub ((Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x))) hcosh (by simp)
  linarith

private lemma exp_neg_sub_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - (1 - u) ∧ Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], ?_⟩
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t)))
    (f' := fun t ↦ t + Real.exp (-t) - 1) hu
    (fun x _ ↦ by
      convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub
        (((hasDerivAt_neg x).exp).fun_sub ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)))
        using 1; ring)
    (fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]) (by simp)
  linarith

private lemma exp_neg_quad_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) ∧
      (1 - u + u ^ 2 / 2) - Real.exp (-u) ≤ u ^ 3 / 6 := by
  refine ⟨by linarith [(exp_neg_sub_one_add_bounds hu).2], ?_⟩
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ t ^ 3 / 6 - ((1 - t + t ^ 2 / 2) - Real.exp (-t)))
    (f' := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t))) hu
    (fun x _ ↦ by
      convert ((hasDerivAt_pow 3 x).div_const 6).fun_sub
        ((((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)).fun_add
          ((hasDerivAt_pow 2 x).div_const 2)).fun_sub (hasDerivAt_neg x).exp) using 1; ring)
    (fun x hx ↦ by linarith [(exp_neg_sub_one_add_bounds hx.1).2]) (by simp)
  linarith

private lemma squeezedVarEnergy1_stat_le_r0 {ℏ ω EJ lam r_star : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hEJ : 0 < EJ) (hr : 0 ≤ r_star)
    (hstat : ℏ * ω * Real.sinh (2 * r_star) =
      EJ * lam ^ 2 * Real.exp (-2 * r_star) *
        Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star))) :
    r_star ≤ lam ^ 2 * EJ / (2 * ℏ * ω) := by
  have ha : 0 < ℏ * ω := mul_pos hℏ hω
  have he1 : Real.exp (-2 * r_star) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam, Real.exp_pos (-2 * r_star)])
  have hpr : Real.exp (-2 * r_star) *
      Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) ≤ 1 := by
    nlinarith [Real.exp_pos (-2 * r_star)]
  have hmul : ℏ * ω * (2 * r_star) ≤ EJ * lam ^ 2 := by
    calc ℏ * ω * (2 * r_star) ≤ ℏ * ω * Real.sinh (2 * r_star) :=
          mul_le_mul_of_nonneg_left (le_sinh_of_nonneg (by linarith)) ha.le
      _ = (EJ * lam ^ 2) * (Real.exp (-2 * r_star) *
            Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star))) := by rw [hstat]; ring
      _ ≤ (EJ * lam ^ 2) * 1 := mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = EJ * lam ^ 2 := mul_one _
  have hr0 : 2 * (ℏ * ω) * (lam ^ 2 * EJ / (2 * ℏ * ω)) = EJ * lam ^ 2 := by
    field_simp [hℏ.ne', hω.ne']
  nlinarith

/-- Proposition 6.12 (existence and stationarity): for positive `ℏ, ω, EJ`, `squeezedVarEnergy1`
attains a global minimum on `ℝ` at some `r_star ≥ 0` satisfying the stationarity equation. -/
theorem squeezedVarEnergy1_exists_global_min {ℏ ω EJ : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hEJ : 0 < EJ) (lam : ℝ) :
    ∃ r_star : ℝ, 0 ≤ r_star ∧
      (∀ r : ℝ, squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ squeezedVarEnergy1 ℏ ω EJ lam r) ∧
      ℏ * ω * Real.sinh (2 * r_star) =
        EJ * lam ^ 2 * Real.exp (-2 * r_star) *
          Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) := by
  have ha : 0 < ℏ * ω := mul_pos hℏ hω
  let R : ℝ := Real.sqrt (EJ / (ℏ * ω)) + 1
  have hcont : Continuous (squeezedVarEnergy1 ℏ ω EJ lam) := by
    unfold squeezedVarEnergy1; fun_prop
  obtain ⟨r_star, hr_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr (by positivity : 0 ≤ R)⟩ hcont.continuousOn
  have hge : ∀ r : ℝ, 0 ≤ r →
      squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ squeezedVarEnergy1 ℏ ω EJ lam r := fun r hr ↦ by
    by_cases hrR : r ≤ R
    · exact hr_min ⟨hr, hrR⟩
    · push Not at hrR
      have h0 : squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ 0 :=
        (hr_min ⟨le_rfl, by positivity⟩).trans (by
          simp only [squeezedVarEnergy1, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, zero_sub, neg_nonpos]; positivity)
      have hlt : Real.sqrt (EJ / (ℏ * ω)) < Real.sinh r :=
        lt_of_lt_of_le (by simp [R]) (le_trans hrR.le (le_sinh_of_nonneg hr))
      have hsq : EJ / (ℏ * ω) < (Real.sinh r) ^ 2 := by
        have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (EJ / (ℏ * ω))]) hlt
        rwa [Real.sq_sqrt (div_pos hEJ ha).le] at this
      have hexp : Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam, Real.exp_pos (-2 * r)])
      simp only [squeezedVarEnergy1] at h0 ⊢; nlinarith [(div_lt_iff₀ ha).mp hsq]
  have hglobal : ∀ r : ℝ,
      squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ squeezedVarEnergy1 ℏ ω EJ lam r := fun r ↦ by
    by_cases hr : 0 ≤ r
    · exact hge r hr
    · push Not at hr
      refine (hge (-r) (by linarith)).trans ?_
      simp only [squeezedVarEnergy1, Real.sinh_neg, neg_sq]
      have h1 : Real.exp (-2 * (-r)) ≤ Real.exp (-2 * r) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r)) ≤
          Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * (-r))) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
      nlinarith
  have hloc : IsLocalMin (squeezedVarEnergy1 ℏ ω EJ lam) r_star :=
    Filter.Eventually.of_forall hglobal
  have hd0 : deriv (squeezedVarEnergy1 ℏ ω EJ lam) r_star = 0 := hloc.deriv_eq_zero
  rw [(hasDerivAt_squeezedVarEnergy1 ℏ ω EJ lam r_star).deriv] at hd0
  exact ⟨r_star, hr_mem.1, hglobal, by linarith⟩

/-- Proposition 6.12 (optimal squeezing asymptotic): for `|lam| ≤ 1`, any nonnegative stationary
point satisfies `|r_star - lam² EJ / (2 ℏ ω)| ≤ C * lam⁴`. -/
theorem squeezedVarEnergy1_opt_squeezing_approx {ℏ ω EJ : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hEJ : 0 < EJ) :
    ∃ C > 0, ∀ lam : ℝ, |lam| ≤ 1 → ∀ r_star : ℝ, 0 ≤ r_star →
      ℏ * ω * Real.sinh (2 * r_star) =
        EJ * lam ^ 2 * Real.exp (-2 * r_star) *
          Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) →
      |r_star - lam ^ 2 * EJ / (2 * ℏ * ω)| ≤ C * lam ^ 4 := by
  let a := ℏ * ω; have ha : 0 < a := mul_pos hℏ hω
  let M := EJ / a; have hM : 0 < M := div_pos hEJ ha
  let C := (Real.sinh M / 4) * M ^ 2 + (M / 2) * (M + 1 / 2)
  refine ⟨C, by have := Real.sinh_pos_iff.mpr hM; positivity, fun lam hlam r_star hr hstat ↦ ?_⟩
  let r0 := lam ^ 2 * EJ / (2 * ℏ * ω)
  have hle : r_star ≤ r0 := squeezedVarEnergy1_stat_le_r0 hℏ hω hEJ hr hstat
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hr0_eq : 2 * r0 = M * lam ^ 2 := by simp only [r0, M, a]; field_simp [hℏ.ne', hω.ne']
  have hsinh : Real.sinh (2 * r_star) - 2 * r_star ≤ (Real.sinh M / 2) * (M ^ 2 * lam ^ 4) := by
    have h1 := sinh_sub_le_sq (by linarith : 0 ≤ 2 * r_star) (by nlinarith : 2 * r_star ≤ M)
    have h2 : (2 * r_star) ^ 2 ≤ (M * lam ^ 2) ^ 2 := by nlinarith
    have hsM : 0 ≤ Real.sinh M := (Real.sinh_pos_iff.mpr hM).le
    nlinarith
  let t := 2 * r_star + (1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)
  have hexp : 1 - Real.exp (-2 * r_star) *
      Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) ≤ (M + 1 / 2) * lam ^ 2 := by
    rw [← Real.exp_add, show -2 * r_star + -(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star) = -t by
      simp [t]; ring]
    have he1 : Real.exp (-2 * r_star) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht : t ≤ (M + 1 / 2) * lam ^ 2 := by simp only [t]; nlinarith [sq_nonneg lam]
    linarith [Real.add_one_le_exp (-t)]
  have hEJ_eq : EJ = a * M := by simp only [M]; field_simp [ha.ne']
  have hdiff : 2 * a * (r0 - r_star) = a * (Real.sinh (2 * r_star) - 2 * r_star) +
      EJ * lam ^ 2 * (1 - Real.exp (-2 * r_star) *
        Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star))) := by
    have : 2 * a * r0 = EJ * lam ^ 2 := by rw [hEJ_eq]; nlinarith
    linarith [hstat]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hbound : 2 * a * (r0 - r_star) ≤ 2 * a * (C * lam ^ 4) := by
    calc 2 * a * (r0 - r_star) ≤ a * ((Real.sinh M / 2) * (M ^ 2 * lam ^ 4)) +
          EJ * lam ^ 2 * ((M + 1 / 2) * lam ^ 2) := by
            rw [hdiff]; nlinarith [show 0 ≤ EJ * lam ^ 2 by positivity]
      _ = 2 * a * (C * lam ^ 4) := by rw [hEJ_eq]; simp only [C]; ring
  nlinarith

/-- Proposition 6.12 (weak-coupling energy expansion at `r₀ = lam² EJ / (2 ℏ ω)`): matches
second-order perturbation theory through `O(lam⁴)` with an `O(lam⁶)` remainder. -/
theorem squeezedVarEnergy1_weak_coupling_approx {ℏ ω EJ : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hEJ : 0 < EJ) :
    ∃ C > 0, ∀ lam : ℝ, |lam| ≤ 1 →
      |squeezedVarEnergy1 ℏ ω EJ lam (lam ^ 2 * EJ / (2 * ℏ * ω)) -
        (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4)| ≤
      C * lam ^ 6 := by
  let a := ℏ * ω; have ha : 0 < a := mul_pos hℏ hω
  let M := EJ / a; have hM : 0 < M := div_pos hEJ ha
  let sM := Real.sinh (M / 2) / 2
  let C1 := a * sM * (2 + sM * (M / 2)) * (M / 2) ^ 3
  let C2 := EJ * (M ^ 2 / 4 + M / 4 + 1 / 48)
  refine ⟨C1 + C2, by
    have : 0 < sM := by have := Real.sinh_pos_iff.mpr (by positivity : 0 < M / 2); positivity
    positivity, fun lam hlam ↦ ?_⟩
  let r0 := lam ^ 2 * EJ / (2 * ℏ * ω)
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hr0_eq : r0 = (M / 2) * lam ^ 2 := by simp only [r0, M, a]; field_simp [hℏ.ne', hω.ne']
  have hr0_nn : 0 ≤ r0 := by rw [hr0_eq]; positivity
  have hr0_le : r0 ≤ M / 2 := by rw [hr0_eq]; nlinarith
  have hterm1 : |a * (Real.sinh r0) ^ 2 - a * r0 ^ 2| ≤ C1 * lam ^ 6 := by
    have hdiff : Real.sinh r0 - r0 ≤ sM * r0 ^ 2 := sinh_sub_le_sq hr0_nn hr0_le
    have hge := le_sinh_of_nonneg hr0_nn
    have hsM : 0 ≤ sM := by have := Real.sinh_pos_iff.mpr (by positivity : 0 < M / 2); positivity
    have hsum : Real.sinh r0 + r0 ≤ (2 + sM * (M / 2)) * r0 := by
      have hquad : sM * r0 ^ 2 ≤ sM * (M / 2) * r0 := by
        calc sM * r0 ^ 2 = sM * (r0 * r0) := by ring
          _ ≤ sM * (M / 2 * r0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr0_le hr0_nn) hsM
          _ = sM * (M / 2) * r0 := by ring
      linarith
    have hsq_nn : 0 ≤ (Real.sinh r0) ^ 2 - r0 ^ 2 := by nlinarith
    rw [abs_of_nonneg (show 0 ≤ a * (Real.sinh r0) ^ 2 - a * r0 ^ 2 by nlinarith)]
    calc a * (Real.sinh r0) ^ 2 - a * r0 ^ 2
        = a * ((Real.sinh r0 - r0) * (Real.sinh r0 + r0)) := by ring
      _ ≤ a * ((sM * r0 ^ 2) * ((2 + sM * (M / 2)) * r0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdiff hsum (by linarith) (by positivity)) ha.le
      _ = C1 * lam ^ 6 := by simp only [C1]; rw [hr0_eq]; ring
  let t := (1 / 2) * lam ^ 2 * Real.exp (-(2 * r0))
  have ht_nn : 0 ≤ t := by positivity
  have ht_le : t ≤ lam ^ 2 / 2 := by
    have he1 : Real.exp (-(2 * r0)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [t]; nlinarith [sq_nonneg lam]
  have h1 := exp_neg_sub_one_add_bounds (by linarith : 0 ≤ 2 * r0)
  have h2 := exp_neg_quad_bounds ht_nn
  have hδ1 : |t - ((1 / 2) * lam ^ 2 - (M / 2) * lam ^ 4)| ≤ (M ^ 2 / 4) * lam ^ 6 := by
    rw [show t - ((1 / 2) * lam ^ 2 - (M / 2) * lam ^ 4) =
      (1 / 2) * lam ^ 2 * (Real.exp (-(2 * r0)) - (1 - 2 * r0)) by
        simp only [t]; rw [hr0_eq]; ring,
      abs_of_nonneg (mul_nonneg (by positivity) h1.1)]
    calc (1 / 2) * lam ^ 2 * (Real.exp (-(2 * r0)) - (1 - 2 * r0))
        ≤ (1 / 2) * lam ^ 2 * ((2 * r0) ^ 2 / 2) := mul_le_mul_of_nonneg_left h1.2 (by positivity)
      _ = (M ^ 2 / 4) * lam ^ 6 := by rw [hr0_eq]; ring
  have hδ2 : |t ^ 2 / 2 - lam ^ 4 / 8| ≤ (M / 4) * lam ^ 6 := by
    have hsub : |t - lam ^ 2 / 2| ≤ (M / 2) * lam ^ 4 := abs_le.mpr
      ⟨by simp only [t]; nlinarith [h1.1, hr0_eq, sq_nonneg lam],
       by linarith [show 0 ≤ (M / 2) * lam ^ 4 by positivity]⟩
    rw [show t ^ 2 / 2 - lam ^ 4 / 8 = (1 / 2) * (t - lam ^ 2 / 2) * (t + lam ^ 2 / 2) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by positivity : 0 ≤ t + lam ^ 2 / 2)]
    calc (1 / 2) * |t - lam ^ 2 / 2| * (t + lam ^ 2 / 2)
        ≤ (1 / 2) * ((M / 2) * lam ^ 4) * lam ^ 2 := by gcongr; linarith
      _ = (M / 4) * lam ^ 6 := by ring
  have hδ3 : |(1 - t + t ^ 2 / 2) - Real.exp (-t)| ≤ (1 / 48) * lam ^ 6 := by
    rw [abs_of_nonneg h2.1]; have := pow_le_pow_left₀ ht_nn ht_le 3; linarith [h2.2]
  have hterm2 : |(-EJ * Real.exp (-t)) -
      (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (2 * ℏ * ω) + EJ / 8) * lam ^ 4)| ≤
      C2 * lam ^ 6 := by
    have hMEJ : EJ * (M / 2) = EJ ^ 2 / (2 * ℏ * ω) := by
      simp only [M, a]; field_simp [hℏ.ne', hω.ne']
    rw [show (-EJ * Real.exp (-t)) -
        (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (2 * ℏ * ω) + EJ / 8) * lam ^ 4) =
        EJ * ((1 - t + t ^ 2 / 2) - Real.exp (-t)) +
          EJ * (t - ((1 / 2) * lam ^ 2 - (M / 2) * lam ^ 4)) - EJ * (t ^ 2 / 2 - lam ^ 4 / 8) by
      rw [← hMEJ]; ring]
    have htr : |EJ * ((1 - t + t ^ 2 / 2) - Real.exp (-t)) +
        EJ * (t - ((1 / 2) * lam ^ 2 - (M / 2) * lam ^ 4)) - EJ * (t ^ 2 / 2 - lam ^ 4 / 8)| ≤
        |EJ * ((1 - t + t ^ 2 / 2) - Real.exp (-t))| +
          |EJ * (t - ((1 / 2) * lam ^ 2 - (M / 2) * lam ^ 4))| +
          |EJ * (t ^ 2 / 2 - lam ^ 4 / 8)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul, abs_of_pos hEJ] at htr; simp only [C2]; nlinarith
  have har0 : a * r0 ^ 2 = EJ ^ 2 / (4 * ℏ * ω) * lam ^ 4 := by
    simp only [a, r0]; field_simp [hℏ.ne', hω.ne']; ring
  have ht_exp : Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r0)) = Real.exp (-t) := by
    simp only [t]; congr 1; rw [show -2 * r0 = -(2 * r0) by ring]; ring
  rw [show squeezedVarEnergy1 ℏ ω EJ lam r0 -
      (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4) =
      (a * (Real.sinh r0) ^ 2 - a * r0 ^ 2) + ((-EJ * Real.exp (-t)) -
        (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (2 * ℏ * ω) + EJ / 8) * lam ^ 4)) by
    simp only [squeezedVarEnergy1, a, ht_exp]; rw [har0]; ring]
  linarith [abs_add_le (a * (Real.sinh r0) ^ 2 - a * r0 ^ 2) ((-EJ * Real.exp (-t)) -
    (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (2 * ℏ * ω) + EJ / 8) * lam ^ 4))]

/-- Proposition 6.12 (exact variational minimum weak-coupling expansion): for `|lam| ≤ 1`, the
global minimum of `squeezedVarEnergy1` matches second-order perturbation theory through `O(lam⁴)`
with an `O(lam⁶)` remainder. -/
theorem squeezedVarEnergy1_min_weak_coupling_approx {ℏ ω EJ : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hEJ : 0 < EJ) :
    ∃ C > 0, ∀ lam : ℝ, |lam| ≤ 1 → ∀ r_star : ℝ, 0 ≤ r_star →
      (∀ r : ℝ, squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ squeezedVarEnergy1 ℏ ω EJ lam r) →
      |squeezedVarEnergy1 ℏ ω EJ lam r_star -
        (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4)| ≤
      C * lam ^ 6 := by
  obtain ⟨Cr, hCr, hopt⟩ := squeezedVarEnergy1_opt_squeezing_approx hℏ hω hEJ
  obtain ⟨Ce, hCe, hwk⟩ := squeezedVarEnergy1_weak_coupling_approx hℏ hω hEJ
  let a := ℏ * ω; have ha : 0 < a := mul_pos hℏ hω
  let M := EJ / a; let Kd := a * (Real.sinh M / 2) * M ^ 2 + 2 * EJ
  have hKd : 0 < Kd := by have := Real.sinh_pos_iff.mpr (div_pos hEJ ha); positivity
  refine ⟨Ce + Kd * Cr, by positivity, fun lam hlam r_star hr hmin ↦ ?_⟩
  let r0 := lam ^ 2 * EJ / (2 * ℏ * ω)
  have hstat : ℏ * ω * Real.sinh (2 * r_star) = EJ * lam ^ 2 * Real.exp (-2 * r_star) *
      Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * r_star)) := by
    have hloc : IsLocalMin (squeezedVarEnergy1 ℏ ω EJ lam) r_star :=
      Filter.Eventually.of_forall hmin
    have hd0 : deriv (squeezedVarEnergy1 ℏ ω EJ lam) r_star = 0 := hloc.deriv_eq_zero
    rw [(hasDerivAt_squeezedVarEnergy1 ℏ ω EJ lam r_star).deriv] at hd0; linarith
  have hval : |squeezedVarEnergy1 ℏ ω EJ lam r0 - squeezedVarEnergy1 ℏ ω EJ lam r_star| ≤
      Kd * Cr * lam ^ 6 := by
    by_cases heq : r_star = r0
    · rw [heq, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hKd.le hCr.le)
        (by rw [show lam ^ 6 = (lam ^ 2) ^ 3 by ring]; positivity)
    · have hlt : r_star < r0 :=
        lt_of_le_of_ne (squeezedVarEnergy1_stat_le_r0 hℏ hω hEJ hr hstat) heq
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (squeezedVarEnergy1 ℏ ω EJ lam) _
        hlt (by unfold squeezedVarEnergy1; fun_prop)
        (fun x _ ↦ hasDerivAt_squeezedVarEnergy1 ℏ ω EJ lam x)
      have hc0 : 0 ≤ c := le_trans hr hc.1.le
      have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
      have hr0_eq : 2 * r0 = M * lam ^ 2 := by simp only [r0, M, a]; field_simp [hℏ.ne', hω.ne']
      have hsinh_c : Real.sinh (2 * c) ≤ (Real.sinh M / 2) * M ^ 2 * lam ^ 2 + M * lam ^ 2 := by
        have h1 := sinh_sub_le_sq (by linarith : 0 ≤ 2 * c) (by nlinarith [hc.2] : 2 * c ≤ M)
        have h2 : (2 * c) ^ 2 ≤ M ^ 2 * lam ^ 2 := by
          have hlam4 : lam ^ 4 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam]
          calc (2 * c) ^ 2 ≤ (M * lam ^ 2) ^ 2 := by nlinarith [hc.2]
            _ = M ^ 2 * lam ^ 4 := by ring
            _ ≤ M ^ 2 * lam ^ 2 := mul_le_mul_of_nonneg_left hlam4 (sq_nonneg M)
        have hsM : 0 ≤ Real.sinh M := (Real.sinh_pos_iff.mpr (div_pos hEJ ha)).le
        nlinarith [hc.2]
      have hd_abs : |ℏ * ω * Real.sinh (2 * c) - EJ * lam ^ 2 * Real.exp (-2 * c) *
          Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c))| ≤ Kd * lam ^ 2 := by
        have hA0 : 0 ≤ a * Real.sinh (2 * c) :=
          mul_nonneg ha.le (Real.sinh_nonneg_iff.mpr (by linarith))
        have hB0 : 0 ≤ EJ * lam ^ 2 * Real.exp (-2 * c) *
            Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c)) := by positivity
        have hB1 : EJ * lam ^ 2 * Real.exp (-2 * c) *
            Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c)) ≤ EJ * lam ^ 2 := by
          have he1 : Real.exp (-2 * c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have he2 : Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam, Real.exp_pos (-2 * c)])
          have hpr : Real.exp (-2 * c) *
              Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c)) ≤ 1 := by
            nlinarith [Real.exp_pos (-2 * c)]
          calc _ = (EJ * lam ^ 2) * (Real.exp (-2 * c) *
                Real.exp (-(1 / 2) * lam ^ 2 * Real.exp (-2 * c))) := by ring
            _ ≤ (EJ * lam ^ 2) * 1 := mul_le_mul_of_nonneg_left hpr (by positivity)
            _ = EJ * lam ^ 2 := mul_one _
        have hA1 : a * Real.sinh (2 * c) ≤ (a * (Real.sinh M / 2) * M ^ 2 + EJ) * lam ^ 2 := by
          have hEJ_eq : a * M = EJ := by simp only [M]; field_simp [ha.ne']
          calc a * Real.sinh (2 * c) ≤ a * ((Real.sinh M / 2) * M ^ 2 * lam ^ 2 + M * lam ^ 2) :=
                mul_le_mul_of_nonneg_left hsinh_c ha.le
            _ = (a * (Real.sinh M / 2) * M ^ 2 + EJ) * lam ^ 2 := by rw [← hEJ_eq]; ring
        have hKd_eq : Kd * lam ^ 2 =
            (a * (Real.sinh M / 2) * M ^ 2 + EJ) * lam ^ 2 + EJ * lam ^ 2 := by
          simp only [Kd]; ring
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      rw [((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm, abs_mul,
        abs_sub_comm r0 r_star]
      calc _ ≤ (Kd * lam ^ 2) * (Cr * lam ^ 4) :=
            mul_le_mul hd_abs (hopt lam hlam r_star hr hstat) (abs_nonneg _) (by positivity)
        _ = Kd * Cr * lam ^ 6 := by ring
  rw [show squeezedVarEnergy1 ℏ ω EJ lam r_star -
      (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4) =
      (squeezedVarEnergy1 ℏ ω EJ lam r0 -
        (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4)) -
      (squeezedVarEnergy1 ℏ ω EJ lam r0 - squeezedVarEnergy1 ℏ ω EJ lam r_star) by ring]
  linarith [abs_sub (squeezedVarEnergy1 ℏ ω EJ lam r0 -
      (-EJ + (1 / 2) * EJ * lam ^ 2 - (EJ ^ 2 / (4 * ℏ * ω) + EJ / 8) * lam ^ 4))
    (squeezedVarEnergy1 ℏ ω EJ lam r0 - squeezedVarEnergy1 ℏ ω EJ lam r_star), hwk lam hlam]
private lemma harmonic_one_dim_spectral_gap {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf2 : Integrable (fun t ↦ (f t) ^ 2))
    (hd2 : Integrable (fun t ↦ (deriv f t) ^ 2))
    (hx2 : Integrable (fun t ↦ t ^ 2 * (f t) ^ 2)) :
    (∫ t, (f t) ^ 2) - (∫ t, TauCeti.hermiteFunction 0 t * f t) ^ 2 ≤
      (∫ t, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) -
        (1 / 2) * ∫ t, (f t) ^ 2 := by
  rw [harmonic_one_dim_annihilation_eq hf hf2 hd2 hx2]
  let A : ℝ → ℝ := fun t ↦ (deriv f t + t * f t) / Real.sqrt 2
  have hA_meas : AEStronglyMeasurable A volume :=
    ((aestronglyMeasurable_deriv f volume).add
      (continuous_id.mul hf.continuous).aestronglyMeasurable).mul_const (Real.sqrt 2)⁻¹
  have hA2 : Integrable (fun t ↦ (A t) ^ 2) :=
    Integrable.mono' (hd2.add hx2) (hA_meas.pow 2) (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (A t))]
      change ((deriv f t + t * f t) / Real.sqrt 2) ^ 2 ≤ (deriv f t) ^ 2 + t ^ 2 * (f t) ^ 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (deriv f t - t * f t)])
  have hf_mem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hf2
  have hA_mem : MemLp A 2 volume := (memLp_two_iff_integrable_sq hA_meas).mpr hA2
  let fLp : Lp ℝ 2 volume := hf_mem.toLp f
  let ALp : Lp ℝ 2 volume := hA_mem.toLp A
  have hf_norm : ‖fLp‖ ^ 2 = ∫ t, (f t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  have hA_norm : ‖ALp‖ ^ 2 = ∫ t, (A t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA_mem.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  have hinner_f : ∀ n : ℕ,
      inner ℝ (TauCeti.hermiteFunctionLp ℝ n) fLp = ∫ t, TauCeti.hermiteFunction n t * f t := by
    intro n; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real n, hf_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_A : ∀ n : ℕ,
      inner ℝ (TauCeti.hermiteFunctionLp ℝ n) ALp = ∫ t, TauCeti.hermiteFunction n t * A t := by
    intro n; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real n, hA_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hladder : ∀ n : ℕ,
      inner ℝ (TauCeti.hermiteFunctionLp ℝ n) ALp =
        Real.sqrt ((n : ℝ) + 1) * inner ℝ (TauCeti.hermiteFunctionLp ℝ (n + 1)) fLp := by
    intro n
    rw [hinner_A, hinner_f]
    have hφ_mem : MemLp (TauCeti.hermiteFunction n) 2 volume := TauCeti.memLp_two_hermiteFunction n
    have hφ'_mem : MemLp (deriv (TauCeti.hermiteFunction n)) 2 volume := by
      have heq : deriv (TauCeti.hermiteFunction n) = fun t ↦
          Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t -
            Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t := by
        ext t; exact TauCeti.deriv_hermiteFunction n t
      rw [heq]
      exact ((TauCeti.memLp_two_hermiteFunction (n - 1)).const_mul _).sub
        ((TauCeti.memLp_two_hermiteFunction (n + 1)).const_mul _)
    have hfd_mem : MemLp (deriv f) 2 volume :=
      (memLp_two_iff_integrable_sq (aestronglyMeasurable_deriv f volume)).mpr hd2
    have hg : Integrable (fun t ↦ TauCeti.hermiteFunction n t * f t) := hφ_mem.integrable_mul hf_mem
    have hg1 : Integrable (fun t ↦ deriv (TauCeti.hermiteFunction n) t * f t) :=
      hφ'_mem.integrable_mul hf_mem
    have hg2 : Integrable (fun t ↦ TauCeti.hermiteFunction n t * deriv f t) :=
      hφ_mem.integrable_mul hfd_mem
    have h0 : ∫ t, (deriv (TauCeti.hermiteFunction n) t * f t +
        TauCeti.hermiteFunction n t * deriv f t) = 0 :=
      integral_deriv_eq_zero_of_integrable hg (hg1.add hg2) fun t ↦ by
        have hdφ : HasDerivAt (TauCeti.hermiteFunction n)
            (deriv (TauCeti.hermiteFunction n) t) t := by
          rw [TauCeti.deriv_hermiteFunction]; exact TauCeti.hasDerivAt_hermiteFunction n t
        exact hdφ.mul (hf t).hasDerivAt
    have hibp : ∫ t, TauCeti.hermiteFunction n t * deriv f t =
        -(∫ t, deriv (TauCeti.hermiteFunction n) t * f t) := by
      linarith [integral_add hg1 hg2]
    have hxφf : Integrable (fun t ↦ t * TauCeti.hermiteFunction n t * f t) := by
      have hxφ : MemLp (fun t ↦ t * TauCeti.hermiteFunction n t) 2 volume := by
        have heq : (fun t ↦ t * TauCeti.hermiteFunction n t) = fun t ↦
            Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t +
              Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t := by
          ext t; exact TauCeti.mul_hermiteFunction n t
        rw [heq]
        exact ((TauCeti.memLp_two_hermiteFunction (n + 1)).const_mul _).add
          ((TauCeti.memLp_two_hermiteFunction (n - 1)).const_mul _)
      exact hxφ.integrable_mul hf_mem
    have hsplit : (fun t ↦ TauCeti.hermiteFunction n t * A t) = fun t ↦
        (1 / Real.sqrt 2) * (TauCeti.hermiteFunction n t * deriv f t +
          t * TauCeti.hermiteFunction n t * f t) := by
      ext t; dsimp only [A]; ring
    have hcomb : -(∫ t, deriv (TauCeti.hermiteFunction n) t * f t) +
        ∫ t, t * TauCeti.hermiteFunction n t * f t =
        ∫ t, (t * TauCeti.hermiteFunction n t - deriv (TauCeti.hermiteFunction n) t) * f t := by
      rw [add_comm, ← sub_eq_add_neg, ← integral_sub hxφf hg1]
      congr 1; ext t; ring
    rw [hsplit, integral_const_mul, integral_add hg2 hxφf, hibp, hcomb]
    simp_rw [TauCeti.mul_sub_deriv_hermiteFunction, mul_assoc, integral_const_mul]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hsum_f := TauCeti.summable_norm_sq_inner_hermiteFunctionLp fLp
  have hsum_A := TauCeti.summable_norm_sq_inner_hermiteFunctionLp ALp
  have hshift := hsum_f.tsum_eq_zero_add
  have hle : ∑' n : ℕ, ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ (n + 1)) fLp‖ ^ 2 ≤
      ∑' n : ℕ, ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ n) ALp‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hsum_f) hsum_A
    rw [hladder n, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [sq_nonneg ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ (n + 1)) fLp‖]
  rw [TauCeti.tsum_norm_sq_inner_hermiteFunctionLp fLp] at hshift
  rw [TauCeti.tsum_norm_sq_inner_hermiteFunctionLp ALp] at hle
  rw [hf_norm, Real.norm_eq_abs, sq_abs, hinner_f 0] at hshift
  rw [hA_norm] at hle
  linarith

private lemma integral_x_pow_four_hermite0_sq :
    Integrable (fun t : ℝ ↦ t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2) ∧
      ∫ t : ℝ, t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2 = 3 / 4 := by
  have hx2 : ∀ t : ℝ, t ^ 2 * TauCeti.hermiteFunction 0 t =
      (1 / Real.sqrt 2) * TauCeti.hermiteFunction 2 t + (1 / 2) * TauCeti.hermiteFunction 0 t := by
    intro t
    have h0 := TauCeti.mul_hermiteFunction 0 t
    have h1 := TauCeti.mul_hermiteFunction 1 t
    simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, add_zero, Nat.cast_one,
      Nat.sub_self] at h0 h1
    rw [show (1 : ℝ) + 1 = 2 by norm_num, div_self two_ne_zero, Real.sqrt_one, one_mul] at h1
    have hrt : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hrt] at h0 h1
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc t ^ 2 * TauCeti.hermiteFunction 0 t = t * (t * TauCeti.hermiteFunction 0 t) := by ring
      _ = (1 / Real.sqrt 2) * (t * TauCeti.hermiteFunction 1 t) := by rw [h0]; ring
      _ = (1 / Real.sqrt 2) * (TauCeti.hermiteFunction 2 t +
            (1 / Real.sqrt 2) * TauCeti.hermiteFunction 0 t) := by rw [h1]
      _ = (1 / Real.sqrt 2) * TauCeti.hermiteFunction 2 t +
            (1 / 2) * TauCeti.hermiteFunction 0 t := by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
          linear_combination -TauCeti.hermiteFunction 0 t * hsq
  have hpt : (fun t : ℝ ↦ t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2) = fun t ↦
      (1 / 2) * (TauCeti.hermiteFunction 2 t * TauCeti.hermiteFunction 2 t) +
        (1 / Real.sqrt 2) * (TauCeti.hermiteFunction 2 t * TauCeti.hermiteFunction 0 t) +
        (1 / 4) * (TauCeti.hermiteFunction 0 t * TauCeti.hermiteFunction 0 t) := by
    ext t
    have hsq : (t ^ 2 * TauCeti.hermiteFunction 0 t) ^ 2 =
        ((1 / Real.sqrt 2) * TauCeti.hermiteFunction 2 t +
          (1 / 2) * TauCeti.hermiteFunction 0 t) ^ 2 := congrArg (· ^ 2) (hx2 t)
    rw [mul_pow, show (t ^ 2) ^ 2 = t ^ 4 by ring] at hsq
    rw [hsq, add_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hpt]
  have i22 := (integrable_hermite_mul_hermite 2 2).const_mul (1 / 2)
  have i20 := (integrable_hermite_mul_hermite 2 0).const_mul (1 / Real.sqrt 2)
  have i00 := (integrable_hermite_mul_hermite 0 0).const_mul (1 / 4)
  have i2220 : Integrable (fun t : ℝ ↦
      (1 / 2) * (TauCeti.hermiteFunction 2 t * TauCeti.hermiteFunction 2 t) +
        (1 / Real.sqrt 2) * (TauCeti.hermiteFunction 2 t * TauCeti.hermiteFunction 0 t)) :=
    i22.add i20
  refine ⟨i2220.add i00, ?_⟩
  rw [integral_add i2220 i00, integral_add i22 i20, integral_const_mul, integral_const_mul,
    integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  norm_num

private lemma one_dim_groundState_lower_bound {ℏ ω EJ lam : ℝ}
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hEJ : 0 < EJ) (hlam_sq : lam ^ 2 ≤ ℏ * ω / EJ)
    {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf2 : Integrable (fun t ↦ (f t) ^ 2)) (hf_norm : ∫ t, (f t) ^ 2 = 1)
    (hfd2 : Integrable (fun t ↦ (deriv f t) ^ 2))
    (hfx2 : Integrable (fun t ↦ t ^ 2 * (f t) ^ 2)) :
    -EJ + (1 / 2) * EJ * lam ^ 2 - (EJ / 8 + 3 * EJ ^ 2 / (2 * ℏ * ω)) * lam ^ 4 ≤
      ℏ * ω * ((∫ t : ℝ, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) - 1 / 2) -
        EJ * ∫ t : ℝ, (f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t) := by
  let c0 : ℝ := ∫ t : ℝ, TauCeti.hermiteFunction 0 t * f t
  let fperp : ℝ → ℝ := fun t ↦ f t - c0 * TauCeti.hermiteFunction 0 t
  let W : ℝ → ℝ := fun t ↦ EJ * (1 - Real.cos (Real.sqrt 2 * lam * t))
  have hgap : 1 - c0 ^ 2 ≤
      (∫ t : ℝ, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) - 1 / 2 := by
    have hg := harmonic_one_dim_spectral_gap hf_diff hf2 hfd2 hfx2
    rw [hf_norm, mul_one] at hg; exact hg
  have hφ0_mem : MemLp (TauCeti.hermiteFunction 0) 2 volume := TauCeti.memLp_two_hermiteFunction 0
  have hf_mem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_diff.continuous.aestronglyMeasurable).mpr hf2
  have hφ0_sq : Integrable (fun t ↦ (TauCeti.hermiteFunction 0 t) ^ 2) := by
    simpa only [sq] using integrable_hermite_mul_hermite 0 0
  have hφ0_norm : ∫ t, (TauCeti.hermiteFunction 0 t) ^ 2 = 1 := by
    simpa only [sq, ↓reduceIte] using TauCeti.integral_hermiteFunction_mul_hermiteFunction 0 0
  have hφ0f_int : Integrable (fun t ↦ TauCeti.hermiteFunction 0 t * f t) :=
    hφ0_mem.integrable_mul hf_mem
  have hfp2 : Integrable (fun t ↦ (fperp t) ^ 2) :=
    ((hf_mem.sub (hφ0_mem.const_mul c0)).integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfp_int : ∫ t, (fperp t) ^ 2 = 1 - c0 ^ 2 := by
    have hpt : (fun t ↦ (fperp t) ^ 2) = fun t ↦ (f t) ^ 2 -
        (2 * c0) * (TauCeti.hermiteFunction 0 t * f t) +
        c0 ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2 := by ext t; simp only [fperp]; ring
    have h12 : Integrable (fun t ↦ (f t) ^ 2 -
        (2 * c0) * (TauCeti.hermiteFunction 0 t * f t)) := hf2.sub (hφ0f_int.const_mul _)
    rw [hpt, integral_add h12 (hφ0_sq.const_mul _),
      integral_sub hf2 (hφ0f_int.const_mul _), integral_const_mul, integral_const_mul,
      hf_norm, hφ0_norm]
    change 1 - 2 * c0 * c0 + c0 ^ 2 * 1 = 1 - c0 ^ 2; ring
  have hc0_le1 : c0 ^ 2 ≤ 1 := by
    linarith [integral_nonneg (μ := volume) fun t : ℝ ↦ sq_nonneg (fperp t)]
  have hW_nn : ∀ t, 0 ≤ W t := fun t ↦
    mul_nonneg hEJ.le (by linarith [Real.cos_le_one (Real.sqrt 2 * lam * t)])
  have hW_le : ∀ t, W t ≤ 2 * EJ := fun t ↦ by
    have := Real.neg_one_le_cos (Real.sqrt 2 * lam * t); dsimp only [W]; nlinarith
  have hW_quad : ∀ t, W t ≤ EJ * lam ^ 2 * t ^ 2 := fun t ↦ by
    dsimp only [W]
    have h1 : 1 - Real.cos (Real.sqrt 2 * lam * t) =
        2 * (Real.sin (Real.sqrt 2 * lam * t / 2)) ^ 2 := by
      have := Real.cos_two_mul' (Real.sqrt 2 * lam * t / 2)
      have hsq := Real.sin_sq_add_cos_sq (Real.sqrt 2 * lam * t / 2)
      rw [show 2 * (Real.sqrt 2 * lam * t / 2) = Real.sqrt 2 * lam * t by ring] at this
      linarith
    have h2 : (Real.sin (Real.sqrt 2 * lam * t / 2)) ^ 2 ≤ (Real.sqrt 2 * lam * t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (Real.sqrt 2 * lam * t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have h3 : 2 * (Real.sqrt 2 * lam * t / 2) ^ 2 = lam ^ 2 * t ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    nlinarith
  have hW_cont : Continuous W := by unfold W; fun_prop
  have hf2W : Integrable (fun t ↦ (f t) ^ 2 * W t) :=
    Integrable.mono' (hf2.const_mul (2 * EJ))
      ((hf_diff.continuous.pow 2).mul hW_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hW_nn t))]
        nlinarith [hW_le t, sq_nonneg (f t)])
  have hφ02W : Integrable (fun t ↦ (TauCeti.hermiteFunction 0 t) ^ 2 * W t) :=
    Integrable.mono' (hφ0_sq.const_mul (2 * EJ))
      (((TauCeti.continuous_hermiteFunction 0).pow 2).mul hW_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hW_nn t))]
        nlinarith [hW_le t, sq_nonneg (TauCeti.hermiteFunction 0 t)])
  have hφ02W2 : Integrable (fun t ↦ (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2) :=
    Integrable.mono' (integral_x_pow_four_hermite0_sq.1.const_mul (EJ ^ 2 * lam ^ 4))
      ((hW_cont.pow 2).mul ((TauCeti.continuous_hermiteFunction 0).pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hw2 : (W t) ^ 2 ≤ (EJ * lam ^ 2 * t ^ 2) ^ 2 :=
          pow_le_pow_left₀ (hW_nn t) (hW_quad t) 2
        have hmul := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (TauCeti.hermiteFunction 0 t))
        linarith [show (EJ * lam ^ 2 * t ^ 2) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2 =
          EJ ^ 2 * lam ^ 4 * (t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2) by ring])
  have hpt_amgm : ∀ t : ℝ,
      c0 ^ 2 * ((TauCeti.hermiteFunction 0 t) ^ 2 * W t) - (ℏ * ω / 2) * (fperp t) ^ 2 -
        (2 / (ℏ * ω)) * c0 ^ 2 * ((W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2) ≤
      (f t) ^ 2 * W t := fun t ↦ by
    have hf_eq : f t = c0 * TauCeti.hermiteFunction 0 t + fperp t := by simp only [fperp]; ring
    have ha_pos : 0 < ℏ * ω := mul_pos hℏ hω
    have hsq_nn : 0 ≤ (Real.sqrt (ℏ * ω / 2) * fperp t +
        Real.sqrt (2 / (ℏ * ω)) * (c0 * W t * TauCeti.hermiteFunction 0 t)) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (ℏ * ω / 2)) ^ 2 = ℏ * ω / 2 := Real.sq_sqrt (by positivity)
    have h2 : (Real.sqrt (2 / (ℏ * ω))) ^ 2 = 2 / (ℏ * ω) := Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt (ℏ * ω / 2) * Real.sqrt (2 / (ℏ * ω)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (ℏ * ω / 2) * (2 / (ℏ * ω)) = 1 by
        field_simp [ha_pos.ne'], Real.sqrt_one]
    have hexp : 0 ≤ (ℏ * ω / 2) * (fperp t) ^ 2 +
        2 * (c0 * W t * TauCeti.hermiteFunction 0 t * fperp t) +
        (2 / (ℏ * ω)) * c0 ^ 2 * ((W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2) := by
      have hid : (Real.sqrt (ℏ * ω / 2) * fperp t +
          Real.sqrt (2 / (ℏ * ω)) * (c0 * W t * TauCeti.hermiteFunction 0 t)) ^ 2 =
          (Real.sqrt (ℏ * ω / 2)) ^ 2 * (fperp t) ^ 2 +
          2 * (Real.sqrt (ℏ * ω / 2) * Real.sqrt (2 / (ℏ * ω))) *
            (c0 * W t * TauCeti.hermiteFunction 0 t * fperp t) +
          (Real.sqrt (2 / (ℏ * ω))) ^ 2 *
            (c0 ^ 2 * ((W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2)) := by ring
      rw [hid, h1, h2, h12] at hsq_nn; linarith
    have hfpW : 0 ≤ (fperp t) ^ 2 * W t := mul_nonneg (sq_nonneg _) (hW_nn t)
    have hdecomp : (f t) ^ 2 * W t = c0 ^ 2 * ((TauCeti.hermiteFunction 0 t) ^ 2 * W t) +
        2 * (c0 * W t * TauCeti.hermiteFunction 0 t * fperp t) + (fperp t) ^ 2 * W t := by
      rw [hf_eq]; ring
    linarith
  have hint_lb : c0 ^ 2 * (∫ t, (TauCeti.hermiteFunction 0 t) ^ 2 * W t) -
      (ℏ * ω / 2) * (1 - c0 ^ 2) -
      (2 / (ℏ * ω)) * c0 ^ 2 * (∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2) ≤
      ∫ t, (f t) ^ 2 * W t := by
    have hl1 : Integrable (fun t ↦ c0 ^ 2 * ((TauCeti.hermiteFunction 0 t) ^ 2 * W t) -
        (ℏ * ω / 2) * (fperp t) ^ 2) := (hφ02W.const_mul _).sub (hfp2.const_mul _)
    have hlhs_int : Integrable (fun t ↦
        (c0 ^ 2 * ((TauCeti.hermiteFunction 0 t) ^ 2 * W t) - (ℏ * ω / 2) * (fperp t) ^ 2) -
        (2 / (ℏ * ω)) * c0 ^ 2 * ((W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2)) :=
      hl1.sub (hφ02W2.const_mul _)
    have hm := integral_mono hlhs_int hf2W hpt_amgm
    rw [integral_sub hl1 (hφ02W2.const_mul _),
      integral_sub (hφ02W.const_mul _) (hfp2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hfp_int] at hm
    exact hm
  have hW0_val : ∫ t, (TauCeti.hermiteFunction 0 t) ^ 2 * W t =
      EJ * (1 - Real.exp (-(lam ^ 2 / 2))) := by
    have hcos0 : ∫ t, (TauCeti.hermiteFunction 0 t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t) =
        Real.exp (-(lam ^ 2 / 2)) := by
      have h := squeezedVacuum_cosine_expectation 0 lam
      have hsq0 : ∀ t : ℝ, squeezedVacuum 0 t = TauCeti.hermiteFunction 0 t := fun t ↦ by
        simp only [squeezedVacuum, zero_div, Real.exp_zero, one_mul]
      simp_rw [hsq0] at h
      rw [h]; congr 1; simp only [mul_zero, Real.exp_zero, mul_one]; ring
    have hpt : (fun t ↦ (TauCeti.hermiteFunction 0 t) ^ 2 * W t) = fun t ↦
        EJ * (TauCeti.hermiteFunction 0 t) ^ 2 -
          EJ * ((TauCeti.hermiteFunction 0 t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t)) := by
      ext t; simp only [W]; ring
    have hcos_int : Integrable (fun t ↦
        (TauCeti.hermiteFunction 0 t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t)) :=
      Integrable.mono' hφ0_sq (((TauCeti.continuous_hermiteFunction 0).pow 2).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
    rw [hpt, integral_sub (hφ0_sq.const_mul EJ) (hcos_int.const_mul EJ),
      integral_const_mul, integral_const_mul, hφ0_norm, hcos0]; ring
  have hW2_ub : ∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2 ≤
      (3 / 4) * EJ ^ 2 * lam ^ 4 := by
    calc ∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2
        ≤ ∫ t, (EJ ^ 2 * lam ^ 4) * (t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2) :=
          integral_mono hφ02W2 (integral_x_pow_four_hermite0_sq.1.const_mul _) fun t ↦ by
            have hw2 : (W t) ^ 2 ≤ (EJ * lam ^ 2 * t ^ 2) ^ 2 :=
              pow_le_pow_left₀ (hW_nn t) (hW_quad t) 2
            have hmul := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (TauCeti.hermiteFunction 0 t))
            linarith [show (EJ * lam ^ 2 * t ^ 2) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2 =
              (EJ ^ 2 * lam ^ 4) * (t ^ 4 * (TauCeti.hermiteFunction 0 t) ^ 2) by ring]
      _ = (EJ ^ 2 * lam ^ 4) * (3 / 4) := by
          rw [integral_const_mul, integral_x_pow_four_hermite0_sq.2]
      _ = (3 / 4) * EJ ^ 2 * lam ^ 4 := by ring
  have hfcos_eq : -EJ * ∫ t, (f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t) =
      -EJ + ∫ t, (f t) ^ 2 * W t := by
    have hfcos_int : Integrable (fun t ↦ (f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t)) :=
      Integrable.mono' hf2 ((hf_diff.continuous.pow 2).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
    have hpt : (fun t ↦ (f t) ^ 2 * W t) = fun t ↦
        EJ * (f t) ^ 2 - EJ * ((f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t)) := by
      ext t; simp only [W]; ring
    rw [hpt, integral_sub (hf2.const_mul EJ) (hfcos_int.const_mul EJ),
      integral_const_mul, integral_const_mul, hf_norm]; ring
  have hexp_b := exp_neg_sub_one_add_bounds (by positivity : 0 ≤ lam ^ 2 / 2)
  have hW0_le_half : EJ * (1 - Real.exp (-(lam ^ 2 / 2))) ≤ ℏ * ω / 2 := by
    have h1 : 1 - Real.exp (-(lam ^ 2 / 2)) ≤ lam ^ 2 / 2 := by linarith [hexp_b.1]
    have h2 : EJ * lam ^ 2 ≤ ℏ * ω := (le_div_iff₀' hEJ).mp hlam_sq
    nlinarith
  have hW0_ge : EJ * (lam ^ 2 / 2 - lam ^ 4 / 8) ≤ EJ * (1 - Real.exp (-(lam ^ 2 / 2))) := by
    have h1 : lam ^ 2 / 2 - (lam ^ 2 / 2) ^ 2 / 2 ≤ 1 - Real.exp (-(lam ^ 2 / 2)) := by
      linarith [hexp_b.2]
    nlinarith
  have h2_term : (2 / (ℏ * ω)) * c0 ^ 2 *
      (∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2) ≤
      (3 * EJ ^ 2 / (2 * ℏ * ω)) * lam ^ 4 := by
    have ha_pos : 0 < ℏ * ω := mul_pos hℏ hω
    have hnn : 0 ≤ ∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    calc (2 / (ℏ * ω)) * c0 ^ 2 * (∫ t, (W t) ^ 2 * (TauCeti.hermiteFunction 0 t) ^ 2)
        ≤ (2 / (ℏ * ω)) * 1 * ((3 / 4) * EJ ^ 2 * lam ^ 4) := by gcongr
      _ = (3 * EJ ^ 2 / (2 * ℏ * ω)) * lam ^ 4 := by field_simp [ha_pos.ne']; ring
  have hperp_nn : 0 ≤ (ℏ * ω / 2 - EJ * (1 - Real.exp (-(lam ^ 2 / 2)))) * (1 - c0 ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  rw [hW0_val] at hint_lb
  have hterm_h : ℏ * ω * (1 - c0 ^ 2) ≤
      ℏ * ω * ((∫ t : ℝ, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) - 1 / 2) :=
    mul_le_mul_of_nonneg_left hgap (mul_nonneg hℏ.le hω.le)
  linarith [hfcos_eq]

/-- Proposition 6.12 (ground-state accuracy in weak coupling): for small `|lam|`, the global
minimum of `squeezedVarEnergy1` bounds `multimodeGroundStateEnergy ℏ EJ ![ω] ![lam]` from above
with error at most `C * lam ^ 4`. -/
theorem squeezedVarEnergy1_min_groundState_error {ℏ ω EJ : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hEJ : 0 < EJ) :
    ∃ δ > 0, ∃ C > 0, ∀ lam : ℝ, |lam| ≤ δ → ∀ r_star : ℝ, 0 ≤ r_star →
      (∀ r : ℝ, squeezedVarEnergy1 ℏ ω EJ lam r_star ≤ squeezedVarEnergy1 ℏ ω EJ lam r) →
      0 ≤ squeezedVarEnergy1 ℏ ω EJ lam r_star -
          multimodeGroundStateEnergy ℏ EJ ![ω] ![lam] ∧
      squeezedVarEnergy1 ℏ ω EJ lam r_star -
          multimodeGroundStateEnergy ℏ EJ ![ω] ![lam] ≤ C * lam ^ 4 := by
  obtain ⟨C6, hC6, hwk⟩ := squeezedVarEnergy1_min_weak_coupling_approx hℏ hω hEJ
  let δ : ℝ := min 1 (Real.sqrt (ℏ * ω / EJ))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hω) hEJ))
  let C : ℝ := 3 * EJ ^ 2 / (2 * ℏ * ω) + C6
  refine ⟨δ, hδ, C, by positivity, fun lam hlam r_star hr hmin ↦ ?_⟩
  have hlam1 : |lam| ≤ 1 := le_trans hlam (min_le_left _ _)
  have hlam_sq_le1 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam1]
  have hlam_sq_le_rat : lam ^ 2 ≤ ℏ * ω / EJ := by
    have h1 : |lam| ≤ Real.sqrt (ℏ * ω / EJ) := le_trans hlam (min_le_right _ _)
    have h2 : |lam| ^ 2 ≤ (Real.sqrt (ℏ * ω / EJ)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h1)
    rwa [sq_abs, Real.sq_sqrt (div_nonneg (mul_nonneg hℏ.le hω.le) hEJ.le)] at h2
  have hupper : multimodeGroundStateEnergy ℏ EJ ![ω] ![lam] ≤
      squeezedVarEnergy1 ℏ ω EJ lam r_star := by
    have h1 := multimodeGroundStateEnergy_le_squeezedVarEnergy (M := 1) (ℏ := ℏ) (EJ := EJ)
      (ω := ![ω]) (lam := ![lam]) hℏ.le (fun i ↦ by fin_cases i; exact hω.le) ![r_star]
    have h2 : squeezedVarEnergy ℏ EJ ![ω] ![lam] ![r_star] =
        squeezedVarEnergy1 ℏ ω EJ lam r_star := by
      simp only [squeezedVarEnergy, squeezedVarEnergy1, Fin.sum_univ_one, Matrix.cons_val_zero,
        mul_assoc]
    exact h2 ▸ h1
  refine ⟨sub_nonneg.mpr hupper, ?_⟩
  have hE0_lb : -EJ + (1 / 2) * EJ * lam ^ 2 - (EJ / 8 + 3 * EJ ^ 2 / (2 * ℏ * ω)) * lam ^ 4 ≤
      multimodeGroundStateEnergy ℏ EJ ![ω] ![lam] := by
    refine le_csInf
      ⟨squeezedVarEnergy ℏ EJ ![ω] ![lam] 0, fun x ↦ ∏ j, squeezedVacuum 0 (x j),
        isHarmonicFormDomain_squeezedVacuum 0,
        (squeezedVacuum_energy_expectation ℏ EJ ![ω] ![lam] 0).symm⟩ ?_
    rintro E ⟨ψ, hψ, rfl⟩
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    let f : ℝ → ℝ := fun t ↦ ψ (e.symm t)
    have hupd : ∀ (t s : ℝ), Function.update (e.symm t) 0 s = e.symm s := fun t s ↦ by
      ext i; fin_cases i; simp [e]
    have hf_diff : Differentiable ℝ f := fun t ↦ by
      have hd := hψ.2.2.1 0 (e.symm t)
      have heq : (fun s ↦ ψ (Function.update (e.symm t) 0 s)) = f := by ext s; simp [f, hupd]
      rw [heq] at hd; exact hd t
    have hf2 : Integrable (fun t ↦ (f t) ^ 2) :=
      hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hψ.1
    have hf_norm : ∫ t, (f t) ^ 2 = 1 :=
      (hmp.symm.integral_comp' (g := fun x ↦ (ψ x) ^ 2)).trans hψ.2.1
    have hfd2 : Integrable (fun t ↦ (deriv f t) ^ 2) := by
      have h := hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hψ.2.2.2.1 0)
      refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      change (deriv (fun s ↦ ψ (Function.update (e.symm t) 0 s)) (e.symm t 0)) ^ 2 = (deriv f t) ^ 2
      have heq : (fun s ↦ ψ (Function.update (e.symm t) 0 s)) = f := by ext s; simp [f, hupd]
      have h0 : e.symm t 0 = t := rfl
      rw [heq, h0]
    have hfx2 : Integrable (fun t ↦ t ^ 2 * (f t) ^ 2) := by
      have h := hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hψ.2.2.2.2 0)
      exact h.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hE_eq : multimodeEnergyExpectation ℏ EJ ![ω] ![lam] ψ =
        ℏ * ω * ((∫ t : ℝ, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2)) - 1 / 2) -
          EJ * ∫ t : ℝ, (f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t) := by
      simp only [multimodeEnergyExpectation, Fin.sum_univ_one, Matrix.cons_val_zero]
      have h1 : ∫ x : Fin 1 → ℝ, ((1 / 2) * (deriv (fun s ↦ ψ (Function.update x 0 s)) (x 0)) ^ 2 +
            (1 / 2) * (x 0) ^ 2 * (ψ x) ^ 2) =
          ∫ t : ℝ, ((1 / 2) * (deriv f t) ^ 2 + (1 / 2) * t ^ 2 * (f t) ^ 2) := by
        have hcomp := hmp.symm.integral_comp' (g := fun x : Fin 1 → ℝ ↦
          (1 / 2) * (deriv (fun s ↦ ψ (Function.update x 0 s)) (x 0)) ^ 2 +
            (1 / 2) * (x 0) ^ 2 * (ψ x) ^ 2)
        refine hcomp.symm.trans ?_
        congr 1; ext t
        have heq : (fun s ↦ ψ (Function.update (e.symm t) 0 s)) = f := by ext s; simp [f, hupd]
        change (1 / 2) * (deriv (fun s ↦ ψ (Function.update (e.symm t) 0 s)) (e.symm t 0)) ^ 2 +
            (1 / 2) * (e.symm t 0) ^ 2 * (ψ (e.symm t)) ^ 2 = _
        have h0 : e.symm t 0 = t := rfl
        rw [heq, h0]
      have h2 : ∫ x : Fin 1 → ℝ, (ψ x) ^ 2 * Real.cos (Real.sqrt 2 * lam * x 0) =
          ∫ t : ℝ, (f t) ^ 2 * Real.cos (Real.sqrt 2 * lam * t) :=
        (hmp.symm.integral_comp' (g := fun x : Fin 1 → ℝ ↦
          (ψ x) ^ 2 * Real.cos (Real.sqrt 2 * lam * x 0))).symm
      rw [h1, h2]
    rw [hE_eq]
    exact one_dim_groundState_lower_bound hℏ hω hEJ hlam_sq_le_rat hf_diff hf2 hf_norm hfd2 hfx2
  have hwk_r := (abs_le.mp (hwk lam hlam1 r_star hr hmin)).2
  have hlam6 : lam ^ 6 ≤ lam ^ 4 := by
    have : lam ^ 6 = lam ^ 4 * lam ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg (sq_nonneg lam) 2]
  have hterm_pos : 0 ≤ EJ ^ 2 / (4 * ℏ * ω) * lam ^ 4 := by positivity
  simp only [C]
  nlinarith

end Papers.arxiv_2601_04407
