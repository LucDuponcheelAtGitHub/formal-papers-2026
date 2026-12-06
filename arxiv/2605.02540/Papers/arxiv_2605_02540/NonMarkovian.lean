module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2605_02540.Closure

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Duhamel Representation, Non-Markovian Kinetic Equation, and Dirichlet Markovian Limit

Formalizes Section 3.3 (`\label{S4E7}`, `\label{S4E8}`–`\label{S5E4}`, lines
2109–2395) of M. Escobedo and J. J. L. Velázquez, *On the onset
of correlations in Wave Turbulence close to singularities* (`arXiv:2605.02540v1`):
- **Four-wave resonance mismatch and Duhamel formula**: `resonanceFreq`, connection to the `(2,
  2)` dispersion
  phase, `duhamelDelta`, `g22DuhamelAmp`, oscillatory ODE verification (`hasDerivAt_duhamelDelta`,
  `inv_I_mul_duhamelDelta_ode`, `g22DuhamelAmp_ode`), and `duhamelDelta_sub_swap`;
- **Non-Markovian equation via variable exchange and relabeling (`\label{S4E8}`–`\label{S5E2}`)**:
  Dirac momentum-conservation coincidences, `(2π)` prefactor cancellations, Fubini exchange
  `ξ̄₂ ↔ k̄₂`, relabeling `(ξ̄₂, η, k̄₂) ↦ (k₂, ξ₁, ξ₂)`, and `nonMarkovian_equation_S5E2`;
- **Kinetic rescaling and full-line Dirichlet Markovian limit (`\label{S5E2a}`–`\label{S5E4}`)**:
  `nonMarkovianKernel_rescale`, `oscillatoryCosIntegral`, exact `θ`-substitution
  `oscillatoryCosIntegral_theta_sub`, compact-interval and full-`ℝ` (`HasCompactSupport`) `C²`
  Dirichlet limits, `8π` Wave Turbulence kinetic prefactor, and smooth bump witness.

## Main declarations

- `resonanceFreq`, `dispersion_two_eq_neg_half_resonanceFreq`, `duhamelDelta`,
  `hasDerivAt_duhamelDelta`, `inv_I_mul_duhamelDelta_ode`, `g22DuhamelAmp`, `g22DuhamelAmp_ode`,
  `duhamelDelta_sub_swap`
- `s4e8_momentum_coincidence_first`, `s4e8_momentum_coincidence_second`, `s4e8_to_s4e9_prefactor`,
  `s4e9_plug_s5e1_prefactor`, `s4e9_plug_xiTilde_prefactor`, `nonMarkovianTermA`,
  `nonMarkovianTermB`, `nonMarkovianTermB_swap`, `nonMarkovian_relabel_eq`,
  `nonMarkovian_relabel_eq_xi1`, `nonMarkovian_equation_S5E2`
- `nonMarkovianKernel_rescale`, `oscillatoryCosIntegral`, `oscillatoryCosIntegral_eq_sin_div`,
  `oscillatoryCosIntegral_integral_eq_sin_div`, `oscillatoryCosIntegral_theta_sub`,
  `tendsto_oscillatoryCosIntegral_markovian_interval`, `tendsto_oscillatoryCosIntegral_markovian`,
  `tendsto_wtKinetic_eight_pi_markovian`, `exists_wtKinetic_eight_pi_markovian_witness`

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 3.3 (lines 2109–2395).
- Statement notes (`arXiv:2605.02540v1`): line 2115 prints `(k_1, k_2, \dots, k_L; \xi_1, \xi_2,
  \dots, \xi_M; t)` where `(k_1, k_2; \xi_1, \xi_2; t)` is meant; `\label{S4E9}` (line 2184)
  divides `\label{S4E8}`'s `ε / (2π)³` by `i (2π)^{3/2}` to obtain `ε / (i (2π)^{9/2})`, which
  cancels `(2π)^{9/2}` against `\label{S5E1}`'s `2 (2π)^{9/2} ε / i` to give `4 ε²` in
  `\label{S5E2}` (whereas `prop3_2_xiTilde`'s `2 (2π)^{3/2} ε / i` leaves `(2π)⁻³`, recorded in
  `s4e9_plug_xiTilde_prefactor`).
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology

/-! ### Four-wave resonance mismatch and Duhamel representation -/

section DuhamelRepresentation

/-- Four-wave frequency mismatch `Ω(k₁, k₂; ξ₁, ξ₂) = ‖k₁‖² + ‖k₂‖² - ‖ξ₁‖² - ‖ξ₂‖²`. -/
noncomputable def resonanceFreq (k₁ k₂ ξ₁ ξ₂ : Vec3) : ℝ :=
  ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 - ‖ξ₁‖ ^ 2 - ‖ξ₂‖ ^ 2

/-- Unfolding lemma for `resonanceFreq`. -/
theorem resonanceFreq_def (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    resonanceFreq k₁ k₂ ξ₁ ξ₂ = ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 - ‖ξ₁‖ ^ 2 - ‖ξ₂‖ ^ 2 := by rw [resonanceFreq]

@[simp, grind =]
theorem resonanceFreq_apply (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    resonanceFreq k₁ k₂ ξ₁ ξ₂ = ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 - ‖ξ₁‖ ^ 2 - ‖ξ₂‖ ^ 2 := by rw [resonanceFreq]

/-- Swapping `(k₁, k₂) ↔ (ξ₁, ξ₂)` negates `resonanceFreq`. -/
theorem resonanceFreq_swap (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    resonanceFreq ξ₁ ξ₂ k₁ k₂ = -resonanceFreq k₁ k₂ ξ₁ ξ₂ := by
  rw [resonanceFreq_def, resonanceFreq_def]; ring

/-- `resonanceFreq` is symmetric in `(k₁, k₂)`. -/
theorem resonanceFreq_symm_left (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    resonanceFreq k₂ k₁ ξ₁ ξ₂ = resonanceFreq k₁ k₂ ξ₁ ξ₂ := by
  rw [resonanceFreq_def, resonanceFreq_def]; ring

/-- `resonanceFreq` is symmetric in `(ξ₁, ξ₂)`. -/
theorem resonanceFreq_symm_right (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    resonanceFreq k₁ k₂ ξ₂ ξ₁ = resonanceFreq k₁ k₂ ξ₁ ξ₂ := by
  rw [resonanceFreq_def, resonanceFreq_def]; ring

/-- The `(2, 2)` Fourier dispersion factor `(1 / 2) (-(‖k₁‖² + ‖k₂‖²) + (‖ξ₁‖² + ‖ξ₂‖²))`
equals `-(1 / 2) * resonanceFreq k₁ k₂ ξ₁ ξ₂`. -/
theorem dispersion_two_eq_neg_half_resonanceFreq (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    (1 / 2 : ℝ) * (-(‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) + (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2)) =
      -(1 / 2 : ℝ) * resonanceFreq k₁ k₂ ξ₁ ξ₂ := by rw [resonanceFreq_def]; ring

/-- `Fin 2`-summed `(2, 2)` dispersion factor matching `-(1 / 2) * resonanceFreq`. -/
theorem dispersion_fin2_eq_neg_half_resonanceFreq (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    (1 / 2 : ℝ) * (-(∑ j : Fin 2, ‖![k₁, k₂] j‖ ^ 2) + (∑ ℓ : Fin 2, ‖![ξ₁, ξ₂] ℓ‖ ^ 2)) =
      -(1 / 2 : ℝ) * resonanceFreq k₁ k₂ ξ₁ ξ₂ := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, resonanceFreq_apply]; ring

/-- The Duhamel integral `Δ(k₁, k₂; ξ₁, ξ₂; t)`:
`∫_0^t exp(i (t - s) / 2 · (‖k₁‖² + ‖k₂‖² - ‖ξ₁‖² - ‖ξ₂‖²)) · (-K[n(·, s)]) ds`. -/
noncomputable def duhamelDelta (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t,
    Complex.exp (Complex.I * (((t - s) / 2 * resonanceFreq k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ)) *
      (-(wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℂ))

/-- Unfolding lemma for `duhamelDelta`. -/
theorem duhamelDelta_def (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) (t : ℝ) :
    duhamelDelta n k₁ k₂ ξ₁ ξ₂ t =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (((t - s) / 2 * resonanceFreq k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ)) *
          (-(wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℂ)) := by rw [duhamelDelta]

/-- Initial condition `Δ(k₁, k₂; ξ₁, ξ₂; 0) = 0`. -/
@[simp]
theorem duhamelDelta_zero (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    duhamelDelta n k₁ k₂ ξ₁ ξ₂ 0 = 0 := by rw [duhamelDelta_def, intervalIntegral.integral_same]

private lemma wtCollisionKernel_ofReal_cast (m : Vec3 → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel (fun k ↦ (m k : ℂ)) k₁ k₂ ξ₁ ξ₂ =
      ((wtCollisionKernel m k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) := by
  simp only [wtCollisionKernel_def]; push_cast; rfl

/-- **Duhamel ODE derivative**:
for any density `n` whose collision polynomial `s ↦ K[n(·, s)]` is continuous in time,
`∂_t Δ(t) = i (Ω / 2) Δ(t) - K[n(·, t)]`. -/
theorem hasDerivAt_duhamelDelta {n : Vec3 → ℝ → ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3} {t : ℝ}
    (hcont : Continuous (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂)) :
    HasDerivAt (duhamelDelta n k₁ k₂ ξ₁ ξ₂)
      (Complex.I * ((resonanceFreq k₁ k₂ ξ₁ ξ₂ / 2 : ℝ) : ℂ) * duhamelDelta n k₁ k₂ ξ₁ ξ₂ t +
        (-(wtCollisionKernel (fun k ↦ n k t) k₁ k₂ ξ₁ ξ₂ : ℂ))) t := by
  set Ω := resonanceFreq k₁ k₂ ξ₁ ξ₂
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-(Complex.I * ((s / 2 * Ω : ℝ) : ℂ))) *
    (-(wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℂ))
  have hfactor : ∀ r : ℝ, duhamelDelta n k₁ k₂ ξ₁ ξ₂ r =
      Complex.exp (Complex.I * ((r / 2 * Ω : ℝ) : ℂ)) * ∫ s in (0 : ℝ)..r, g s := fun r ↦ by
    rw [duhamelDelta_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hg_cont : Continuous g := by
    have hcont' : Continuous (fun s ↦ -((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hcont).neg
    have hK_cont : Continuous (fun s ↦ -(wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℂ)) :=
      hcont'.congr fun s ↦ by rw [← wtCollisionKernel_ofReal_cast]
    exact (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_id.div_const 2).mul
        continuous_const))).neg)).mul hK_cont
  have hint_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hexp_deriv : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ((r / 2 * Ω : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t / 2 * Ω : ℝ) : ℂ)) * (Complex.I * ((Ω / 2 : ℝ) : ℂ))) t := by
    have hreal : HasDerivAt (fun r : ℝ ↦ r / 2 * Ω) (Ω / 2) t := by
      simpa [one_div, mul_comm, div_eq_mul_inv] using
        ((hasDerivAt_id t).div_const 2).mul_const Ω
    simpa [mul_comm] using (hreal.ofReal_comp.const_mul Complex.I).cexp
  rw [funext hfactor]
  convert hexp_deriv.mul hint_deriv using 1
  simp only [g]
  have hcancel : Complex.exp (Complex.I * ((t / 2 * Ω : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((t / 2 * Ω : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(wtCollisionKernel (fun k ↦ n k t) k₁ k₂ ξ₁ ξ₂ : ℂ)) * hcancel.symm

/-- Explicit `deriv` form of `hasDerivAt_duhamelDelta` with unpacked cubic polynomial. -/
theorem deriv_duhamelDelta {n : Vec3 → ℝ → ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3} {t : ℝ}
    (hcont : Continuous (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂)) :
    deriv (duhamelDelta n k₁ k₂ ξ₁ ξ₂) t =
      Complex.I * ((resonanceFreq k₁ k₂ ξ₁ ξ₂ / 2 : ℝ) : ℂ) * duhamelDelta n k₁ k₂ ξ₁ ξ₂ t +
        ((n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) -
          (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t : ℝ) : ℂ) := by
  rw [(hasDerivAt_duhamelDelta hcont).deriv, wtCollisionKernel_ofReal_cast, wtCollisionKernel_def]
  push_cast; ring

/-- Unit-prefactor Schrödinger ODE `i ∂_t (Δ / i) = -(1/2) Ω (Δ / i) - K[n]`. -/
theorem inv_I_mul_duhamelDelta_ode {n : Vec3 → ℝ → ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3} {t : ℝ}
    (hcont : Continuous (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂)) :
    Complex.I * deriv (fun s ↦ Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ s) t =
      -(1 / 2 : ℂ) * (resonanceFreq k₁ k₂ ξ₁ ξ₂ : ℂ) *
          (Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ t) +
        ((n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) -
          (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t : ℝ) : ℂ) := by
  rw [((hasDerivAt_duhamelDelta hcont).const_mul Complex.I⁻¹).deriv,
    wtCollisionKernel_ofReal_cast, wtCollisionKernel_def]
  have hI : Complex.I * Complex.I⁻¹ = 1 := mul_inv_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * (Complex.I⁻¹ * (Complex.I * ((resonanceFreq k₁ k₂ ξ₁ ξ₂ / 2 : ℝ) : ℂ) *
        duhamelDelta n k₁ k₂ ξ₁ ξ₂ t + -(((n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t -
          n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) : ℝ) : ℂ)))
      = (Complex.I * Complex.I) * ((resonanceFreq k₁ k₂ ξ₁ ξ₂ / 2 : ℝ) : ℂ) *
          (Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ t) +
        (Complex.I * Complex.I⁻¹) * (-(((n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t -
          n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) : ℝ) : ℂ)) := by ring
    _ = -(1 / 2 : ℂ) * (resonanceFreq k₁ k₂ ξ₁ ξ₂ : ℂ) *
          (Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ t) +
        ((n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) -
          (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t : ℝ) : ℂ) := by
        rw [Complex.I_mul_I, hI]; push_cast; ring

/-- Off-Dirac amplitude `(2 (2π)^{9/2} ε / i) Δ(k₁, k₂; ξ₁, ξ₂; t)` of `Ĝ_{2,2}`. -/
noncomputable def g22DuhamelAmp (ε : ℝ) (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) (t : ℝ) : ℂ :=
  (((2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) * ε : ℝ) : ℂ) / Complex.I) *
    duhamelDelta n k₁ k₂ ξ₁ ξ₂ t

/-- Unfolding lemma for `g22DuhamelAmp`. -/
theorem g22DuhamelAmp_def (ε : ℝ) (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) (t : ℝ) :
    g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂ t =
      (((2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) * ε : ℝ) : ℂ) / Complex.I) *
        duhamelDelta n k₁ k₂ ξ₁ ξ₂ t := by rw [g22DuhamelAmp]

/-- Initial condition `g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂ 0 = 0`. -/
@[simp]
theorem g22DuhamelAmp_zero (ε : ℝ) (n : Vec3 → ℝ → ℝ) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂ 0 = 0 := by simp [g22DuhamelAmp_def]

/-- **Schrödinger-form Duhamel ODE for `Ĝ_{2,2}`**:
`i ∂_t g22DuhamelAmp = -(1/2) Ω · g22DuhamelAmp`
`+ 2 ε (2π)^{9/2} [n₁ n₂ (n₃ + n₄) - (n₁ + n₂) n₃ n₄]`. -/
theorem g22DuhamelAmp_ode {ε : ℝ} {n : Vec3 → ℝ → ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3} {t : ℝ}
    (hcont : Continuous (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂)) :
    Complex.I * deriv (g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂) t =
      -(1 / 2 : ℂ) * (resonanceFreq k₁ k₂ ξ₁ ξ₂ : ℂ) * g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂ t +
        ((2 * ε * (2 * Real.pi) ^ ((9 : ℝ) / 2) *
          (n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) -
            (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t) : ℝ) : ℂ) := by
  set a : ℂ := ((2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) * ε : ℝ) : ℂ)
  have hfun : g22DuhamelAmp ε n k₁ k₂ ξ₁ ξ₂ =
      fun s ↦ a * (Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ s) := by
    ext s; rw [g22DuhamelAmp_def]; ring
  have hd : HasDerivAt (fun s ↦ Complex.I⁻¹ * duhamelDelta n k₁ k₂ ξ₁ ξ₂ s) _ t :=
    (hasDerivAt_duhamelDelta hcont).const_mul Complex.I⁻¹
  rw [hfun, (hd.const_mul a).deriv, ← hd.deriv]
  linear_combination a * inv_I_mul_duhamelDelta_ode hcont + (by dsimp [a]; push_cast; ring :
    a * ((n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) - (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t : ℝ) : ℂ) =
      ((2 * ε * (2 * Real.pi) ^ ((9 : ℝ) / 2) *
        (n k₁ t * n k₂ t * (n ξ₁ t + n ξ₂ t) -
          (n k₁ t + n k₂ t) * n ξ₁ t * n ξ₂ t) : ℝ) : ℂ))

/-- **Exact cosine recombination identity**:
for any time-integrable cubic collision polynomial `s ↦ K[n(·, s)](k₁, k₂; ξ₁, ξ₂)` on `[0, t]`,
`Δ(ξ₁, ξ₂; k₁, k₂; t) - Δ(k₁, k₂; ξ₁, ξ₂; t)
  = 2 ∫_0^t cos(((t - s)/2) Ω(k₁, k₂; ξ₁, ξ₂)) K[n(·, s)](k₁, k₂; ξ₁, ξ₂) ds`. -/
theorem duhamelDelta_sub_swap {n : Vec3 → ℝ → ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3} {t : ℝ}
    (hK : IntervalIntegrable
      (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂) volume 0 t) :
    duhamelDelta n ξ₁ ξ₂ k₁ k₂ t - duhamelDelta n k₁ k₂ ξ₁ ξ₂ t =
      2 * ((∫ s in (0 : ℝ)..t,
        Real.cos ((t - s) / 2 * resonanceFreq k₁ k₂ ξ₁ ξ₂) *
          wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) := by
  set Ω := resonanceFreq k₁ k₂ ξ₁ ξ₂
  have hc : IntervalIntegrable
      (fun s ↦ ((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ)) volume 0 t :=
    ⟨Complex.ofRealCLM.integrable_comp hK.1, Complex.ofRealCLM.integrable_comp hK.2⟩
  have hKc : IntervalIntegrable
      (fun s ↦ wtCollisionKernel (fun k ↦ (n k s : ℂ)) k₁ k₂ ξ₁ ξ₂) volume 0 t :=
    hc.congr fun s _ ↦ (wtCollisionKernel_ofReal_cast _ _ _ _ _).symm
  have hint := hKc.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦
    Complex.exp (Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ))).continuousOn
  have hint' := hKc.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦
    Complex.exp (-(Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ)))).continuousOn
  rw [duhamelDelta_def, duhamelDelta_def]
  have h1 : (∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (((t - s) / 2 * resonanceFreq ξ₁ ξ₂ k₁ k₂ : ℝ) : ℂ)) *
          (-(wtCollisionKernel (fun k ↦ (n k s : ℂ)) ξ₁ ξ₂ k₁ k₂))) =
      ∫ s in (0 : ℝ)..t, Complex.exp (-(Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ))) *
        wtCollisionKernel (fun k ↦ (n k s : ℂ)) k₁ k₂ ξ₁ ξ₂ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [resonanceFreq_swap, wtCollisionKernel_swap]; dsimp only [Ω]
    have hexp : Complex.exp (Complex.I * (((t - s) / 2 * -Ω : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ))) := by congr 1; push_cast; ring
    rw [hexp]; ring
  have h2 : (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ)) *
        (-(wtCollisionKernel (fun k ↦ (n k s : ℂ)) k₁ k₂ ξ₁ ξ₂))) =
      -(∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (((t - s) / 2 * Ω : ℝ) : ℂ)) *
        wtCollisionKernel (fun k ↦ (n k s : ℂ)) k₁ k₂ ξ₁ ξ₂) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [h1, h2, sub_neg_eq_add, ← intervalIntegral.integral_add hint' hint,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  set θ : ℝ := (t - s) / 2 * Ω
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) + Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos, show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring,
      show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
    ring
  rw [wtCollisionKernel_ofReal_cast]
  calc
    Complex.exp (-(Complex.I * (θ : ℂ))) *
          ((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) +
        Complex.exp (Complex.I * (θ : ℂ)) *
          ((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ)
      = (Complex.exp (-(Complex.I * (θ : ℂ))) + Complex.exp (Complex.I * (θ : ℂ))) *
          ((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) := by ring
    _ = 2 * (Real.cos θ : ℂ) *
          ((wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) := by rw [← hcos]
    _ = 2 * ((Real.cos θ * wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ ξ₂ : ℝ) : ℂ) := by
        push_cast; ring

end DuhamelRepresentation

/-! ### Non-Markovian equation via variable exchange and relabeling -/

section NonMarkovianDerivation

local instance instIsAddHaarMeasure_vec3_nonMarkovian :
    (volume : Measure Vec3).IsAddHaarMeasure := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]; infer_instance

/-- First Dirac momentum-conservation coincidence `k₁ + k̄₂ - (ξ₁ + k̄₂ - ξ̄₂) - ξ̄₂ = k₁ - ξ₁`. -/
theorem s4e8_momentum_coincidence_first (k₁ ξ₁ kbar₂ xibar₂ : Vec3) :
    k₁ + kbar₂ - (ξ₁ + kbar₂ - xibar₂) - xibar₂ = k₁ - ξ₁ := by abel

/-- Second Dirac momentum-conservation coincidence `(k₁ - k̄₂ + ξ̄₂) + k̄₂ - ξ₁ - ξ̄₂ = k₁ - ξ₁`. -/
theorem s4e8_momentum_coincidence_second (k₁ ξ₁ kbar₂ xibar₂ : Vec3) :
    (k₁ - kbar₂ + xibar₂) + kbar₂ - ξ₁ - xibar₂ = k₁ - ξ₁ := by abel

private lemma two_pi_cube_mul_three_halves :
    (((2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) := by
  exact_mod_cast (show (2 * Real.pi) ^ (3 : ℕ) * (2 * Real.pi) ^ ((3 : ℝ) / 2) =
      (2 * Real.pi) ^ ((9 : ℝ) / 2) by
    rw [← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_add (by positivity)]; norm_num)

/-- Dividing `ε / (2π)³` by `i (2π)^{3/2}` yields `ε / (i (2π)^{9/2})`. -/
theorem s4e8_to_s4e9_prefactor (ε : ℝ) :
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) /
        (Complex.I * (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) =
      (ε : ℂ) / (Complex.I * (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_div, div_div, mul_left_comm _ Complex.I _, two_pi_cube_mul_three_halves]

/-- Prefactor cancellation `(ε / (i (2π)^{9/2})) * (2 (2π)^{9/2} ε / i) = -2 ε²`. -/
theorem s4e9_plug_s5e1_prefactor (ε : ℝ) :
    ((ε : ℂ) / (Complex.I * (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ))) *
        (((2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) * ε : ℝ) : ℂ) / Complex.I) =
      -(2 * (ε : ℂ) ^ 2) := by
  have h92_ne : (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _).ne'
  push_cast; field_simp [h92_ne, Complex.I_ne_zero]
  rw [show Complex.I ^ 2 = -1 by rw [sq, Complex.I_mul_I]]; ring

/-- Companion prefactor product using `prop3_2_xiTilde`'s amplitude
`2 (2π)^{3/2} ε / i`, retaining `(2π)⁻³` and yielding `-2 ε² / (2π)³`. -/
theorem s4e9_plug_xiTilde_prefactor (ε : ℝ) :
    ((ε : ℂ) / (Complex.I * (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ))) *
        (((2 * (2 * Real.pi) ^ ((3 : ℝ) / 2) * ε : ℝ) : ℂ) / Complex.I) =
      -(2 * (ε : ℂ) ^ 2 / ((2 * Real.pi) ^ (3 : ℕ) : ℂ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h3_ne : (((2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 3 h2pi_pos.ne')
  have h32_ne : (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos h2pi_pos _).ne'
  rw [← two_pi_cube_mul_three_halves]; push_cast
  field_simp [h3_ne, h32_ne, Complex.I_ne_zero]
  rw [show Complex.I ^ 2 = -1 by rw [sq, Complex.I_mul_I]]; ring

/-- First integral term after integrating out `η` against `δ(η + k̄₂ - ξ̄₂ - k₁)`:
`∫ dk̄₂ ∫ dξ̄₂ D(k₁ + ξ̄₂ - k̄₂, k̄₂; k₁, ξ̄₂)`. -/
noncomputable def nonMarkovianTermA (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) : ℂ :=
  ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D (k₁ + xibar₂ - kbar₂) kbar₂ k₁ xibar₂

/-- Unfolding lemma for `nonMarkovianTermA`. -/
theorem nonMarkovianTermA_def (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) :
    nonMarkovianTermA D k₁ =
      ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D (k₁ + xibar₂ - kbar₂) kbar₂ k₁ xibar₂ := by
  rw [nonMarkovianTermA]

@[simp, grind =]
theorem nonMarkovianTermA_apply (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) :
    nonMarkovianTermA D k₁ =
      ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D (k₁ + xibar₂ - kbar₂) kbar₂ k₁ xibar₂ := by
  rw [nonMarkovianTermA]

/-- Second integral term after integrating out `η` against `δ(η + ξ̄₂ - k₁ - k̄₂)`:
`∫ dk̄₂ ∫ dξ̄₂ D(k₁, k̄₂; k₁ + k̄₂ - ξ̄₂, ξ̄₂)`. -/
noncomputable def nonMarkovianTermB (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) : ℂ :=
  ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D k₁ kbar₂ (k₁ + kbar₂ - xibar₂) xibar₂

/-- Unfolding lemma for `nonMarkovianTermB`. -/
theorem nonMarkovianTermB_def (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) :
    nonMarkovianTermB D k₁ =
      ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D k₁ kbar₂ (k₁ + kbar₂ - xibar₂) xibar₂ := by
  rw [nonMarkovianTermB]

@[simp, grind =]
theorem nonMarkovianTermB_apply (D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ : Vec3) :
    nonMarkovianTermB D k₁ =
      ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3, D k₁ kbar₂ (k₁ + kbar₂ - xibar₂) xibar₂ := by
  rw [nonMarkovianTermB]

private lemma integral_iterated_sub {f g : Vec3 → Vec3 → ℂ}
    (hf : Integrable (fun p : Vec3 × Vec3 ↦ f p.1 p.2) (volume.prod volume))
    (hg : Integrable (fun p : Vec3 × Vec3 ↦ g p.1 p.2) (volume.prod volume)) :
    (∫ x : Vec3, ∫ y : Vec3, f x y) - (∫ x : Vec3, ∫ y : Vec3, g x y) =
      ∫ x : Vec3, ∫ y : Vec3, (f x y - g x y) := by
  rw [← MeasureTheory.integral_sub hf.integral_prod_left hg.integral_prod_left]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with x hfx hgx
  exact (MeasureTheory.integral_sub hfx hgx).symm

/-- **Intermediate variable exchange `ξ̄₂ ↔ k̄₂` in Term B**:
aligns the second Dirac constraint `η = k₁ + k̄₂ - ξ̄₂` with the first `η = k₁ + ξ̄₂ - k̄₂`. -/
theorem nonMarkovianTermB_swap {D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ} {k₁ : Vec3}
    (hA : Integrable (fun p : Vec3 × Vec3 ↦ D (k₁ + p.2 - p.1) p.1 k₁ p.2))
    (hB : Integrable (fun p : Vec3 × Vec3 ↦ D k₁ p.1 (k₁ + p.1 - p.2) p.2)) :
    nonMarkovianTermA D k₁ - nonMarkovianTermB D k₁ =
      ∫ kbar₂ : Vec3, ∫ xibar₂ : Vec3,
        (D (k₁ + xibar₂ - kbar₂) kbar₂ k₁ xibar₂ -
          D k₁ xibar₂ (k₁ + xibar₂ - kbar₂) kbar₂) := by
  have hAp : Integrable (fun p : Vec3 × Vec3 ↦ D (k₁ + p.2 - p.1) p.1 k₁ p.2)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hBp : Integrable (fun p : Vec3 × Vec3 ↦ D k₁ p.1 (k₁ + p.1 - p.2) p.2)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hswapB : nonMarkovianTermB D k₁ =
      ∫ xibar₂ : Vec3, ∫ kbar₂ : Vec3, D k₁ kbar₂ (k₁ + kbar₂ - xibar₂) xibar₂ := by
    rw [nonMarkovianTermB_def]; exact MeasureTheory.integral_integral_swap hBp
  rw [nonMarkovianTermA_def, hswapB]
  exact integral_iterated_sub hAp hBp.swap

/-- **Variable exchange and relabeling `(ξ̄₂, η, k̄₂) ↦ (k₂, ξ₁, ξ₂)` in `(k₂, ξ₂)` variables**:
transforms `2 ε² (Term A - Term B)` into
`2 ε² ∫ dk₂ ∫ dξ₂ (D(k₁ + k₂ - ξ₂, ξ₂; k₁, k₂) - D(k₁, k₂; k₁ + k₂ - ξ₂, ξ₂))`. -/
theorem nonMarkovian_relabel_eq (ε : ℝ) {D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ} {k₁ : Vec3}
    (hA : Integrable (fun p : Vec3 × Vec3 ↦ D (k₁ + p.2 - p.1) p.1 k₁ p.2))
    (hB : Integrable (fun p : Vec3 × Vec3 ↦ D k₁ p.1 (k₁ + p.1 - p.2) p.2)) :
    2 * (ε : ℂ) ^ 2 * (nonMarkovianTermA D k₁ - nonMarkovianTermB D k₁) =
      2 * (ε : ℂ) ^ 2 * ∫ k₂ : Vec3, ∫ ξ₂ : Vec3,
        (D (k₁ + k₂ - ξ₂) ξ₂ k₁ k₂ - D k₁ k₂ (k₁ + k₂ - ξ₂) ξ₂) := by
  congr 1
  have hAp : Integrable (fun p : Vec3 × Vec3 ↦ D (k₁ + p.2 - p.1) p.1 k₁ p.2)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hBp : Integrable (fun p : Vec3 × Vec3 ↦ D k₁ p.1 (k₁ + p.1 - p.2) p.2)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hswapA : nonMarkovianTermA D k₁ =
      ∫ xibar₂ : Vec3, ∫ kbar₂ : Vec3, D (k₁ + xibar₂ - kbar₂) kbar₂ k₁ xibar₂ := by
    rw [nonMarkovianTermA_def]; exact MeasureTheory.integral_integral_swap hAp
  rw [hswapA, nonMarkovianTermB_def]
  exact integral_iterated_sub hAp.swap hBp

/-- **Variable exchange and relabeling in `(k₂, ξ₁)` variables (`ξ₂ = k₁ + k₂ - ξ₁`)**:
shifting `ξ₂ ↦ k₁ + k₂ - ξ₁` by Haar invariance on `Vec3` rewrites
`nonMarkovian_relabel_eq` on `{ξ₁ + ξ₂ = k₁ + k₂}`. -/
theorem nonMarkovian_relabel_eq_xi1 (ε : ℝ) {D : Vec3 → Vec3 → Vec3 → Vec3 → ℂ} {k₁ : Vec3}
    (hA : Integrable (fun p : Vec3 × Vec3 ↦ D (k₁ + p.2 - p.1) p.1 k₁ p.2))
    (hB : Integrable (fun p : Vec3 × Vec3 ↦ D k₁ p.1 (k₁ + p.1 - p.2) p.2)) :
    2 * (ε : ℂ) ^ 2 * (nonMarkovianTermA D k₁ - nonMarkovianTermB D k₁) =
      2 * (ε : ℂ) ^ 2 * ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        (D ξ₁ (k₁ + k₂ - ξ₁) k₁ k₂ - D k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) := by
  rw [nonMarkovian_relabel_eq ε hA hB]; congr 1
  refine MeasureTheory.integral_congr_ae (.of_forall fun k₂ ↦ ?_); dsimp only
  let f : Vec3 → ℂ := fun ξ₁ ↦ D ξ₁ (k₁ + k₂ - ξ₁) k₁ k₂ - D k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)
  refine Eq.trans ?_ (MeasureTheory.integral_sub_left_eq_self f (volume : Measure Vec3) (k₁ + k₂))
  exact MeasureTheory.integral_congr_ae (.of_forall fun ξ₂ ↦ by
    dsimp only [f]; rw [show k₁ + k₂ - (k₁ + k₂ - ξ₂) = ξ₂ by abel])

/-- **Deduction of the non-Markovian kinetic equation**:
substituting `D = duhamelDelta n · · · · t` into `2 ε² (Term A - Term B)` and combining
`nonMarkovian_relabel_eq_xi1` with `duhamelDelta_sub_swap` yields the double-momentum and time
integral form. -/
theorem nonMarkovian_equation_S5E2 (ε : ℝ) {n : Vec3 → ℝ → ℝ} {k₁ : Vec3} {t : ℝ}
    (hA : Integrable (fun p : Vec3 × Vec3 ↦ duhamelDelta n (k₁ + p.2 - p.1) p.1 k₁ p.2 t))
    (hB : Integrable (fun p : Vec3 × Vec3 ↦ duhamelDelta n k₁ p.1 (k₁ + p.1 - p.2) p.2 t))
    (hK : ∀ k₂ ξ₁ : Vec3, IntervalIntegrable
      (fun s ↦ wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) volume 0 t) :
    2 * (ε : ℂ) ^ 2 *
        (nonMarkovianTermA (fun a b c d ↦ duhamelDelta n a b c d t) k₁ -
          nonMarkovianTermB (fun a b c d ↦ duhamelDelta n a b c d t) k₁) =
      ((4 * ε ^ 2 * ∫ k₂ : Vec3, ∫ ξ₁ : Vec3, ∫ s in (0 : ℝ)..t,
        Real.cos ((t - s) / 2 * resonanceFreq k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) *
          wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) : ℝ) : ℂ) := by
  rw [nonMarkovian_relabel_eq_xi1 ε hA hB]
  let F : Vec3 → Vec3 → ℝ := fun k₂ ξ₁ ↦ ∫ s in (0 : ℝ)..t,
    Real.cos ((t - s) / 2 * resonanceFreq k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) *
      wtCollisionKernel (fun k ↦ n k s) k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)
  have hinner : ∀ k₂ : Vec3, (∫ ξ₁ : Vec3,
      (duhamelDelta n ξ₁ (k₁ + k₂ - ξ₁) k₁ k₂ t -
        duhamelDelta n k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) t)) =
      (2 : ℂ) * ((∫ ξ₁ : Vec3, F k₂ ξ₁ : ℝ) : ℂ) := fun k₂ ↦ by
    simp_rw [fun ξ₁ ↦ duhamelDelta_sub_swap (hK k₂ ξ₁)]
    rw [MeasureTheory.integral_const_mul]; congr 1; exact integral_ofReal
  simp_rw [hinner]; rw [MeasureTheory.integral_const_mul]
  have houter : (∫ k₂ : Vec3, ((∫ ξ₁ : Vec3, F k₂ ξ₁ : ℝ) : ℂ)) =
      ((∫ k₂ : Vec3, ∫ ξ₁ : Vec3, F k₂ ξ₁ : ℝ) : ℂ) := integral_ofReal
  rw [houter]; push_cast; ring

end NonMarkovianDerivation

/-! ### Kinetic time rescaling and full-line Dirichlet Markovian limit -/

section DirichletMarkovianLimit

/-- **Kinetic time rescaling of the non-Markovian memory integral**:
under `τ = ε² t` and `σ = ε² s` (`ε > 0`),
`∫_0^{τ / ε²} cos(((τ / ε² - s) / 2) Ω) N(ε² s) ds`
`= ∫_0^τ ε⁻² cos(((τ - σ) / (2 ε²)) Ω) N(σ) dσ`. -/
theorem nonMarkovianKernel_rescale {ε τ Ω : ℝ} (hε : 0 < ε) (N : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..(τ / ε ^ 2), Real.cos ((τ / ε ^ 2 - s) / 2 * Ω) * N (ε ^ 2 * s)) =
      ∫ σ in (0 : ℝ)..τ, (1 / ε ^ 2) * Real.cos ((τ - σ) / (2 * ε ^ 2) * Ω) * N σ := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun σ ↦ (1 / ε ^ 2) * Real.cos ((τ - σ) / (2 * ε ^ 2) * Ω) * N σ) hε2 (a := 0) (b := τ / ε ^ 2)
  rw [mul_zero, mul_div_cancel₀ _ hε2] at hsub
  have hsub2 := congrArg (fun x ↦ ε ^ 2 * x) hsub
  simp only [smul_eq_mul] at hsub2
  rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, ← intervalIntegral.integral_const_mul] at hsub2
  rw [← hsub2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show (τ - ε ^ 2 * s) / (2 * ε ^ 2) * Ω = (τ / ε ^ 2 - s) / 2 * Ω by field_simp [hε2]]
  field_simp [hε2]

/-- The oscillatory cosine kernel `K_{τ, ε}(Ω) = ∫_0^τ ε⁻² cos((τ - σ) Ω / (2 ε²)) dσ`. -/
noncomputable def oscillatoryCosIntegral (τ ε Ω : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..τ, (1 / ε ^ 2) * Real.cos ((τ - σ) * Ω / (2 * ε ^ 2))

/-- Unfolding lemma for `oscillatoryCosIntegral`. -/
theorem oscillatoryCosIntegral_def (τ ε Ω : ℝ) :
    oscillatoryCosIntegral τ ε Ω =
      ∫ σ in (0 : ℝ)..τ, (1 / ε ^ 2) * Real.cos ((τ - σ) * Ω / (2 * ε ^ 2)) := by
  rw [oscillatoryCosIntegral]

@[simp, grind =]
theorem oscillatoryCosIntegral_apply (τ ε Ω : ℝ) :
    oscillatoryCosIntegral τ ε Ω =
      ∫ σ in (0 : ℝ)..τ, (1 / ε ^ 2) * Real.cos ((τ - σ) * Ω / (2 * ε ^ 2)) := by
  rw [oscillatoryCosIntegral]

/-- Symmetry of the oscillatory time integral under `σ ↦ τ - σ`. -/
theorem oscillatoryCosIntegral_eq_forward (τ ε Ω : ℝ) :
    oscillatoryCosIntegral τ ε Ω =
      ∫ σ in (0 : ℝ)..τ, (1 / ε ^ 2) * Real.cos (σ * Ω / (2 * ε ^ 2)) := by
  rw [oscillatoryCosIntegral_def]
  have h := intervalIntegral.integral_comp_sub_left
    (fun u ↦ (1 / ε ^ 2) * Real.cos (u * Ω / (2 * ε ^ 2))) τ (a := (0 : ℝ)) (b := τ)
  simpa only [sub_self, sub_zero] using h

/-- **Exact evaluation of the oscillatory cosine integral**:
for `ε ≠ 0` and `Ω ≠ 0`, `oscillatoryCosIntegral τ ε Ω = (2 / Ω) sin(τ Ω / (2ε²))`. -/
theorem oscillatoryCosIntegral_eq_sin_div {τ ε Ω : ℝ} (hε : ε ≠ 0) (hΩ : Ω ≠ 0) :
    oscillatoryCosIntegral τ ε Ω = (2 / Ω) * Real.sin (τ * Ω / (2 * ε ^ 2)) := by
  rw [oscillatoryCosIntegral_eq_forward]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun u : ℝ ↦ (2 / Ω) * Real.sin (u * Ω / (2 * ε ^ 2)))
        ((1 / ε ^ 2) * Real.cos (σ * Ω / (2 * ε ^ 2))) σ := fun σ _ ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ u * Ω / (2 * ε ^ 2)) (Ω / (2 * ε ^ 2)) σ := by
      simpa using ((hasDerivAt_id σ).mul_const Ω).div_const (2 * ε ^ 2)
    have hmul := (HasDerivAt.sin hinner).const_mul (2 / Ω)
    rwa [show (2 / Ω) * (Real.cos (σ * Ω / (2 * ε ^ 2)) * (Ω / (2 * ε ^ 2))) =
      (1 / ε ^ 2) * Real.cos (σ * Ω / (2 * ε ^ 2)) by field_simp [hΩ, hε2]] at hmul
  have hcont : Continuous (fun σ : ℝ ↦ (1 / ε ^ 2) * Real.cos (σ * Ω / (2 * ε ^ 2))) := by fun_prop
  simpa [zero_mul, zero_div, Real.sin_zero, mul_zero, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)

/-- Exact value of `oscillatoryCosIntegral` at resonance `Ω = 0`: `τ / ε²`. -/
theorem oscillatoryCosIntegral_zero (τ ε : ℝ) : oscillatoryCosIntegral τ ε 0 = τ / ε ^ 2 := by
  simp [div_eq_mul_inv, mul_comm]

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff,
    show {x : ℝ | x ≠ 0}ᶜ = ({0} : Set ℝ) by ext x; simp]
  exact MeasureTheory.measure_singleton (0 : ℝ)

/-- Full-line sine-quotient integral identity for `ε ≠ 0`. -/
theorem oscillatoryCosIntegral_integral_eq_sin_div {τ ε : ℝ} (hε : ε ≠ 0) (ψ : ℝ → ℝ) :
    (∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω) =
      ∫ Ω : ℝ, ψ Ω * ((2 / Ω) * Real.sin (τ * Ω / (2 * ε ^ 2))) := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with Ω hΩ
  rw [oscillatoryCosIntegral_eq_sin_div hε hΩ]

/-- **Full-line `θ`-substitution identity**:
for any `τ > 0`, `ε ≠ 0`, and test function `ψ : ℝ → ℝ`, substituting `Ω = 2 ε² θ / τ` gives
`∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω = 2 * ∫ θ : ℝ, ψ (2 * ε² * θ / τ) * (sin θ / θ)`. -/
theorem oscillatoryCosIntegral_theta_sub {τ ε : ℝ} (hτ : 0 < τ) (hε : ε ≠ 0) (ψ : ℝ → ℝ) :
    (∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω) =
      2 * ∫ θ : ℝ, ψ (2 * ε ^ 2 * θ / τ) * (Real.sin θ / θ) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  set c : ℝ := 2 * ε ^ 2 / τ
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let f : ℝ → ℝ := fun Ω ↦ ψ Ω * oscillatoryCosIntegral τ ε Ω
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) f c (hR := hc_pos.le)
  rw [Module.finrank_self, pow_one, smul_eq_mul] at hscale
  have hmul : c * ∫ x : ℝ, f (c • x) = c * (c⁻¹ * ∫ y : ℝ, f y) :=
    congrArg (fun x ↦ c * x) hscale
  rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, ← MeasureTheory.integral_const_mul] at hmul
  rw [← hmul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with θ hθ
  dsimp only [f]
  rw [smul_eq_mul, oscillatoryCosIntegral_eq_sin_div hε (mul_ne_zero hc_ne hθ),
    show τ * (c * θ) / (2 * ε ^ 2) = θ by dsimp [c]; field_simp [hτ.ne', hε2_pos.ne'],
    show c * θ = 2 * ε ^ 2 * θ / τ by dsimp [c]; ring]
  have htau_ne : τ ≠ 0 := hτ.ne'
  have hε2_ne : ε ^ 2 ≠ 0 := hε2_pos.ne'
  dsimp [c]; field_simp [htau_ne, hε2_ne, hθ]

private theorem tendsto_symmetric_sinc_integral :
    Tendsto (fun R : ℝ ↦ ∫ θ in (-R)..R, Real.sin θ / θ) atTop (𝓝 Real.pi) := by
  have hae : ∀ a b : ℝ, (∫ θ in a..b, Real.sin θ / θ) = ∫ θ in a..b, Real.sinc θ := fun a b ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with θ hθ _
    exact (Real.sinc_of_ne_zero hθ).symm
  have heven : ∀ R : ℝ, (∫ θ in (-R)..R, Real.sin θ / θ) =
      2 * ∫ θ in (0 : ℝ)..R, Real.sinc θ := fun R ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ Real.sinc θ) := Real.continuous_sinc
    rw [hae (-R) R, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hcomp := intervalIntegral.integral_comp_neg (fun θ ↦ Real.sinc θ) (a := (0 : ℝ)) (b := R)
    have hsymm : (fun θ ↦ Real.sinc (-θ)) = fun θ ↦ Real.sinc θ := by
      ext θ; by_cases h0 : θ = 0
      · simp [h0]
      · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h0), Real.sinc_of_ne_zero h0,
          Real.sin_neg, neg_div_neg_eq]
    rw [hsymm, neg_zero] at hcomp; rw [← hcomp]; ring
  simp_rw [heven]
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    TauCeti.Contour.tendsto_integral_sinc_atTop.const_mul (2 : ℝ)

private theorem tendsto_integral_mul_sin_atTop {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    Tendsto (fun lam : ℝ ↦ ∫ Ω in (-M)..M, g Ω * Real.sin (lam * Ω)) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  let C : ℝ := max C₀ 0
  have hC_bound : ∀ Ω ∈ Set.uIcc (-M) M, |deriv g Ω| ≤ C := fun Ω hΩ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₀ Ω hΩ) (le_max_left _ _)
  have hbound : ∀ lam : ℝ, 0 < lam →
      |∫ Ω in (-M)..M, g Ω * Real.sin (lam * Ω)| ≤ (|g M| + |g (-M)| + 2 * M * C) / lam := by
    intro lam hlam
    have hlam_ne : lam ≠ 0 := hlam.ne'
    let v : ℝ → ℝ := fun Ω ↦ -(Real.cos (lam * Ω) / lam)
    have hu : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt g (deriv g Ω) Ω :=
      fun Ω _ ↦ (hg.differentiable (by norm_num) Ω).hasDerivAt
    have hv : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt v (Real.sin (lam * Ω)) Ω := fun Ω _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ lam * x) lam Ω := by
        simpa using (hasDerivAt_id Ω).const_mul lam
      have hdiv : HasDerivAt (fun x : ℝ ↦ -(Real.cos (lam * x) / lam))
          (-(-Real.sin (lam * Ω) * lam / lam)) Ω := (hlin.cos.div_const lam).neg
      rwa [show -(-Real.sin (lam * Ω) * lam / lam) = Real.sin (lam * Ω) by
        field_simp [hlam_ne]] at hdiv
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-M) M)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable (-M) M)]
    have h1 : |g M * v M - g (-M) * v (-M)| ≤ (|g M| + |g (-M)|) / lam := by
      have hcosM : |Real.cos (lam * M)| ≤ 1 := Real.abs_cos_le_one _
      have hcosN : |Real.cos (lam * (-M))| ≤ 1 := Real.abs_cos_le_one _
      calc |g M * v M - g (-M) * v (-M)|
        _ ≤ |g M * v M| + |g (-M) * v (-M)| := abs_sub _ _
        _ = |g M| * (|Real.cos (lam * M)| / lam) + |g (-M)| * (|Real.cos (lam * (-M))| / lam) := by
            simp [v, abs_mul, abs_div, abs_of_pos hlam]
        _ ≤ |g M| * (1 / lam) + |g (-M)| * (1 / lam) := by gcongr
        _ = (|g M| + |g (-M)|) / lam := by ring
    have h2 : |∫ Ω in (-M)..M, deriv g Ω * v Ω| ≤ (2 * M * C) / lam := by
      have hle : -M ≤ M := by linarith
      calc |∫ Ω in (-M)..M, deriv g Ω * v Ω|
        _ ≤ ∫ Ω in (-M)..M, |deriv g Ω * v Ω| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in (-M)..M, C / lam := by
            refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun Ω hΩ ↦ ?_
            · exact ((hg.continuous_deriv le_rfl).mul (((Real.continuous_cos.comp
                (continuous_const.mul continuous_id)).div_const lam).neg)).abs.intervalIntegrable
                (-M) M
            · have hΩ' : Ω ∈ Set.uIcc (-M) M := by rwa [Set.uIcc_of_le hle]
              have hcos : |Real.cos (lam * Ω)| ≤ 1 := Real.abs_cos_le_one _
              calc |deriv g Ω * v Ω| = |deriv g Ω| * (|Real.cos (lam * Ω)| / lam) := by
                    simp [v, abs_mul, abs_div, abs_of_pos hlam]
                _ ≤ C * (1 / lam) := by gcongr; exact hC_bound Ω hΩ'
                _ = C / lam := by ring
        _ = (2 * M * C) / lam := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hcomb : (|g M| + |g (-M)|) / lam + (2 * M * C) / lam =
        (|g M| + |g (-M)| + 2 * M * C) / lam := by ring
    linarith [abs_sub (g M * v M - g (-M) * v (-M)) (∫ Ω in (-M)..M, deriv g Ω * v Ω)]
  have hzero : Tendsto (fun lam : ℝ ↦ (|g M| + |g (-M)| + 2 * M * C) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  simpa [Real.norm_eq_abs] using hbound lam hlam

private lemma exists_c1_secant_of_contDiff_two {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ Ω : ℝ, ψ Ω = ψ 0 + Ω * g Ω := by
  let g : ℝ → ℝ := fun Ω ↦ ∫ t in (0 : ℝ)..1, deriv ψ (t * Ω)
  have hg_eq : ∀ Ω : ℝ, ψ Ω = ψ 0 + Ω * g Ω := fun Ω ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ψ (s * Ω)) (Ω * deriv ψ (t * Ω)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * Ω) Ω t := by
        simpa using (hasDerivAt_id t).mul_const Ω
      have h1 : HasDerivAt (fun s ↦ ψ (s * Ω)) (deriv ψ (t * Ω) * Ω) t :=
        ((hψ.differentiable (by norm_num) (t * Ω)).hasDerivAt).comp t hlin
      rwa [mul_comm] at h1
    have hcont : Continuous (fun t : ℝ ↦ Ω * deriv ψ (t * Ω)) :=
      continuous_const.mul ((hψ.continuous_deriv (by norm_num)).comp
        (continuous_id.mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc; linarith
  have hdψ : ContDiff ℝ 1 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp (hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2
  have hg_hasDeriv : ∀ Ω : ℝ,
      HasDerivAt g (∫ t in (0 : ℝ)..1, t * deriv (deriv ψ) (t * Ω)) Ω := fun Ω ↦ by
    have hcont_d2 : Continuous (fun p : ℝ × ℝ ↦ p.1 * deriv (deriv ψ) (p.1 * p.2)) :=
      continuous_fst.mul ((hdψ.continuous_deriv le_rfl).comp (continuous_fst.mul continuous_snd))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall Ω 1)).exists_bound_of_continuousOn
      hcont_d2.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t ↦ deriv ψ (t * x)) (F' := fun x t ↦ t * deriv (deriv ψ) (t * x))
      (bound := fun _ ↦ max C 0) (a := 0) (b := 1) (x₀ := Ω) (Metric.ball_mem_nhds Ω zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (hdψ.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
      ((hdψ.continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      ((continuous_id.mul ((hdψ.continuous_deriv le_rfl).comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun t ht x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact le_trans (hC (t, x) ⟨⟨ht.1.le, ht.2⟩, Metric.ball_subset_closedBall hx⟩)
          (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t _ x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ t * y) t x := by
          simpa using (hasDerivAt_id x).const_mul t
        have h1 : HasDerivAt (fun y ↦ deriv ψ (t * y)) (deriv (deriv ψ) (t * x) * t) x :=
          ((hdψ.differentiable (by norm_num) (t * x)).hasDerivAt).comp x hlin
        rwa [mul_comm] at h1)).2
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun Ω ↦ (hg_hasDeriv Ω).differentiableAt, ?_⟩, hg_eq⟩
  rw [show deriv g = fun Ω ↦ ∫ t in (0 : ℝ)..1, t * deriv (deriv ψ) (t * Ω) from
    funext fun Ω ↦ (hg_hasDeriv Ω).deriv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_snd.mul ((hdψ.continuous_deriv le_rfl).comp (continuous_snd.mul continuous_fst)))
    0 1

/-- **Compact-interval Markovian Dirichlet limit**:
for any `τ > 0`, `M > 0`, and `C²` test function `ψ : ℝ → ℝ`, as `ε → 0⁺`,
`∫_{-M}^M ψ(Ω) oscillatoryCosIntegral τ ε Ω dΩ → 2 π ψ(0)`. -/
theorem tendsto_oscillatoryCosIntegral_markovian_interval {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Tendsto (fun ε : ℝ ↦ ∫ Ω in (-M)..M, ψ Ω * oscillatoryCosIntegral τ ε Ω)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * ψ 0)) := by
  obtain ⟨g, hg_c1, hg_eq⟩ := exists_c1_secant_of_contDiff_two hψ
  have hlam_top : Tendsto (fun ε : ℝ ↦ τ / (2 * ε ^ 2)) (𝓝[>] 0) atTop := by
    have hc : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (2 * (0 : ℝ) ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hsq : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos (by norm_num) (pow_pos hε 2)
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hτ (tendsto_inv_nhdsGT_zero.comp hsq)
  have hterm1 : Tendsto (fun ε : ℝ ↦
      2 * ψ 0 * ∫ θ in (-(τ / (2 * ε ^ 2) * M))..(τ / (2 * ε ^ 2) * M), Real.sin θ / θ)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * ψ 0)) := by
    have hlim := (tendsto_symmetric_sinc_integral.comp
      (Filter.Tendsto.atTop_mul_const hM hlam_top)).const_mul (2 * ψ 0)
    rwa [show 2 * ψ 0 * Real.pi = 2 * Real.pi * ψ 0 by ring] at hlim
  have hterm2 : Tendsto (fun ε : ℝ ↦ 2 * ∫ Ω in (-M)..M, g Ω * Real.sin (τ / (2 * ε ^ 2) * Ω))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_integral_mul_sin_atTop hM hg_c1).comp hlam_top).const_mul (2 : ℝ)
  refine (by simpa using hterm1.add hterm2 : Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set lam : ℝ := τ / (2 * ε ^ 2)
  have hlam_ne : lam ≠ 0 := (by positivity : 0 < lam).ne'
  have hae : ∀ᵐ Ω ∂volume, Ω ∈ Set.uIoc (-M) M → ψ Ω * oscillatoryCosIntegral τ ε Ω =
      2 * ψ 0 * (Real.sin (lam * Ω) / Ω) + 2 * (g Ω * Real.sin (lam * Ω)) := by
    filter_upwards [ae_ne_zero_real] with Ω hΩ _
    rw [oscillatoryCosIntegral_eq_sin_div hε.ne' hΩ, hg_eq Ω,
      show τ * Ω / (2 * ε ^ 2) = lam * Ω by simp only [lam]; ring]
    field_simp [hΩ]
  rw [intervalIntegral.integral_congr_ae hae]
  have hint_sin : IntervalIntegrable
      (fun Ω : ℝ ↦ 2 * ψ 0 * (Real.sin (lam * Ω) / Ω)) volume (-M) M := by
    have hcont : Continuous (fun Ω : ℝ ↦ 2 * ψ 0 * (lam * Real.sinc (lam * Ω))) :=
      continuous_const.mul (continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id)))
    refine (hcont.intervalIntegrable (-M) M).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae ae_ne_zero_real] with Ω hΩ
    rw [Real.sinc_of_ne_zero (mul_ne_zero hlam_ne hΩ)]; field_simp [hlam_ne, hΩ]
  have hint_rem : IntervalIntegrable (fun Ω : ℝ ↦ 2 * (g Ω * Real.sin (lam * Ω))) volume (-M) M :=
    (continuous_const.mul (hg_c1.continuous.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable (-M) M
  rw [intervalIntegral.integral_add hint_sin hint_rem,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 2
  have hsub := intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ Real.sin θ / θ) hlam_ne
    (a := -M) (b := M)
  rw [show (fun Ω : ℝ ↦ Real.sin (lam * Ω) / (lam * Ω)) =
      fun Ω : ℝ ↦ lam⁻¹ * (Real.sin (lam * Ω) / Ω) by ext Ω; field_simp [hlam_ne],
    intervalIntegral.integral_const_mul, mul_neg, smul_eq_mul] at hsub
  simpa [mul_comm] using (mul_left_cancel₀ (inv_ne_zero hlam_ne) hsub).symm

private lemma integral_mul_eq_intervalIntegral_of_hasCompactSupport {ψ : ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ M > 0, ∀ K : ℝ → ℝ, (∫ Ω : ℝ, ψ Ω * K Ω) = ∫ Ω in (-M)..M, ψ Ω * K Ω := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun K ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M)]; symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
  have hge : M ≤ |Ω| := by
    rcases not_and_or.mp hΩ with h1 | h2
    · linarith [not_lt.mp h1, neg_le_abs Ω]
    · linarith [not_le.mp h2, le_abs_self Ω]
  have hnot_ball : Ω ∉ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    exact lt_of_lt_of_le (by dsimp [M]; linarith [le_max_left R 0]) hge
  have hzero : ψ Ω = 0 := by
    by_contra hne; exact hnot_ball (hR (subset_tsupport ψ hne))
  rw [hzero, zero_mul]

/-- **Full-line Markovian Dirichlet limit**:
for any `τ > 0` and any compactly supported `C²` test function `ψ : ℝ → ℝ`, as `ε → 0⁺`,
`∫_{ℝ} ψ(Ω) (∫_0^τ ε⁻² cos((τ - σ) Ω / (2ε²)) dσ) dΩ → 2 π ψ(0)`. -/
theorem tendsto_oscillatoryCosIntegral_markovian {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ ↦ ∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * ψ 0)) := by
  obtain ⟨M, hM, heq⟩ := integral_mul_eq_intervalIntegral_of_hasCompactSupport hsupp
  simp_rw [heq]; exact tendsto_oscillatoryCosIntegral_markovian_interval hτ hM hψ

/-- **Wave Turbulence kinetic `8π` Markovian limit**:
multiplying the full-line limit by `4` yields `8π ψ(0)`. -/
theorem tendsto_wtKinetic_eight_pi_markovian {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ ↦ 4 * ∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * ψ 0)) := by
  have hlim := (tendsto_oscillatoryCosIntegral_markovian hτ hψ hsupp).const_mul (4 : ℝ)
  rwa [show (4 : ℝ) * (2 * Real.pi * ψ 0) = 8 * Real.pi * ψ 0 by ring] at hlim

/-- **Non-vacuity witness for the full-line `8π` Markovian limit**:
for every `τ > 0`, there exists a smooth compactly supported bump function `ψ : ℝ → ℝ` with
`ψ 0 = 1` along which `4 * ∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω → 8π ≠ 0` as `ε → 0⁺`. -/
theorem exists_wtKinetic_eight_pi_markovian_witness {τ : ℝ} (hτ : 0 < τ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 ∧
      Tendsto (fun ε : ℝ ↦ 4 * ∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω)
        (𝓝[>] 0) (𝓝 (8 * Real.pi)) ∧ (8 * Real.pi : ℝ) ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_zero : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  refine ⟨b, b.contDiff, b.hasCompactSupport, hb_zero, ?_, by positivity⟩
  simpa [hb_zero] using tendsto_wtKinetic_eight_pi_markovian hτ b.contDiff b.hasCompactSupport

end DirichletMarkovianLimit


end Papers.arxiv_2605_02540
