module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Perturbative Dynamics of the Driven 1D Harmonic Oscillator

This module formalizes the one-dimensional harmonic oscillator application of time-dependent
logarithmic perturbation theory (`TDLPT-revised_v2.tex`, Section 4.1 and Appendix C `app:Stark`):

* Ground-state wave function `hoPsi0` (`TauCeti.hermiteFunction 0`), logarithmic phase `hoPhi0`,
  eigen-equation `H₀ ψ₀ = (1 / 2) ψ₀`, and reduction of `gaugeOp` to the 1D Hermite operator
  `hoGaugeOp u x = -(1 / 2) u''(x) + x u'(x)` on `EuclideanSpace ℝ (Fin 1)`.
* Exact closed-form first- and second-order corrections `hoPhi1`, `hoQ2`, `hoPhi2` (including the
  triple-integral representation), verification of the linear hierarchy PDEs and initial
  conditions, vanishing of higher pseudopotentials `Q_n` for `n ≥ 3`, expectation-value relations
  (`E₁ = 0`), and exact satisfaction of the driven time-dependent Schrödinger equation by
  `exp (Φ₀ + λ Φ₁ + λ² Φ₂)`.
* Adiabatic monochromatic laser switching `g(s) = exp(-ε |s|) cos(ω s)` as `ε → 0⁺` yielding
  `hoW ω t`, cycle-averaged AC Stark shift `1 / (4 (ω² - 1))`, convergence of the nonadiabatic
  turn-on time average as `T → ∞`, and agreement with the Kramers--Heisenberg sum-over-states
  formula via `TauCeti.hermiteFunctionLp` and `TauCeti.mul_hermiteSchwartzMap`.

## Main declarations

* `Papers.«arxiv-2604.14812».hoPsi0`, `Papers.«arxiv-2604.14812».hoPhi0`:
  unperturbed ground-state wave function and phase.
* `Papers.«arxiv-2604.14812».hoGaugeOp`: 1D gauge-rotated Hermite generator.
* `Papers.«arxiv-2604.14812».hoPhi1`, `Papers.«arxiv-2604.14812».hoQ2`,
  `Papers.«arxiv-2604.14812».hoPhi2`: closed-form TDLPT corrections.
* `Papers.«arxiv-2604.14812».hoExactWavefun_tdse`: exact TDSE satisfaction for the 3-term
  truncated logarithmic ansatz.
* `Papers.«arxiv-2604.14812».adiabatic_integral_eval`,
  `Papers.«arxiv-2604.14812».adiabatic_integral_tendsto`,
  `Papers.«arxiv-2604.14812».hoACStarkShift_eq`,
  `Papers.«arxiv-2604.14812».hoNonadiabatic_tendsto_ACStarkShift`,
  `Papers.«arxiv-2604.14812».hoKramersHeisenberg_eq`: monochromatic laser AC Stark shift and
  sum-over-states equivalence.

## Source correspondence

* `TDLPT-revised_v2.tex` Section 4.1 (`Harmonic Oscillator in an External Electric Field`,
  lines 652–782).
* `TDLPT-revised_v2.tex` Appendix C (`Dynamic Energy Shift for the Harmonic Oscillator`,
  `app:Stark`, lines 1305–1339).
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set
open scoped Interval Topology SchwartzMap

section GroundStateAndGaugeOperator

/-- Unperturbed ground-state wave function `ψ₀(x) = π^(-1/4) exp(-x² / 2)` of the 1D harmonic
oscillator, realized by `TauCeti.hermiteFunction 0`. -/
noncomputable def hoPsi0 (x : ℝ) : ℝ :=
  TauCeti.hermiteFunction 0 x

theorem hoPsi0_def (x : ℝ) : hoPsi0 x = TauCeti.hermiteFunction 0 x :=
  (rfl)

theorem hoPsi0_apply (x : ℝ) :
    hoPsi0 x = Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) :=
  TauCeti.hermiteFunction_zero x

theorem hoPsi0_eq_fun : hoPsi0 = TauCeti.hermiteFunction 0 :=
  funext hoPsi0_def

theorem hoPsi0_neg (x : ℝ) : hoPsi0 (-x) = hoPsi0 x := by
  simp only [hoPsi0_def, TauCeti.hermiteFunction_neg, pow_zero, one_mul]

theorem hoPsi0_pos (x : ℝ) : 0 < hoPsi0 x := by
  rw [hoPsi0_apply]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))

theorem contDiff_hoPsi0 : ContDiff ℝ ⊤ hoPsi0 := by
  rw [hoPsi0_eq_fun]
  exact TauCeti.contDiff_hermiteFunction 0

theorem continuous_hoPsi0 : Continuous hoPsi0 :=
  contDiff_hoPsi0.continuous

/-- Ground-state logarithmic phase spatial part `φ₀(x) = x² / 2 + (1 / 4) ln π`. -/
noncomputable def hoPhi0Fun (x : ℝ) : ℝ :=
  x ^ 2 / 2 + Real.log Real.pi / 4

theorem hoPhi0Fun_def (x : ℝ) : hoPhi0Fun x = x ^ 2 / 2 + Real.log Real.pi / 4 :=
  (rfl)

/-- Zeroth-order time-dependent phase `Φ₀(x, t) = -φ₀(x) - i (1 / 2) t`. -/
noncomputable def hoPhi0 (x t : ℝ) : ℂ :=
  -(hoPhi0Fun x : ℂ) - Complex.I * (1 / 2 : ℂ) * (t : ℂ)

theorem hoPhi0_def (x t : ℝ) :
    hoPhi0 x t = -(hoPhi0Fun x : ℂ) - Complex.I * (1 / 2 : ℂ) * (t : ℂ) :=
  (rfl)

@[simp]
theorem hoPhi0_zero (x : ℝ) : hoPhi0 x 0 = -(hoPhi0Fun x : ℂ) := by
  simp [hoPhi0_def]

/-- Exact exponential identity `ψ₀(x) = exp(-φ₀(x))` for the 1D harmonic oscillator ground
state. -/
theorem hoPsi0_eq_exp_neg_hoPhi0Fun (x : ℝ) : hoPsi0 x = Real.exp (-hoPhi0Fun x) := by
  rw [hoPsi0_apply, hoPhi0Fun_def, neg_add, Real.exp_add, div_eq_mul_inv]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (Real.sqrt Real.pi) = Real.exp (Real.log Real.pi / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le, Real.rpow_def_of_pos hpi]
    congr 1
    ring
  rw [hsq, Real.exp_neg]

/-- `L²(ℝ)` normalization `∫ x, ψ₀(x)² dx = 1` of the harmonic oscillator ground state. -/
theorem hoPsi0_normalized : ∫ x : ℝ, hoPsi0 x ^ 2 = 1 := by
  have h := TauCeti.integral_hermiteFunction_mul_hermiteFunction 0 0
  simp only [↓reduceIte] at h
  simp_rw [hoPsi0_def, sq]
  exact h

/-- Ground-state eigenvalue equation `-(1 / 2) ψ₀''(x) + (1 / 2) x² ψ₀(x) = (1 / 2) ψ₀(x)`. -/
theorem hoPsi0_eigen_eq (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv hoPsi0) x + (1 / 2 : ℝ) * x ^ 2 * hoPsi0 x =
      (1 / 2 : ℝ) * hoPsi0 x := by
  have h := TauCeti.hermiteFunction_oscillator 0 x
  rw [← hoPsi0_eq_fun] at h
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h
  linarith

/-- One-dimensional gauge-rotated Hermite differential operator
`(L u)(x) = -(1 / 2) u''(x) + x u'(x)`. -/
noncomputable def hoGaugeOp (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (deriv u) x + (x : ℂ) * deriv u x

theorem hoGaugeOp_def (u : ℝ → ℂ) (x : ℝ) :
    hoGaugeOp u x = -(1 / 2 : ℂ) * deriv (deriv u) x + (x : ℂ) * deriv u x :=
  (rfl)

private theorem hasDerivAt_ofReal_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
  simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c

private theorem hoGaugeOp_mul_id (c : ℂ) (x : ℝ) :
    hoGaugeOp (fun y : ℝ ↦ c * (y : ℂ)) x = c * (x : ℂ) := by
  have h1 : deriv (fun y : ℝ ↦ c * (y : ℂ)) = fun _ ↦ c :=
    funext fun y ↦ (hasDerivAt_ofReal_mul c y).deriv
  rw [hoGaugeOp_def, h1]
  simp [mul_comm]

/-- The coordinate function `x ↦ x` is an eigenfunction of `hoGaugeOp` with unit eigenvalue. -/
theorem hoGaugeOp_id (x : ℝ) : hoGaugeOp (fun y : ℝ ↦ (y : ℂ)) x = (x : ℂ) := by
  simpa using hoGaugeOp_mul_id 1 x

/-- Constant functions lie in the kernel of `hoGaugeOp`. -/
@[simp]
theorem hoGaugeOp_const (c : ℂ) (x : ℝ) : hoGaugeOp (fun _ : ℝ ↦ c) x = 0 := by
  simp [hoGaugeOp_def]

private noncomputable def coord1DEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private theorem coord1DEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : coord1DEquiv x = x 0 :=
  rfl

private theorem coord1DEquiv_stdBasis : coord1DEquiv (stdBasis 0) = 1 := by
  simp [coord1DEquiv, stdBasis_def]

/-- Directional derivative along coordinate `0` of a function pulled back from `ℝ` to
`EuclideanSpace ℝ (Fin 1)` equals the ordinary derivative on `ℝ`. -/
theorem partialDir_zero_oneD (u : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDir 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) x = deriv u (x 0) := by
  rw [partialDir_def,
    show (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) = u ∘ coord1DEquiv from rfl,
    coord1DEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coord1DEquiv_stdBasis, fderiv_apply_one_eq_deriv,
    coord1DEquiv_apply]

/-- On `EuclideanSpace ℝ (Fin 1)`, `laplacian` of `y ↦ u (y 0)` equals `u'' (x 0)`. -/
theorem laplacian_oneD (u : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    laplacian (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) x = deriv (deriv u) (x 0) := by
  rw [laplacian_def, Fin.sum_univ_one]
  have hfun : partialDir 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv u (y 0) :=
    funext (partialDir_zero_oneD u)
  rw [hfun, partialDir_zero_oneD]

/-- On `EuclideanSpace ℝ (Fin 1)`, the general TDLPT `gaugeOp` at `φ₀(y) = hoPhi0Fun (y 0)`
reduces exactly to `hoGaugeOp u (x 0)`. -/
theorem gaugeOp_hoPhi0Fun_eq (u : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    gaugeOp (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPhi0Fun (y 0)) (fun y ↦ u (y 0)) x =
      hoGaugeOp u (x 0) := by
  have hdphi : deriv (fun y : ℝ ↦ (hoPhi0Fun y : ℂ)) (x 0) = (x 0 : ℂ) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + Real.log Real.pi / 4) (x 0) (x 0) := by
      simpa using ((hasDerivAt_pow 2 (x 0)).div_const 2).add_const (Real.log Real.pi / 4)
    exact h1.ofReal_comp.deriv
  rw [gaugeOp_def, laplacian_oneD, gradDot_def, Fin.sum_univ_one,
    partialDir_zero_oneD (fun y : ℝ ↦ (hoPhi0Fun y : ℂ)), partialDir_zero_oneD u,
    hdphi, hoGaugeOp_def]
  ring

/-- On `EuclideanSpace ℝ (Fin 1)`, the free Hamiltonian `schrodingerOp` with harmonic potential
`(1 / 2) x²` acts on `ψ₀` with eigenvalue `1 / 2`. -/
theorem schrodingerOp_hoPsi0_eq (x : EuclideanSpace ℝ (Fin 1)) :
    schrodingerOp (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * y 0 ^ 2)
      (fun y ↦ (hoPsi0 (y 0) : ℂ)) x = (1 / 2 : ℂ) * (hoPsi0 (x 0) : ℂ) := by
  have hd1 : deriv (fun y : ℝ ↦ (hoPsi0 y : ℂ)) = fun y : ℝ ↦ ((deriv hoPsi0 y : ℝ) : ℂ) := by
    funext y
    exact (contDiff_hoPsi0.differentiable (by decide) y).hasDerivAt.ofReal_comp.deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ (hoPsi0 y : ℂ))) (x 0) =
      ((deriv (deriv hoPsi0) (x 0) : ℝ) : ℂ) := by
    rw [hd1]
    have hdiff1 : Differentiable ℝ (deriv hoPsi0) := by
      rw [hoPsi0_eq_fun]
      exact fun y ↦ (TauCeti.hasDerivAt_deriv_hermiteFunction 0 y).differentiableAt
    exact (hdiff1 (x 0)).hasDerivAt.ofReal_comp.deriv
  rw [schrodingerOp_def, laplacian_oneD (fun y : ℝ ↦ (hoPsi0 y : ℂ)), hd2]
  have heig := congrArg (fun r : ℝ ↦ (r : ℂ)) (hoPsi0_eigen_eq (x 0))
  push_cast at heig
  simpa [mul_assoc] using heig

/-- On `EuclideanSpace ℝ (Fin 1)`, `weightedExpectation` reduces to the 1D integral against
`hoPsi0 x ^ 2`. -/
theorem weightedExpectation_oneD (f : ℝ → ℂ) :
    weightedExpectation (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
        (fun y ↦ f (y 0)) =
      ∫ x : ℝ, f x * ((hoPsi0 x ^ 2 : ℝ) : ℂ) := by
  rw [weightedExpectation_def, Measure.restrict_univ]
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).integral_comp'
    (fun y : Fin 1 → ℝ ↦ f (y 0) * ((hoPsi0 (y 0) ^ 2 : ℝ) : ℂ))
  have h2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun x : ℝ ↦ f x * ((hoPsi0 x ^ 2 : ℝ) : ℂ))
  exact h1.trans h2

end GroundStateAndGaugeOperator

section ClosedFormCorrections

private noncomputable def hoTimeInt (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))

private theorem hoTimeInt_def (g : ℝ → ℝ) (t : ℝ) :
    hoTimeInt g t =
      ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) :=
  (rfl)

private theorem hoTimeInt_eq_exp_mul (g : ℝ → ℝ) (t : ℝ) :
    hoTimeInt g t =
      Complex.exp (-Complex.I * (t : ℂ)) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ)) := by
  rw [hoTimeInt_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

private theorem hasDerivAt_hoTimeInt {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (hoTimeInt g) (-Complex.I * hoTimeInt g t + (g t : ℂ)) t := by
  let J : ℝ → ℂ := fun r ↦ ∫ s in (0 : ℝ)..r, (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  have hJ_cont : Continuous fun s : ℝ ↦ (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ)) := by
    fun_prop
  have hJ : HasDerivAt J ((g t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t :=
    intervalIntegral.integral_hasDerivAt_right (hJ_cont.intervalIntegrable 0 t)
      (hJ_cont.stronglyMeasurableAtFilter _ _) hJ_cont.continuousAt
  have hE : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    have h := (hasDerivAt_ofReal_mul (-Complex.I) t).cexp
    simpa [mul_comm] using h
  have hprod := hE.mul hJ
  have hfun : (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ))) * J = hoTimeInt g :=
    funext fun r ↦ (hoTimeInt_eq_exp_mul g r).symm
  rw [hfun] at hprod
  convert hprod using 1
  have hcancel : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [hoTimeInt_eq_exp_mul g t]
  calc
    -Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) * J t) + (g t : ℂ)
      = -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * J t +
          (g t : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by
        rw [hcancel, mul_one]; ring
    _ = -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * J t +
          Complex.exp (-Complex.I * (t : ℂ)) * ((g t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
        ring

/-- First-order TDLPT correction `Φ₁(x, t) = -i x ∫₀ᵗ g(s) exp(-i(t - s)) ds` for the driven
1D harmonic oscillator (`eq:Phi_1`). -/
noncomputable def hoPhi1 (g : ℝ → ℝ) (x t : ℝ) : ℂ :=
  -Complex.I * (x : ℂ) *
    ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))

theorem hoPhi1_def (g : ℝ → ℝ) (x t : ℝ) :
    hoPhi1 g x t = -Complex.I * (x : ℂ) *
      ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) :=
  (rfl)

private theorem hoPhi1_eq_mul_hoTimeInt (g : ℝ → ℝ) (x t : ℝ) :
    hoPhi1 g x t = -Complex.I * (x : ℂ) * hoTimeInt g t :=
  (rfl)

@[simp]
theorem hoPhi1_zero (g : ℝ → ℝ) (x : ℝ) : hoPhi1 g x 0 = 0 := by
  simp [hoPhi1_def]

/-- Second-order TDLPT pseudopotential `Q₂(t) = (1 / 2) (∫₀ᵗ g(s) exp(-i(t - s)) ds)²`. -/
noncomputable def hoQ2 (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    (∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))) ^ 2

theorem hoQ2_def (g : ℝ → ℝ) (t : ℝ) :
    hoQ2 g t = (1 / 2 : ℂ) *
      (∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))) ^ 2 :=
  (rfl)

private theorem hoQ2_eq_half_sq (g : ℝ → ℝ) (t : ℝ) :
    hoQ2 g t = (1 / 2 : ℂ) * hoTimeInt g t ^ 2 :=
  (rfl)

@[simp]
theorem hoQ2_zero (g : ℝ → ℝ) : hoQ2 g 0 = 0 := by
  simp [hoQ2_def]

/-- Second-order TDLPT correction `Φ₂(t) = -i ∫₀ᵗ Q₂(s) ds`, independent of `x` (`eq:Phi_2`). -/
noncomputable def hoPhi2 (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  -Complex.I * ∫ s in (0 : ℝ)..t, hoQ2 g s

theorem hoPhi2_def (g : ℝ → ℝ) (t : ℝ) :
    hoPhi2 g t = -Complex.I * ∫ s in (0 : ℝ)..t, hoQ2 g s :=
  (rfl)

@[simp]
theorem hoPhi2_zero (g : ℝ → ℝ) : hoPhi2 g 0 = 0 := by
  simp [hoPhi2_def]

/-- Exact triple-integral representation of the second-order correction `Φ₂(t)`. -/
theorem hoPhi2_eq_triple_integral (g : ℝ → ℝ) (t : ℝ) :
    hoPhi2 g t = -(Complex.I / 2) *
      ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, ∫ u in (0 : ℝ)..s,
        Complex.exp (-Complex.I * ((2 * s - τ - u : ℝ) : ℂ)) * (g τ : ℂ) * (g u : ℂ) := by
  rw [hoPhi2_def]
  have hinner : ∀ s : ℝ,
      hoQ2 g s = (1 / 2 : ℂ) *
        ∫ τ in (0 : ℝ)..s, ∫ u in (0 : ℝ)..s,
          Complex.exp (-Complex.I * ((2 * s - τ - u : ℝ) : ℂ)) * (g τ : ℂ) * (g u : ℂ) := by
    intro s
    rw [hoQ2_def, pow_two]
    congr 1
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp :
        Complex.exp (-Complex.I * ((s - τ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((s - u : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((2 * s - τ - u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (g τ : ℂ) * Complex.exp (-Complex.I * ((s - τ : ℝ) : ℂ)) *
          ((g u : ℂ) * Complex.exp (-Complex.I * ((s - u : ℝ) : ℂ)))
        = (Complex.exp (-Complex.I * ((s - τ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((s - u : ℝ) : ℂ))) * (g τ : ℂ) * (g u : ℂ) := by ring
      _ = Complex.exp (-Complex.I * ((2 * s - τ - u : ℝ) : ℂ)) * (g τ : ℂ) * (g u : ℂ) := by
        rw [hexp]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  ring

private theorem hasDerivAt_hoPhi1_time {g : ℝ → ℝ} (hg : Continuous g) (x t : ℝ) :
    HasDerivAt (fun s ↦ hoPhi1 g x s)
      (-Complex.I * (x : ℂ) * (-Complex.I * hoTimeInt g t + (g t : ℂ))) t := by
  have hfun : (fun s ↦ hoPhi1 g x s) = fun s ↦ (-Complex.I * (x : ℂ)) * hoTimeInt g s :=
    funext fun s ↦ hoPhi1_eq_mul_hoTimeInt g x s
  rw [hfun]
  exact (hasDerivAt_hoTimeInt hg t).const_mul (-Complex.I * (x : ℂ))

/-- First-order correction `Φ₁` satisfies the linear TDLPT PDE
`i ∂_t Φ₁(x, t) = L Φ₁(x, t) + x g(t)`. -/
theorem hoPhi1_pde (g : ℝ → ℝ) (hg : Continuous g) (x t : ℝ) :
    Complex.I * deriv (fun s ↦ hoPhi1 g x s) t =
      hoGaugeOp (fun y ↦ hoPhi1 g y t) x + ((x * g t : ℝ) : ℂ) := by
  rw [(hasDerivAt_hoPhi1_time hg x t).deriv]
  have hfun : (fun y : ℝ ↦ hoPhi1 g y t) =
      fun y : ℝ ↦ (-Complex.I * hoTimeInt g t) * (y : ℂ) :=
    funext fun y ↦ by rw [hoPhi1_eq_mul_hoTimeInt]; ring
  have hgauge : hoGaugeOp (fun y ↦ hoPhi1 g y t) x = hoPhi1 g x t := by
    rw [hfun, hoGaugeOp_mul_id, hoPhi1_eq_mul_hoTimeInt]
    ring
  rw [hgauge, hoPhi1_eq_mul_hoTimeInt]
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  push_cast
  ring_nf
  simp only [Complex.I_sq, hi3]
  ring

private theorem continuous_hoTimeInt {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (hoTimeInt g) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hoTimeInt hg t).continuousAt

private theorem continuous_hoQ2 {g : ℝ → ℝ} (hg : Continuous g) : Continuous (hoQ2 g) := by
  have hfun : hoQ2 g = fun t ↦ (1 / 2 : ℂ) * hoTimeInt g t ^ 2 :=
    funext (hoQ2_eq_half_sq g)
  rw [hfun]
  exact continuous_const.mul ((continuous_hoTimeInt hg).pow 2)

private theorem hasDerivAt_hoPhi2 {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (hoPhi2 g) (-Complex.I * hoQ2 g t) t := by
  have hQcont := continuous_hoQ2 hg
  have hI : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, hoQ2 g s) (hoQ2 g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hQcont.intervalIntegrable 0 t)
      (hQcont.stronglyMeasurableAtFilter _ _) hQcont.continuousAt
  have hfun : hoPhi2 g = fun r ↦ -Complex.I * ∫ s in (0 : ℝ)..r, hoQ2 g s :=
    funext (hoPhi2_def g)
  rw [hfun]
  exact hI.const_mul (-Complex.I)

/-- Second-order correction `Φ₂` satisfies the linear TDLPT PDE
`i ∂_t Φ₂(t) = L Φ₂(t) + Q₂(t)` (with `L Φ₂ = 0` by `x`-independence). -/
theorem hoPhi2_pde (g : ℝ → ℝ) (hg : Continuous g) (x t : ℝ) :
    Complex.I * deriv (hoPhi2 g) t =
      hoGaugeOp (fun _ ↦ hoPhi2 g t) x + hoQ2 g t := by
  rw [(hasDerivAt_hoPhi2 hg t).deriv, hoGaugeOp_const, zero_add]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Perturbative phase sequence `Φ_n` for the driven 1D harmonic oscillator, truncating identically
to zero for `n ≥ 3`. -/
noncomputable def hoPhiSeq (g : ℝ → ℝ) : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ
  | 0, y, t => hoPhi0 (y 0) t
  | 1, y, t => hoPhi1 g (y 0) t
  | 2, _, t => hoPhi2 g t
  | _ + 3, _, _ => 0

@[simp]
theorem hoPhiSeq_zero (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    hoPhiSeq g 0 y t = hoPhi0 (y 0) t :=
  (rfl)

@[simp]
theorem hoPhiSeq_one (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    hoPhiSeq g 1 y t = hoPhi1 g (y 0) t :=
  (rfl)

@[simp]
theorem hoPhiSeq_two (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    hoPhiSeq g 2 y t = hoPhi2 g t :=
  (rfl)

@[simp]
theorem hoPhiSeq_add_three (g : ℝ → ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    hoPhiSeq g (n + 3) y t = 0 :=
  (rfl)

/-- On `EuclideanSpace ℝ (Fin 1)`, the second pseudopotential `Q₂` computed from `hoPhiSeq g`
agrees with `hoQ2 g t`. -/
theorem hoPseudopotential_two_eq (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g) 2 x t = hoQ2 g t := by
  rw [pseudopotential_two, gradDot_def, Fin.sum_univ_one]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPhiSeq g 1 y t) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (-Complex.I * hoTimeInt g t) * (y 0 : ℂ) :=
    funext fun y ↦ by rw [hoPhiSeq_one, hoPhi1_eq_mul_hoTimeInt]; ring
  rw [hfun, partialDir_zero_oneD (fun z : ℝ ↦ (-Complex.I * hoTimeInt g t) * (z : ℂ)),
    (hasDerivAt_ofReal_mul (-Complex.I * hoTimeInt g t) (x 0)).deriv, hoQ2_eq_half_sq]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Whenever `Φ₂` is spatially constant and `Φ_k = 0` for `k ≥ 3`, every pseudopotential `Q_n`
with `n ≥ 3` vanishes identically. -/
theorem ho_higher_pseudopotential_zero {d : ℕ}
    (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (hΦ₂ : ∀ t, ∃ c : ℂ, ∀ y, Φ 2 y t = c)
    (hΦ_ge : ∀ n, 3 ≤ n → ∀ y t, Φ n y t = 0)
    {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential V_int Φ n x t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [pseudopotential_add_two]
  suffices hsum : ∑ k ∈ Finset.Icc 1 (m + 2),
      gradDot (fun y ↦ Φ (m + 3 - k) y t) (fun y ↦ Φ k y t) x = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases lt_trichotomy k 2 with hk1 | rfl | hk3
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    rcases eq_or_lt_of_le (show 2 ≤ m + 2 by omega) with hm_eq | hm_gt
    · have h2 : m + 3 - 1 = 2 := by omega
      obtain ⟨c, hc⟩ := hΦ₂ t
      rw [h2, show (fun y ↦ Φ 2 y t) = fun _ ↦ c from funext hc, gradDot_const_left]
    · rw [show (fun y ↦ Φ (m + 3 - 1) y t) = fun _ ↦ 0 from
        funext fun y ↦ hΦ_ge (m + 3 - 1) (by omega) y t, gradDot_zero_left]
  · obtain ⟨c, hc⟩ := hΦ₂ t
    rw [show (fun y ↦ Φ 2 y t) = fun _ ↦ c from funext hc, gradDot_const_right]
  · rw [show (fun y ↦ Φ k y t) = fun _ ↦ 0 from funext fun y ↦ hΦ_ge k hk3 y t,
      gradDot_zero_right]

/-- Higher pseudopotentials `Q_n` (`n ≥ 3`) vanish identically for the driven 1D harmonic
oscillator (`hoPhiSeq`). -/
theorem hoPhiSeq_higher_pseudopotential_zero (g : ℝ → ℝ) {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g) n x t = 0 :=
  ho_higher_pseudopotential_zero _ (hoPhiSeq g)
    (fun t ↦ ⟨hoPhi2 g t, fun _ ↦ rfl⟩)
    (fun m hm y t ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact hoPhiSeq_add_three g k y t)
    hn x t

/-- Exact truncated TDLPT wave function
`ψ(x, t) = exp (Φ₀(x, t) + λ Φ₁(x, t) + λ² Φ₂(t))`. -/
noncomputable def hoExactWavefun (g : ℝ → ℝ) (lam x t : ℝ) : ℂ :=
  Complex.exp (hoPhi0 x t + (lam : ℂ) * hoPhi1 g x t + (lam : ℂ) ^ 2 * hoPhi2 g t)

theorem hoExactWavefun_def (g : ℝ → ℝ) (lam x t : ℝ) :
    hoExactWavefun g lam x t =
      Complex.exp (hoPhi0 x t + (lam : ℂ) * hoPhi1 g x t + (lam : ℂ) ^ 2 * hoPhi2 g t) :=
  (rfl)

@[simp]
theorem hoExactWavefun_zero (g : ℝ → ℝ) (lam x : ℝ) :
    hoExactWavefun g lam x 0 = (hoPsi0 x : ℂ) := by
  rw [hoExactWavefun_def, hoPhi0_zero, hoPhi1_zero, hoPhi2_zero, mul_zero, mul_zero,
    add_zero, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, hoPsi0_eq_exp_neg_hoPhi0Fun]

/-- Exact satisfaction of the driven time-dependent Schrödinger equation (`TDLPT-revised_v2.tex`,
Section 4.1): `i ∂_t ψ = -(1 / 2) ∂_x² ψ + ((1 / 2) x² + λ x g(t)) ψ`. -/
theorem hoExactWavefun_tdse (g : ℝ → ℝ) (hg : Continuous g) (lam x t : ℝ) :
    Complex.I * deriv (fun s ↦ hoExactWavefun g lam x s) t =
      -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ hoExactWavefun g lam y t)) x +
        (((1 / 2 : ℝ) * x ^ 2 + lam * x * g t : ℝ) : ℂ) * hoExactWavefun g lam x t := by
  let A : ℂ := -Complex.I * hoTimeInt g t
  let C : ℂ := -(Real.log Real.pi / 4 : ℂ) - Complex.I * (1 / 2 : ℂ) * (t : ℂ) +
    (lam : ℂ) ^ 2 * hoPhi2 g t
  let φx : ℝ → ℂ := fun y ↦ -((y : ℂ) ^ 2 / 2) + (lam : ℂ) * A * (y : ℂ) + C
  have hφx_eq : ∀ y : ℝ,
      hoPhi0 y t + (lam : ℂ) * hoPhi1 g y t + (lam : ℂ) ^ 2 * hoPhi2 g t = φx y := by
    intro y
    simp only [φx, hoPhi0_def, hoPhi0Fun_def, hoPhi1_eq_mul_hoTimeInt, A, C]
    push_cast
    ring
  have hwave_x : (fun y : ℝ ↦ hoExactWavefun g lam y t) = fun y ↦ Complex.exp (φx y) :=
    funext fun y ↦ by rw [hoExactWavefun_def, hφx_eq y]
  have hdφx : ∀ y : ℝ, HasDerivAt φx (-(y : ℂ) + (lam : ℂ) * A) y := by
    intro y
    have hy : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    have hy2 : HasDerivAt (fun z : ℝ ↦ -((z : ℂ) ^ 2 / 2)) (-(y : ℂ)) y := by
      convert ((hy.pow 2).div_const 2).neg using 1
      ring
    simpa [φx] using (hy2.add (hasDerivAt_ofReal_mul ((lam : ℂ) * A) y)).add_const C
  have hdψx_fun : deriv (fun y : ℝ ↦ hoExactWavefun g lam y t) =
      fun y : ℝ ↦ (-(y : ℂ) + (lam : ℂ) * A) * Complex.exp (φx y) := by
    funext y
    rw [hwave_x, (hdφx y).cexp.deriv, mul_comm]
  have hd2ψx : HasDerivAt (deriv (fun y : ℝ ↦ hoExactWavefun g lam y t))
      ((-1 : ℂ) * Complex.exp (φx x) +
        (-(x : ℂ) + (lam : ℂ) * A) * (Complex.exp (φx x) * (-(x : ℂ) + (lam : ℂ) * A))) x := by
    rw [hdψx_fun]
    have hfactor : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) + (lam : ℂ) * A) (-1) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).neg.add_const ((lam : ℂ) * A)
    exact hfactor.mul (hdφx x).cexp
  have hd_t0 : HasDerivAt (fun s : ℝ ↦ hoPhi0 x s) (-Complex.I * (1 / 2 : ℂ)) t := by
    have hsub := (hasDerivAt_const t (-(hoPhi0Fun x : ℂ))).sub
      (hasDerivAt_ofReal_mul (Complex.I * (1 / 2 : ℂ)) t)
    convert hsub using 1
    · funext s; simp [hoPhi0_def, mul_assoc]
    · ring
  have hd_phase_t : HasDerivAt
      (fun s ↦ hoPhi0 x s + (lam : ℂ) * hoPhi1 g x s + (lam : ℂ) ^ 2 * hoPhi2 g s)
      (-Complex.I * (1 / 2 : ℂ) +
        (lam : ℂ) * (-Complex.I * (x : ℂ) * (-Complex.I * hoTimeInt g t + (g t : ℂ))) +
        (lam : ℂ) ^ 2 * (-Complex.I * hoQ2 g t)) t :=
    (hd_t0.add ((hasDerivAt_hoPhi1_time hg x t).const_mul (lam : ℂ))).add
      ((hasDerivAt_hoPhi2 hg t).const_mul ((lam : ℂ) ^ 2))
  have hd_wave_t : HasDerivAt (fun s ↦ hoExactWavefun g lam x s)
      (hoExactWavefun g lam x t * (-Complex.I * (1 / 2 : ℂ) +
        (lam : ℂ) * (-Complex.I * (x : ℂ) * (-Complex.I * hoTimeInt g t + (g t : ℂ))) +
        (lam : ℂ) ^ 2 * (-Complex.I * hoQ2 g t))) t :=
    hd_phase_t.cexp
  rw [hd_wave_t.deriv, hd2ψx.deriv]
  have hψ_eq : Complex.exp (φx x) = hoExactWavefun g lam x t := by
    rw [hoExactWavefun_def, hφx_eq x]
  rw [hψ_eq]
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [A, hoQ2_eq_half_sq]
  push_cast
  ring_nf
  simp only [Complex.I_sq, hi3]
  ring

/-- Oddness of `x ↦ x * ψ₀(x)²` implies `∫ x, x ψ₀(x)² dx = 0`. -/
theorem hoExpectation_x_eq_zero :
    ∫ x : ℝ, (x : ℂ) * ((hoPsi0 x ^ 2 : ℝ) : ℂ) = 0 := by
  let F : ℝ → ℂ := fun x ↦ (x : ℂ) * ((hoPsi0 x ^ 2 : ℝ) : ℂ)
  have hodd : ∀ x : ℝ, F (-x) = -F x := by
    intro x
    simp only [F, hoPsi0_neg, Complex.ofReal_neg]
    ring
  have hcomp : ∫ x : ℝ, F (-x) = ∫ x : ℝ, F x := by
    have hmap := ((Homeomorph.neg ℝ).isClosedEmbedding.integral_map
      (μ := (volume : Measure ℝ)) F).symm
    rwa [show Measure.map (⇑(Homeomorph.neg ℝ)) volume = (volume : Measure ℝ) from
      Measure.map_neg_eq_self volume] at hmap
  have hneg : ∫ x : ℝ, F (-x) = -∫ x : ℝ, F x := by
    simp_rw [hodd, integral_neg]
  have h2 : (2 : ℂ) * ∫ x : ℝ, F x = 0 := by
    linear_combination hcomp.symm + hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- First-order instantaneous energy shift `E₁(t) = ⟨x g(t)⟩_{ψ₀}` vanishes identically. -/
theorem hoInstantaneousEnergyShift_one_eq_zero (g : ℝ → ℝ) (t : ℝ) :
    instantaneousEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
      (pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g)) 1 t = 0 := by
  rw [instantaneousEnergyShift_def]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g) 1 y t) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (g t : ℂ) * (y 0 : ℂ) := by
    funext y
    rw [pseudopotential_one]
    push_cast
    ring
  rw [hfun, weightedExpectation_oneD (fun z : ℝ ↦ (g t : ℂ) * (z : ℂ))]
  simp_rw [mul_assoc, integral_const_mul, hoExpectation_x_eq_zero, mul_zero]

/-- First-order dynamic energy shift `Ē₁` vanishes identically for any averaging window. -/
theorem hoDynamicEnergyShift_one_eq_zero (g : ℝ → ℝ) (t₀ T : ℝ) :
    dynamicEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
      (pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g)) 1 t₀ T = 0 := by
  rw [dynamicEnergyShift_def]
  split_ifs
  · simp_rw [hoInstantaneousEnergyShift_one_eq_zero]
    simp
  · rfl

/-- Higher-order dynamic energy shifts `Ē_n` (`n ≥ 3`) vanish identically for `hoPhiSeq g`. -/
theorem hoDynamicEnergyShift_higher_eq_zero (g : ℝ → ℝ) {n : ℕ} (hn : 3 ≤ n) (t₀ T : ℝ) :
    dynamicEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
      (pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g)) n t₀ T = 0 := by
  rw [dynamicEnergyShift_def]
  split_ifs
  · have hinst : ∀ t : ℝ,
        instantaneousEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
          (pseudopotential (fun y s ↦ ((y 0 * g s : ℝ) : ℂ)) (hoPhiSeq g)) n t = 0 := by
      intro t
      rw [instantaneousEnergyShift_def]
      simp_rw [hoPhiSeq_higher_pseudopotential_zero g hn]
      rw [weightedExpectation_def]
      simp
    simp_rw [hinst]
    simp
  · rfl

/-- Ground-state expectation of `Φ₁` vanishes identically: `⟨Φ₁(·, t)⟩_{ψ₀} = 0`. -/
theorem hoExpectation_hoPhi1_eq_zero (g : ℝ → ℝ) (t : ℝ) :
    ∫ x : ℝ, hoPhi1 g x t * ((hoPsi0 x ^ 2 : ℝ) : ℂ) = 0 := by
  have hfun : (fun x : ℝ ↦ hoPhi1 g x t * ((hoPsi0 x ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ ↦ (-Complex.I * hoTimeInt g t) * ((x : ℂ) * ((hoPsi0 x ^ 2 : ℝ) : ℂ)) := by
    funext x
    rw [hoPhi1_eq_mul_hoTimeInt]
    ring
  rw [hfun, integral_const_mul, hoExpectation_x_eq_zero, mul_zero]

/-- Second-order expectation-value evolution identity `i ∂_t ⟨Φ₂(t)⟩_{ψ₀} = ⟨Q₂(t)⟩_{ψ₀}`. -/
theorem hoExpectation_hoPhi2_ode (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    Complex.I * deriv (fun s ↦ ∫ x : ℝ, hoPhi2 g s * ((hoPsi0 x ^ 2 : ℝ) : ℂ)) t =
      ∫ x : ℝ, hoQ2 g t * ((hoPsi0 x ^ 2 : ℝ) : ℂ) := by
  have hnorm : ∫ x : ℝ, ((hoPsi0 x ^ 2 : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, hoPsi0_normalized, Complex.ofReal_one]
  have hL : (fun s ↦ ∫ x : ℝ, hoPhi2 g s * ((hoPsi0 x ^ 2 : ℝ) : ℂ)) = hoPhi2 g :=
    funext fun s ↦ by rw [integral_const_mul, hnorm, mul_one]
  have hR : ∫ x : ℝ, hoQ2 g t * ((hoPsi0 x ^ 2 : ℝ) : ℂ) = hoQ2 g t := by
    rw [integral_const_mul, hnorm, mul_one]
  rw [hL, hR]
  have h := hoPhi2_pde g hg 0 t
  rwa [hoGaugeOp_const, zero_add] at h

end ClosedFormCorrections

section AdiabaticAndACStarkShift

/-- Adiabatic monochromatic frequency-domain profile
`W(t) = (i cos(ω t) + ω sin(ω t)) / (ω² - 1)` (`TDLPT-revised_v2.tex`, Appendix C `app:Stark`). -/
noncomputable def hoW (ω t : ℝ) : ℂ :=
  (Complex.I * (Real.cos (ω * t) : ℂ) + (ω : ℂ) * (Real.sin (ω * t) : ℂ)) /
    ((ω ^ 2 - 1 : ℝ) : ℂ)

theorem hoW_def (ω t : ℝ) :
    hoW ω t = (Complex.I * (Real.cos (ω * t) : ℂ) + (ω : ℂ) * (Real.sin (ω * t) : ℂ)) /
      ((ω ^ 2 - 1 : ℝ) : ℂ) :=
  (rfl)

private theorem ho_one_add_ne_zero {ω : ℝ} (hω : ω ^ 2 ≠ 1) : ((1 + ω : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (fun h ↦ hω (by nlinarith))

private theorem ho_one_sub_ne_zero {ω : ℝ} (hω : ω ^ 2 ≠ 1) : ((1 - ω : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (fun h ↦ hω (by nlinarith))

private theorem complex_ofReal_cos_mul (α s : ℝ) :
    (Real.cos (α * s) : ℂ) =
      (Complex.exp (Complex.I * (α : ℂ) * (s : ℂ)) +
        Complex.exp (-Complex.I * (α : ℂ) * (s : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  congr 1
  push_cast
  ring_nf

private theorem complex_ofReal_sin_mul (α s : ℝ) :
    (Real.sin (α * s) : ℂ) =
      (Complex.exp (-Complex.I * (α : ℂ) * (s : ℂ)) -
        Complex.exp (Complex.I * (α : ℂ) * (s : ℂ))) * Complex.I / 2 := by
  rw [Complex.ofReal_sin, Complex.sin]
  congr 1
  push_cast
  ring_nf

private theorem hoAB_mul {ω : ℝ} (hω : ω ^ 2 ≠ 1) :
    (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) * (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) =
      1 / (4 * ((ω : ℂ) ^ 2 - 1)) := by
  have h1p := ho_one_add_ne_zero hω
  have h1m := ho_one_sub_ne_zero hω
  have hsq : ((ω : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hω
  push_cast at h1p h1m ⊢
  field_simp [h1p, h1m, hsq]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem hoW_eq_exp_decomp {ω : ℝ} (hω : ω ^ 2 ≠ 1) (t : ℝ) :
    hoW ω t =
      (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
        (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  have h1p := ho_one_add_ne_zero hω
  have h1m := ho_one_sub_ne_zero hω
  have hsq : ((ω ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hω)
  rw [hoW_def, complex_ofReal_cos_mul, complex_ofReal_sin_mul]
  push_cast at h1p h1m hsq ⊢
  field_simp [h1p, h1m, hsq]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem integrableOn_exp_neg_abs_mul_Iic {ε : ℝ} (hε : 0 < ε) (α t : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ)))
      (Set.Iic t) := by
  let f : ℝ → ℂ := fun s ↦
    (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hIic0 : IntegrableOn f (Set.Iic (0 : ℝ)) := by
    have hbase : IntegrableOn (fun s : ℝ ↦ Complex.exp (((ε : ℂ) + Complex.I * (α : ℂ)) * s))
        (Set.Iic (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Iic (by simpa using hε) 0
    refine hbase.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    dsimp only [f]
    rw [abs_of_nonpos hs, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rcases le_total t 0 with ht | ht
  · exact hIic0.mono_set (Set.Iic_subset_Iic.mpr ht)
  · rw [← Set.Iic_union_Ioc_eq_Iic ht]
    exact hIic0.union ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)

private theorem integral_exp_neg_abs_mul_Iic_nonpos {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    ∫ s in Set.Iic t,
        (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ)) =
      Complex.exp (((ε : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ)) /
        ((ε : ℂ) + Complex.I * (α : ℂ)) := by
  have heq : EqOn
      (fun s : ℝ ↦ (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ)))
      (fun s : ℝ ↦ Complex.exp (((ε : ℂ) + Complex.I * (α : ℂ)) * (s : ℂ))) (Set.Iic t) := by
    intro s hs
    dsimp only
    rw [abs_of_nonpos (le_trans hs ht), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Iic heq,
    integral_exp_mul_complex_Iic (by simpa using hε) t]

private theorem integral_exp_neg_abs_mul_Iic_nonneg {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Iic t,
        (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ)) =
      1 / ((ε : ℂ) + Complex.I * (α : ℂ)) +
        (Complex.exp ((-(ε : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ)) - 1) /
          (-(ε : ℂ) + Complex.I * (α : ℂ)) := by
  let f : ℝ → ℂ := fun s ↦
    (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hIic0 : IntegrableOn f (Set.Iic 0) := integrableOn_exp_neg_abs_mul_Iic hε α 0
  have hIoc : IntegrableOn f (Set.Ioc 0 t) :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hunion := setIntegral_union (Set.Iic_disjoint_Ioc (le_refl 0)) measurableSet_Ioc hIic0 hIoc
  rw [Set.Iic_union_Ioc_eq_Iic ht] at hunion
  rw [hunion]
  have hleft : ∫ s in Set.Iic (0 : ℝ), f s = 1 / ((ε : ℂ) + Complex.I * (α : ℂ)) := by
    have h0 := integral_exp_neg_abs_mul_Iic_nonpos hε α (le_refl 0)
    simpa only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div] using h0
  have hright : ∫ s in Set.Ioc 0 t, f s =
      (Complex.exp ((-(ε : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ)) - 1) /
        (-(ε : ℂ) + Complex.I * (α : ℂ)) := by
    rw [← intervalIntegral.integral_of_le ht]
    have heq : EqOn f
        (fun s : ℝ ↦ Complex.exp ((-(ε : ℂ) + Complex.I * (α : ℂ)) * (s : ℂ))) [[0, t]] := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      dsimp only [f]
      rw [abs_of_nonneg hs.1, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hne : (-(ε : ℂ) + Complex.I * (α : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    rw [intervalIntegral.integral_congr heq, integral_exp_mul_complex hne]
    simp
  rw [hleft, hright]

/-- Exact closed-form evaluation of the adiabatic monochromatic driving integral over `Set.Iic t`
for any `ε > 0`, split by the sign of `t`. -/
theorem adiabatic_integral_eval (ω t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Set.Iic t,
        (Real.exp (-ε * |s|) * Real.cos (ω * s) : ℝ) *
          Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
      (Complex.exp (-Complex.I * (t : ℂ)) / 2) *
        if t ≤ 0 then
          Complex.exp (((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) /
              ((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) +
            Complex.exp (((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) /
              ((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ))
        else
          (1 / ((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) +
            (Complex.exp ((-(ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
              (-(ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ))) +
          (1 / ((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) +
            (Complex.exp ((-(ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
              (-(ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ))) := by
  let fPlus : ℝ → ℂ := fun s ↦
    (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * (((1 + ω) * s : ℝ) : ℂ))
  let fMinus : ℝ → ℂ := fun s ↦
    (Real.exp (-ε * |s|) : ℂ) * Complex.exp (Complex.I * (((1 - ω) * s : ℝ) : ℂ))
  have hint_p : IntegrableOn fPlus (Set.Iic t) := integrableOn_exp_neg_abs_mul_Iic hε (1 + ω) t
  have hint_m : IntegrableOn fMinus (Set.Iic t) := integrableOn_exp_neg_abs_mul_Iic hε (1 - ω) t
  have hdecomp : ∀ s : ℝ,
      ((Real.exp (-ε * |s|) * Real.cos (ω * s) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * (t : ℂ)) / 2) * (fPlus s + fMinus s) := by
    intro s
    have hexp : Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he1 : Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) =
        Complex.exp (Complex.I * (((1 + ω) * s : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (s : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) =
        Complex.exp (Complex.I * (((1 - ω) * s : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [fPlus, fMinus]
    rw [Complex.ofReal_mul, complex_ofReal_cos_mul, hexp]
    linear_combination
      (Complex.exp (-Complex.I * (t : ℂ)) * (Real.exp (-ε * |s|) : ℂ) / 2) * he1 +
        (Complex.exp (-Complex.I * (t : ℂ)) * (Real.exp (-ε * |s|) : ℂ) / 2) * he2
  simp_rw [hdecomp, integral_const_mul, integral_add hint_p hint_m]
  congr 1
  split_ifs with ht
  · rw [integral_exp_neg_abs_mul_Iic_nonpos hε (1 + ω) ht,
      integral_exp_neg_abs_mul_Iic_nonpos hε (1 - ω) ht]
  · have ht_pos : 0 ≤ t := le_of_not_ge ht
    rw [integral_exp_neg_abs_mul_Iic_nonneg hε (1 + ω) ht_pos,
      integral_exp_neg_abs_mul_Iic_nonneg hε (1 - ω) ht_pos]

private theorem continuousAt_adiabatic_neg_term {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    ContinuousAt
      (fun ε : ℝ ↦ Complex.exp (((ε : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ)) /
        ((ε : ℂ) + Complex.I * (α : ℂ))) 0 := by
  have hden : (0 : ℂ) + Complex.I * (α : ℂ) ≠ 0 := by simpa [Complex.I_ne_zero] using hα
  exact (Complex.continuous_exp.continuousAt.comp (by fun_prop)).div (by fun_prop)
    (by simpa using hden)

private theorem continuousAt_adiabatic_pos_term {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    ContinuousAt
      (fun ε : ℝ ↦ 1 / ((ε : ℂ) + Complex.I * (α : ℂ)) +
        (Complex.exp ((-(ε : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ)) - 1) /
          (-(ε : ℂ) + Complex.I * (α : ℂ))) 0 := by
  have h1 : (0 : ℂ) + Complex.I * (α : ℂ) ≠ 0 := by simpa [Complex.I_ne_zero] using hα
  have h2 : -(0 : ℂ) + Complex.I * (α : ℂ) ≠ 0 := by simpa [Complex.I_ne_zero] using hα
  exact (continuousAt_const.div (by fun_prop) (by simpa using h1)).add
    (((Complex.continuous_exp.continuousAt.comp (by fun_prop)).sub continuousAt_const).div
      (by fun_prop) (by simpa using h2))

/-- Adiabatic limit `ε → 0⁺` of the monochromatic driving integral equals `hoW ω t`
(`eq:adiabatic`, Appendix C `app:Stark`). -/
theorem adiabatic_integral_tendsto {ω : ℝ} (hω : ω ^ 2 ≠ 1) (t : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ s in Set.Iic t,
          (Real.exp (-ε * |s|) * Real.cos (ω * s) : ℝ) *
            Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (hoW ω t)) := by
  have h1p : (1 + ω : ℝ) ≠ 0 := fun h ↦ hω (by nlinarith)
  have h1m : (1 - ω : ℝ) ≠ 0 := fun h ↦ hω (by nlinarith)
  let F : ℝ → ℂ := fun ε ↦
    (Complex.exp (-Complex.I * (t : ℂ)) / 2) *
      if t ≤ 0 then
        Complex.exp (((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) /
            ((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) +
          Complex.exp (((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) /
            ((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ))
      else
        (1 / ((ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) +
          (Complex.exp ((-(ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
            (-(ε : ℂ) + Complex.I * ((1 + ω : ℝ) : ℂ))) +
        (1 / ((ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) +
          (Complex.exp ((-(ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
            (-(ε : ℂ) + Complex.I * ((1 - ω : ℝ) : ℂ)))
  have hev : (fun ε : ℝ ↦
      ∫ s in Set.Iic t,
        (Real.exp (-ε * |s|) * Real.cos (ω * s) : ℝ) *
          Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))) =ᶠ[𝓝[>] 0] F :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ adiabatic_integral_eval ω t hε
  refine Tendsto.congr' hev.symm ?_
  have hF0 : F 0 = hoW ω t := by
    rw [hoW_eq_exp_decomp hω t]
    have ha : Complex.exp (-Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * ((1 + ω : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hb : Complex.exp (-Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * ((1 - ω : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsplit : (Complex.exp (-Complex.I * (t : ℂ)) / 2) *
        (Complex.exp (Complex.I * ((1 + ω : ℝ) : ℂ) * (t : ℂ)) /
            (Complex.I * ((1 + ω : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((1 - ω : ℝ) : ℂ) * (t : ℂ)) /
            (Complex.I * ((1 - ω : ℝ) : ℂ))) =
        (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
          (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
      linear_combination
        (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) * ha +
          (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) * hb
    dsimp only [F]
    split_ifs with ht
    · simpa [zero_add] using hsplit
    · have hc : ∀ z e : ℂ, 1 / z + (e - 1) / z = e / z := fun z e ↦ by ring
      simpa only [Complex.ofReal_zero, zero_add, neg_zero, hc] using hsplit
  rw [← hF0]
  refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
  dsimp only [F]
  split_ifs
  · exact continuousAt_const.mul
      ((continuousAt_adiabatic_neg_term h1p t).add (continuousAt_adiabatic_neg_term h1m t))
  · exact continuousAt_const.mul
      ((continuousAt_adiabatic_pos_term h1p t).add (continuousAt_adiabatic_pos_term h1m t))

/-- Cycle-averaged adiabatic AC Stark shift (`TDLPT-revised_v2.tex`, Section 4.1 and Appendix C
`app:Stark`): for any `ω ≠ 0` with `ω² ≠ 1`, `T = 2π / |ω|`, and arbitrary reference time `t₀ : ℝ`,
`T⁻¹ ∫_{t₀ - T/2}^{t₀ + T/2} (1 / 2) W(t)² dt = 1 / (4 (ω² - 1))`. -/
theorem hoACStarkShift_eq {ω : ℝ} (hω0 : ω ≠ 0) (hω1 : ω ^ 2 ≠ 1) (t₀ : ℝ) :
    let T : ℝ := 2 * Real.pi / |ω|
    ((T⁻¹ : ℝ) : ℂ) * ∫ t in (t₀ - T / 2)..(t₀ + T / 2), (1 / 2 : ℂ) * hoW ω t ^ 2 =
      1 / (4 * ((ω : ℂ) ^ 2 - 1)) := by
  intro T
  have hT_pos : 0 < T := div_pos (by positivity) (abs_pos.mpr hω0)
  have hT_ne : T ≠ 0 := hT_pos.ne'
  let a : ℂ := 1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))
  let b : ℂ := 1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))
  have hWsq : ∀ t : ℝ,
      (1 / 2 : ℂ) * hoW ω t ^ 2 =
        a * b + ((1 / 2 : ℂ) * a ^ 2) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (t : ℂ)) +
          ((1 / 2 : ℂ) * b ^ 2) * Complex.exp ((-2 * Complex.I * (ω : ℂ)) * (t : ℂ)) := by
    intro t
    rw [hoW_eq_exp_decomp hω1 t]
    have hp : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) ^ 2 =
        Complex.exp ((2 * Complex.I * (ω : ℂ)) * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]; congr 1; ring
    have hm : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) ^ 2 =
        Complex.exp ((-2 * Complex.I * (ω : ℂ)) * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]; congr 1; ring
    have hpm : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    dsimp only [a, b]
    linear_combination ((1 / 2 : ℂ) * a ^ 2) * hp + ((1 / 2 : ℂ) * b ^ 2) * hm + a * b * hpm
  have hper_p : Complex.exp ((2 * Complex.I * (ω : ℂ)) * ((t₀ + T / 2 : ℝ) : ℂ)) =
      Complex.exp ((2 * Complex.I * (ω : ℂ)) * ((t₀ - T / 2 : ℝ) : ℂ)) := by
    have hdiff : (2 * Complex.I * (ω : ℂ)) * ((t₀ + T / 2 : ℝ) : ℂ) =
        (2 * Complex.I * (ω : ℂ)) * ((t₀ - T / 2 : ℝ) : ℂ) +
          (2 * Complex.I * ((ω * T : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add]
    suffices h1 : Complex.exp (2 * Complex.I * ((ω * T : ℝ) : ℂ)) = 1 by rw [h1, mul_one]
    rcases le_or_gt 0 ω with hω_pos | hω_neg
    · have hωT : ω * T = 2 * Real.pi := by
        dsimp only [T]; rw [abs_of_nonneg hω_pos]; field_simp [hω0]
      rw [hωT]
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I 2
    · have hωT : ω * T = -(2 * Real.pi) := by
        dsimp only [T]; rw [abs_of_neg hω_neg]; field_simp [hω0]
      rw [hωT, show (2 * Complex.I * ((-(2 * Real.pi) : ℝ) : ℂ)) =
        ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-2)
  have hper_m : Complex.exp ((-2 * Complex.I * (ω : ℂ)) * ((t₀ + T / 2 : ℝ) : ℂ)) =
      Complex.exp ((-2 * Complex.I * (ω : ℂ)) * ((t₀ - T / 2 : ℝ) : ℂ)) := by
    have hneg : ∀ s : ℝ, (-2 * Complex.I * (ω : ℂ)) * (s : ℂ) =
        -((2 * Complex.I * (ω : ℂ)) * (s : ℂ)) := fun s ↦ by ring
    rw [hneg, hneg, Complex.exp_neg, Complex.exp_neg, hper_p]
  have hint_p : ∫ t in (t₀ - T / 2)..(t₀ + T / 2),
      Complex.exp ((2 * Complex.I * (ω : ℂ)) * (t : ℂ)) = 0 := by
    rw [integral_exp_mul_complex (by simp [Complex.I_ne_zero, hω0]), hper_p, sub_self, zero_div]
  have hint_m : ∫ t in (t₀ - T / 2)..(t₀ + T / 2),
      Complex.exp ((-2 * Complex.I * (ω : ℂ)) * (t : ℂ)) = 0 := by
    rw [integral_exp_mul_complex (by simp [Complex.I_ne_zero, hω0]), hper_m, sub_self, zero_div]
  simp_rw [hWsq]
  have i_c : IntervalIntegrable (fun _ : ℝ ↦ a * b) volume (t₀ - T / 2) (t₀ + T / 2) :=
    intervalIntegrable_const
  have i_p : IntervalIntegrable
      (fun t : ℝ ↦ ((1 / 2 : ℂ) * a ^ 2) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (t : ℂ)))
      volume (t₀ - T / 2) (t₀ + T / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i_m : IntervalIntegrable
      (fun t : ℝ ↦ ((1 / 2 : ℂ) * b ^ 2) * Complex.exp ((-2 * Complex.I * (ω : ℂ)) * (t : ℂ)))
      volume (t₀ - T / 2) (t₀ + T / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (i_c.add i_p) i_m, intervalIntegral.integral_add i_c i_p,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint_p, hint_m, mul_zero, mul_zero, add_zero, add_zero,
    show (t₀ + T / 2) - (t₀ - T / 2) = T by ring, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hT_ne, Complex.ofReal_one, one_mul]
  exact hoAB_mul hω1

/-- For the adiabatic monochromatic first-order profile `Φ₁(y, t) = -i y₀ W(t)`, the
second-order instantaneous energy shift equals `(1 / 2) W(t)²` (`TDLPT-revised_v2.tex`,
Appendix C `app:Stark`). -/
theorem hoAdiabaticInstantaneousShift_eq (ω : ℝ)
    (V_int : EuclideanSpace ℝ (Fin 1) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ)
    (hΦ₁ : ∀ y t, Φ 1 y t = -Complex.I * (y 0 : ℂ) * hoW ω t) (t : ℝ) :
    instantaneousEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
      (pseudopotential V_int Φ) 2 t = (1 / 2 : ℂ) * hoW ω t ^ 2 := by
  rw [instantaneousEnergyShift_def]
  have hQ2 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ pseudopotential V_int Φ 2 y t) =
      fun _ ↦ (1 / 2 : ℂ) * hoW ω t ^ 2 := by
    funext y
    rw [pseudopotential_two, gradDot_def, Fin.sum_univ_one]
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ Φ 1 z t) =
        fun z : EuclideanSpace ℝ (Fin 1) ↦ (-Complex.I * hoW ω t) * (z 0 : ℂ) :=
      funext fun z ↦ by rw [hΦ₁ z t]; ring
    rw [hfun, partialDir_zero_oneD (fun r : ℝ ↦ (-Complex.I * hoW ω t) * (r : ℂ)),
      (hasDerivAt_ofReal_mul (-Complex.I * hoW ω t) (y 0)).deriv]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hQ2, weightedExpectation_oneD (fun _ : ℝ ↦ (1 / 2 : ℂ) * hoW ω t ^ 2),
    integral_const_mul, integral_complex_ofReal, hoPsi0_normalized, Complex.ofReal_one, mul_one]

/-- Cycle-averaged dynamic second-order energy shift `Ē₂` for the adiabatic monochromatic profile
equals `1 / (4 (ω² - 1))`, independent of `t₀` (`TDLPT-revised_v2.tex`, Section 4.1 and
Appendix C `app:Stark`). -/
theorem hoAdiabaticDynamicShift_eq {ω : ℝ} (hω0 : ω ≠ 0) (hω1 : ω ^ 2 ≠ 1)
    (V_int : EuclideanSpace ℝ (Fin 1) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ)
    (hΦ₁ : ∀ y t, Φ 1 y t = -Complex.I * (y 0 : ℂ) * hoW ω t) (t₀ : ℝ) :
    dynamicEnergyShift (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPsi0 (y 0)) Set.univ
      (pseudopotential V_int Φ) 2 t₀ (2 * Real.pi / |ω|) =
      1 / (4 * ((ω : ℂ) ^ 2 - 1)) := by
  have hT_pos : 0 < 2 * Real.pi / |ω| := div_pos (by positivity) (abs_pos.mpr hω0)
  rw [dynamicEnergyShift_of_pos _ _ _ _ _ hT_pos]
  simp_rw [hoAdiabaticInstantaneousShift_eq ω V_int Φ hΦ₁]
  exact hoACStarkShift_eq hω0 hω1 t₀

private theorem hoTimeInt_cos_eq {ω : ℝ} (hω1 : ω ^ 2 ≠ 1) (t : ℝ) :
    hoTimeInt (fun s ↦ Real.cos (ω * s)) t =
      (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
        (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) -
        (Complex.I / ((ω ^ 2 - 1 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) := by
  have h1p := ho_one_add_ne_zero hω1
  have h1m := ho_one_sub_ne_zero hω1
  have h1pI : Complex.I * ((1 + ω : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero h1p
  have h1mI : Complex.I * ((1 - ω : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero h1m
  have hsq : ((ω ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hω1)
  rw [hoTimeInt_eq_exp_mul]
  have hcos_eq : ∀ s : ℝ,
      (Real.cos (ω * s) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) =
        (1 / 2 : ℂ) * Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (s : ℂ)) +
          (1 / 2 : ℂ) * Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (s : ℂ)) := by
    intro s
    have ha : Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) =
        Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hb : Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) =
        Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [complex_ofReal_cos_mul]
    linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb
  simp_rw [hcos_eq]
  have hp_int : IntervalIntegrable
      (fun s : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (s : ℂ)))
      volume 0 t := Continuous.intervalIntegrable (by fun_prop) _ _
  have hm_int : IntervalIntegrable
      (fun s : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (s : ℂ)))
      volume 0 t := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hp_int hm_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex h1pI, integral_exp_mul_complex h1mI]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have ha : Complex.exp (-Complex.I * (t : ℂ)) *
      Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hb : Complex.exp (-Complex.I * (t : ℂ)) *
      Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcoeffs : 1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ)) +
      1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ)) =
      Complex.I / ((ω ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast at h1p h1m hsq ⊢
    field_simp [h1p, h1m, hsq]
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc
    Complex.exp (-Complex.I * (t : ℂ)) *
        ((1 / 2 : ℂ) * ((Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
            (Complex.I * ((1 + ω : ℝ) : ℂ))) +
          (1 / 2 : ℂ) * ((Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ)) - 1) /
            (Complex.I * ((1 - ω : ℝ) : ℂ))))
      = (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))) *
            (Complex.exp (-Complex.I * (t : ℂ)) *
              Complex.exp ((Complex.I * ((1 + ω : ℝ) : ℂ)) * (t : ℂ))) +
          (1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) *
            (Complex.exp (-Complex.I * (t : ℂ)) *
              Complex.exp ((Complex.I * ((1 - ω : ℝ) : ℂ)) * (t : ℂ))) -
          (1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ)) +
            1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))) * Complex.exp (-Complex.I * (t : ℂ)) := by
        ring
    _ = _ := by rw [ha, hb, hcoeffs]

private theorem tendsto_inv_mul_integral_exp_imag_mul {α : ℝ} (hα : α ≠ 0) (coeff : ℂ) :
    Tendsto
      (fun T : ℝ ↦ ((T⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T, coeff * Complex.exp ((Complex.I * (α : ℂ)) * (t : ℂ)))
      atTop (𝓝 0) := by
  have hαc : Complex.I * (α : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
  have heq : ∀ T : ℝ,
      ((T⁻¹ : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..T, coeff * Complex.exp ((Complex.I * (α : ℂ)) * (t : ℂ)) =
        coeff * (((T⁻¹ : ℝ) : ℂ) * ((Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1) /
          (Complex.I * (α : ℂ)))) := by
    intro T
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hαc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  simp_rw [heq]
  suffices h : Tendsto (fun T : ℝ ↦ ((T⁻¹ : ℝ) : ℂ) *
      ((Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1) / (Complex.I * (α : ℂ))))
      atTop (𝓝 0) by
    simpa only [mul_zero] using h.const_mul coeff
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖((T⁻¹ : ℝ) : ℂ) *
          ((Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1) / (Complex.I * (α : ℂ)))‖ ≤
        (2 / |α|) * T⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hexp1 : ‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ))‖ = 1 := by
      rw [show (Complex.I * (α : ℂ)) * (T : ℂ) = ((α * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnum : ‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1‖ ≤ 2 := by
      calc ‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1‖
          ≤ ‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp1, norm_one]; norm_num
    have hden : ‖Complex.I * (α : ℂ)‖ = |α| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hden]
    calc T⁻¹ * (‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ)) - 1‖ / |α|)
        ≤ T⁻¹ * (2 / |α|) := by gcongr
      _ = (2 / |α|) * T⁻¹ := mul_comm _ _
  have hzero : Tendsto (fun T : ℝ ↦ (2 / |α|) * T⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero

/-- Nonadiabatic laser turn-on at `t = 0`: the time-averaged second-order pseudopotential
`T⁻¹ ∫₀ᵀ Q₂(t) dt` converges to the same AC Stark shift `1 / (4 (ω² - 1))` as `T → ∞`
(`TDLPT-revised_v2.tex`, Section 4.1, nonadiabatic turn-on footnote). -/
theorem hoNonadiabatic_tendsto_ACStarkShift {ω : ℝ} (hω0 : ω ≠ 0) (hω1 : ω ^ 2 ≠ 1) :
    Tendsto
      (fun T : ℝ ↦ ((T⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, hoQ2 (fun s ↦ Real.cos (ω * s)) t)
      atTop (𝓝 (1 / (4 * ((ω : ℂ) ^ 2 - 1)))) := by
  let a : ℂ := 1 / (2 * Complex.I * ((1 + ω : ℝ) : ℂ))
  let b : ℂ := 1 / (2 * Complex.I * ((1 - ω : ℝ) : ℂ))
  let c : ℂ := -(Complex.I / ((ω ^ 2 - 1 : ℝ) : ℂ))
  have hab : a * b = 1 / (4 * ((ω : ℂ) ^ 2 - 1)) := hoAB_mul hω1
  have hQ2_exp : ∀ t : ℝ,
      hoQ2 (fun s ↦ Real.cos (ω * s)) t =
        a * b +
          ((1 / 2 : ℂ) * a ^ 2) * Complex.exp ((Complex.I * ((2 * ω : ℝ) : ℂ)) * (t : ℂ)) +
          ((1 / 2 : ℂ) * b ^ 2) * Complex.exp ((Complex.I * ((-2 * ω : ℝ) : ℂ)) * (t : ℂ)) +
          ((1 / 2 : ℂ) * c ^ 2) * Complex.exp ((Complex.I * ((-2 : ℝ) : ℂ)) * (t : ℂ)) +
          (a * c) * Complex.exp ((Complex.I * ((ω - 1 : ℝ) : ℂ)) * (t : ℂ)) +
          (b * c) * Complex.exp ((Complex.I * ((-(ω + 1) : ℝ) : ℂ)) * (t : ℂ)) := by
    intro t
    rw [hoQ2_eq_half_sq, hoTimeInt_cos_eq hω1 t]
    have e1 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) ^ 2 =
        Complex.exp ((Complex.I * ((2 * ω : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) ^ 2 =
        Complex.exp ((Complex.I * ((-2 * ω : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (-Complex.I * (t : ℂ)) ^ 2 =
        Complex.exp ((Complex.I * ((-2 : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have e5 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) =
        Complex.exp ((Complex.I * ((ω - 1 : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e6 : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) =
        Complex.exp ((Complex.I * ((-(ω + 1) : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [a, b, c]
    rw [sub_eq_add_neg]
    linear_combination
      ((1 / 2 : ℂ) * a ^ 2) * e1 + ((1 / 2 : ℂ) * b ^ 2) * e2 +
        ((1 / 2 : ℂ) * c ^ 2) * e3 + (a * b) * e4 + (a * c) * e5 + (b * c) * e6
  have ht1 := tendsto_inv_mul_integral_exp_imag_mul
    (mul_ne_zero two_ne_zero hω0) ((1 / 2 : ℂ) * a ^ 2)
  have ht2 := tendsto_inv_mul_integral_exp_imag_mul
    (mul_ne_zero (show (-2 : ℝ) ≠ 0 by norm_num) hω0) ((1 / 2 : ℂ) * b ^ 2)
  have ht3 := tendsto_inv_mul_integral_exp_imag_mul
    (show (-2 : ℝ) ≠ 0 by norm_num) ((1 / 2 : ℂ) * c ^ 2)
  have ht4 := tendsto_inv_mul_integral_exp_imag_mul
    (show ω - 1 ≠ 0 from fun h ↦ hω1 (by nlinarith)) (a * c)
  have ht5 := tendsto_inv_mul_integral_exp_imag_mul
    (show -(ω + 1) ≠ 0 from fun h ↦ hω1 (by nlinarith)) (b * c)
  have hcomb := (((((tendsto_const_nhds (x := a * b)).add ht1).add ht2).add ht3).add ht4).add ht5
  simp only [add_zero, hab] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp_rw [hQ2_exp]
  have i0 : IntervalIntegrable (fun _ : ℝ ↦ a * b) volume 0 T := intervalIntegrable_const
  have ic : ∀ α : ℝ, ∀ k : ℂ, IntervalIntegrable
      (fun t : ℝ ↦ k * Complex.exp ((Complex.I * (α : ℂ)) * (t : ℂ))) volume 0 T :=
    fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have i1 := ic (2 * ω) ((1 / 2 : ℂ) * a ^ 2)
  have i2 := ic (-2 * ω) ((1 / 2 : ℂ) * b ^ 2)
  have i3 := ic (-2) ((1 / 2 : ℂ) * c ^ 2)
  have i4 := ic (ω - 1) (a * c)
  have i5 := ic (-(ω + 1)) (b * c)
  rw [intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
    intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_add, mul_add, mul_add,
    mul_add, mul_add, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne',
    Complex.ofReal_one, one_mul, hab]

/-- Position-times-ground-state Schwartz function `x ↦ x ψ₀(x)`. -/
noncomputable def xHermite0Schwartz : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) (TauCeti.hermiteSchwartzMap 0)

theorem xHermite0Schwartz_def :
    xHermite0Schwartz = SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) (TauCeti.hermiteSchwartzMap 0) :=
  (rfl)

@[simp]
theorem xHermite0Schwartz_apply (x : ℝ) : xHermite0Schwartz x = x * hoPsi0 x := by
  rw [xHermite0Schwartz_def, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    TauCeti.hermiteSchwartzMap_apply, hoPsi0_def, smul_eq_mul]

/-- `L²(ℝ; ℂ)` element representing the dipole-acted ground state `x ψ₀(x)`. -/
noncomputable def xHermite0Lp : Lp ℂ 2 (volume : Measure ℝ) :=
  ((xHermite0Schwartz.memLp 2 volume).ofReal (K := ℂ)).toLp
    (fun x : ℝ ↦ (xHermite0Schwartz x : ℂ))

theorem xHermite0Lp_def :
    xHermite0Lp = ((xHermite0Schwartz.memLp 2 volume).ofReal (K := ℂ)).toLp
      (fun x : ℝ ↦ (xHermite0Schwartz x : ℂ)) :=
  (rfl)

theorem xHermite0Lp_ae_eq :
    ⇑xHermite0Lp =ᵐ[volume] fun x : ℝ ↦ ((x * hoPsi0 x : ℝ) : ℂ) := by
  rw [xHermite0Lp_def]
  filter_upwards [MemLp.coeFn_toLp ((xHermite0Schwartz.memLp 2 volume).ofReal (K := ℂ))]
    with x hx
  exact hx.trans (congrArg Complex.ofReal (xHermite0Schwartz_apply x))

/-- Ladder relation in `L²(ℝ; ℂ)`: `x ψ₀ = (1 / √2) ψ₁` via `TauCeti.mul_hermiteSchwartzMap`. -/
theorem xHermite0Lp_eq_smul :
    xHermite0Lp = ((1 / Real.sqrt 2 : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ 1 := by
  have hsch := TauCeti.mul_hermiteSchwartzMap 0
  have h12 : Real.sqrt (((0 : ℝ) + 1) / 2) = 1 / Real.sqrt 2 := by
    rw [zero_add, Real.sqrt_div (by norm_num), Real.sqrt_one]
  simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_smul, add_zero, h12] at hsch
  rw [← xHermite0Schwartz_def] at hsch
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [xHermite0Lp_ae_eq, TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) 1] with x hx1 hx2
  have hpt : xHermite0Schwartz x = (1 / Real.sqrt 2) * TauCeti.hermiteFunction 1 x := by
    have hx := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f x) hsch
    simpa [TauCeti.hermiteSchwartzMap_apply, smul_eq_mul] using hx
  rw [xHermite0Schwartz_apply] at hpt
  rw [hx1, Pi.smul_apply, hx2, Complex.coe_algebraMap, smul_eq_mul, hpt]
  push_cast
  ring

/-- Transition dipole matrix elements `⟨ψ_k, x ψ₀⟩` equal `1 / √2` for `k = 1` and `0` otherwise. -/
theorem inner_hermiteFunctionLp_xHermite0Lp (k : ℕ) :
    inner ℂ (TauCeti.hermiteFunctionLp ℂ k) xHermite0Lp =
      if k = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  rw [xHermite0Lp_eq_smul, inner_smul_right, TauCeti.inner_hermiteFunctionLp k 1]
  split_ifs <;> simp

/-- Exact agreement between the Kramers--Heisenberg sum-over-states formula (`eq:standard`) and the
TDLPT AC Stark shift `1 / (4 (ω² - 1))`. -/
theorem hoKramersHeisenberg_eq {ω : ℝ} (hω : ω ^ 2 ≠ 1) :
    -(1 / 2 : ℂ) * ∑' k : ℕ,
        (if k = 0 then (0 : ℂ)
         else ((Complex.normSq (inner ℂ (TauCeti.hermiteFunctionLp ℂ k) xHermite0Lp) : ℝ) : ℂ) *
            (k : ℂ) / ((k : ℂ) ^ 2 - (ω : ℂ) ^ 2)) =
      1 / (4 * ((ω : ℂ) ^ 2 - 1)) := by
  have hterm : ∀ k : ℕ, k ≠ 1 →
      (if k = 0 then (0 : ℂ)
       else ((Complex.normSq (inner ℂ (TauCeti.hermiteFunctionLp ℂ k) xHermite0Lp) : ℝ) : ℂ) *
          (k : ℂ) / ((k : ℂ) ^ 2 - (ω : ℂ) ^ 2)) = 0 := by
    intro k hk
    rw [inner_hermiteFunctionLp_xHermite0Lp k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    split_ifs <;> simp
  rw [tsum_eq_single 1 hterm, inner_hermiteFunctionLp_xHermite0Lp 1]
  simp only [one_ne_zero, ↓reduceIte, Complex.normSq_ofReal]
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hsq2]
  have hdenom : (1 : ℂ) - (ω : ℂ) ^ 2 ≠ 0 := by
    intro h0
    apply hω
    have : (1 : ℝ) - ω ^ 2 = 0 := by exact_mod_cast h0
    linarith
  have hdenom2 : ((ω : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hω
  push_cast
  field_simp [hdenom, hdenom2]
  ring

end AdiabaticAndACStarkShift

end Papers.arxiv_2604_14812
