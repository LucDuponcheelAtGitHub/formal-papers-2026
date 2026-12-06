module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Webb, Georg Maierhofer, "Stable
   Hermite transforms via the Golub-Welsch algorithm", arXiv:2604.02041,
   https://arxiv.org/abs/2604.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2604_02041.Transform
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Gross--Pitaevskii Equation and Split-Step Hermite Collocation Method

This module formalizes the downstream PDE application in Section 4.2 of Webb and Maierhofer,
analyzing the time-splitting Hermite collocation method for the one-dimensional Gross--Pitaevskii
equation under standard Lean axioms.

## Main declarations

* `harmonicOscillatorReal`, `harmonicOscillatorReal_hermiteFunction`, `hermiteExpansionComplex`,
  `harmonicOscillatorComplex`, `harmonicOscillatorComplex_hermiteExpansionComplex`: diagonal action
  of the quantum harmonic oscillator operator `-(1/2) ∂_{xx} + (1/2) x^2` on real and complex
  Hermite function expansions.
* `gpLinearFlow`, `hasDerivAt_gpLinearFlow`, `hasDerivAt_hermiteExpansionComplex_gpLinearFlow`,
  `gpLinearFlow_zero`, `gpLinearFlow_add`, `sum_normSq_gpLinearFlow`: exact modal flow for the
  linear harmonic oscillator subproblem, PDE verification, semigroup laws, and `ℓ²` conservation.
* `gpNonlinearFlow`, `normSq_gpNonlinearFlow`, `hasDerivAt_gpNonlinearFlow`,
  `eq_gpNonlinearFlow_of_hasDerivAt`, `gpNonlinearFlow_zero`, `gpNonlinearFlow_add`: exact
  pointwise flow for the cubic nonlinear subproblem, modulus invariance, ODE uniqueness, and
  semigroup laws.
* `hermiteTransformMatrixComplex`, `hermiteDiagFactorComplex`, `hermiteOrthFactorComplex`,
  `hermiteTransformMatrixComplex_eq_diagFactor_mul_transpose_orthFactor`,
  `hermiteTransformMatrixComplex_inv_eq_orthFactor_mul_inv_diagFactor`,
  `conjTranspose_hermiteOrthFactorComplex_mul_self`,
  `hermiteOrthFactorComplex_mul_conjTranspose_self`, `gpSplitStepDirect`, `gpSplitStepGW`,
  `gpSplitStepGW_eq_direct`, `sum_normSq_gpSplitStepGW`: complex Hermite transform factorization,
  equivalence of the direct and Golub--Welsch split-step schemes, and exact discrete `L²` norm
  conservation.
* `gpInitialWavePacket`, `gpInitialWavePacket_ne_zero`, `normSq_gpInitialWavePacket`,
  `gpInitialNodeValues`, `sum_normSq_gpSplitStepGW_initial_pos`: the Gaussian wave-packet initial
  condition from the numerical experiment and non-vacuity of the discrete `L²` invariant.

## Source correspondence

* Section 4.2 (`\eqref{eqn:Gross-Pitaevskii_equation}`, unnumbered display at lines 468–471):
  quantum harmonic oscillator eigenvalue equation on Hermite functions and finite expansions.
* Section 4.2 (`\eqref{eqn:exact_sln1}`, `\eqref{eqn:exact_sln2}`): exact flows of the linear and
  nonlinear split-step subproblems.
* Section 4.2 (lines 484–485): direct vs. Golub--Welsch split-step collocation schemes, exact
  equivalence, discrete `L²` conservation, and initial condition `u_0(x)`.

## Formalization Notes

None for the section formalized in this module.
-/

public section

noncomputable section

open Finset Complex
open scoped Matrix

namespace Papers.arxiv_2604_02041

/-! ### Quantum Harmonic Oscillator Diagonal Action -/

/-- The one-dimensional quantum harmonic oscillator operator `-(1/2) f''(x) + (1/2) x^2 f(x)` on
real-valued functions. -/
def harmonicOscillatorReal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) x + (1 / 2 : ℝ) * x ^ 2 * f x

/-- Definitional equation for `harmonicOscillatorReal`. -/
theorem harmonicOscillatorReal_def (f : ℝ → ℝ) (x : ℝ) :
    harmonicOscillatorReal f x =
      -(1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) x + (1 / 2 : ℝ) * x ^ 2 * f x :=
  harmonicOscillatorReal.eq_1 f x

/-- Each Hermite function `ψ_n` is an eigenfunction of `harmonicOscillatorReal` with eigenvalue
`n + 1/2`. -/
theorem harmonicOscillatorReal_hermiteFunction (n : ℕ) (x : ℝ) :
    harmonicOscillatorReal (TauCeti.hermiteFunction n) x =
      ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x := by
  have hosc := TauCeti.hermiteFunction_oscillator n x
  rw [harmonicOscillatorReal_def]
  linarith

/-- Finite complex-coefficient Hermite function expansion `∑ n, c_n ψ_n(x)` of length `N`. -/
def hermiteExpansionComplex {N : ℕ} (c : Fin N → ℂ) (x : ℝ) : ℂ :=
  ∑ n : Fin N, c n * (TauCeti.hermiteFunction n x : ℂ)

/-- Definitional equation for `hermiteExpansionComplex`. -/
theorem hermiteExpansionComplex_def {N : ℕ} (c : Fin N → ℂ) (x : ℝ) :
    hermiteExpansionComplex c x = ∑ n : Fin N, c n * (TauCeti.hermiteFunction n x : ℂ) :=
  hermiteExpansionComplex.eq_1 c x

/-- Zero coefficient vector produces the zero complex Hermite expansion. -/
@[simp]
theorem hermiteExpansionComplex_zero {N : ℕ} (x : ℝ) :
    hermiteExpansionComplex (0 : Fin N → ℂ) x = 0 := by
  simp [hermiteExpansionComplex_def]

/-- Additivity of `hermiteExpansionComplex` in the coefficient vector. -/
@[simp]
theorem hermiteExpansionComplex_add {N : ℕ} (c d : Fin N → ℂ) (x : ℝ) :
    hermiteExpansionComplex (c + d) x =
      hermiteExpansionComplex c x + hermiteExpansionComplex d x := by
  simp [hermiteExpansionComplex_def, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `hermiteExpansionComplex` in the coefficient vector. -/
@[simp]
theorem hermiteExpansionComplex_smul {N : ℕ} (a : ℂ) (c : Fin N → ℂ) (x : ℝ) :
    hermiteExpansionComplex (a • c) x = a * hermiteExpansionComplex c x := by
  simp [hermiteExpansionComplex_def, mul_assoc, Finset.mul_sum]

/-- Evaluation of a single-mode complex Hermite expansion. -/
@[simp]
theorem hermiteExpansionComplex_single {N : ℕ} (n : Fin N) (a : ℂ) (x : ℝ) :
    hermiteExpansionComplex (Pi.single n a) x = a * (TauCeti.hermiteFunction n x : ℂ) := by
  rw [hermiteExpansionComplex_def, Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · intro hm
    exact absurd (Finset.mem_univ n) hm

/-- The one-dimensional quantum harmonic oscillator operator `-(1/2) u''(x) + (1/2) x^2 u(x)` on
complex-valued functions of a real spatial variable. -/
def harmonicOscillatorComplex (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((1 / 2 : ℂ) * _root_.deriv (_root_.deriv u) x) + ((1 / 2 : ℂ) * (x : ℂ) ^ 2) * u x

/-- Definitional equation for `harmonicOscillatorComplex`. -/
theorem harmonicOscillatorComplex_def (u : ℝ → ℂ) (x : ℝ) :
    harmonicOscillatorComplex u x =
      -((1 / 2 : ℂ) * _root_.deriv (_root_.deriv u) x) + ((1 / 2 : ℂ) * (x : ℂ) ^ 2) * u x :=
  harmonicOscillatorComplex.eq_1 u x

private lemma hasDerivAt_ofReal_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ))
      ((_root_.deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) x :=
  (((TauCeti.contDiff_hermiteFunction n).differentiable (by decide) x).hasDerivAt).ofReal_comp

private lemma hasDerivAt_ofReal_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((_root_.deriv (TauCeti.hermiteFunction n) y : ℝ) : ℂ))
      ((_root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ) x := by
  have h1 := (TauCeti.hasDerivAt_deriv_hermiteFunction n x).ofReal_comp
  have h2 := TauCeti.deriv_deriv_hermiteFunction n x
  simpa only [h2] using h1

private lemma hasDerivAt_const_mul_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (c : ℂ)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y : ℝ ↦ c * f y) (c * f') x := by
  convert (hasDerivAt_const x c).mul hf using 1
  ring

private lemma deriv_hermiteExpansionComplex {N : ℕ} (c : Fin N → ℂ) (x : ℝ) :
    _root_.deriv (hermiteExpansionComplex c) x =
      ∑ n : Fin N, c n * ((_root_.deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
  have hsum :
      HasDerivAt (fun y : ℝ ↦ ∑ n : Fin N, c n * (TauCeti.hermiteFunction n y : ℂ))
        (∑ n : Fin N, c n * ((_root_.deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ)) x := by
    convert HasDerivAt.sum (𝕜 := ℝ) (F := ℂ) (u := Finset.univ) fun n _ ↦
      hasDerivAt_const_mul_complex (c n) (hasDerivAt_ofReal_hermiteFunction n x) using 1
    ext y
    simp
  have hfn : hermiteExpansionComplex c =
      fun y : ℝ ↦ ∑ n : Fin N, c n * (TauCeti.hermiteFunction n y : ℂ) := by
    ext y
    exact hermiteExpansionComplex_def c y
  rw [hfn]
  exact hsum.deriv

private lemma deriv_deriv_hermiteExpansionComplex {N : ℕ} (c : Fin N → ℂ) (x : ℝ) :
    _root_.deriv (_root_.deriv (hermiteExpansionComplex c)) x =
      ∑ n : Fin N,
        c n * ((_root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ) := by
  have hsum :
      HasDerivAt
        (fun y : ℝ ↦ ∑ n : Fin N,
          c n * ((_root_.deriv (TauCeti.hermiteFunction n) y : ℝ) : ℂ))
        (∑ n : Fin N,
          c n * ((_root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ)) x := by
    convert HasDerivAt.sum (𝕜 := ℝ) (F := ℂ) (u := Finset.univ) fun n _ ↦
      hasDerivAt_const_mul_complex (c n) (hasDerivAt_ofReal_deriv_hermiteFunction n x) using 1
    ext y
    simp
  have hfn : _root_.deriv (hermiteExpansionComplex c) =
      fun y : ℝ ↦ ∑ n : Fin N, c n * ((_root_.deriv (TauCeti.hermiteFunction n) y : ℝ) : ℂ) := by
    ext y
    exact deriv_hermiteExpansionComplex c y
  rw [hfn]
  exact hsum.deriv

/-- Diagonal action of `harmonicOscillatorComplex` on finite Hermite expansions: each mode `n` is
multiplied by `n + 1/2`. -/
theorem harmonicOscillatorComplex_hermiteExpansionComplex {N : ℕ} (c : Fin N → ℂ) (x : ℝ) :
    harmonicOscillatorComplex (hermiteExpansionComplex c) x =
      hermiteExpansionComplex (fun n ↦ ((n : ℂ) + 1 / 2) * c n) x := by
  rw [harmonicOscillatorComplex_def, deriv_deriv_hermiteExpansionComplex,
    hermiteExpansionComplex_def, hermiteExpansionComplex_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hreal :
      -((1 / 2 : ℝ) * _root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x) +
        (1 / 2 : ℝ) * x ^ 2 * TauCeti.hermiteFunction n x =
      ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x := by
    have h := harmonicOscillatorReal_hermiteFunction n x
    rw [harmonicOscillatorReal_def] at h
    linarith
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hc
  calc
    -((1 / 2 : ℂ) *
          (c n * ((_root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ))) +
        (1 / 2 : ℂ) * (x : ℂ) ^ 2 * (c n * (TauCeti.hermiteFunction n x : ℂ))
      = c n * (-((1 / 2 : ℂ) *
            ((_root_.deriv (_root_.deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ)) +
          (1 / 2 : ℂ) * (x : ℂ) ^ 2 * (TauCeti.hermiteFunction n x : ℂ)) := by ring
    _ = c n * (((n : ℂ) + 1 / 2) * (TauCeti.hermiteFunction n x : ℂ)) := by rw [hc]
    _ = (((n : ℂ) + 1 / 2) * c n) * (TauCeti.hermiteFunction n x : ℂ) := by ring

/-! ### Linear Subproblem Exact Flow (`\eqref{eqn:exact_sln1}`) -/

private lemma normSq_exp_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    Complex.normSq (Complex.exp z) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hz, Real.exp_zero, one_pow]

/-- Exact modal evolution operator `c_n ↦ exp(-i τ (n + 1/2)) c_n` for the linear harmonic
oscillator subproblem `∂_t u^{(1)} = -i (-(1/2) ∂_{xx} + (1/2) x^2) u^{(1)}`. -/
def gpLinearFlow {N : ℕ} (τ : ℝ) (c : Fin N → ℂ) (n : Fin N) : ℂ :=
  Complex.exp (-Complex.I * (τ : ℂ) * ((n : ℂ) + 1 / 2)) * c n

/-- Definitional equation for `gpLinearFlow`. -/
theorem gpLinearFlow_def {N : ℕ} (τ : ℝ) (c : Fin N → ℂ) (n : Fin N) :
    gpLinearFlow τ c n = Complex.exp (-Complex.I * (τ : ℂ) * ((n : ℂ) + 1 / 2)) * c n :=
  gpLinearFlow.eq_1 τ c n

/-- Time derivative of the `n`-th modal coefficient under `gpLinearFlow`. -/
theorem hasDerivAt_gpLinearFlow {N : ℕ} (c : Fin N → ℂ) (n : Fin N) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gpLinearFlow t c n)
      (-Complex.I * ((n : ℂ) + 1 / 2) * gpLinearFlow τ c n) τ := by
  have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have harg :
      HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) * ((n : ℂ) + 1 / 2))
        (-Complex.I * (1 : ℂ) * ((n : ℂ) + 1 / 2)) τ := by
    convert (hasDerivAt_const_mul_complex (-Complex.I) hreal).mul
      (hasDerivAt_const τ ((n : ℂ) + 1 / 2)) using 1
    ring
  have hexp := (Complex.hasDerivAt_exp _).comp τ harg
  have hmul := hexp.mul_const (c n)
  convert hmul using 1
  · ext t
    exact gpLinearFlow_def t c n
  · rw [gpLinearFlow_def]
    ring

/-- The Hermite expansion evolved by `gpLinearFlow` solves the linear harmonic oscillator
Schrödinger equation `∂_t u = -i (-(1/2) ∂_{xx} + (1/2) x^2) u` pointwise everywhere. -/
theorem hasDerivAt_hermiteExpansionComplex_gpLinearFlow {N : ℕ} (c : Fin N → ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hermiteExpansionComplex (gpLinearFlow s c) x)
      (-Complex.I *
        harmonicOscillatorComplex (hermiteExpansionComplex (gpLinearFlow t c)) x) t := by
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ n : Fin N, gpLinearFlow s c n * (TauCeti.hermiteFunction n x : ℂ))
        (∑ n : Fin N,
          (-Complex.I * ((n : ℂ) + 1 / 2) * gpLinearFlow t c n) *
            (TauCeti.hermiteFunction n x : ℂ)) t := by
    convert HasDerivAt.sum (𝕜 := ℝ) (F := ℂ) (u := Finset.univ) (fun n _ ↦
      (hasDerivAt_gpLinearFlow c n t).mul_const (TauCeti.hermiteFunction n x : ℂ))
      using 1
    ext s
    simp
  convert hsum using 1
  · ext s
    exact hermiteExpansionComplex_def (gpLinearFlow s c) x
  · rw [harmonicOscillatorComplex_hermiteExpansionComplex, hermiteExpansionComplex_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Identity law for `gpLinearFlow` at `τ = 0`. -/
@[simp]
theorem gpLinearFlow_zero {N : ℕ} (c : Fin N → ℂ) :
    gpLinearFlow 0 c = c := by
  ext n
  simp [gpLinearFlow_def]

/-- Semigroup law for `gpLinearFlow`. -/
theorem gpLinearFlow_add {N : ℕ} (τ₁ τ₂ : ℝ) (c : Fin N → ℂ) :
    gpLinearFlow (τ₁ + τ₂) c = gpLinearFlow τ₁ (gpLinearFlow τ₂ c) := by
  ext n
  rw [gpLinearFlow_def, gpLinearFlow_def, gpLinearFlow_def, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Pointwise modal squared modulus is preserved by `gpLinearFlow`. -/
theorem normSq_gpLinearFlow_apply {N : ℕ} (τ : ℝ) (c : Fin N → ℂ) (n : Fin N) :
    Complex.normSq (gpLinearFlow τ c n) = Complex.normSq (c n) := by
  have hre : (-Complex.I * (τ : ℂ) * ((n : ℂ) + 1 / 2)).re = 0 := by
    simp [mul_assoc]
  rw [gpLinearFlow_def, map_mul, normSq_exp_of_re_eq_zero hre, one_mul]

/-- Exact discrete `ℓ²` norm conservation under `gpLinearFlow`. -/
theorem sum_normSq_gpLinearFlow {N : ℕ} (τ : ℝ) (c : Fin N → ℂ) :
    ∑ n : Fin N, Complex.normSq (gpLinearFlow τ c n) = ∑ n : Fin N, Complex.normSq (c n) :=
  Finset.sum_congr rfl fun n _ ↦ normSq_gpLinearFlow_apply τ c n

/-! ### Nonlinear Subproblem Exact Flow and Uniqueness (`\eqref{eqn:exact_sln2}`) -/

/-- Exact pointwise solution operator `z ↦ exp(-i β τ |z|^2) z` for the cubic nonlinear
subproblem `∂_t u^{(2)} = -i β |u^{(2)}|^2 u^{(2)}`. -/
def gpNonlinearFlow (β τ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (β : ℂ) * (τ : ℂ) * (Complex.normSq z : ℂ)) * z

/-- Definitional equation for `gpNonlinearFlow`. -/
theorem gpNonlinearFlow_def (β τ : ℝ) (z : ℂ) :
    gpNonlinearFlow β τ z =
      Complex.exp (-Complex.I * (β : ℂ) * (τ : ℂ) * (Complex.normSq z : ℂ)) * z :=
  gpNonlinearFlow.eq_1 β τ z

/-- Pointwise squared modulus invariance under `gpNonlinearFlow`. -/
theorem normSq_gpNonlinearFlow (β τ : ℝ) (z : ℂ) :
    Complex.normSq (gpNonlinearFlow β τ z) = Complex.normSq z := by
  have hre : (-Complex.I * (β : ℂ) * (τ : ℂ) * (Complex.normSq z : ℂ)).re = 0 := by
    simp [mul_assoc]
  rw [gpNonlinearFlow_def, map_mul, normSq_exp_of_re_eq_zero hre, one_mul]

/-- Time derivative of `gpNonlinearFlow β t z`, verifying `\eqref{eqn:exact_sln2}`. -/
theorem hasDerivAt_gpNonlinearFlow (β : ℝ) (z : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gpNonlinearFlow β t z)
      (-Complex.I * (β : ℂ) * (Complex.normSq (gpNonlinearFlow β τ z) : ℂ) *
        gpNonlinearFlow β τ z) τ := by
  have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have harg :
      HasDerivAt (fun t : ℝ ↦ -Complex.I * (β : ℂ) * (t : ℂ) * (Complex.normSq z : ℂ))
        (-Complex.I * (β : ℂ) * (1 : ℂ) * (Complex.normSq z : ℂ)) τ :=
    (hreal.const_mul (-Complex.I * (β : ℂ))).mul_const (Complex.normSq z : ℂ)
  have hexp := (Complex.hasDerivAt_exp _).comp τ harg
  have hmul := hexp.mul_const z
  convert hmul using 1
  · ext t
    exact gpNonlinearFlow_def β t z
  · rw [normSq_gpNonlinearFlow, gpNonlinearFlow_def]
    ring

/-- Uniqueness and modulus conservation for the nonlinear ODE `u'(t) = -i β |u(t)|^2 u(t)`:
any differentiable solution has constant `Complex.normSq (u t)` and equals
`gpNonlinearFlow β t (u 0)`. -/
theorem eq_gpNonlinearFlow_of_hasDerivAt (β : ℝ) (u : ℝ → ℂ)
    (hu : ∀ t : ℝ, HasDerivAt u (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t) t) :
    (∀ t : ℝ, Complex.normSq (u t) = Complex.normSq (u 0)) ∧
      (∀ t : ℝ, u t = gpNonlinearFlow β t (u 0)) := by
  have hnorm_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.normSq (u s)) 0 t := by
    intro t
    have hconj : HasDerivAt (fun s : ℝ ↦ star (u s))
        (star (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t)) t :=
      (hu t).star
    have hprod : HasDerivAt (fun s : ℝ ↦ star (u s) * u s)
        (star (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t) * u t +
          star (u t) * (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t)) t :=
      hconj.mul (hu t)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    have hval :
        Complex.reCLM
          (star (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t) * u t +
            star (u t) * (-Complex.I * (β : ℂ) * (Complex.normSq (u t) : ℂ) * u t)) = 0 := by
      simp only [Complex.reCLM_apply, star_mul, star_neg, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      rw [← Complex.zero_re]
      congr 1
      ring
    rw [hval] at hre
    convert hre using 1
    ext s
    have hsq : ((Complex.normSq (u s) : ℂ)).re = (star (u s) * u s).re := by
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    simpa [Function.comp_apply] using hsq
  have hnorm_const : ∀ t : ℝ, Complex.normSq (u t) = Complex.normSq (u 0) :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hnorm_deriv s).differentiableAt)
      (fun s ↦ (hnorm_deriv s).deriv) t 0
  refine ⟨hnorm_const, ?_⟩
  let c₀ : ℂ := Complex.I * (β : ℂ) * (Complex.normSq (u 0) : ℂ)
  let w : ℝ → ℂ := fun t : ℝ ↦ Complex.exp (c₀ * (t : ℂ)) * u t
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have hreal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ * (s : ℂ)) (c₀ * 1) t :=
      hreal.const_mul c₀
    have hexp := (Complex.hasDerivAt_exp _).comp t hlin
    have hmul := hexp.mul (hu t)
    convert hmul using 1
    · ext s
      rfl
    · dsimp only [c₀, Function.comp_apply]
      rw [hnorm_const t]
      ring
  have hw_const : ∀ t : ℝ, w t = w 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  intro t
  have hwt : Complex.exp (c₀ * (t : ℂ)) * u t = u 0 := by
    have h := hw_const t
    dsimp only [w] at h
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
    exact h
  dsimp only [c₀] at hwt
  calc
    u t = (Complex.exp (-Complex.I * (β : ℂ) * (t : ℂ) * (Complex.normSq (u 0) : ℂ)) *
            Complex.exp (Complex.I * (β : ℂ) * (Complex.normSq (u 0) : ℂ) * (t : ℂ))) * u t := by
          rw [← Complex.exp_add]
          have hzero :
              -Complex.I * (β : ℂ) * (t : ℂ) * (Complex.normSq (u 0) : ℂ) +
                Complex.I * (β : ℂ) * (Complex.normSq (u 0) : ℂ) * (t : ℂ) = 0 := by ring
          rw [hzero, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * (β : ℂ) * (t : ℂ) * (Complex.normSq (u 0) : ℂ)) *
          (Complex.exp (Complex.I * (β : ℂ) * (Complex.normSq (u 0) : ℂ) * (t : ℂ)) * u t) := by
          rw [mul_assoc]
    _ = gpNonlinearFlow β t (u 0) := by
          rw [hwt, gpNonlinearFlow_def]

/-- Identity law for `gpNonlinearFlow` at `τ = 0`. -/
@[simp]
theorem gpNonlinearFlow_zero (β : ℝ) (z : ℂ) :
    gpNonlinearFlow β 0 z = z := by
  simp [gpNonlinearFlow_def]

/-- Semigroup law for `gpNonlinearFlow`. -/
theorem gpNonlinearFlow_add (β τ₁ τ₂ : ℝ) (z : ℂ) :
    gpNonlinearFlow β (τ₁ + τ₂) z = gpNonlinearFlow β τ₁ (gpNonlinearFlow β τ₂ z) := by
  rw [gpNonlinearFlow_def, gpNonlinearFlow_def, normSq_gpNonlinearFlow, gpNonlinearFlow_def,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Hermite Collocation Split-Step Scheme and Discrete `L²` Conservation -/

/-- Complex lift of the forward Hermite transform matrix `T_ℂ`. -/
def hermiteTransformMatrixComplex (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (hermiteTransformMatrix N).map Complex.ofReal

/-- Definitional equation for `hermiteTransformMatrixComplex`. -/
theorem hermiteTransformMatrixComplex_def (N : ℕ) :
    hermiteTransformMatrixComplex N = (hermiteTransformMatrix N).map Complex.ofReal :=
  hermiteTransformMatrixComplex.eq_1 N

/-- Entrywise formula for `hermiteTransformMatrixComplex`. -/
@[simp]
theorem hermiteTransformMatrixComplex_apply (N : ℕ) (i j : Fin N) :
    hermiteTransformMatrixComplex N i j = (hermiteTransformMatrix N i j : ℂ) := by
  rw [hermiteTransformMatrixComplex_def, Matrix.map_apply]

/-- Complex lift of the diagonal scaling matrix `D_ℂ`. -/
def hermiteDiagFactorComplex (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (hermiteDiagFactor N).map Complex.ofReal

/-- Definitional equation for `hermiteDiagFactorComplex`. -/
theorem hermiteDiagFactorComplex_def (N : ℕ) :
    hermiteDiagFactorComplex N = (hermiteDiagFactor N).map Complex.ofReal :=
  hermiteDiagFactorComplex.eq_1 N

/-- Entrywise formula for `hermiteDiagFactorComplex`. -/
@[simp]
theorem hermiteDiagFactorComplex_apply (N : ℕ) (i j : Fin N) :
    hermiteDiagFactorComplex N i j = (hermiteDiagFactor N i j : ℂ) := by
  rw [hermiteDiagFactorComplex_def, Matrix.map_apply]

/-- Complex lift of the orthogonal matrix factor `Q_ℂ`. -/
def hermiteOrthFactorComplex (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (hermiteOrthFactor N).map Complex.ofReal

/-- Definitional equation for `hermiteOrthFactorComplex`. -/
theorem hermiteOrthFactorComplex_def (N : ℕ) :
    hermiteOrthFactorComplex N = (hermiteOrthFactor N).map Complex.ofReal :=
  hermiteOrthFactorComplex.eq_1 N

/-- Entrywise formula for `hermiteOrthFactorComplex`. -/
@[simp]
theorem hermiteOrthFactorComplex_apply (N : ℕ) (i j : Fin N) :
    hermiteOrthFactorComplex N i j = (hermiteOrthFactor N i j : ℂ) := by
  rw [hermiteOrthFactorComplex_def, Matrix.map_apply]

private lemma map_ofReal_mul {m n k : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one (N : ℕ) :
    (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Orthogonal decomposition of the complex forward Hermite transform matrix: `T_ℂ = D_ℂ Q_ℂᵀ`. -/
theorem hermiteTransformMatrixComplex_eq_diagFactor_mul_transpose_orthFactor (N : ℕ) :
    hermiteTransformMatrixComplex N =
      hermiteDiagFactorComplex N * (hermiteOrthFactorComplex N)ᵀ := by
  rw [hermiteTransformMatrixComplex_def, hermiteDiagFactorComplex_def, hermiteOrthFactorComplex_def,
    hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor, map_ofReal_mul]
  rfl

/-- `Q_ℂᴴ * Q_ℂ = 1` for the complex-lifted orthogonal factor. -/
@[simp]
theorem conjTranspose_hermiteOrthFactorComplex_mul_self (N : ℕ) :
    (hermiteOrthFactorComplex N)ᴴ * hermiteOrthFactorComplex N = 1 := by
  have hct : (hermiteOrthFactorComplex N)ᴴ = ((hermiteOrthFactor N)ᵀ).map Complex.ofReal := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hct, hermiteOrthFactorComplex_def, ← map_ofReal_mul,
    transpose_hermiteOrthFactor_mul_self, map_ofReal_one]

/-- `Q_ℂ * Q_ℂᴴ = 1` for the complex-lifted orthogonal factor. -/
@[simp]
theorem hermiteOrthFactorComplex_mul_conjTranspose_self (N : ℕ) :
    hermiteOrthFactorComplex N * (hermiteOrthFactorComplex N)ᴴ = 1 := by
  have hct : (hermiteOrthFactorComplex N)ᴴ = ((hermiteOrthFactor N)ᵀ).map Complex.ofReal := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hct, hermiteOrthFactorComplex_def, ← map_ofReal_mul,
    hermiteOrthFactor_mul_transpose_self, map_ofReal_one]

/-- `hermiteOrthFactorComplex N` lies in the complex unitary group `U(N)`. -/
theorem hermiteOrthFactorComplex_mem_unitaryGroup (N : ℕ) :
    hermiteOrthFactorComplex N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (hermiteOrthFactorComplex_mul_conjTranspose_self N)

/-- Explicit inverse of `hermiteDiagFactorComplex N`. -/
theorem hermiteDiagFactorComplex_inv (N : ℕ) :
    (hermiteDiagFactorComplex N)⁻¹ = ((hermiteDiagFactor N)⁻¹).map Complex.ofReal := by
  have hleft : (hermiteDiagFactor N)⁻¹ * hermiteDiagFactor N = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_hermiteDiagFactor N))
  refine Matrix.inv_eq_left_inv ?_
  rw [hermiteDiagFactorComplex_def, ← map_ofReal_mul, hleft, map_ofReal_one]

/-- Explicit inverse of `hermiteTransformMatrixComplex N`. -/
theorem hermiteTransformMatrixComplex_inv (N : ℕ) :
    (hermiteTransformMatrixComplex N)⁻¹ = ((hermiteTransformMatrix N)⁻¹).map Complex.ofReal := by
  refine Matrix.inv_eq_left_inv ?_
  rw [hermiteTransformMatrixComplex_def, ← map_ofReal_mul,
    inv_mul_hermiteTransformMatrix, map_ofReal_one]

/-- Orthogonal decomposition of the complex inverse Hermite transform matrix:
`T_ℂ⁻¹ = Q_ℂ D_ℂ⁻¹`. -/
theorem hermiteTransformMatrixComplex_inv_eq_orthFactor_mul_inv_diagFactor (N : ℕ) :
    (hermiteTransformMatrixComplex N)⁻¹ =
      hermiteOrthFactorComplex N * (hermiteDiagFactorComplex N)⁻¹ := by
  rw [hermiteTransformMatrixComplex_inv, hermiteOrthFactorComplex_def,
    hermiteDiagFactorComplex_inv, hermiteTransformMatrix_inv_eq_orthFactor_mul_inv_diagFactor,
    map_ofReal_mul]

/-- One Lie--Trotter split-step update for the Gross--Pitaevskii equation using the direct
transform matrices `T_ℂ` and `T_ℂ⁻¹`. -/
def gpSplitStepDirect (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) : Fin N → ℂ :=
  let c₁ := gpLinearFlow τ c
  let v := hermiteTransformMatrixComplex N *ᵥ c₁
  let v₂ := fun i : Fin N ↦ gpNonlinearFlow β τ (v i)
  (hermiteTransformMatrixComplex N)⁻¹ *ᵥ v₂

/-- Definitional equation for `gpSplitStepDirect`. -/
theorem gpSplitStepDirect_def (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) :
    gpSplitStepDirect N β τ c =
      (hermiteTransformMatrixComplex N)⁻¹ *ᵥ
        (fun i : Fin N ↦ gpNonlinearFlow β τ ((hermiteTransformMatrixComplex N *ᵥ
          gpLinearFlow τ c) i)) :=
  gpSplitStepDirect.eq_1 N β τ c

/-- One Lie--Trotter split-step update for the Gross--Pitaevskii equation using the Golub--Welsch
orthogonal factorization `T_ℂ = D_ℂ Q_ℂᵀ` and `T_ℂ⁻¹ = Q_ℂ D_ℂ⁻¹`. -/
def gpSplitStepGW (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) : Fin N → ℂ :=
  let c₁ := gpLinearFlow τ c
  let v := hermiteDiagFactorComplex N *ᵥ ((hermiteOrthFactorComplex N)ᵀ *ᵥ c₁)
  let v₂ := fun i : Fin N ↦ gpNonlinearFlow β τ (v i)
  hermiteOrthFactorComplex N *ᵥ ((hermiteDiagFactorComplex N)⁻¹ *ᵥ v₂)

/-- Definitional equation for `gpSplitStepGW`. -/
theorem gpSplitStepGW_def (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) :
    gpSplitStepGW N β τ c =
      hermiteOrthFactorComplex N *ᵥ ((hermiteDiagFactorComplex N)⁻¹ *ᵥ
        (fun i : Fin N ↦ gpNonlinearFlow β τ
          ((hermiteDiagFactorComplex N *ᵥ
            ((hermiteOrthFactorComplex N)ᵀ *ᵥ gpLinearFlow τ c)) i))) :=
  gpSplitStepGW.eq_1 N β τ c

/-- Exact algebraic equivalence between the Golub--Welsch split-step update and the direct
Hermite collocation split-step update. -/
theorem gpSplitStepGW_eq_direct (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) :
    gpSplitStepGW N β τ c = gpSplitStepDirect N β τ c := by
  rw [gpSplitStepGW_def, gpSplitStepDirect_def,
    hermiteTransformMatrixComplex_inv_eq_orthFactor_mul_inv_diagFactor,
    hermiteTransformMatrixComplex_eq_diagFactor_mul_transpose_orthFactor,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma sum_normSq_mulVec_of_conjTranspose_mul_self_eq_one {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (v : Fin N → ℂ) :
    ∑ i : Fin N, Complex.normSq ((U *ᵥ v) i) = ∑ j : Fin N, Complex.normSq (v j) := by
  have hcomplex :
      (∑ i : Fin N, (Complex.normSq ((U *ᵥ v) i) : ℂ)) =
        ∑ j : Fin N, (Complex.normSq (v j) : ℂ) := by
    simp_rw [Complex.normSq_eq_conj_mul_self, Matrix.mulVec, dotProduct, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        ∑ k : Fin N, ∑ i : Fin N, (starRingEnd ℂ) (U i j) * (starRingEnd ℂ) (v j) *
            (U i k * v k) =
          ∑ k : Fin N, (starRingEnd ℂ) (v j) * ((∑ i : Fin N, Uᴴ j i * U i k) * v k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def]
      ring
    simp_rw [← Matrix.mul_apply] at hinner
    rw [hinner, hU, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hre := congrArg Complex.re hcomplex
  simpa using hre

private lemma sum_normSq_orthFactor_mulVec {N : ℕ} (v : Fin N → ℂ) :
    ∑ i : Fin N, Complex.normSq ((hermiteOrthFactorComplex N *ᵥ v) i) =
      ∑ j : Fin N, Complex.normSq (v j) :=
  sum_normSq_mulVec_of_conjTranspose_mul_self_eq_one (hermiteOrthFactorComplex N)
    (conjTranspose_hermiteOrthFactorComplex_mul_self N) v

private lemma sum_normSq_transpose_orthFactor_mulVec {N : ℕ} (v : Fin N → ℂ) :
    ∑ i : Fin N, Complex.normSq (((hermiteOrthFactorComplex N)ᵀ *ᵥ v) i) =
      ∑ j : Fin N, Complex.normSq (v j) := by
  refine sum_normSq_mulVec_of_conjTranspose_mul_self_eq_one (hermiteOrthFactorComplex N)ᵀ ?_ v
  have hct : ((hermiteOrthFactorComplex N)ᵀ)ᴴ * (hermiteOrthFactorComplex N)ᵀ =
      (hermiteOrthFactorComplex N * (hermiteOrthFactorComplex N)ᴴ)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, mul_comm]
  rw [hct, hermiteOrthFactorComplex_mul_conjTranspose_self, Matrix.transpose_one]

private lemma inv_diagFactorComplex_mulVec_gpNonlinearFlow_diagFactorComplex_mulVec
    (N : ℕ) (β τ : ℝ) (y : Fin N → ℂ) (i : Fin N) :
    ((hermiteDiagFactorComplex N)⁻¹ *ᵥ
      (fun k : Fin N ↦ gpNonlinearFlow β τ ((hermiteDiagFactorComplex N *ᵥ y) k))) i =
        gpNonlinearFlow β τ ((hermiteDiagVec N i : ℂ) * y i) /
          (hermiteDiagVec N i : ℂ) := by
  have hDy : (hermiteDiagFactorComplex N *ᵥ y) i = (hermiteDiagVec N i : ℂ) * y i := by
    rw [hermiteDiagFactorComplex_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hermiteDiagFactor_def]
    · intro j _ hj
      rw [Matrix.map_apply, hermiteDiagFactor_def, Matrix.diagonal_apply_ne _ hj.symm,
        Complex.ofReal_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hermiteDiagFactorComplex_inv, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [Matrix.map_apply, hermiteDiagFactor_inv, Matrix.diagonal_apply_eq, Complex.ofReal_inv,
      hDy, inv_mul_eq_div]
  · intro j _ hj
    rw [Matrix.map_apply, hermiteDiagFactor_inv, Matrix.diagonal_apply_ne _ hj.symm,
      Complex.ofReal_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Exact discrete `L²` norm conservation for the Golub--Welsch split-step scheme:
`∑ n, |c^{(m+1)}_n|^2 = ∑ n, |c^{(m)}_n|^2` for all `N`, `β`, and `τ`. -/
theorem sum_normSq_gpSplitStepGW (N : ℕ) (β τ : ℝ) (c : Fin N → ℂ) :
    ∑ n : Fin N, Complex.normSq (gpSplitStepGW N β τ c n) =
      ∑ n : Fin N, Complex.normSq (c n) := by
  rw [gpSplitStepGW_def, sum_normSq_orthFactor_mulVec]
  have hcancel :
      ∀ i : Fin N,
        Complex.normSq
          (((hermiteDiagFactorComplex N)⁻¹ *ᵥ
            (fun k : Fin N ↦ gpNonlinearFlow β τ
              ((hermiteDiagFactorComplex N *ᵥ
                ((hermiteOrthFactorComplex N)ᵀ *ᵥ gpLinearFlow τ c)) k))) i) =
        Complex.normSq (((hermiteOrthFactorComplex N)ᵀ *ᵥ gpLinearFlow τ c) i) := by
    intro i
    have hd_ne : (hermiteDiagVec N i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hermiteDiagVec_pos N i).ne'
    rw [inv_diagFactorComplex_mulVec_gpNonlinearFlow_diagFactorComplex_mulVec,
      gpNonlinearFlow_def, mul_div_assoc, mul_div_cancel_left₀ _ hd_ne, map_mul]
    have hre :
        (-Complex.I * (β : ℂ) * (τ : ℂ) *
          (Complex.normSq ((hermiteDiagVec N i : ℂ) *
            ((hermiteOrthFactorComplex N)ᵀ *ᵥ gpLinearFlow τ c) i) : ℂ)).re = 0 := by
      simp [mul_assoc]
    rw [normSq_exp_of_re_eq_zero hre, one_mul]
  simp_rw [hcancel]
  rw [sum_normSq_transpose_orthFactor_mulVec, sum_normSq_gpLinearFlow]

/-! ### Initial Wave-Packet Witness -/

/-- Initial condition `u_0(x) = √8 exp(-(x + 25)^2 / 8) exp(i x / 2)` used in the
Gross--Pitaevskii numerical experiment (`main.tex:484`). -/
def gpInitialWavePacket (x : ℝ) : ℂ :=
  Real.sqrt 8 * Complex.exp (-(((x : ℂ) + 25) ^ 2 / 8)) * Complex.exp (Complex.I * (x : ℂ) / 2)

/-- Definitional equation for `gpInitialWavePacket`. -/
theorem gpInitialWavePacket_def (x : ℝ) :
    gpInitialWavePacket x =
      Real.sqrt 8 * Complex.exp (-(((x : ℂ) + 25) ^ 2 / 8)) *
        Complex.exp (Complex.I * (x : ℂ) / 2) :=
  gpInitialWavePacket.eq_1 x

/-- The initial wave packet `gpInitialWavePacket x` is everywhere nonzero. -/
theorem gpInitialWavePacket_ne_zero (x : ℝ) :
    gpInitialWavePacket x ≠ 0 := by
  rw [gpInitialWavePacket_def]
  have hs8 : (Real.sqrt 8 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact mul_ne_zero (mul_ne_zero hs8 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

/-- Pointwise squared modulus `|u_0(x)|^2 = 8 exp(-(x + 25)^2 / 4)` of the initial wave packet. -/
theorem normSq_gpInitialWavePacket (x : ℝ) :
    Complex.normSq (gpInitialWavePacket x) = 8 * Real.exp (-((x + 25) ^ 2 / 4)) := by
  have hgauss : -(((x : ℂ) + 25) ^ 2 / 8) = ((-((x + 25) ^ 2 / 8) : ℝ) : ℂ) := by
    push_cast
    ring
  have hphase_re : (Complex.I * (x : ℂ) / 2).re = 0 := by
    simp
  have hexp_sq :
      Real.exp (-((x + 25) ^ 2 / 8)) ^ 2 = Real.exp (-((x + 25) ^ 2 / 4)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [gpInitialWavePacket_def, map_mul, map_mul, hgauss, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num), Complex.normSq_eq_norm_sq, Complex.norm_exp,
    Complex.ofReal_re, hexp_sq, normSq_exp_of_re_eq_zero hphase_re, mul_one]

/-- Nodal values of the initial wave packet `gpInitialWavePacket` at the `N` Gauss--Hermite
quadrature nodes. -/
def gpInitialNodeValues (N : ℕ) (i : Fin N) : ℂ :=
  gpInitialWavePacket (Polynomial.hermiteZero N i)

/-- Definitional equation for `gpInitialNodeValues`. -/
theorem gpInitialNodeValues_def (N : ℕ) (i : Fin N) :
    gpInitialNodeValues N i = gpInitialWavePacket (Polynomial.hermiteZero N i) :=
  gpInitialNodeValues.eq_1 N i

/-- Non-vacuity witness: for every `1 ≤ N`, the Hermite interpolant coefficients of
`gpInitialWavePacket` evolve under `gpSplitStepGW` with strictly positive discrete `L²` norm. -/
theorem sum_normSq_gpSplitStepGW_initial_pos {N : ℕ} (hN : 1 ≤ N) (β τ : ℝ) :
    0 < ∑ n : Fin N,
      Complex.normSq (gpSplitStepGW N β τ
        ((hermiteTransformMatrixComplex N)⁻¹ *ᵥ gpInitialNodeValues N) n) := by
  rw [sum_normSq_gpSplitStepGW]
  let c₀ := (hermiteTransformMatrixComplex N)⁻¹ *ᵥ gpInitialNodeValues N
  have hne : c₀ ≠ 0 := by
    intro hc0
    have hv : hermiteTransformMatrixComplex N *ᵥ c₀ = gpInitialNodeValues N := by
      dsimp only [c₀]
      rw [Matrix.mulVec_mulVec, hermiteTransformMatrixComplex_inv,
        hermiteTransformMatrixComplex_def, ← map_ofReal_mul, hermiteTransformMatrix_mul_inv,
        map_ofReal_one, Matrix.one_mulVec]
    rw [hc0, Matrix.mulVec_zero] at hv
    have h0 := congrFun hv ⟨0, hN⟩
    rw [Pi.zero_apply, gpInitialNodeValues_def] at h0
    exact gpInitialWavePacket_ne_zero _ h0.symm
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hne
  refine Finset.sum_pos' (fun n _ ↦ Complex.normSq_nonneg _) ⟨n₀, Finset.mem_univ n₀, ?_⟩
  exact Complex.normSq_pos.mpr hn₀

end Papers.arxiv_2604_02041

end
