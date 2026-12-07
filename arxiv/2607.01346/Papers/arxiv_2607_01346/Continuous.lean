module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous 1D Slab Micro-Macro Transport (MMT) System

This module formalizes Section 2 of Shaw and Anistratov (*Hybrid Two-Level Transport Method with
Solution Decomposition in Macro and Micro Components*, `arXiv:2607.01346v2`, `2026-08-07`): the
continuous 1D monoenergetic slab transport problem, the $P_1$ macro-micro decomposition, exact
Eddington and boundary closure factors, the two-level continuous MMT system, exact equivalence
theorems between the continuous transport problem and the continuous MMT system, and an explicit
positive uniform slab witness.

## Main declarations

- `scalarFlux`, `particleCurrent`, `secondMoment`, `inflowFluxPos`, `inflowFluxNeg`,
  `inflowCurrentPos`, `inflowCurrentNeg`: angular and half-range boundary moments on `[-1, 1]`,
  `[0, 1]`, and `[-1, 0]`, with `_def` unfolding lemmas.
- `integral_one_neg_one_one`, `integral_id_neg_one_one`, `integral_sq_neg_one_one`,
  `integral_cube_neg_one_one`, `integral_one_neg_one_zero`, `integral_id_neg_one_zero`,
  `integral_one_zero_one`, `integral_id_zero_one`: polynomial moment integrals over `[-1, 1]`,
  `[-1, 0]`, and `[0, 1]`.
- `macroP1`, `microSource`: the $P_1$ macro angular flux and micro transport source, together with
  exact angular moment identities (`scalarFlux_macroP1`, `particleCurrent_macroP1`,
  `secondMoment_macroP1`, `integral_microSource`, `integral_mul_microSource`).
- `eddingtonFactor`, `leftBoundaryFactor`, `rightBoundaryFactor`: exact variable Eddington and
  half-range boundary closure factors, including `[0, 1]` bounds, strict sign lemmas, and exact
  isotropic values `1 / 3`, `-1 / 2`, and `1 / 2`.
- `IsSlabTransportSolution`, `IsSlabMMTSolution`: continuous 1D slab transport problem and
  continuous two-level MMT system predicates.
- `isSlabMMTSolution_of_isSlabTransportSolution`, `microMoments_eq_zero_of_isSlabMMTSolution`,
  `isSlabTransportSolution_of_isSlabMMTSolution`: exact equivalence between the continuous slab
  transport problem and the continuous MMT system.
- `uniformSlab_isSlabTransportSolution`, `uniformSlab_isSlabMMTSolution`: explicit positive
  uniform-slab non-vacuity witness.

## Source correspondence

Equation numbers refer to `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv-v2.tex`
(`arXiv:2607.01346v2`, Section 2, lines 92--197):
- Eqs. (1)--(2) (lines 96--102): `IsSlabTransportSolution`.
- Eqs. (3)--(4), (8) (lines 110--119, 138--140): `macroP1`, `scalarFlux_macroP1`,
  `particleCurrent_macroP1`.
- Eqs. (5)--(7), (9) (lines 122--135, 145--147): `microSource`, `microSource_eq_macroP1`, and
  the micro problem components of `IsSlabMMTSolution`.
- Eqs. (10a)--(12) (lines 155--174): `inflowFluxPos`, `inflowFluxNeg`, `inflowCurrentPos`,
  `inflowCurrentNeg`, and the LOQD components of `IsSlabMMTSolution`.
- Eqs. (13)--(14b) (lines 177--189): `eddingtonFactor`, `leftBoundaryFactor`,
  `rightBoundaryFactor`.
- Equivalence of Section 2 formulation: `isSlabMMTSolution_of_isSlabTransportSolution`,
  `microMoments_eq_zero_of_isSlabMMTSolution`, `isSlabTransportSolution_of_isSlabMMTSolution`.

## Formalization Notes

Section 2 equivalence is formulated for classical $C^1$-in-$x$ solutions on $[0, X]$; note that
`microMoments_eq_zero_of_isSlabMMTSolution` and `isSlabTransportSolution_of_isSlabMMTSolution`
only require pointwise positivity $\Sigma_t(x) > 0$ without assuming continuity of $\Sigma_t$.
Piecewise-constant heterogeneous media are handled cellwise in Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2607_01346

open MeasureTheory Set Filter
open scoped Topology

/-! ### Angular and Half-Range Moments -/

/-- Zeroth angular moment (scalar flux) $\phi(x) = \int_{-1}^1 \psi(x, \mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def scalarFlux (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, ψ x μ

/-- First angular moment (particle current)
$J(x) = \int_{-1}^1 \mu\,\psi(x, \mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def particleCurrent (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * ψ x μ

/-- Second angular moment $\int_{-1}^1 \mu^2\,\psi(x, \mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def secondMoment (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ

/-- Left incoming half-range flux $\phi_{in}^+ = \int_0^1 \psi_{in}^+(\mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def inflowFluxPos (ψInPos : ℝ → ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, ψInPos μ

/-- Right incoming half-range flux
$\phi_{in}^- = \int_{-1}^0 \psi_{in}^-(\mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def inflowFluxNeg (ψInNeg : ℝ → ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..0, ψInNeg μ

/-- Left incoming half-range current
$J_{in}^+ = \int_0^1 \mu\,\psi_{in}^+(\mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def inflowCurrentPos (ψInPos : ℝ → ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, μ * ψInPos μ

/-- Right incoming half-range current
$J_{in}^- = \int_{-1}^0 \mu\,\psi_{in}^-(\mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def inflowCurrentNeg (ψInNeg : ℝ → ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ

/-- Unfolding lemma for `scalarFlux`. -/
theorem scalarFlux_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    scalarFlux ψ x = ∫ μ in (-1 : ℝ)..1, ψ x μ := rfl

/-- Unfolding lemma for `particleCurrent`. -/
theorem particleCurrent_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    particleCurrent ψ x = ∫ μ in (-1 : ℝ)..1, μ * ψ x μ := rfl

/-- Unfolding lemma for `secondMoment`. -/
theorem secondMoment_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    secondMoment ψ x = ∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ := rfl

/-- Unfolding lemma for `inflowFluxPos`. -/
theorem inflowFluxPos_def (ψInPos : ℝ → ℝ) :
    inflowFluxPos ψInPos = ∫ μ in (0 : ℝ)..1, ψInPos μ := rfl

/-- Unfolding lemma for `inflowFluxNeg`. -/
theorem inflowFluxNeg_def (ψInNeg : ℝ → ℝ) :
    inflowFluxNeg ψInNeg = ∫ μ in (-1 : ℝ)..0, ψInNeg μ := rfl

/-- Unfolding lemma for `inflowCurrentPos`. -/
theorem inflowCurrentPos_def (ψInPos : ℝ → ℝ) :
    inflowCurrentPos ψInPos = ∫ μ in (0 : ℝ)..1, μ * ψInPos μ := rfl

/-- Unfolding lemma for `inflowCurrentNeg`. -/
theorem inflowCurrentNeg_def (ψInNeg : ℝ → ℝ) :
    inflowCurrentNeg ψInNeg = ∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ := rfl

/-- Exact integral of $1$ over $[-1, 1]$. -/
theorem integral_one_neg_one_one : ∫ _μ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by
  norm_num [intervalIntegral.integral_const]

/-- Exact integral of $\mu$ over $[-1, 1]$. -/
theorem integral_id_neg_one_one : ∫ μ in (-1 : ℝ)..1, μ = 0 := by
  norm_num [integral_id]

/-- Exact integral of $\mu^2$ over $[-1, 1]$. -/
theorem integral_sq_neg_one_one : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = (2 / 3 : ℝ) := by
  norm_num [integral_pow]

/-- Exact integral of $\mu^3$ over $[-1, 1]$. -/
theorem integral_cube_neg_one_one : ∫ μ in (-1 : ℝ)..1, μ ^ 3 = 0 := by
  norm_num [integral_pow]

/-- Exact integral of $1$ over $[-1, 0]$. -/
theorem integral_one_neg_one_zero : ∫ _μ in (-1 : ℝ)..0, (1 : ℝ) = 1 := by
  norm_num [intervalIntegral.integral_const]

/-- Exact integral of $\mu$ over $[-1, 0]$. -/
theorem integral_id_neg_one_zero : ∫ μ in (-1 : ℝ)..0, μ = (-1 / 2 : ℝ) := by
  norm_num [integral_id]

/-- Exact integral of $1$ over $[0, 1]$. -/
theorem integral_one_zero_one : ∫ _μ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
  norm_num [intervalIntegral.integral_const]

/-- Exact integral of $\mu$ over $[0, 1]$. -/
theorem integral_id_zero_one : ∫ μ in (0 : ℝ)..1, μ = (1 / 2 : ℝ) := by
  norm_num [integral_id]

/-- Linearity of `scalarFlux` under pointwise addition. -/
theorem scalarFlux_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (h₁ : IntervalIntegrable (ψ₁ x) volume (-1) 1)
    (h₂ : IntervalIntegrable (ψ₂ x) volume (-1) 1) :
    scalarFlux (fun y μ ↦ ψ₁ y μ + ψ₂ y μ) x = scalarFlux ψ₁ x + scalarFlux ψ₂ x :=
  intervalIntegral.integral_add h₁ h₂

/-- Linearity of `scalarFlux` under scalar multiplication. -/
theorem scalarFlux_smul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    scalarFlux (fun y μ ↦ c * ψ y μ) x = c * scalarFlux ψ x :=
  intervalIntegral.integral_const_mul c (ψ x)

/-- Linearity of `particleCurrent` under pointwise addition. -/
theorem particleCurrent_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (h₁ : IntervalIntegrable (fun μ ↦ μ * ψ₁ x μ) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun μ ↦ μ * ψ₂ x μ) volume (-1) 1) :
    particleCurrent (fun y μ ↦ ψ₁ y μ + ψ₂ y μ) x =
      particleCurrent ψ₁ x + particleCurrent ψ₂ x := by
  simp only [particleCurrent_def]
  have hmul : (fun μ ↦ μ * (ψ₁ x μ + ψ₂ x μ)) = fun μ ↦ μ * ψ₁ x μ + μ * ψ₂ x μ := by
    ext μ; ring
  rw [hmul, intervalIntegral.integral_add h₁ h₂]

/-- Linearity of `particleCurrent` under scalar multiplication. -/
theorem particleCurrent_smul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    particleCurrent (fun y μ ↦ c * ψ y μ) x = c * particleCurrent ψ x := by
  simp only [particleCurrent_def]
  have hmul : (fun μ ↦ μ * (c * ψ x μ)) = fun μ ↦ c * (μ * ψ x μ) := by
    ext μ; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- Linearity of `secondMoment` under pointwise addition. -/
theorem secondMoment_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (h₁ : IntervalIntegrable (fun μ ↦ μ ^ 2 * ψ₁ x μ) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun μ ↦ μ ^ 2 * ψ₂ x μ) volume (-1) 1) :
    secondMoment (fun y μ ↦ ψ₁ y μ + ψ₂ y μ) x = secondMoment ψ₁ x + secondMoment ψ₂ x := by
  simp only [secondMoment_def]
  have hmul : (fun μ ↦ μ ^ 2 * (ψ₁ x μ + ψ₂ x μ)) =
      fun μ ↦ μ ^ 2 * ψ₁ x μ + μ ^ 2 * ψ₂ x μ := by
    ext μ; ring
  rw [hmul, intervalIntegral.integral_add h₁ h₂]

/-! ### Macro $P_1$ Component and Micro Source -/

/-- The $P_1$ macro component $\Psi(x, \mu) = \frac{1}{2}(\phi(x) + 3\mu J(x))$. -/
@[expose] noncomputable def macroP1 (φ J : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (φ x + 3 * μ * J x)

/-- Unfolding lemma for `macroP1`. -/
theorem macroP1_def (φ J : ℝ → ℝ) (x μ : ℝ) :
    macroP1 φ J x μ = (1 / 2 : ℝ) * (φ x + 3 * μ * J x) := rfl

/-- The micro transport equation source term $Q_\Psi(x, \mu)$. -/
@[expose] noncomputable def microSource (sigmaT sigmaS q φ J φ' J' : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (sigmaS x * φ x + q x - μ * (φ' x + 3 * μ * J' x) - sigmaT x * (φ x + 3 * μ * J x))

/-- Unfolding lemma for `microSource`. -/
theorem microSource_def (sigmaT sigmaS q φ J φ' J' : ℝ → ℝ) (x μ : ℝ) :
    microSource sigmaT sigmaS q φ J φ' J' x μ = (1 / 2 : ℝ) *
      (sigmaS x * φ x + q x - μ * (φ' x + 3 * μ * J' x) - sigmaT x * (φ x + 3 * μ * J x)) := rfl

/-- Algebraic equivalence between the expanded and $P_1$-written forms of `microSource`. -/
theorem microSource_eq_macroP1 (sigmaT sigmaS q φ J φ' J' : ℝ → ℝ) (x μ : ℝ) :
    microSource sigmaT sigmaS q φ J φ' J' x μ =
      (1 / 2 : ℝ) * (sigmaS x * φ x + q x) - μ * macroP1 φ' J' x μ -
        sigmaT x * macroP1 φ J x μ := by
  simp only [microSource_def, macroP1_def]
  ring

/-- The $P_1$ macro component preserves the scalar flux:
$\int_{-1}^1 \Psi(x, \mu)\,\mathrm{d}\mu = \phi(x)$. -/
theorem scalarFlux_macroP1 (φ J : ℝ → ℝ) (x : ℝ) :
    scalarFlux (macroP1 φ J) x = φ x := by
  simp only [scalarFlux_def, macroP1_def]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ φ x) volume (-1) 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ 3 * μ * J x) volume (-1) 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable (-1) 1
  have hrew : (fun μ : ℝ ↦ 3 * μ * J x) = fun μ ↦ (3 * J x) * μ := by
    ext μ; ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2, hrew,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id_neg_one_one, smul_eq_mul]
  ring

/-- The $P_1$ macro component preserves the particle current:
$\int_{-1}^1 \mu\,\Psi(x, \mu)\,\mathrm{d}\mu = J(x)$. -/
theorem particleCurrent_macroP1 (φ J : ℝ → ℝ) (x : ℝ) :
    particleCurrent (macroP1 φ J) x = J x := by
  simp only [particleCurrent_def, macroP1_def]
  have hrew : (fun μ : ℝ ↦ μ * ((1 / 2 : ℝ) * (φ x + 3 * μ * J x))) =
      fun μ ↦ ((1 / 2 : ℝ) * φ x) * μ + ((3 / 2 : ℝ) * J x) * μ ^ 2 := by
    ext μ; ring
  have h1 : IntervalIntegrable (fun μ : ℝ ↦ ((1 / 2 : ℝ) * φ x) * μ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ ((3 / 2 : ℝ) * J x) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  rw [hrew, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id_neg_one_one, integral_sq_neg_one_one]
  ring

/-- Second angular moment of the $P_1$ macro component:
$\int_{-1}^1 \mu^2\,\Psi(x, \mu)\,\mathrm{d}\mu = \frac{1}{3}\phi(x)$. -/
theorem secondMoment_macroP1 (φ J : ℝ → ℝ) (x : ℝ) :
    secondMoment (macroP1 φ J) x = (1 / 3 : ℝ) * φ x := by
  simp only [secondMoment_def, macroP1_def]
  have hrew : (fun μ : ℝ ↦ μ ^ 2 * ((1 / 2 : ℝ) * (φ x + 3 * μ * J x))) =
      fun μ ↦ ((1 / 2 : ℝ) * φ x) * μ ^ 2 + ((3 / 2 : ℝ) * J x) * μ ^ 3 := by
    ext μ; ring
  have h1 : IntervalIntegrable (fun μ : ℝ ↦ ((1 / 2 : ℝ) * φ x) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ ((3 / 2 : ℝ) * J x) * μ ^ 3) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable (-1) 1
  rw [hrew, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_cube_neg_one_one]
  ring

/-- Zeroth angular moment of the micro source $Q_\Psi(x, \mu)$. -/
theorem integral_microSource (sigmaT sigmaS q φ J φ' J' : ℝ → ℝ) (x : ℝ) :
    ∫ μ in (-1 : ℝ)..1, microSource sigmaT sigmaS q φ J φ' J' x μ =
      sigmaS x * φ x + q x - J' x - sigmaT x * φ x := by
  simp only [microSource_def]
  have hrew : (fun μ : ℝ ↦ (1 / 2 : ℝ) *
      (sigmaS x * φ x + q x - μ * (φ' x + 3 * μ * J' x) - sigmaT x * (φ x + 3 * μ * J x))) =
      fun μ ↦ (((1 / 2 : ℝ) * (sigmaS x * φ x + q x - sigmaT x * φ x)) * 1 +
        ((-(1 / 2 : ℝ)) * (φ' x + 3 * sigmaT x * J x)) * μ) +
        ((-(3 / 2 : ℝ) * J' x) * μ ^ 2) := by
    ext μ; ring
  have h1 : IntervalIntegrable
      (fun _ : ℝ ↦ ((1 / 2 : ℝ) * (sigmaS x * φ x + q x - sigmaT x * φ x)) * (1 : ℝ))
      volume (-1) 1 :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable
      (fun μ : ℝ ↦ ((-(1 / 2 : ℝ)) * (φ' x + 3 * sigmaT x * J x)) * μ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have h3 : IntervalIntegrable (fun μ : ℝ ↦ (-(3 / 2 : ℝ) * J' x) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  rw [hrew, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_neg_one_one, integral_id_neg_one_one,
    integral_sq_neg_one_one]
  ring

/-- First angular moment of the micro source $Q_\Psi(x, \mu)$. -/
theorem integral_mul_microSource (sigmaT sigmaS q φ J φ' J' : ℝ → ℝ) (x : ℝ) :
    ∫ μ in (-1 : ℝ)..1, μ * microSource sigmaT sigmaS q φ J φ' J' x μ =
      -(1 / 3 : ℝ) * φ' x - sigmaT x * J x := by
  simp only [microSource_def]
  have hrew : (fun μ : ℝ ↦ μ * ((1 / 2 : ℝ) *
      (sigmaS x * φ x + q x - μ * (φ' x + 3 * μ * J' x) - sigmaT x * (φ x + 3 * μ * J x)))) =
      fun μ ↦ (((1 / 2 : ℝ) * (sigmaS x * φ x + q x - sigmaT x * φ x)) * μ +
        ((-(1 / 2 : ℝ)) * (φ' x + 3 * sigmaT x * J x)) * μ ^ 2) +
        ((-(3 / 2 : ℝ) * J' x) * μ ^ 3) := by
    ext μ; ring
  have h1 : IntervalIntegrable
      (fun μ : ℝ ↦ ((1 / 2 : ℝ) * (sigmaS x * φ x + q x - sigmaT x * φ x)) * μ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable
      (fun μ : ℝ ↦ ((-(1 / 2 : ℝ)) * (φ' x + 3 * sigmaT x * J x)) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  have h3 : IntervalIntegrable (fun μ : ℝ ↦ (-(3 / 2 : ℝ) * J' x) * μ ^ 3) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable (-1) 1
  rw [hrew, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id_neg_one_one, integral_sq_neg_one_one,
    integral_cube_neg_one_one]
  ring

/-! ### Exact Eddington and Boundary Closures -/

/-- Exact quasidiffusion (Eddington) factor $E(x)$ for an angular flux $\psi$. -/
@[expose] noncomputable def eddingtonFactor (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  secondMoment ψ x / scalarFlux ψ x

/-- Exact left half-range boundary closure factor $C_L$ at $x = 0$. -/
@[expose] noncomputable def leftBoundaryFactor (ψ : ℝ → ℝ → ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ) / (∫ μ in (-1 : ℝ)..0, ψ 0 μ)

/-- Exact right half-range boundary closure factor $C_R$ at $x = X$. -/
@[expose] noncomputable def rightBoundaryFactor (ψ : ℝ → ℝ → ℝ) (X : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, μ * ψ X μ) / (∫ μ in (0 : ℝ)..1, ψ X μ)

/-- Unfolding lemma for `eddingtonFactor`. -/
theorem eddingtonFactor_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    eddingtonFactor ψ x = secondMoment ψ x / scalarFlux ψ x := rfl

/-- Unfolding lemma for `leftBoundaryFactor`. -/
theorem leftBoundaryFactor_def (ψ : ℝ → ℝ → ℝ) :
    leftBoundaryFactor ψ =
      (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ) / (∫ μ in (-1 : ℝ)..0, ψ 0 μ) := rfl

/-- Unfolding lemma for `rightBoundaryFactor`. -/
theorem rightBoundaryFactor_def (ψ : ℝ → ℝ → ℝ) (X : ℝ) :
    rightBoundaryFactor ψ X =
      (∫ μ in (0 : ℝ)..1, μ * ψ X μ) / (∫ μ in (0 : ℝ)..1, ψ X μ) := rfl

/-- Nonnegativity of `secondMoment` for nonnegative angular flux on `[-1, 1]`. -/
theorem secondMoment_nonneg_of_nonneg {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hnonneg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ ψ x μ) :
    0 ≤ secondMoment ψ x :=
  intervalIntegral.integral_nonneg (by norm_num) fun μ hμ ↦
    mul_nonneg (sq_nonneg μ) (hnonneg μ hμ)

/-- Upper bound `secondMoment ψ x ≤ scalarFlux ψ x` for continuous nonnegative angular flux. -/
theorem secondMoment_le_scalarFlux {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousOn (ψ x) (Icc (-1) 1))
    (hnonneg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ ψ x μ) :
    secondMoment ψ x ≤ scalarFlux ψ x := by
  have hi2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * ψ x μ) volume (-1) 1 :=
    ((continuous_pow 2).continuousOn.mul hcont).intervalIntegrable_of_Icc (by norm_num)
  have hi0 : IntervalIntegrable (ψ x) volume (-1) 1 := hcont.intervalIntegrable_of_Icc (by norm_num)
  refine intervalIntegral.integral_mono_on (by norm_num) hi2 hi0 fun μ hμ ↦ ?_
  have hsq : μ ^ 2 ≤ 1 := by nlinarith [hμ.1, hμ.2]
  exact mul_le_of_le_one_left (hnonneg μ hμ) hsq

/-- Bounds `0 ≤ eddingtonFactor ψ x ≤ 1` for continuous nonnegative angular flux with positive
scalar flux. -/
theorem eddingtonFactor_nonneg_le_one {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousOn (ψ x) (Icc (-1) 1))
    (hnonneg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ ψ x μ)
    (hpos : 0 < scalarFlux ψ x) :
    0 ≤ eddingtonFactor ψ x ∧ eddingtonFactor ψ x ≤ 1 :=
  ⟨div_nonneg (secondMoment_nonneg_of_nonneg hnonneg) hpos.le,
    (div_le_one hpos).mpr (secondMoment_le_scalarFlux hcont hnonneg)⟩

/-- Strict positivity `0 < eddingtonFactor ψ x` when `ψ x` is continuous, nonnegative, and has
positive scalar flux on `[-1, 1]`. -/
theorem eddingtonFactor_pos {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousOn (ψ x) (Icc (-1) 1))
    (hnonneg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ ψ x μ)
    (hpos : 0 < scalarFlux ψ x) :
    0 < eddingtonFactor ψ x := by
  refine div_pos ?_ hpos
  have hex : ∃ c ∈ Icc (-1 : ℝ) 1, c ≠ 0 ∧ 0 < ψ x c := by
    by_contra hno
    push Not at hno
    have hle0 : ∀ μ ∈ Icc (-1 : ℝ) 1, μ ≠ 0 → ψ x μ ≤ 0 := fun μ hμ hne ↦ hno μ hμ hne
    have hzero_on : EqOn (ψ x) 0 (Icc (-1) 1 \ {0}) := fun μ hμ ↦
      le_antisymm (hle0 μ hμ.1 hμ.2) (hnonneg μ hμ.1)
    have h0_eq : ψ x 0 = 0 := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (𝓝[Icc (-1 : ℝ) 1] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat) ?_
        filter_upwards with n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
        exact ⟨by linarith [div_pos one_pos hn1], hle1⟩
      have htend : Filter.Tendsto (fun n : ℕ ↦ ψ x ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (𝓝 (ψ x 0)) := (hcont 0 (by constructor <;> norm_num)).tendsto.comp hseq
      have hev : (fun n : ℕ ↦ ψ x ((1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
        ext n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ Icc (-1 : ℝ) 1 \ {0} :=
          ⟨⟨by linarith [div_pos one_pos hn1], div_le_one_of_le₀ (by linarith) hn1.le⟩,
            div_ne_zero one_ne_zero hn1.ne'⟩
        exact hzero_on hmem
      rw [hev] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    have hle_zero : scalarFlux ψ x ≤ 0 := by
      have h0 : scalarFlux ψ x = ∫ _μ in (-1 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hμ
        by_cases hμ0 : μ = 0
        · subst hμ0; exact h0_eq
        · exact hzero_on ⟨hμ, hμ0⟩
      rw [h0, intervalIntegral.integral_zero]
    linarith
  rcases hex with ⟨c, hc, hc0, hψc⟩
  have hc2 : 0 < c ^ 2 * ψ x c := mul_pos (sq_pos_iff.mpr hc0) hψc
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 1) continuousOn_const ((continuous_pow 2).continuousOn.mul hcont)
    (fun μ hμ ↦ mul_nonneg (sq_nonneg μ) (hnonneg μ (Ioc_subset_Icc_self hμ))) ⟨c, hc, hc2⟩
  simpa [secondMoment_def, intervalIntegral.integral_zero] using hlt

/-- Strict negativity `leftBoundaryFactor ψ < 0` when `ψ 0` is continuous and nonnegative on
`[-1, 0]` with positive outgoing integral $\int_{-1}^0 \psi(0, \mu)\,\mathrm{d}\mu > 0$. -/
theorem leftBoundaryFactor_neg {ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (ψ 0) (Icc (-1) 0))
    (hnonneg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ ψ 0 μ)
    (hpos : 0 < ∫ μ in (-1 : ℝ)..0, ψ 0 μ) :
    leftBoundaryFactor ψ < 0 := by
  rw [leftBoundaryFactor_def, div_neg_iff]
  refine Or.inr ⟨?_, hpos⟩
  have hex : ∃ c ∈ Icc (-1 : ℝ) 0, c < 0 ∧ 0 < ψ 0 c := by
    by_contra hno
    push Not at hno
    have hzero_on : EqOn (ψ 0) 0 (Ico (-1 : ℝ) 0) := fun μ hμ ↦
      le_antisymm (hno μ (Ico_subset_Icc_self hμ) hμ.2) (hnonneg μ (Ico_subset_Icc_self hμ))
    have h0_eq : ψ 0 0 = 0 := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (𝓝[Icc (-1 : ℝ) 0] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        · filter_upwards with n
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hge : (-1 : ℝ) ≤ -((1 : ℝ) / ((n : ℝ) + 1)) := by
            rw [neg_le_neg_iff]
            exact div_le_one_of_le₀ (by linarith) hn1.le
          exact ⟨hge, by linarith [div_pos one_pos hn1]⟩
      have htend : Filter.Tendsto (fun n : ℕ ↦ ψ 0 (-((1 : ℝ) / ((n : ℝ) + 1))))
          Filter.atTop (𝓝 (ψ 0 0)) := (hcont 0 (by constructor <;> norm_num)).tendsto.comp hseq
      have hev : (fun n : ℕ ↦ ψ 0 (-((1 : ℝ) / ((n : ℝ) + 1)))) = fun _ ↦ 0 := by
        ext n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmem : -((1 : ℝ) / ((n : ℝ) + 1)) ∈ Ico (-1 : ℝ) 0 := by
          refine ⟨?_, by rw [neg_lt_zero]; positivity⟩
          rw [neg_le_neg_iff]
          exact div_le_one_of_le₀ (by linarith) hn1.le
        exact hzero_on hmem
      rw [hev] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    have hle_zero : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≤ 0 := by
      have h0 : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) = ∫ _μ in (-1 : ℝ)..0, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hμ
        rcases eq_or_lt_of_le hμ.2 with h0 | hlt
        · subst h0; exact h0_eq
        · exact hzero_on ⟨hμ.1, hlt⟩
      rw [h0, intervalIntegral.integral_zero]
    linarith
  rcases hex with ⟨c, hc, hc_neg, hψc⟩
  have hc_mul : c * ψ 0 c < 0 := mul_neg_of_neg_of_pos hc_neg hψc
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 0) (continuousOn_id.mul hcont) continuousOn_const
    (fun μ hμ ↦ mul_nonpos_of_nonpos_of_nonneg (Ioc_subset_Icc_self hμ).2
      (hnonneg μ (Ioc_subset_Icc_self hμ)))
    ⟨c, hc, hc_mul⟩
  simpa [intervalIntegral.integral_zero] using hlt

/-- Strict positivity `0 < rightBoundaryFactor ψ X` when `ψ X` is continuous and nonnegative on
`[0, 1]` with positive outgoing integral $\int_0^1 \psi(X, \mu)\,\mathrm{d}\mu > 0$. -/
theorem rightBoundaryFactor_pos {ψ : ℝ → ℝ → ℝ} {X : ℝ}
    (hcont : ContinuousOn (ψ X) (Icc 0 1))
    (hnonneg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ ψ X μ)
    (hpos : 0 < ∫ μ in (0 : ℝ)..1, ψ X μ) :
    0 < rightBoundaryFactor ψ X := by
  rw [rightBoundaryFactor_def]
  refine div_pos ?_ hpos
  have hex : ∃ c ∈ Icc (0 : ℝ) 1, 0 < c ∧ 0 < ψ X c := by
    by_contra hno
    push Not at hno
    have hzero_on : EqOn (ψ X) 0 (Ioc (0 : ℝ) 1) := fun μ hμ ↦
      le_antisymm (hno μ (Ioc_subset_Icc_self hμ) hμ.1) (hnonneg μ (Ioc_subset_Icc_self hμ))
    have h0_eq : ψ X 0 = 0 := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat) ?_
        filter_upwards with n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact ⟨(div_pos one_pos hn1).le, div_le_one_of_le₀ (by linarith) hn1.le⟩
      have htend : Filter.Tendsto (fun n : ℕ ↦ ψ X ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (𝓝 (ψ X 0)) := (hcont 0 (by constructor <;> norm_num)).tendsto.comp hseq
      have hev : (fun n : ℕ ↦ ψ X ((1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
        ext n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact hzero_on ⟨div_pos one_pos hn1, div_le_one_of_le₀ (by linarith) hn1.le⟩
      rw [hev] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    have hle_zero : (∫ μ in (0 : ℝ)..1, ψ X μ) ≤ 0 := by
      have h0 : (∫ μ in (0 : ℝ)..1, ψ X μ) = ∫ _μ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hμ
        rcases eq_or_lt_of_le hμ.1 with h0 | hlt
        · subst h0; exact h0_eq
        · exact hzero_on ⟨hlt, hμ.2⟩
      rw [h0, intervalIntegral.integral_zero]
    linarith
  rcases hex with ⟨c, hc, hc_pos, hψc⟩
  have hc_mul : 0 < c * ψ X c := mul_pos hc_pos hψc
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) continuousOn_const (continuousOn_id.mul hcont)
    (fun μ hμ ↦ mul_nonneg hμ.1.le (hnonneg μ (Ioc_subset_Icc_self hμ)))
    ⟨c, hc, hc_mul⟩
  simpa [intervalIntegral.integral_zero] using hlt

/-- Exact isotropic Eddington factor $E(x) = 1 / 3$. -/
theorem eddingtonFactor_isotropic {φ : ℝ → ℝ} {x : ℝ} (hφ : φ x ≠ 0) :
    eddingtonFactor (macroP1 φ (fun _ ↦ 0)) x = (1 / 3 : ℝ) := by
  rw [eddingtonFactor_def, secondMoment_macroP1, scalarFlux_macroP1]
  field_simp [hφ]

/-- Exact isotropic left boundary factor $C_L = -1 / 2$. -/
theorem leftBoundaryFactor_isotropic {φ : ℝ → ℝ} (hφ : φ 0 ≠ 0) :
    leftBoundaryFactor (macroP1 φ (fun _ ↦ 0)) = (-1 / 2 : ℝ) := by
  simp only [leftBoundaryFactor_def, macroP1_def]
  have h1 : (∫ μ in (-1 : ℝ)..0, μ * ((1 / 2 : ℝ) * (φ 0 + 3 * μ * 0))) =
      ((1 / 2 : ℝ) * φ 0) * (-1 / 2 : ℝ) := by
    have hrew : (fun μ : ℝ ↦ μ * ((1 / 2 : ℝ) * (φ 0 + 3 * μ * 0))) =
        fun μ ↦ ((1 / 2 : ℝ) * φ 0) * μ := by ext μ; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id_neg_one_zero]
  have h2 : (∫ μ in (-1 : ℝ)..0, (1 / 2 : ℝ) * (φ 0 + 3 * μ * 0)) =
      ((1 / 2 : ℝ) * φ 0) := by
    have hrew : (fun μ : ℝ ↦ (1 / 2 : ℝ) * (φ 0 + 3 * μ * 0)) =
        fun _ ↦ ((1 / 2 : ℝ) * φ 0) * (1 : ℝ) := by ext μ; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_one_neg_one_zero, mul_one]
  rw [h1, h2]
  field_simp [hφ]

/-- Exact isotropic right boundary factor $C_R = 1 / 2$. -/
theorem rightBoundaryFactor_isotropic {φ : ℝ → ℝ} {X : ℝ} (hφ : φ X ≠ 0) :
    rightBoundaryFactor (macroP1 φ (fun _ ↦ 0)) X = (1 / 2 : ℝ) := by
  simp only [rightBoundaryFactor_def, macroP1_def]
  have h1 : (∫ μ in (0 : ℝ)..1, μ * ((1 / 2 : ℝ) * (φ X + 3 * μ * 0))) =
      ((1 / 2 : ℝ) * φ X) * (1 / 2 : ℝ) := by
    have hrew : (fun μ : ℝ ↦ μ * ((1 / 2 : ℝ) * (φ X + 3 * μ * 0))) =
        fun μ ↦ ((1 / 2 : ℝ) * φ X) * μ := by ext μ; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id_zero_one]
  have h2 : (∫ μ in (0 : ℝ)..1, (1 / 2 : ℝ) * (φ X + 3 * μ * 0)) =
      ((1 / 2 : ℝ) * φ X) := by
    have hrew : (fun μ : ℝ ↦ (1 / 2 : ℝ) * (φ X + 3 * μ * 0)) =
        fun _ ↦ ((1 / 2 : ℝ) * φ X) * (1 : ℝ) := by ext μ; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_one_zero_one, mul_one]
  rw [h1, h2]
  field_simp [hφ]

/-! ### Continuous 1D Slab Transport and MMT Systems -/

/-- Classical solution predicate for the steady-state monoenergetic 1D slab transport problem on
$[0, X] \times [-1, 1]$ with prescribed incoming boundary fluxes $\psi_{in}^+$ ($\mu \in (0, 1]$)
and $\psi_{in}^-$ ($\mu \in [-1, 0)$). -/
@[expose] def IsSlabTransportSolution (X : ℝ) (sigmaT sigmaS q ψInPos ψInNeg : ℝ → ℝ)
    (ψ ψx : ℝ → ℝ → ℝ) : Prop :=
  0 < X ∧
    ContinuousOn (Function.uncurry ψ) (Icc 0 X ×ˢ Icc (-1) 1) ∧
    ContinuousOn (Function.uncurry ψx) (Icc 0 X ×ˢ Icc (-1) 1) ∧
    (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ψ t μ) (ψx x μ) (Icc 0 X) x) ∧
    (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      μ * ψx x μ + sigmaT x * ψ x μ = (1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x)) ∧
    (∀ μ ∈ Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
    (∀ μ ∈ Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)

/-- Unfolding lemma for `IsSlabTransportSolution`. -/
@[simp, grind =] theorem isSlabTransportSolution_iff (X : ℝ)
    (sigmaT sigmaS q ψInPos ψInNeg : ℝ → ℝ) (ψ ψx : ℝ → ℝ → ℝ) :
    IsSlabTransportSolution X sigmaT sigmaS q ψInPos ψInNeg ψ ψx ↔
      0 < X ∧
        ContinuousOn (Function.uncurry ψ) (Icc 0 X ×ˢ Icc (-1) 1) ∧
        ContinuousOn (Function.uncurry ψx) (Icc 0 X ×ˢ Icc (-1) 1) ∧
        (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
          HasDerivWithinAt (fun t ↦ ψ t μ) (ψx x μ) (Icc 0 X) x) ∧
        (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
          μ * ψx x μ + sigmaT x * ψ x μ = (1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x)) ∧
        (∀ μ ∈ Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
        (∀ μ ∈ Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :=
  Iff.rfl

/-- Classical solution predicate for the continuous two-level micro-macro transport (MMT) system
on $[0, X]$ coupling the high-order micro transport problem for $\delta\psi$, the low-order
quasidiffusion (LOQD) equations for $(\phi, J)$, and the exact closures $(E, C_L, C_R)$. -/
@[expose] def IsSlabMMTSolution (X : ℝ) (sigmaT sigmaS q ψInPos ψInNeg : ℝ → ℝ)
    (φ φ' J J' E Eφ' : ℝ → ℝ) (C_L C_R : ℝ) (δψ δψx : ℝ → ℝ → ℝ) : Prop :=
  let ψ : ℝ → ℝ → ℝ := fun x μ ↦ macroP1 φ J x μ + δψ x μ
  0 < X ∧
    ContinuousOn φ (Icc 0 X) ∧ ContinuousOn φ' (Icc 0 X) ∧
    ContinuousOn J (Icc 0 X) ∧ ContinuousOn J' (Icc 0 X) ∧
    ContinuousOn E (Icc 0 X) ∧
    (∀ x ∈ Icc 0 X, HasDerivWithinAt φ (φ' x) (Icc 0 X) x) ∧
    (∀ x ∈ Icc 0 X, HasDerivWithinAt J (J' x) (Icc 0 X) x) ∧
    (∀ x ∈ Icc 0 X, HasDerivWithinAt (fun t ↦ E t * φ t) (Eφ' x) (Icc 0 X) x) ∧
    ContinuousOn (Function.uncurry δψ) (Icc 0 X ×ˢ Icc (-1) 1) ∧
    ContinuousOn (Function.uncurry δψx) (Icc 0 X ×ˢ Icc (-1) 1) ∧
    (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ δψ t μ) (δψx x μ) (Icc 0 X) x) ∧
    (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      μ * δψx x μ + sigmaT x * δψ x μ = microSource sigmaT sigmaS q φ J φ' J' x μ) ∧
    (∀ μ ∈ Ioc (0 : ℝ) 1, δψ 0 μ = ψInPos μ - macroP1 φ J 0 μ) ∧
    (∀ μ ∈ Ico (-1 : ℝ) 0, δψ X μ = ψInNeg μ - macroP1 φ J X μ) ∧
    (∀ x ∈ Icc 0 X, J' x + (sigmaT x - sigmaS x) * φ x = q x) ∧
    (∀ x ∈ Icc 0 X, Eφ' x + sigmaT x * J x = 0) ∧
    J 0 = C_L * (φ 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos ∧
    J X = C_R * (φ X - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg ∧
    (∀ x ∈ Icc 0 X, scalarFlux ψ x ≠ 0) ∧
    (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≠ 0 ∧
    (∫ μ in (0 : ℝ)..1, ψ X μ) ≠ 0 ∧
    (∀ x ∈ Icc 0 X, E x = eddingtonFactor ψ x) ∧
    C_L = leftBoundaryFactor ψ ∧
    C_R = rightBoundaryFactor ψ X

/-- Unfolding lemma for `IsSlabMMTSolution`. -/
@[simp, grind =] theorem isSlabMMTSolution_iff (X : ℝ) (sigmaT sigmaS q ψInPos ψInNeg : ℝ → ℝ)
    (φ φ' J J' E Eφ' : ℝ → ℝ) (C_L C_R : ℝ) (δψ δψx : ℝ → ℝ → ℝ) :
    IsSlabMMTSolution X sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' C_L C_R δψ δψx ↔
      (let ψ : ℝ → ℝ → ℝ := fun x μ ↦ macroP1 φ J x μ + δψ x μ
      0 < X ∧
        ContinuousOn φ (Icc 0 X) ∧ ContinuousOn φ' (Icc 0 X) ∧
        ContinuousOn J (Icc 0 X) ∧ ContinuousOn J' (Icc 0 X) ∧
        ContinuousOn E (Icc 0 X) ∧
        (∀ x ∈ Icc 0 X, HasDerivWithinAt φ (φ' x) (Icc 0 X) x) ∧
        (∀ x ∈ Icc 0 X, HasDerivWithinAt J (J' x) (Icc 0 X) x) ∧
        (∀ x ∈ Icc 0 X, HasDerivWithinAt (fun t ↦ E t * φ t) (Eφ' x) (Icc 0 X) x) ∧
        ContinuousOn (Function.uncurry δψ) (Icc 0 X ×ˢ Icc (-1) 1) ∧
        ContinuousOn (Function.uncurry δψx) (Icc 0 X ×ˢ Icc (-1) 1) ∧
        (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
          HasDerivWithinAt (fun t ↦ δψ t μ) (δψx x μ) (Icc 0 X) x) ∧
        (∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
          μ * δψx x μ + sigmaT x * δψ x μ = microSource sigmaT sigmaS q φ J φ' J' x μ) ∧
        (∀ μ ∈ Ioc (0 : ℝ) 1, δψ 0 μ = ψInPos μ - macroP1 φ J 0 μ) ∧
        (∀ μ ∈ Ico (-1 : ℝ) 0, δψ X μ = ψInNeg μ - macroP1 φ J X μ) ∧
        (∀ x ∈ Icc 0 X, J' x + (sigmaT x - sigmaS x) * φ x = q x) ∧
        (∀ x ∈ Icc 0 X, Eφ' x + sigmaT x * J x = 0) ∧
        J 0 = C_L * (φ 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos ∧
        J X = C_R * (φ X - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg ∧
        (∀ x ∈ Icc 0 X, scalarFlux ψ x ≠ 0) ∧
        (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≠ 0 ∧
        (∫ μ in (0 : ℝ)..1, ψ X μ) ≠ 0 ∧
        (∀ x ∈ Icc 0 X, E x = eddingtonFactor ψ x) ∧
        C_L = leftBoundaryFactor ψ ∧
        C_R = rightBoundaryFactor ψ X) :=
  Iff.rfl

/-! ### Exact Equivalence Theorems -/

private lemma continuousOn_slice_right {F : ℝ → ℝ → ℝ} {s t : Set ℝ} {x : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ t)) (hx : x ∈ s) :
    ContinuousOn (F x) t :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩

private lemma hasDerivWithinAt_angularMoment {w wx : ℝ → ℝ → ℝ} {X : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 X ×ˢ Icc (-1) 1))
    (hwx : ContinuousOn (Function.uncurry wx) (Icc 0 X ×ˢ Icc (-1) 1))
    (hderiv : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ w t μ) (wx x μ) (Icc 0 X) x)
    (k : ℕ) :
    ContinuousOn (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * w x μ) (Icc 0 X) ∧
      ContinuousOn (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * wx x μ) (Icc 0 X) ∧
      ∀ x ∈ Icc 0 X, HasDerivWithinAt (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * w t μ)
        (∫ μ in (-1 : ℝ)..1, μ ^ k * wx x μ) (Icc 0 X) x := by
  have hswap_w : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ k * w p.2 p.1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) := by
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ k) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) :=
      (continuous_pow k).comp continuous_fst |>.continuousOn
    have hw_sw : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) :=
      hw.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
    exact hpow.mul hw_sw
  have hswap_wx : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ k * wx p.2 p.1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) := by
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ k) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) :=
      (continuous_pow k).comp continuous_fst |>.continuousOn
    have hwx_sw : ContinuousOn (fun p : ℝ × ℝ ↦ wx p.2 p.1) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 X) :=
      hwx.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
    exact hpow.mul hwx_sw
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hcont_w : ContinuousOn (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * w x μ) (Icc 0 X) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hswap_w continuousOn_const
      continuousOn_const (fun _ _ ↦ hm1) (fun _ _ ↦ h1)
  have hcont_wx : ContinuousOn (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * wx x μ) (Icc 0 X) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hswap_wx continuousOn_const
      continuousOn_const (fun _ _ ↦ hm1) (fun _ _ ↦ h1)
  refine ⟨hcont_w, hcont_wx, fun x hx ↦ ?_⟩
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun μ t ↦ μ ^ k * w t μ) (Ft := fun μ t ↦ μ ^ k * wx t μ)
    (s := fun _ ↦ (1 : ℝ)) (A := -1) (B := 1) (t₁ := 0) (t₂ := X) (a := -1) (t₀ := x)
    (s' := 0) hswap_w hswap_wx
    (fun μ hμ t ht ↦ (hderiv t ht μ hμ).const_mul (μ ^ k))
    hm1 hx (Filter.Eventually.of_forall fun _ ↦ h1) (hasDerivWithinAt_const x (Icc 0 X) 1)
  simpa using hleib

private lemma integral_mul_eq_zero_add_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    ∫ μ in (-1 : ℝ)..1, f μ = (∫ μ in (-1 : ℝ)..0, f μ) + ∫ μ in (0 : ℝ)..1, f μ := by
  have hi1 : IntervalIntegrable f volume (-1) 0 :=
    (hf.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable f volume 0 1 :=
    (hf.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

private lemma integral_congr_Ioc_zero_one {f g : ℝ → ℝ}
    (heq : ∀ μ ∈ Ioc (0 : ℝ) 1, f μ = g μ) :
    ∫ μ in (0 : ℝ)..1, f μ = ∫ μ in (0 : ℝ)..1, g μ := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Filter.Eventually.of_forall fun μ hμ ↦ heq μ hμ

private lemma integral_congr_Ico_neg_one_zero {f g : ℝ → ℝ}
    (heq : ∀ μ ∈ Ico (-1 : ℝ) 0, f μ = g μ) :
    ∫ μ in (-1 : ℝ)..0, f μ = ∫ μ in (-1 : ℝ)..0, g μ := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  have hμ0 : ∀ᵐ μ ∂volume, μ ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hμ0] with μ hne hμ
  exact heq μ ⟨hμ.1.le, lt_of_le_of_ne hμ.2 hne⟩

/-- Forward equivalence: every classical solution of the continuous 1D slab transport problem yields
a classical solution of the continuous two-level MMT system with $\phi = \int_{-1}^1 \psi\,d\mu$,
$J = \int_{-1}^1 \mu\psi\,d\mu$, and $\delta\psi = \psi - \Psi$. -/
theorem isSlabMMTSolution_of_isSlabTransportSolution
    {X : ℝ} {sigmaT sigmaS q ψInPos ψInNeg : ℝ → ℝ} {ψ ψx : ℝ → ℝ → ℝ}
    (hsol : IsSlabTransportSolution X sigmaT sigmaS q ψInPos ψInNeg ψ ψx)
    (hφ_ne : ∀ x ∈ Icc 0 X, scalarFlux ψ x ≠ 0)
    (hL_ne : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≠ 0)
    (hR_ne : (∫ μ in (0 : ℝ)..1, ψ X μ) ≠ 0) :
    let φ : ℝ → ℝ := scalarFlux ψ
    let φ' : ℝ → ℝ := scalarFlux ψx
    let J : ℝ → ℝ := particleCurrent ψ
    let J' : ℝ → ℝ := particleCurrent ψx
    let E : ℝ → ℝ := eddingtonFactor ψ
    let Eφ' : ℝ → ℝ := secondMoment ψx
    let C_L : ℝ := leftBoundaryFactor ψ
    let C_R : ℝ := rightBoundaryFactor ψ X
    let δψ : ℝ → ℝ → ℝ := fun x μ ↦ ψ x μ - macroP1 φ J x μ
    let δψx : ℝ → ℝ → ℝ := fun x μ ↦ ψx x μ - macroP1 φ' J' x μ
    IsSlabMMTSolution X sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' C_L C_R δψ δψx := by
  rcases hsol with ⟨hX, hψ_cont, hψx_cont, hderiv, hpde, hbcL, hbcR⟩
  have hm0 := hasDerivWithinAt_angularMoment hψ_cont hψx_cont hderiv 0
  have hm1 := hasDerivWithinAt_angularMoment hψ_cont hψx_cont hderiv 1
  have hm2 := hasDerivWithinAt_angularMoment hψ_cont hψx_cont hderiv 2
  have hφ_cont : ContinuousOn (scalarFlux ψ) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * ψ x μ) = scalarFlux ψ := by
      ext x; simp [scalarFlux_def]
    rw [← hfun]
    exact hm0.1
  have hφ'_cont : ContinuousOn (scalarFlux ψx) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * ψx x μ) = scalarFlux ψx := by
      ext x; simp [scalarFlux_def]
    rw [← hfun]
    exact hm0.2.1
  have hφ_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (scalarFlux ψ) (scalarFlux ψx x) (Icc 0 X) x := by
    intro x hx
    have hfun : (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * ψ t μ) = scalarFlux ψ := by
      ext t; simp [scalarFlux_def]
    have hval : (∫ μ in (-1 : ℝ)..1, μ ^ 0 * ψx x μ) = scalarFlux ψx x := by
      simp [scalarFlux_def]
    rw [← hfun, ← hval]
    exact hm0.2.2 x hx
  have hJ_cont : ContinuousOn (particleCurrent ψ) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * ψ x μ) = particleCurrent ψ := by
      ext x; simp [particleCurrent_def]
    rw [← hfun]
    exact hm1.1
  have hJ'_cont : ContinuousOn (particleCurrent ψx) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * ψx x μ) = particleCurrent ψx := by
      ext x; simp [particleCurrent_def]
    rw [← hfun]
    exact hm1.2.1
  have hJ_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (particleCurrent ψ) (particleCurrent ψx x) (Icc 0 X) x := by
    intro x hx
    have hfun : (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * ψ t μ) = particleCurrent ψ := by
      ext t; simp [particleCurrent_def]
    have hval : (∫ μ in (-1 : ℝ)..1, μ ^ 1 * ψx x μ) = particleCurrent ψx x := by
      simp [particleCurrent_def]
    rw [← hfun, ← hval]
    exact hm1.2.2 x hx
  have hEφ_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (fun t ↦ eddingtonFactor ψ t * scalarFlux ψ t)
        (secondMoment ψx x) (Icc 0 X) x := by
    intro x hx
    refine (hm2.2.2 x hx).congr (fun t ht ↦ ?_) ?_
    · simp only [eddingtonFactor_def, secondMoment_def]
      rw [div_mul_cancel₀ _ (hφ_ne t ht)]
    · simp only [eddingtonFactor_def, secondMoment_def]
      rw [div_mul_cancel₀ _ (hφ_ne x hx)]
  have hE_cont : ContinuousOn (eddingtonFactor ψ) (Icc 0 X) := by
    have h2_cont : ContinuousOn (secondMoment ψ) (Icc 0 X) := hm2.1
    exact h2_cont.div hφ_cont hφ_ne
  have hmacro_cont : ContinuousOn
      (Function.uncurry (macroP1 (scalarFlux ψ) (particleCurrent ψ)))
      (Icc 0 X ×ˢ Icc (-1) 1) := by
    have hφ_p : ContinuousOn (fun p : ℝ × ℝ ↦ scalarFlux ψ p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hJ_p : ContinuousOn (fun p : ℝ × ℝ ↦ particleCurrent ψ p.1)
        (Icc 0 X ×ˢ Icc (-1) 1) :=
      hJ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hμ_p : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc 0 X ×ˢ Icc (-1) 1) := continuousOn_snd
    exact continuousOn_const.mul (hφ_p.add ((continuousOn_const.mul hμ_p).mul hJ_p))
  have hmacro'_cont : ContinuousOn
      (Function.uncurry (macroP1 (scalarFlux ψx) (particleCurrent ψx)))
      (Icc 0 X ×ˢ Icc (-1) 1) := by
    have hφ'_p : ContinuousOn (fun p : ℝ × ℝ ↦ scalarFlux ψx p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hφ'_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hJ'_p : ContinuousOn (fun p : ℝ × ℝ ↦ particleCurrent ψx p.1)
        (Icc 0 X ×ˢ Icc (-1) 1) :=
      hJ'_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hμ_p : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc 0 X ×ˢ Icc (-1) 1) := continuousOn_snd
    exact continuousOn_const.mul (hφ'_p.add ((continuousOn_const.mul hμ_p).mul hJ'_p))
  have hδψ_deriv : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ψ t μ - macroP1 (scalarFlux ψ) (particleCurrent ψ) t μ)
        (ψx x μ - macroP1 (scalarFlux ψx) (particleCurrent ψx) x μ) (Icc 0 X) x := by
    intro x hx μ hμ
    have hm := ((hφ_deriv x hx).add ((hJ_deriv x hx).const_mul (3 * μ))).const_mul (1 / 2 : ℝ)
    have hm_eq : HasDerivWithinAt
        (fun t ↦ macroP1 (scalarFlux ψ) (particleCurrent ψ) t μ)
        (macroP1 (scalarFlux ψx) (particleCurrent ψx) x μ) (Icc 0 X) x :=
      (hm.congr (fun t _ ↦ by
        change (1 / 2 : ℝ) * (scalarFlux ψ t + 3 * μ * particleCurrent ψ t) =
          macroP1 (scalarFlux ψ) (particleCurrent ψ) t μ
        rfl)
        (by
          change (1 / 2 : ℝ) * (scalarFlux ψ x + 3 * μ * particleCurrent ψ x) =
            macroP1 (scalarFlux ψ) (particleCurrent ψ) x μ
          rfl)).congr_deriv (by simp only [macroP1_def])
    exact (hderiv x hx μ hμ).sub hm_eq
  have hdecomp_eq : ∀ x μ,
      macroP1 (scalarFlux ψ) (particleCurrent ψ) x μ +
        (ψ x μ - macroP1 (scalarFlux ψ) (particleCurrent ψ) x μ) = ψ x μ := by
    intro x μ; ring
  have hbal : ∀ x ∈ Icc 0 X,
      particleCurrent ψx x + (sigmaT x - sigmaS x) * scalarFlux ψ x = q x := by
    intro x hx
    have hslice_w : ContinuousOn (ψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hψ_cont hx
    have hslice_wx : ContinuousOn (ψx x) (Icc (-1) 1) :=
      continuousOn_slice_right hψx_cont hx
    have hint_μwx : IntervalIntegrable (fun μ ↦ μ * ψx x μ) volume (-1) 1 :=
      (continuousOn_id.mul hslice_wx).intervalIntegrable_of_Icc (by norm_num)
    have hint_sigmaT : IntervalIntegrable (fun μ ↦ sigmaT x * ψ x μ) volume (-1) 1 :=
      (continuousOn_const.mul hslice_w).intervalIntegrable_of_Icc (by norm_num)
    have hpde_int : ∫ μ in (-1 : ℝ)..1, (μ * ψx x μ + sigmaT x * ψ x μ) =
        ∫ _μ in (-1 : ℝ)..1, (1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x) :=
      intervalIntegral.integral_congr fun μ hμ ↦
        hpde x hx μ (by rwa [uIcc_of_le (by norm_num)] at hμ)
    rw [intervalIntegral.integral_add hint_μwx hint_sigmaT, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hpde_int
    simp only [particleCurrent_def, scalarFlux_def] at hpde_int ⊢
    linarith
  have hmom : ∀ x ∈ Icc 0 X, secondMoment ψx x + sigmaT x * particleCurrent ψ x = 0 := by
    intro x hx
    have hslice_w : ContinuousOn (ψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hψ_cont hx
    have hslice_wx : ContinuousOn (ψx x) (Icc (-1) 1) :=
      continuousOn_slice_right hψx_cont hx
    have hint_μ2wx : IntervalIntegrable (fun μ ↦ μ ^ 2 * ψx x μ) volume (-1) 1 :=
      ((continuous_pow 2).continuousOn.mul hslice_wx).intervalIntegrable_of_Icc (by norm_num)
    have hint_sigmaTμ : IntervalIntegrable (fun μ ↦ sigmaT x * (μ * ψ x μ)) volume (-1) 1 :=
      (continuousOn_const.mul (continuousOn_id.mul hslice_w)).intervalIntegrable_of_Icc
        (by norm_num)
    have hpde_mul : ∀ μ ∈ Icc (-1 : ℝ) 1,
        μ ^ 2 * ψx x μ + sigmaT x * (μ * ψ x μ) =
          ((1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x)) * μ := fun μ hμ ↦ by
      have hp := hpde x hx μ hμ
      calc
        μ ^ 2 * ψx x μ + sigmaT x * (μ * ψ x μ) =
            μ * (μ * ψx x μ + sigmaT x * ψ x μ) := by ring
        _ = ((1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x)) * μ := by
            rw [hp]; ring
    have hpde_int : ∫ μ in (-1 : ℝ)..1, (μ ^ 2 * ψx x μ + sigmaT x * (μ * ψ x μ)) =
        ∫ μ in (-1 : ℝ)..1, ((1 / 2 : ℝ) * (sigmaS x * scalarFlux ψ x + q x)) * μ :=
      intervalIntegral.integral_congr fun μ hμ ↦
        hpde_mul μ (by rwa [uIcc_of_le (by norm_num)] at hμ)
    rw [intervalIntegral.integral_add hint_μ2wx hint_sigmaTμ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_neg_one_one, mul_zero] at hpde_int
    simpa [secondMoment_def, particleCurrent_def] using hpde_int
  have h0_mem : (0 : ℝ) ∈ Icc 0 X := ⟨le_rfl, hX.le⟩
  have hX_mem : X ∈ Icc 0 X := ⟨hX.le, le_rfl⟩
  have hψ0_cont : ContinuousOn (ψ 0) (Icc (-1) 1) :=
    continuousOn_slice_right hψ_cont h0_mem
  have hψX_cont : ContinuousOn (ψ X) (Icc (-1) 1) :=
    continuousOn_slice_right hψ_cont hX_mem
  have hbc_L_eq : particleCurrent ψ 0 =
      leftBoundaryFactor ψ * (scalarFlux ψ 0 - inflowFluxPos ψInPos) +
        inflowCurrentPos ψInPos := by
    have hsplit_φ := integral_mul_eq_zero_add_one hψ0_cont
    have hsplit_J := integral_mul_eq_zero_add_one (continuousOn_id.mul hψ0_cont)
    have hsplit_J' : ∫ μ in (-1 : ℝ)..1, μ * ψ 0 μ =
        (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ) + ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ := by
      simpa [Pi.mul_apply, id_eq] using hsplit_J
    have hpos_φ : ∫ μ in (0 : ℝ)..1, ψ 0 μ = inflowFluxPos ψInPos := by
      rw [inflowFluxPos_def]
      exact integral_congr_Ioc_zero_one hbcL
    have hpos_J : ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ = inflowCurrentPos ψInPos := by
      rw [inflowCurrentPos_def]
      exact integral_congr_Ioc_zero_one fun μ hμ ↦ by rw [hbcL μ hμ]
    simp only [scalarFlux_def, particleCurrent_def, leftBoundaryFactor_def]
    rw [hsplit_φ, hsplit_J', hpos_φ, hpos_J]
    have hsub : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) + inflowFluxPos ψInPos - inflowFluxPos ψInPos =
        ∫ μ in (-1 : ℝ)..0, ψ 0 μ := by ring
    rw [hsub, div_mul_cancel₀ _ hL_ne]
  have hbc_R_eq : particleCurrent ψ X =
      rightBoundaryFactor ψ X * (scalarFlux ψ X - inflowFluxNeg ψInNeg) +
        inflowCurrentNeg ψInNeg := by
    have hsplit_φ := integral_mul_eq_zero_add_one hψX_cont
    have hsplit_J := integral_mul_eq_zero_add_one (continuousOn_id.mul hψX_cont)
    have hsplit_J' : ∫ μ in (-1 : ℝ)..1, μ * ψ X μ =
        (∫ μ in (-1 : ℝ)..0, μ * ψ X μ) + ∫ μ in (0 : ℝ)..1, μ * ψ X μ := by
      simpa [Pi.mul_apply, id_eq] using hsplit_J
    have hneg_φ : ∫ μ in (-1 : ℝ)..0, ψ X μ = inflowFluxNeg ψInNeg := by
      rw [inflowFluxNeg_def]
      exact integral_congr_Ico_neg_one_zero hbcR
    have hneg_J : ∫ μ in (-1 : ℝ)..0, μ * ψ X μ = inflowCurrentNeg ψInNeg := by
      rw [inflowCurrentNeg_def]
      exact integral_congr_Ico_neg_one_zero fun μ hμ ↦ by rw [hbcR μ hμ]
    simp only [scalarFlux_def, particleCurrent_def, rightBoundaryFactor_def]
    rw [hsplit_φ, hsplit_J', hneg_φ, hneg_J]
    have hsub : inflowFluxNeg ψInNeg + (∫ μ in (0 : ℝ)..1, ψ X μ) - inflowFluxNeg ψInNeg =
        ∫ μ in (0 : ℝ)..1, ψ X μ := by ring
    rw [hsub, div_mul_cancel₀ _ hR_ne]
    ring
  refine ⟨hX, hφ_cont, hφ'_cont, hJ_cont, hJ'_cont, hE_cont, hφ_deriv, hJ_deriv, hEφ_deriv,
    hψ_cont.sub hmacro_cont, hψx_cont.sub hmacro'_cont, hδψ_deriv, ?_, ?_, ?_, hbal, hmom,
    hbc_L_eq, hbc_R_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx μ hμ
    have hp := hpde x hx μ hμ
    simp only [microSource_eq_macroP1]
    linarith
  · intro μ hμ
    dsimp only
    rw [hbcL μ hμ]
  · intro μ hμ
    dsimp only
    rw [hbcR μ hμ]
  · intro x hx
    simpa [hdecomp_eq] using hφ_ne x hx
  · simpa [hdecomp_eq] using hL_ne
  · simpa [hdecomp_eq] using hR_ne
  · intro x hx
    simp only [eddingtonFactor_def, secondMoment_def, scalarFlux_def, hdecomp_eq]
  · simp only [leftBoundaryFactor_def, hdecomp_eq]
  · simp only [rightBoundaryFactor_def, hdecomp_eq]

/-- Moment-preservation theorem for the continuous MMT system: under positive total cross
section $\Sigma_t > 0$ and physical flux nonnegativity $\Psi + \delta\psi \ge 0$, every classical
MMT solution satisfies $\int_{-1}^1 \delta\psi(x, \mu)\,d\mu = 0$ and
$\int_{-1}^1 \mu\,\delta\psi(x, \mu)\,d\mu = 0$ on $[0, X]$. -/
theorem microMoments_eq_zero_of_isSlabMMTSolution
    {X : ℝ} {sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' : ℝ → ℝ}
    {C_L C_R : ℝ} {δψ δψx : ℝ → ℝ → ℝ}
    (hmmt : IsSlabMMTSolution X sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' C_L C_R δψ δψx)
    (hsigmaT_pos : ∀ x ∈ Icc 0 X, 0 < sigmaT x)
    (hψ_nonneg : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ macroP1 φ J x μ + δψ x μ)
    (hφ_pos : ∀ x ∈ Icc 0 X, 0 < scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) x)
    (hL_pos : 0 < ∫ μ in (-1 : ℝ)..0, (macroP1 φ J 0 μ + δψ 0 μ))
    (hR_pos : 0 < ∫ μ in (0 : ℝ)..1, (macroP1 φ J X μ + δψ X μ)) :
    ∀ x ∈ Icc 0 X, scalarFlux δψ x = 0 ∧ particleCurrent δψ x = 0 := by
  rcases hmmt with ⟨hX, hφ_cont, _, hJ_cont, _, hE_cont, hφ_deriv, _,
    hEφ_deriv, hδψ_cont, hδψx_cont, hδψ_deriv, hδψ_pde, hδψ_bcL, hδψ_bcR, hbal, hmom, hbcL_loqd,
    hbcR_loqd, hφ_ne, hL_ne, hR_ne, hE_eq, hCL_eq, hCR_eq⟩
  let ψ : ℝ → ℝ → ℝ := fun x μ ↦ macroP1 φ J x μ + δψ x μ
  have hm0 := hasDerivWithinAt_angularMoment hδψ_cont hδψx_cont hδψ_deriv 0
  have hm1 := hasDerivWithinAt_angularMoment hδψ_cont hδψx_cont hδψ_deriv 1
  have hm2 := hasDerivWithinAt_angularMoment hδψ_cont hδψx_cont hδψ_deriv 2
  have hδφ_cont : ContinuousOn (scalarFlux δψ) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * δψ x μ) = scalarFlux δψ := by
      ext x; simp [scalarFlux_def]
    rw [← hfun]
    exact hm0.1
  have hδJ_cont : ContinuousOn (particleCurrent δψ) (Icc 0 X) := by
    have hfun : (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψ x μ) = particleCurrent δψ := by
      ext x; simp [particleCurrent_def]
    rw [← hfun]
    exact hm1.1
  have hδJ_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (particleCurrent δψ) (particleCurrent δψx x) (Icc 0 X) x := by
    intro x hx
    have hfun : (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψ t μ) = particleCurrent δψ := by
      ext t; simp [particleCurrent_def]
    have hval : (∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψx x μ) = particleCurrent δψx x := by
      simp [particleCurrent_def]
    rw [← hfun, ← hval]
    exact hm1.2.2 x hx
  have hδ_bal : ∀ x ∈ Icc 0 X,
      particleCurrent δψx x + sigmaT x * scalarFlux δψ x = 0 := by
    intro x hx
    have hslice_w : ContinuousOn (δψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont hx
    have hslice_wx : ContinuousOn (δψx x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψx_cont hx
    have hint_μwx : IntervalIntegrable (fun μ ↦ μ * δψx x μ) volume (-1) 1 :=
      (continuousOn_id.mul hslice_wx).intervalIntegrable_of_Icc (by norm_num)
    have hint_sigmaT : IntervalIntegrable (fun μ ↦ sigmaT x * δψ x μ) volume (-1) 1 :=
      (continuousOn_const.mul hslice_w).intervalIntegrable_of_Icc (by norm_num)
    have hpde_int : ∫ μ in (-1 : ℝ)..1, (μ * δψx x μ + sigmaT x * δψ x μ) =
        ∫ μ in (-1 : ℝ)..1, microSource sigmaT sigmaS q φ J φ' J' x μ :=
      intervalIntegral.integral_congr fun μ hμ ↦
        hδψ_pde x hx μ (by rwa [uIcc_of_le (by norm_num)] at hμ)
    rw [intervalIntegral.integral_add hint_μwx hint_sigmaT, intervalIntegral.integral_const_mul,
      integral_microSource] at hpde_int
    have hbx := hbal x hx
    simp only [particleCurrent_def, scalarFlux_def] at hpde_int ⊢
    linarith
  have hδ_mom : ∀ x ∈ Icc 0 X,
      secondMoment δψx x + sigmaT x * particleCurrent δψ x =
        -(1 / 3 : ℝ) * φ' x - sigmaT x * J x := by
    intro x hx
    have hslice_w : ContinuousOn (δψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont hx
    have hslice_wx : ContinuousOn (δψx x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψx_cont hx
    have hint_μ2wx : IntervalIntegrable (fun μ ↦ μ ^ 2 * δψx x μ) volume (-1) 1 :=
      ((continuous_pow 2).continuousOn.mul hslice_wx).intervalIntegrable_of_Icc (by norm_num)
    have hint_sigmaTμ : IntervalIntegrable (fun μ ↦ sigmaT x * (μ * δψ x μ)) volume (-1) 1 :=
      (continuousOn_const.mul (continuousOn_id.mul hslice_w)).intervalIntegrable_of_Icc
        (by norm_num)
    have hpde_mul : ∀ μ ∈ Icc (-1 : ℝ) 1,
        μ ^ 2 * δψx x μ + sigmaT x * (μ * δψ x μ) =
          μ * microSource sigmaT sigmaS q φ J φ' J' x μ := by
      intro μ hμ
      have hp := hδψ_pde x hx μ hμ
      calc
        μ ^ 2 * δψx x μ + sigmaT x * (μ * δψ x μ) =
            μ * (μ * δψx x μ + sigmaT x * δψ x μ) := by ring
        _ = μ * microSource sigmaT sigmaS q φ J φ' J' x μ := by rw [hp]
    have hpde_int : ∫ μ in (-1 : ℝ)..1, (μ ^ 2 * δψx x μ + sigmaT x * (μ * δψ x μ)) =
        ∫ μ in (-1 : ℝ)..1, μ * microSource sigmaT sigmaS q φ J φ' J' x μ :=
      intervalIntegral.integral_congr fun μ hμ ↦
        hpde_mul μ (by rwa [uIcc_of_le (by norm_num)] at hμ)
    rw [intervalIntegral.integral_add hint_μ2wx hint_sigmaTμ, intervalIntegral.integral_const_mul,
      integral_mul_microSource] at hpde_int
    simpa [secondMoment_def, particleCurrent_def] using hpde_int
  have hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc 0 X ×ˢ Icc (-1) 1) := by
    have hφ_p : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hJ_p : ContinuousOn (fun p : ℝ × ℝ ↦ J p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hJ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hμ_p : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc 0 X ×ˢ Icc (-1) 1) := continuousOn_snd
    exact (continuousOn_const.mul (hφ_p.add ((continuousOn_const.mul hμ_p).mul hJ_p))).add hδψ_cont
  have hE_rel : ∀ x ∈ Icc 0 X,
      E x * (φ x + scalarFlux δψ x) = (1 / 3 : ℝ) * φ x + secondMoment δψ x := by
    intro x hx
    have hslice_macro : ContinuousOn (macroP1 φ J x) (Icc (-1) 1) := by
      have : (macroP1 φ J x) = fun μ ↦ (1 / 2 : ℝ) * (φ x + 3 * μ * J x) := rfl
      rw [this]
      fun_prop
    have hslice_δ : ContinuousOn (δψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont hx
    have hi_m0 : IntervalIntegrable (macroP1 φ J x) volume (-1) 1 :=
      hslice_macro.intervalIntegrable_of_Icc (by norm_num)
    have hi_d0 : IntervalIntegrable (δψ x) volume (-1) 1 :=
      hslice_δ.intervalIntegrable_of_Icc (by norm_num)
    have hi_m2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * macroP1 φ J x μ) volume (-1) 1 :=
      ((continuous_pow 2).continuousOn.mul hslice_macro).intervalIntegrable_of_Icc (by norm_num)
    have hi_d2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * δψ x μ) volume (-1) 1 :=
      ((continuous_pow 2).continuousOn.mul hslice_δ).intervalIntegrable_of_Icc (by norm_num)
    have hsf_ψ : scalarFlux ψ x = φ x + scalarFlux δψ x := by
      change scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) x = φ x + scalarFlux δψ x
      rw [scalarFlux_add hi_m0 hi_d0, scalarFlux_macroP1]
    have hsm_ψ : secondMoment ψ x = (1 / 3 : ℝ) * φ x + secondMoment δψ x := by
      change secondMoment (fun y μ ↦ macroP1 φ J y μ + δψ y μ) x =
        (1 / 3 : ℝ) * φ x + secondMoment δψ x
      rw [secondMoment_add hi_m2 hi_d2, secondMoment_macroP1]
    have hsf_ne : φ x + scalarFlux δψ x ≠ 0 := by
      rw [← hsf_ψ]
      exact hφ_ne x hx
    rw [hE_eq x hx, eddingtonFactor_def, hsm_ψ, hsf_ψ, div_mul_cancel₀ _ hsf_ne]
  have hEδφ_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (fun t ↦ E t * scalarFlux δψ t) (-(sigmaT x * particleCurrent δψ x))
        (Icc 0 X) x := by
    intro x hx
    have hsum_deriv : HasDerivWithinAt (fun t ↦ E t * (φ t + scalarFlux δψ t))
        ((1 / 3 : ℝ) * φ' x + secondMoment δψx x) (Icc 0 X) x := by
      have h2 : HasDerivWithinAt (secondMoment δψ) (secondMoment δψx x) (Icc 0 X) x := by
        have hfun : (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * δψ t μ) = secondMoment δψ := by
          ext t; rfl
        rw [← hfun]
        exact hm2.2.2 x hx
      have h13 : HasDerivWithinAt (fun t ↦ (1 / 3 : ℝ) * φ t + secondMoment δψ t)
          ((1 / 3 : ℝ) * φ' x + secondMoment δψx x) (Icc 0 X) x :=
        ((hφ_deriv x hx).const_mul (1 / 3 : ℝ)).add h2
      exact h13.congr (fun t ht ↦ hE_rel t ht) (hE_rel x hx)
    have hsub := hsum_deriv.sub (hEφ_deriv x hx)
    refine (hsub.congr (fun t _ ↦ by
        dsimp only [Pi.sub_apply]
        ring)
      (by
        dsimp only [Pi.sub_apply]
        ring)).congr_deriv ?_
    have hmx := hmom x hx
    have hδmx := hδ_mom x hx
    linarith
  have hE_pos : ∀ x ∈ Icc 0 X, 0 < E x := by
    intro x hx
    rw [hE_eq x hx]
    exact eddingtonFactor_pos (continuousOn_slice_right hψ_cont hx)
      (hψ_nonneg x hx) (hφ_pos x hx)
  have h0_mem : (0 : ℝ) ∈ Icc 0 X := ⟨le_rfl, hX.le⟩
  have hX_mem : X ∈ Icc 0 X := ⟨hX.le, le_rfl⟩
  have hψ0_cont : ContinuousOn (ψ 0) (Icc (-1) 1) :=
    continuousOn_slice_right hψ_cont h0_mem
  have hψX_cont : ContinuousOn (ψ X) (Icc (-1) 1) :=
    continuousOn_slice_right hψ_cont hX_mem
  have hbc0 : particleCurrent δψ 0 = C_L * scalarFlux δψ 0 := by
    have hsplit_φ := integral_mul_eq_zero_add_one hψ0_cont
    have hsplit_J := integral_mul_eq_zero_add_one (continuousOn_id.mul hψ0_cont)
    have hsplit_J' : ∫ μ in (-1 : ℝ)..1, μ * ψ 0 μ =
        (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ) + ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ := by
      simpa [Pi.mul_apply, id_eq] using hsplit_J
    have hpos_φ : ∫ μ in (0 : ℝ)..1, ψ 0 μ = inflowFluxPos ψInPos := by
      rw [inflowFluxPos_def]
      exact integral_congr_Ioc_zero_one fun μ hμ ↦ by
        change macroP1 φ J 0 μ + δψ 0 μ = ψInPos μ
        rw [hδψ_bcL μ hμ]; ring
    have hpos_J : ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ = inflowCurrentPos ψInPos := by
      rw [inflowCurrentPos_def]
      exact integral_congr_Ioc_zero_one fun μ hμ ↦ by
        change μ * (macroP1 φ J 0 μ + δψ 0 μ) = μ * ψInPos μ
        rw [hδψ_bcL μ hμ]; ring
    have hslice_m0 : ContinuousOn (macroP1 φ J 0) (Icc (-1) 1) := by
      have : (macroP1 φ J 0) = fun μ ↦ (1 / 2 : ℝ) * (φ 0 + 3 * μ * J 0) := rfl
      rw [this]; fun_prop
    have hslice_d0 : ContinuousOn (δψ 0) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont h0_mem
    have hsf_ψ0 : scalarFlux ψ 0 = φ 0 + scalarFlux δψ 0 := by
      change scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) 0 = φ 0 + scalarFlux δψ 0
      rw [scalarFlux_add (hslice_m0.intervalIntegrable_of_Icc (by norm_num))
        (hslice_d0.intervalIntegrable_of_Icc (by norm_num)), scalarFlux_macroP1]
    have hpc_ψ0 : particleCurrent ψ 0 = J 0 + particleCurrent δψ 0 := by
      change particleCurrent (fun y μ ↦ macroP1 φ J y μ + δψ y μ) 0 = J 0 + particleCurrent δψ 0
      have him0 : IntervalIntegrable (fun μ ↦ μ * macroP1 φ J 0 μ) volume (-1) 1 :=
        (continuousOn_id.mul hslice_m0).intervalIntegrable_of_Icc (by norm_num)
      have hid0 : IntervalIntegrable (fun μ ↦ μ * δψ 0 μ) volume (-1) 1 :=
        (continuousOn_id.mul hslice_d0).intervalIntegrable_of_Icc (by norm_num)
      rw [particleCurrent_add him0 hid0, particleCurrent_macroP1]
    have hCL_eq' : ∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ = C_L * ∫ μ in (-1 : ℝ)..0, ψ 0 μ := by
      rw [hCL_eq, leftBoundaryFactor_def, div_mul_cancel₀ _ hL_ne]
    have hψ0_J_eq : particleCurrent ψ 0 =
        C_L * (scalarFlux ψ 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos := by
      simp only [particleCurrent_def, scalarFlux_def] at hsplit_φ hsplit_J' ⊢
      rw [hsplit_J', hsplit_φ, hpos_J, hpos_φ, hCL_eq']
      ring
    rw [hpc_ψ0, hsf_ψ0, hbcL_loqd] at hψ0_J_eq
    linarith [hψ0_J_eq]
  have hbcX : particleCurrent δψ X = C_R * scalarFlux δψ X := by
    have hsplit_φ := integral_mul_eq_zero_add_one hψX_cont
    have hsplit_J := integral_mul_eq_zero_add_one (continuousOn_id.mul hψX_cont)
    have hsplit_J' : ∫ μ in (-1 : ℝ)..1, μ * ψ X μ =
        (∫ μ in (-1 : ℝ)..0, μ * ψ X μ) + ∫ μ in (0 : ℝ)..1, μ * ψ X μ := by
      simpa [Pi.mul_apply, id_eq] using hsplit_J
    have hneg_φ : ∫ μ in (-1 : ℝ)..0, ψ X μ = inflowFluxNeg ψInNeg := by
      rw [inflowFluxNeg_def]
      exact integral_congr_Ico_neg_one_zero fun μ hμ ↦ by
        change macroP1 φ J X μ + δψ X μ = ψInNeg μ
        rw [hδψ_bcR μ hμ]; ring
    have hneg_J : ∫ μ in (-1 : ℝ)..0, μ * ψ X μ = inflowCurrentNeg ψInNeg := by
      rw [inflowCurrentNeg_def]
      exact integral_congr_Ico_neg_one_zero fun μ hμ ↦ by
        change μ * (macroP1 φ J X μ + δψ X μ) = μ * ψInNeg μ
        rw [hδψ_bcR μ hμ]; ring
    have hslice_mX : ContinuousOn (macroP1 φ J X) (Icc (-1) 1) := by
      have : (macroP1 φ J X) = fun μ ↦ (1 / 2 : ℝ) * (φ X + 3 * μ * J X) := rfl
      rw [this]; fun_prop
    have hslice_dX : ContinuousOn (δψ X) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont hX_mem
    have hsf_ψX : scalarFlux ψ X = φ X + scalarFlux δψ X := by
      change scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) X = φ X + scalarFlux δψ X
      rw [scalarFlux_add (hslice_mX.intervalIntegrable_of_Icc (by norm_num))
        (hslice_dX.intervalIntegrable_of_Icc (by norm_num)), scalarFlux_macroP1]
    have hpc_ψX : particleCurrent ψ X = J X + particleCurrent δψ X := by
      change particleCurrent (fun y μ ↦ macroP1 φ J y μ + δψ y μ) X = J X + particleCurrent δψ X
      have himX : IntervalIntegrable (fun μ ↦ μ * macroP1 φ J X μ) volume (-1) 1 :=
        (continuousOn_id.mul hslice_mX).intervalIntegrable_of_Icc (by norm_num)
      have hidX : IntervalIntegrable (fun μ ↦ μ * δψ X μ) volume (-1) 1 :=
        (continuousOn_id.mul hslice_dX).intervalIntegrable_of_Icc (by norm_num)
      rw [particleCurrent_add himX hidX, particleCurrent_macroP1]
    have hCR_eq' : ∫ μ in (0 : ℝ)..1, μ * ψ X μ = C_R * ∫ μ in (0 : ℝ)..1, ψ X μ := by
      rw [hCR_eq, rightBoundaryFactor_def, div_mul_cancel₀ _ hR_ne]
    have hψX_J_eq : particleCurrent ψ X =
        C_R * (scalarFlux ψ X - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg := by
      simp only [particleCurrent_def, scalarFlux_def] at hsplit_φ hsplit_J' ⊢
      rw [hsplit_J', hsplit_φ, hneg_J, hneg_φ, hCR_eq']
      ring
    rw [hpc_ψX, hsf_ψX, hbcR_loqd] at hψX_J_eq
    linarith [hψX_J_eq]
  have hCL_neg : C_L < 0 := by
    rw [hCL_eq]
    exact leftBoundaryFactor_neg (hψ0_cont.mono (Icc_subset_Icc_right (by norm_num)))
      (fun μ hμ ↦ hψ_nonneg 0 h0_mem μ (Icc_subset_Icc_right (by norm_num) hμ)) hL_pos
  have hCR_pos : 0 < C_R := by
    rw [hCR_eq]
    exact rightBoundaryFactor_pos (hψX_cont.mono (Icc_subset_Icc_left (by norm_num)))
      (fun μ hμ ↦ hψ_nonneg X hX_mem μ (Icc_subset_Icc_left (by norm_num) hμ)) hR_pos
  have hW_deriv : ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (fun t ↦ E t * scalarFlux δψ t * particleCurrent δψ t)
        (-(sigmaT x * (particleCurrent δψ x) ^ 2) -
          sigmaT x * E x * (scalarFlux δψ x) ^ 2) (Icc 0 X) x := by
    intro x hx
    have hmul := (hEδφ_deriv x hx).mul (hδJ_deriv x hx)
    refine hmul.congr_deriv ?_
    have hbx := hδ_bal x hx
    have hJx : particleCurrent δψx x = -(sigmaT x * scalarFlux δψ x) := by linarith
    rw [hJx]
    ring
  have hW_anti : AntitoneOn (fun t ↦ E t * scalarFlux δψ t * particleCurrent δψ t) (Icc 0 X) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 X)
      (f' := fun x ↦ -(sigmaT x * (particleCurrent δψ x) ^ 2) -
        sigmaT x * E x * (scalarFlux δψ x) ^ 2)
      ((hE_cont.mul hδφ_cont).mul hδJ_cont) ?_ ?_
    · intro x hx
      exact (hW_deriv x (interior_subset hx)).mono interior_subset
    · intro x hx
      have hx_icc := interior_subset hx
      have hsigma := (hsigmaT_pos x hx_icc).le
      have hEx := (hE_pos x hx_icc).le
      have ht1 : 0 ≤ sigmaT x * particleCurrent δψ x ^ 2 := by positivity
      have ht2 : 0 ≤ sigmaT x * E x * scalarFlux δψ x ^ 2 := by positivity
      linarith
  have hW0_nonpos : E 0 * scalarFlux δψ 0 * particleCurrent δψ 0 ≤ 0 := by
    rw [hbc0]
    have : E 0 * scalarFlux δψ 0 * (C_L * scalarFlux δψ 0) =
        C_L * E 0 * (scalarFlux δψ 0) ^ 2 := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hCL_neg.le
      (hE_pos 0 h0_mem).le) (sq_nonneg _)
  have hWX_nonneg : 0 ≤ E X * scalarFlux δψ X * particleCurrent δψ X := by
    rw [hbcX]
    have : E X * scalarFlux δψ X * (C_R * scalarFlux δψ X) =
        C_R * E X * (scalarFlux δψ X) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg hCR_pos.le (hE_pos X hX_mem).le) (sq_nonneg _)
  have hW_zero : ∀ x ∈ Icc 0 X, E x * scalarFlux δψ x * particleCurrent δψ x = 0 := by
    intro x hx
    have h1 := hW_anti h0_mem hx hx.1
    have h2 := hW_anti hx hX_mem hx.2
    linarith
  have h_pointwise_zero : ∀ x ∈ Icc 0 X,
      sigmaT x * (particleCurrent δψ x) ^ 2 + sigmaT x * E x * (scalarFlux δψ x) ^ 2 = 0 := by
    intro x hx
    have h0_deriv : HasDerivWithinAt (fun t ↦ E t * scalarFlux δψ t * particleCurrent δψ t) 0
        (Icc 0 X) x :=
      (hasDerivWithinAt_const x (Icc 0 X) (0 : ℝ)).congr (fun t ht ↦ hW_zero t ht) (hW_zero x hx)
    have heq := ((uniqueDiffOn_Icc hX) x hx).eq_deriv (Icc 0 X) (hW_deriv x hx) h0_deriv
    linarith
  intro x hx
  have hpx := h_pointwise_zero x hx
  have hsigma := hsigmaT_pos x hx
  have hEx := hE_pos x hx
  have h1 : 0 ≤ sigmaT x * (particleCurrent δψ x) ^ 2 := mul_nonneg hsigma.le (sq_nonneg _)
  have h2 : 0 ≤ sigmaT x * E x * (scalarFlux δψ x) ^ 2 :=
    mul_nonneg (mul_nonneg hsigma.le hEx.le) (sq_nonneg _)
  have h1_zero : sigmaT x * (particleCurrent δψ x) ^ 2 = 0 := by linarith
  have h2_zero : sigmaT x * E x * (scalarFlux δψ x) ^ 2 = 0 := by linarith
  have hJ_zero : particleCurrent δψ x = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h1_zero).resolve_left hsigma.ne')
  have hφ_zero : scalarFlux δψ x = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h2_zero).resolve_left (mul_ne_zero hsigma.ne' hEx.ne'))
  exact ⟨hφ_zero, hJ_zero⟩

/-- Backward equivalence: every classical MMT solution (with positive $\Sigma_t$ and nonnegative
total angular flux $\psi = \Psi + \delta\psi$ having positive scalar flux and incoming/outgoing
half-range integrals) defines a classical solution $\psi = \Psi + \delta\psi$ of the continuous 1D
slab transport problem. -/
theorem isSlabTransportSolution_of_isSlabMMTSolution
    {X : ℝ} {sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' : ℝ → ℝ}
    {C_L C_R : ℝ} {δψ δψx : ℝ → ℝ → ℝ}
    (hmmt : IsSlabMMTSolution X sigmaT sigmaS q ψInPos ψInNeg φ φ' J J' E Eφ' C_L C_R δψ δψx)
    (hsigmaT_pos : ∀ x ∈ Icc 0 X, 0 < sigmaT x)
    (hψ_nonneg : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ macroP1 φ J x μ + δψ x μ)
    (hφ_pos : ∀ x ∈ Icc 0 X, 0 < scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) x)
    (hL_pos : 0 < ∫ μ in (-1 : ℝ)..0, (macroP1 φ J 0 μ + δψ 0 μ))
    (hR_pos : 0 < ∫ μ in (0 : ℝ)..1, (macroP1 φ J X μ + δψ X μ)) :
    IsSlabTransportSolution X sigmaT sigmaS q ψInPos ψInNeg
      (fun x μ ↦ macroP1 φ J x μ + δψ x μ) (fun x μ ↦ macroP1 φ' J' x μ + δψx x μ) := by
  have hmom := microMoments_eq_zero_of_isSlabMMTSolution hmmt hsigmaT_pos hψ_nonneg
    hφ_pos hL_pos hR_pos
  rcases hmmt with ⟨hX, hφ_cont, hφ'_cont, hJ_cont, hJ'_cont, _, hφ_deriv, hJ_deriv, _, hδψ_cont,
    hδψx_cont, hδψ_deriv, hδψ_pde, hδψ_bcL, hδψ_bcR, _, _, _, _, _, _, _, _, _, _⟩
  have hmacro_cont : ContinuousOn (Function.uncurry (macroP1 φ J)) (Icc 0 X ×ˢ Icc (-1) 1) := by
    have hφ_p : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hJ_p : ContinuousOn (fun p : ℝ × ℝ ↦ J p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hJ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    exact continuousOn_const.mul (hφ_p.add ((continuousOn_const.mul continuousOn_snd).mul hJ_p))
  have hmacro'_cont : ContinuousOn (Function.uncurry (macroP1 φ' J'))
      (Icc 0 X ×ˢ Icc (-1) 1) := by
    have hφ'_p : ContinuousOn (fun p : ℝ × ℝ ↦ φ' p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hφ'_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hJ'_p : ContinuousOn (fun p : ℝ × ℝ ↦ J' p.1) (Icc 0 X ×ˢ Icc (-1) 1) :=
      hJ'_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    exact continuousOn_const.mul (hφ'_p.add ((continuousOn_const.mul continuousOn_snd).mul hJ'_p))
  refine ⟨hX, hmacro_cont.add hδψ_cont, hmacro'_cont.add hδψx_cont, ?_, ?_, ?_, ?_⟩
  · intro x hx μ hμ
    have hm := ((hφ_deriv x hx).add ((hJ_deriv x hx).const_mul (3 * μ))).const_mul (1 / 2 : ℝ)
    have hm_eq : HasDerivWithinAt (fun t ↦ macroP1 φ J t μ) (macroP1 φ' J' x μ) (Icc 0 X) x :=
      (hm.congr (fun t _ ↦ by
        change (1 / 2 : ℝ) * (φ t + 3 * μ * J t) = macroP1 φ J t μ
        rfl)
        (by
          change (1 / 2 : ℝ) * (φ x + 3 * μ * J x) = macroP1 φ J x μ
          rfl)).congr_deriv (by simp only [macroP1_def])
    exact hm_eq.add (hδψ_deriv x hx μ hμ)
  · intro x hx μ hμ
    have hslice_m : ContinuousOn (macroP1 φ J x) (Icc (-1) 1) := by
      have : macroP1 φ J x = fun μ ↦ (1 / 2 : ℝ) * (φ x + 3 * μ * J x) := rfl
      rw [this]; fun_prop
    have hslice_d : ContinuousOn (δψ x) (Icc (-1) 1) :=
      continuousOn_slice_right hδψ_cont hx
    have hsf_ψ : scalarFlux (fun y μ ↦ macroP1 φ J y μ + δψ y μ) x = φ x := by
      rw [scalarFlux_add (hslice_m.intervalIntegrable_of_Icc (by norm_num))
        (hslice_d.intervalIntegrable_of_Icc (by norm_num)), scalarFlux_macroP1, (hmom x hx).1,
        add_zero]
    rw [hsf_ψ]
    have hp := hδψ_pde x hx μ hμ
    rw [microSource_eq_macroP1] at hp
    linarith
  · intro μ hμ
    dsimp only
    rw [hδψ_bcL μ hμ]; ring
  · intro μ hμ
    dsimp only
    rw [hδψ_bcR μ hμ]; ring

/-! ### Non-Vacuity Witness: Uniform Positive Slab -/

/-- The constant unit angular flux $\psi(x, \mu) = 1$ solves the uniform positive slab transport
problem with $X = 1$, $\Sigma_t = 1$, $\Sigma_s = 1 / 2$, $q = 1$, and $\psi_{in}^\pm = 1$. -/
theorem uniformSlab_isSlabTransportSolution :
    IsSlabTransportSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  refine ⟨one_pos, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_⟩
  · intro x _ μ _
    exact hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)
  · intro x _ μ _
    have hsf : scalarFlux (fun _ _ : ℝ ↦ (1 : ℝ)) x = 2 := by
      simp only [scalarFlux_def, integral_one_neg_one_one]
    rw [hsf]
    norm_num
  · intro _ _; rfl
  · intro _ _; rfl

/-- The constant unit angular flux induces an explicit positive continuous MMT solution on the
uniform slab ($X = 1$, $\Sigma_t = 1$, $\Sigma_s = 1 / 2$, $q = 1$, $\phi = 2$, $J = 0$,
$E = 1 / 3$, $C_L = -1 / 2$, $C_R = 1 / 2$, $\delta\psi = 0$). -/
theorem uniformSlab_isSlabMMTSolution :
    IsSlabMMTSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 1 / 3) (fun _ ↦ 0) (-1 / 2) (1 / 2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have htr := uniformSlab_isSlabTransportSolution
  have hφ_ne : ∀ x ∈ Icc (0 : ℝ) 1, scalarFlux (fun _ _ : ℝ ↦ (1 : ℝ)) x ≠ 0 := by
    intro x _
    simp only [scalarFlux_def, integral_one_neg_one_one]
    norm_num
  have hL_ne : (∫ _μ in (-1 : ℝ)..0, (1 : ℝ)) ≠ 0 := by
    rw [integral_one_neg_one_zero]
    norm_num
  have hR_ne : (∫ _μ in (0 : ℝ)..1, (1 : ℝ)) ≠ 0 := by
    rw [integral_one_zero_one]
    norm_num
  have hmmt := isSlabMMTSolution_of_isSlabTransportSolution htr hφ_ne hL_ne hR_ne
  dsimp only at hmmt
  have hsf_eq : (scalarFlux (fun _ _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 2 := by
    ext x; simp only [scalarFlux_def, integral_one_neg_one_one]
  have hsf'_eq : (scalarFlux (fun _ _ : ℝ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    ext x; simp only [scalarFlux_def, intervalIntegral.integral_zero]
  have hpc_eq : (particleCurrent (fun _ _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := by
    ext x
    simp only [particleCurrent_def, mul_one, integral_id_neg_one_one]
  have hpc'_eq : (particleCurrent (fun _ _ : ℝ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    ext x
    simp only [particleCurrent_def, mul_zero, intervalIntegral.integral_zero]
  have hsm'_eq : (secondMoment (fun _ _ : ℝ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    ext x
    simp only [secondMoment_def, mul_zero, intervalIntegral.integral_zero]
  have hE_eq : eddingtonFactor (fun _ _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 1 / 3 := by
    ext x
    simp only [eddingtonFactor_def, secondMoment_def, mul_one, integral_sq_neg_one_one, hsf_eq]
    norm_num
  have hCL_eq : leftBoundaryFactor (fun _ _ : ℝ ↦ (1 : ℝ)) = (-1 / 2 : ℝ) := by
    simp only [leftBoundaryFactor_def, mul_one, integral_id_neg_one_zero, integral_one_neg_one_zero]
    norm_num
  have hCR_eq : rightBoundaryFactor (fun _ _ : ℝ ↦ (1 : ℝ)) 1 = (1 / 2 : ℝ) := by
    simp only [rightBoundaryFactor_def, mul_one, integral_id_zero_one, integral_one_zero_one]
    norm_num
  have h01 : (fun x μ : ℝ ↦ (1 : ℝ) - macroP1 (fun _ ↦ 2) (fun _ ↦ 0) x μ) =
      fun _ _ ↦ 0 := by
    ext x μ; simp only [macroP1_def]; norm_num
  have h02 : (fun x μ : ℝ ↦ (0 : ℝ) - macroP1 (fun _ ↦ 0) (fun _ ↦ 0) x μ) =
      fun _ _ ↦ 0 := by
    ext x μ; simp only [macroP1_def]; norm_num
  rw [hsf_eq, hsf'_eq, hpc_eq, hpc'_eq, hE_eq, hsm'_eq, hCL_eq, hCR_eq, h01, h02] at hmmt
  exact hmmt

end Papers.arxiv_2607_01346
