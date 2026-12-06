module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2605_02540.Hierarchy

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Isotropic Wave Turbulence Kinetic Equation and Self-Similar Blow-Up Profiles

Formalizes Section 4 of M. Escobedo and J. J. L. Velázquez, *On the onset of correlations in
Wave Turbulence close to singularities* (`arXiv:2605.02540v1`).

We work on `Vec3 := EuclideanSpace ℝ (Fin 3)` and the positive energy half-line `ℝ` with
Lebesgue measure, formalizing:
- the energy variable `ε = |k|² / 2`, the isotropic collision kernel
  `W(ε_1, ε_2, ε_3, ε_4) = min{1, √(ε_2/ε_1), √(ε_3/ε_1), √(ε_4/ε_1)}`,
  and the cubic collision operator `ℂ[f](ε_1)` over
  `{(ε_3, ε_4) ∈ ℝ_+² : ε_3 + ε_4 ≥ ε_1}` with `Γ = 1 / (8 π⁶)`;
- symmetry, `0`-homogeneity of `W`, exact scaling covariance `ℂ[A · φ(· / λ)](ε_1) =
  A³ λ² ℂ[φ](ε_1 / λ)` (rigorously justifying the dimensional relation `[f]² [ε]² [τ] = 1` of
  `\label{A1}`), vanishing on constants and Rayleigh–Jeans equilibria `C / (ε + μ)`,
  integrability on decaying profiles with exponent `ν > 1`, and a continuous compactly
  supported nonnegative nonzero-collision witness;
- the self-similar blow-up ansatz `f(ε, τ) = √(2β) (-τ)^{-α} φ(ε / (-τ)^{2β})`,
  its exact time derivative, and the equivalence theorem proving that under `α - 2β = 1/2`, `f`
  solves `∂_τ f = ℂ[f]` if and only if `φ` solves the
  integro-differential equation `α φ + 2β ω φ' = 2β ℂ[φ]`, equivalently the
  nonlinear eigenvalue problem `ν φ + ω φ' = ℂ[φ]` with
  `ν = α / (2β) = (2β + 1/2) / (2β) > 1`;
- the momentum-variable self-similar profile `n(k, τ) = (-τ)^{-2β - 1/2} Φ(k / (-τ)^β)` with
  `Φ(z) = √(2β) φ(|z|² / 2)`, its exact identification with the
  energy-variable profile, radial isotropy, and the stationary power-law tail limit as `τ → 0⁻`;
- a check of the numerical exponent relation for the table entry `ν = 1.234`, `α = 2.639`,
  `β_energy = 2.139` vs `β = 1.068...`.

## Main declarations

- `Papers.arxiv_2605_02540.energyVar`, `Papers.arxiv_2605_02540.gammaConst`,
  `Papers.arxiv_2605_02540.collisionDomain`
- `Papers.arxiv_2605_02540.isotropicKernel`,
  `Papers.arxiv_2605_02540.isotropicKernel_nonneg`,
  `Papers.arxiv_2605_02540.isotropicKernel_le_one`,
  `Papers.arxiv_2605_02540.isotropicKernel_swap`,
  `Papers.arxiv_2605_02540.isotropicKernel_scale`
- `Papers.arxiv_2605_02540.isotropicIntegrand`,
  `Papers.arxiv_2605_02540.isotropicCollision`,
  `Papers.arxiv_2605_02540.isotropicCollision_scale`,
  `Papers.arxiv_2605_02540.isotropicCollision_const`,
  `Papers.arxiv_2605_02540.isotropicCollision_rayleighJeans`,
  `Papers.arxiv_2605_02540.isotropicCollision_integrableOn_of_decay`,
  `Papers.arxiv_2605_02540.exists_nonzero_isotropicCollision`
- `Papers.arxiv_2605_02540.selfSimilarEnergyProfile`,
  `Papers.arxiv_2605_02540.hasDerivAt_selfSimilarEnergyProfile`
- `Papers.arxiv_2605_02540.selfSimilarNu`,
  `Papers.arxiv_2605_02540.one_lt_selfSimilarNu`,
  `Papers.arxiv_2605_02540.selfSimilarEnergyProfile_solves_iff`,
  `Papers.arxiv_2605_02540.selfSimilarEnergyProfile_solves_eigenvalue_iff`
- `Papers.arxiv_2605_02540.selfSimilarMomentumProfile`,
  `Papers.arxiv_2605_02540.selfSimilarMomentumDensity`,
  `Papers.arxiv_2605_02540.selfSimilarMomentumDensity_eq_energy`,
  `Papers.arxiv_2605_02540.tendsto_selfSimilarMomentumDensity_zero`
- `Papers.arxiv_2605_02540.lacaze_table_beta_discrepancy`

## Source correspondence

- `PaperHierarchies4CC_copia_5.tex`, Section 4 (lines 2398–2619):
  - `\label{S6E1}`: `energyVar`.
  - `\label{T2E6}`–`\label{T2E9}`: `gammaConst`, `collisionDomain`, `isotropicKernel`,
    `isotropicIntegrand`, `isotropicCollision`, `isotropicCollision_integrableOn_of_decay`,
    `exists_nonzero_isotropicCollision`.
  - `\label{A1}`–`\label{A4}`, `\label{S6E3}`: `isotropicCollision_scale`,
    `selfSimilarEnergyProfile`, `selfSimilarNu`, `selfSimilarEnergyProfile_solves_iff`,
    `selfSimilarEnergyProfile_solves_eigenvalue_iff`.
  - Table (lines 2566–2572): `lacaze_table_beta_discrepancy`.
  - `\label{S5E5}`, `\label{A5}`: `selfSimilarMomentumProfile`, `selfSimilarMomentumDensity`,
    `selfSimilarMomentumDensity_eq_energy`, `tendsto_selfSimilarMomentumDensity_zero`.

## Formalization Notes

- Section 4.2, table (line 2569): in the row for Lacaze et al. (`[LLPR]`), the value `2.139`
  under column `β` is the energy-scaling exponent `2β` (`α - 2β_k = 1/2` gives `2β_k = 2.139`,
  `β_k ≈ 1.0695`, matching `β = 1.068...` in `\label{S5E5}`), not `β` as defined in `\label{A2}`.
  Verified in `lacaze_table_beta_discrepancy`.
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Energy variable and isotropic collision operator -/

section IsotropicCollision

/-- Energy variable `ε = |k|² / 2` for a wave vector `k ∈ ℝ³`. -/
noncomputable def energyVar (k : Vec3) : ℝ :=
  ‖k‖ ^ 2 / 2

/-- Unfolding lemma for `energyVar`. -/
theorem energyVar_def (k : Vec3) :
    energyVar k = ‖k‖ ^ 2 / 2 := by
  rw [energyVar]

/-- Evaluation formula for `energyVar`. -/
@[simp, grind =]
theorem energyVar_apply (k : Vec3) :
    energyVar k = ‖k‖ ^ 2 / 2 := by
  rw [energyVar]

/-- `energyVar` is nonnegative. -/
theorem energyVar_nonneg (k : Vec3) : 0 ≤ energyVar k := by
  rw [energyVar_def]
  positivity

/-- `energyVar` scales quadratically under scalar dilation. -/
theorem energyVar_smul (c : ℝ) (k : Vec3) :
    energyVar (c • k) = c ^ 2 * energyVar k := by
  simp only [energyVar_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The prefactor `Γ = 1 / (8 π⁶)` in the isotropic wave-turbulence collision operator. -/
noncomputable def gammaConst : ℝ :=
  1 / (8 * Real.pi ^ 6)

/-- Unfolding lemma for `gammaConst`. -/
theorem gammaConst_def : gammaConst = 1 / (8 * Real.pi ^ 6) := by
  rw [gammaConst]

/-- `gammaConst` is strictly positive. -/
theorem gammaConst_pos : 0 < gammaConst := by
  rw [gammaConst_def]
  positivity

/-- The integration domain `{(ε_3, ε_4) ∈ ℝ_+² : ε_3 + ε_4 ≥ ε_1}` of the isotropic collision
operator. -/
def collisionDomain (ε₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ε₁ ≤ p.1 + p.2}

/-- Unfolding lemma for `collisionDomain`. -/
theorem collisionDomain_def (ε₁ : ℝ) :
    collisionDomain ε₁ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ε₁ ≤ p.1 + p.2} := by
  rw [collisionDomain]

/-- Membership characterization of `collisionDomain` in terms of `ε_2 = ε_3 + ε_4 - ε_1 ≥ 0`,
`ε_3 ≥ 0`, and `ε_4 ≥ 0`. -/
@[simp]
theorem mem_collisionDomain_iff (ε₁ : ℝ) (p : ℝ × ℝ) :
    p ∈ collisionDomain ε₁ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ p.1 + p.2 - ε₁ := by
  rw [collisionDomain_def]
  simp [sub_nonneg]

/-- `collisionDomain ε₁` is a measurable (closed) subset of `ℝ × ℝ`. -/
theorem measurableSet_collisionDomain (ε₁ : ℝ) : MeasurableSet (collisionDomain ε₁) := by
  rw [collisionDomain_def]
  have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} :=
    (isClosed_le continuous_const continuous_fst).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | ε₁ ≤ p.1 + p.2} :=
    (isClosed_le continuous_const (continuous_fst.add continuous_snd)).measurableSet
  exact h1.inter (h2.inter h3)

/-- The isotropic collision kernel:
`W(ε_1, ε_3 + ε_4 - ε_1, ε_3, ε_4) = min{1, √((ε_3 + ε_4 - ε_1)/ε_1), √(ε_3/ε_1), √(ε_4/ε_1)}`. -/
noncomputable def isotropicKernel (ε₁ ε₃ ε₄ : ℝ) : ℝ :=
  min 1 (min (Real.sqrt ((ε₃ + ε₄ - ε₁) / ε₁))
    (min (Real.sqrt (ε₃ / ε₁)) (Real.sqrt (ε₄ / ε₁))))

/-- Unfolding lemma for `isotropicKernel`. -/
theorem isotropicKernel_def (ε₁ ε₃ ε₄ : ℝ) :
    isotropicKernel ε₁ ε₃ ε₄ =
      min 1 (min (Real.sqrt ((ε₃ + ε₄ - ε₁) / ε₁))
        (min (Real.sqrt (ε₃ / ε₁)) (Real.sqrt (ε₄ / ε₁)))) := by
  rw [isotropicKernel]

/-- `isotropicKernel` is nonnegative everywhere. -/
theorem isotropicKernel_nonneg (ε₁ ε₃ ε₄ : ℝ) : 0 ≤ isotropicKernel ε₁ ε₃ ε₄ := by
  rw [isotropicKernel_def]
  exact le_min zero_le_one
    (le_min (Real.sqrt_nonneg _) (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- `isotropicKernel` is bounded above by `1`. -/
theorem isotropicKernel_le_one (ε₁ ε₃ ε₄ : ℝ) : isotropicKernel ε₁ ε₃ ε₄ ≤ 1 := by
  rw [isotropicKernel_def]
  exact min_le_left _ _

/-- `isotropicKernel` is symmetric in `(ε_3, ε_4)`. -/
theorem isotropicKernel_swap (ε₁ ε₃ ε₄ : ℝ) :
    isotropicKernel ε₁ ε₄ ε₃ = isotropicKernel ε₁ ε₃ ε₄ := by
  simp only [isotropicKernel_def, add_comm ε₄ ε₃, min_comm (Real.sqrt (ε₄ / ε₁))]

/-- **Exact `0`-homogeneity of `isotropicKernel`**: for any `λ ≠ 0`,
`W(λ ε_1, λ ε_3, λ ε_4) = W(ε_1, ε_3, ε_4)`. -/
@[simp]
theorem isotropicKernel_scale {lam : ℝ} (hlam : lam ≠ 0) (ε₁ ε₃ ε₄ : ℝ) :
    isotropicKernel (lam * ε₁) (lam * ε₃) (lam * ε₄) = isotropicKernel ε₁ ε₃ ε₄ := by
  rw [isotropicKernel_def, isotropicKernel_def]
  have h1 : (lam * ε₃ + lam * ε₄ - lam * ε₁) / (lam * ε₁) = (ε₃ + ε₄ - ε₁) / ε₁ := by
    rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hlam]
  rw [h1, mul_div_mul_left _ _ hlam, mul_div_mul_left _ _ hlam]

private lemma min_div_of_pos {a b c : ℝ} (hc : 0 < c) :
    min a b / c = min (a / c) (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    min_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hc))]

/-- Explicit square-root factorization of `isotropicKernel` for `ε_1 > 0`. -/
theorem isotropicKernel_eq_div_sqrt {ε₁ : ℝ} (hε₁ : 0 < ε₁) (ε₃ ε₄ : ℝ) :
    isotropicKernel ε₁ ε₃ ε₄ =
      min (Real.sqrt ε₁) (min (Real.sqrt (ε₃ + ε₄ - ε₁))
        (min (Real.sqrt ε₃) (Real.sqrt ε₄))) / Real.sqrt ε₁ := by
  rw [isotropicKernel_def]
  have hpos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have h0 : (0 : ℝ) ≤ ε₁ := le_of_lt hε₁
  rw [min_div_of_pos hpos, min_div_of_pos hpos, min_div_of_pos hpos,
    div_self (ne_of_gt hpos), Real.sqrt_div' _ h0, Real.sqrt_div' _ h0, Real.sqrt_div' _ h0]

/-- `isotropicKernel ε₁` is continuous as a function of `(ε₃, ε₄) ∈ ℝ × ℝ`. -/
theorem continuous_isotropicKernel (ε₁ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ isotropicKernel ε₁ p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ isotropicKernel ε₁ p.1 p.2) =
      fun p : ℝ × ℝ ↦
        min 1 (min (Real.sqrt ((p.1 + p.2 - ε₁) / ε₁))
          (min (Real.sqrt (p.1 / ε₁)) (Real.sqrt (p.2 / ε₁)))) := by
    ext p
    exact isotropicKernel_def ε₁ p.1 p.2
  rw [hfun]
  fun_prop

/-- The cubic collision integrand:
`W(ε_1, ε_2, ε_3, ε_4) [(f_1 + f_2) f_3 f_4 - (f_3 + f_4) f_1 f_2]` with `ε_2 = ε_3 + ε_4 - ε_1`. -/
noncomputable def isotropicIntegrand (f : ℝ → ℝ) (ε₁ ε₃ ε₄ : ℝ) : ℝ :=
  let ε₂ := ε₃ + ε₄ - ε₁
  isotropicKernel ε₁ ε₃ ε₄ *
    ((f ε₁ + f ε₂) * f ε₃ * f ε₄ - (f ε₃ + f ε₄) * f ε₁ * f ε₂)

/-- Unfolding lemma for `isotropicIntegrand`. -/
theorem isotropicIntegrand_def (f : ℝ → ℝ) (ε₁ ε₃ ε₄ : ℝ) :
    isotropicIntegrand f ε₁ ε₃ ε₄ =
      isotropicKernel ε₁ ε₃ ε₄ *
        ((f ε₁ + f (ε₃ + ε₄ - ε₁)) * f ε₃ * f ε₄ -
          (f ε₃ + f ε₄) * f ε₁ * f (ε₃ + ε₄ - ε₁)) := by
  rw [isotropicIntegrand]

/-- `isotropicIntegrand` is measurable on `ℝ × ℝ` whenever `f : ℝ → ℝ` is measurable. -/
theorem measurable_isotropicIntegrand {f : ℝ → ℝ} (hf : Measurable f) (ε₁ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ isotropicIntegrand f ε₁ p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ isotropicIntegrand f ε₁ p.1 p.2) =
      fun p : ℝ × ℝ ↦ isotropicKernel ε₁ p.1 p.2 *
        ((f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2 -
          (f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)) := by
    ext p
    exact isotropicIntegrand_def f ε₁ p.1 p.2
  rw [hfun]
  have hker : Measurable (fun p : ℝ × ℝ ↦ isotropicKernel ε₁ p.1 p.2) :=
    (continuous_isotropicKernel ε₁).measurable
  have hf1 : Measurable (fun p : ℝ × ℝ ↦ f p.1) := hf.comp measurable_fst
  have hf2 : Measurable (fun p : ℝ × ℝ ↦ f p.2) := hf.comp measurable_snd
  have hf12 : Measurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2 - ε₁)) :=
    hf.comp ((measurable_fst.add measurable_snd).sub_const ε₁)
  exact hker.mul
    ((((measurable_const.add hf12).mul hf1).mul hf2).sub
      (((hf1.add hf2).mul measurable_const).mul hf12))

/-- The isotropic wave-turbulence collision operator:
`ℂ[f](ε_1) = Γ ∬_{collisionDomain ε_1} isotropicIntegrand f ε_1 ε_3 ε_4 dε_3 dε_4`. -/
noncomputable def isotropicCollision (f : ℝ → ℝ) (ε₁ : ℝ) : ℝ :=
  gammaConst * ∫ p in collisionDomain ε₁, isotropicIntegrand f ε₁ p.1 p.2

/-- Unfolding lemma for `isotropicCollision`. -/
theorem isotropicCollision_def (f : ℝ → ℝ) (ε₁ : ℝ) :
    isotropicCollision f ε₁ =
      gammaConst * ∫ p in collisionDomain ε₁, isotropicIntegrand f ε₁ p.1 p.2 := by
  rw [isotropicCollision]

/-- `isotropicIntegrand` vanishes identically for any constant function `f(ε) = c`. -/
@[simp]
theorem isotropicIntegrand_const (c ε₁ ε₃ ε₄ : ℝ) :
    isotropicIntegrand (fun _ ↦ c) ε₁ ε₃ ε₄ = 0 := by
  rw [isotropicIntegrand_def]
  ring

/-- Constant functions are equilibria of `isotropicCollision`. -/
@[simp]
theorem isotropicCollision_const (c ε₁ : ℝ) :
    isotropicCollision (fun _ ↦ c) ε₁ = 0 := by
  simp [isotropicCollision_def]

/-- **Rayleigh–Jeans equilibrium cancellation**: for `f(ε) = C / (ε + μ)` with `μ > 0` and
`ε_1 > 0`, the cubic collision integrand vanishes at every resonant quadruple
`ε_1 + ε_2 = ε_3 + ε_4` with `ε_2, ε_3, ε_4 ≥ 0`, hence `ℂ[f](ε_1) = 0`. -/
theorem isotropicCollision_rayleighJeans {C μ ε₁ : ℝ} (hμ : 0 < μ) (hε₁ : 0 < ε₁) :
    isotropicCollision (fun ε ↦ C / (ε + μ)) ε₁ = 0 := by
  rw [isotropicCollision_def]
  have hzero : ∀ p ∈ collisionDomain ε₁,
      isotropicIntegrand (fun ε ↦ C / (ε + μ)) ε₁ p.1 p.2 = 0 := by
    intro p hp
    rw [mem_collisionDomain_iff] at hp
    obtain ⟨hp1, hp2, hp12⟩ := hp
    rw [isotropicIntegrand_def]
    have hd1 : ε₁ + μ ≠ 0 := ne_of_gt (by linarith)
    have hd2 : p.1 + p.2 - ε₁ + μ ≠ 0 := ne_of_gt (by linarith)
    have hd3 : p.1 + μ ≠ 0 := ne_of_gt (by linarith)
    have hd4 : p.2 + μ ≠ 0 := ne_of_gt (by linarith)
    have hbal :
        (C / (ε₁ + μ) + C / (p.1 + p.2 - ε₁ + μ)) * (C / (p.1 + μ)) * (C / (p.2 + μ)) -
          (C / (p.1 + μ) + C / (p.2 + μ)) * (C / (ε₁ + μ)) * (C / (p.1 + p.2 - ε₁ + μ)) = 0 := by
      field_simp [hd1, hd2, hd3, hd4]
      ring
    rw [hbal, mul_zero]
  rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

/-- **Exact scaling covariance of `isotropicCollision`**:
for any amplitude `A : ℝ`, energy scale `λ > 0`, positive energy `ε₁ > 0`, and profile `φ : ℝ → ℝ`,
setting `g(ε) = A * φ(ε / λ)` yields `ℂ[g](ε_1) = A³ λ² ℂ[φ](ε_1 / λ)`. -/
theorem isotropicCollision_scale (A : ℝ) {lam ε₁ : ℝ} (hlam : 0 < lam) (hε₁ : 0 < ε₁)
    (φ : ℝ → ℝ) :
    isotropicCollision (fun ε ↦ A * φ (ε / lam)) ε₁ =
      A ^ 3 * lam ^ 2 * isotropicCollision φ (ε₁ / lam) := by
  rw [isotropicCollision_def, isotropicCollision_def]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hε₁_pos : 0 < ε₁ / lam := div_pos hε₁ hlam
  have hdom : (fun p : ℝ × ℝ ↦ (lam * p.1, lam * p.2)) ⁻¹' collisionDomain ε₁ =
      collisionDomain (ε₁ / lam) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, mem_collisionDomain_iff]
    constructor
    · rintro ⟨hu, hv, huv⟩
      refine ⟨nonneg_of_mul_nonneg_right hu hlam, nonneg_of_mul_nonneg_right hv hlam, ?_⟩
      have h1 : lam * (u + v - ε₁ / lam) = lam * u + lam * v - ε₁ := by
        field_simp [hlam_ne]
      exact nonneg_of_mul_nonneg_right (h1.symm ▸ huv) hlam
    · rintro ⟨hu, hv, huv⟩
      refine ⟨mul_nonneg (le_of_lt hlam) hu, mul_nonneg (le_of_lt hlam) hv, ?_⟩
      have h1 : lam * u + lam * v - ε₁ = lam * (u + v - ε₁ / lam) := by
        field_simp [hlam_ne]
      rw [h1]
      exact mul_nonneg (le_of_lt hlam) huv
  have hind : ∀ p : ℝ × ℝ,
      (collisionDomain ε₁).indicator (fun q : ℝ × ℝ ↦
          isotropicIntegrand (fun ε ↦ A * φ (ε / lam)) ε₁ q.1 q.2) (lam • p) =
        A ^ 3 * (collisionDomain (ε₁ / lam)).indicator
          (fun q : ℝ × ℝ ↦ isotropicIntegrand φ (ε₁ / lam) q.1 q.2) p := by
    intro p
    change (collisionDomain ε₁).indicator (fun q : ℝ × ℝ ↦
        isotropicIntegrand (fun ε ↦ A * φ (ε / lam)) ε₁ q.1 q.2) (lam * p.1, lam * p.2) = _
    by_cases hp : p ∈ collisionDomain (ε₁ / lam)
    · have hp' : (lam * p.1, lam * p.2) ∈ collisionDomain ε₁ := by
        simpa [← hdom] using hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
      have hε : ε₁ = lam * (ε₁ / lam) := (mul_div_cancel₀ ε₁ hlam_ne).symm
      rw [isotropicIntegrand_def, isotropicIntegrand_def]
      conv_lhs => rw [hε, isotropicKernel_scale hlam_ne, isotropicKernel_eq_div_sqrt hε₁_pos]
      conv_rhs => rw [isotropicKernel_eq_div_sqrt hε₁_pos]
      have h2 : (lam * p.1 + lam * p.2 - lam * (ε₁ / lam)) / lam = p.1 + p.2 - ε₁ / lam := by
        rw [← mul_add, ← mul_sub, mul_div_cancel_left₀ _ hlam_ne]
      rw [mul_div_cancel_left₀ _ hlam_ne, mul_div_cancel_left₀ _ hlam_ne,
        mul_div_cancel_left₀ _ hlam_ne, h2]
      ring
    · have hp' : (lam * p.1, lam * p.2) ∉ collisionDomain ε₁ := by
        simpa [← hdom] using hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp, mul_zero]
  have hmeas_dom : MeasurableSet (collisionDomain ε₁) := measurableSet_collisionDomain ε₁
  have hmeas_dom' : MeasurableSet (collisionDomain (ε₁ / lam)) :=
    measurableSet_collisionDomain (ε₁ / lam)
  rw [← MeasureTheory.integral_indicator hmeas_dom,
    ← MeasureTheory.integral_indicator hmeas_dom']
  have hsmul : ∀ f : ℝ × ℝ → ℝ,
      ∫ p : ℝ × ℝ, f (lam • p) = (lam ^ 2)⁻¹ * ∫ q : ℝ × ℝ, f q := by
    intro f
    have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    have hcov := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (ℝ × ℝ))) f lam (hR := le_of_lt hlam)
    rw [hfin, smul_eq_mul] at hcov
    exact hcov
  have hcov_inst := hsmul ((collisionDomain ε₁).indicator (fun q : ℝ × ℝ ↦
      isotropicIntegrand (fun ε ↦ A * φ (ε / lam)) ε₁ q.1 q.2))
  have hlhs_eq :
      (∫ p : ℝ × ℝ, (collisionDomain ε₁).indicator
          (fun q : ℝ × ℝ ↦ isotropicIntegrand (fun ε ↦ A * φ (ε / lam)) ε₁ q.1 q.2)
          (lam • p)) =
        A ^ 3 * ∫ p : ℝ × ℝ, (collisionDomain (ε₁ / lam)).indicator
          (fun q : ℝ × ℝ ↦ isotropicIntegrand φ (ε₁ / lam) q.1 q.2) p := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hind)
  rw [hlhs_eq] at hcov_inst
  have hint_eq :
      (∫ q : ℝ × ℝ, (collisionDomain ε₁).indicator
          (fun q : ℝ × ℝ ↦ isotropicIntegrand (fun ε ↦ A * φ (ε / lam)) ε₁ q.1 q.2) q) =
        A ^ 3 * lam ^ 2 * ∫ p : ℝ × ℝ, (collisionDomain (ε₁ / lam)).indicator
          (fun q : ℝ × ℝ ↦ isotropicIntegrand φ (ε₁ / lam) q.1 q.2) p := by
    have hsq_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
    have hmul := congrArg (fun x ↦ lam ^ 2 * x) hcov_inst.symm
    field_simp [hsq_ne] at hmul ⊢
    linarith
  rw [hint_eq]
  ring

private lemma integrableOn_add_one_rpow_Ici {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-ν)) (Ici 0) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-ν)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (a := -ν) (c := 0) (m := 1) (by linarith) (by linarith)
  exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integrableOn_prod_add_one_rpow_Ici {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + 1) ^ (-ν) * (p.2 + 1) ^ (-ν))
      (Ici 0 ×ˢ Ici 0) := by
  have h1 : Integrable (fun x : ℝ ↦ (x + 1) ^ (-ν)) (volume.restrict (Ici 0)) :=
    integrableOn_add_one_rpow_Ici hν
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h1.mul_prod h1

private lemma integrableOn_shifted_rpow_collisionDomain (ε₁ : ℝ) {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))
      (collisionDomain ε₁) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν)
  have hg_meas : Measurable g :=
    ((measurable_fst.add measurable_const).pow_const (-ν)).mul
      ((((measurable_fst.add measurable_snd).sub_const ε₁).add measurable_const).pow_const (-ν))
  let h : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator fun t ↦ ENNReal.ofReal ((t + 1) ^ (-ν))
  have hh_meas : Measurable h :=
    ((measurable_id.add measurable_const).pow_const (-ν)).ennreal_ofReal.indicator
      measurableSet_Ici
  have hh_lt : ∫⁻ t, h t < ∞ := by
    rw [lintegral_indicator measurableSet_Ici]
    have h1 := (integrableOn_add_one_rpow_Ici hν).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal] at h1
    · exact h1
    · exact ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦
        Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) _
  have hle : ∀ p : ℝ × ℝ,
      (collisionDomain ε₁).indicator (fun q ↦ ‖g q‖ₑ) p ≤ h p.1 * h (p.1 + p.2 - ε₁) := by
    intro p
    by_cases hp : p ∈ collisionDomain ε₁
    · obtain ⟨hp1, _, hp12⟩ := (mem_collisionDomain_iff ε₁ p).mp hp
      rw [Set.indicator_of_mem hp]
      have h1_nn : 0 ≤ (p.1 + 1) ^ (-ν) := Real.rpow_nonneg (by linarith) _
      have h2_nn : 0 ≤ (p.1 + p.2 - ε₁ + 1) ^ (-ν) := Real.rpow_nonneg (by linarith) _
      have hg_nn : 0 ≤ g p := mul_nonneg h1_nn h2_nn
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hg_nn]
      dsimp only [g, h]
      rw [Set.indicator_of_mem (mem_Ici.mpr hp1), Set.indicator_of_mem (mem_Ici.mpr hp12),
        ENNReal.ofReal_mul h1_nn]
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have hprod_lt : ∫⁻ p : ℝ × ℝ, h p.1 * h (p.1 + p.2 - ε₁) < ∞ := by
    have hmeas_prod : Measurable fun p : ℝ × ℝ ↦ h p.1 * h (p.1 + p.2 - ε₁) :=
      (hh_meas.comp measurable_fst).mul
        (hh_meas.comp ((measurable_fst.add measurable_snd).sub_const ε₁))
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : ℝ, h x * h (x + y - ε₁) = h x * ∫⁻ u : ℝ, h u := by
      intro x
      have hy_meas : Measurable fun y : ℝ ↦ h (x + y - ε₁) :=
        hh_meas.comp ((measurable_const.add measurable_id).sub_const ε₁)
      rw [lintegral_const_mul _ hy_meas]
      congr 1
      have hshift : (fun y : ℝ ↦ h (x + y - ε₁)) = fun y : ℝ ↦ h ((x - ε₁) + y) := by
        ext y
        congr 1
        ring
      rw [hshift, lintegral_add_left_eq_self h (x - ε₁)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hh_meas]
    exact ENNReal.mul_lt_top hh_lt hh_lt
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator (measurableSet_collisionDomain ε₁)]
  exact (lintegral_mono hle).trans_lt hprod_lt

private lemma integrableOn_shifted_rpow_symm_collisionDomain (ε₁ : ℝ) {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))
      (collisionDomain ε₁) := by
  have h1 := integrableOn_shifted_rpow_collisionDomain ε₁ hν
  rw [← integrable_indicator_iff (measurableSet_collisionDomain ε₁)] at h1 ⊢
  have heq : (collisionDomain ε₁).indicator
        (fun p : ℝ × ℝ ↦ (p.2 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν)) =
      ((collisionDomain ε₁).indicator
        (fun p : ℝ × ℝ ↦ (p.1 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))) ∘ Prod.swap := by
    ext ⟨x, y⟩
    have hmem : (x, y) ∈ collisionDomain ε₁ ↔ (y, x) ∈ collisionDomain ε₁ := by
      simp only [mem_collisionDomain_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h2, h1, ?_⟩ <;> linarith
    by_cases hxy : (x, y) ∈ collisionDomain ε₁
    · simp [hxy, hmem.mp hxy, add_comm]
    · simp [hxy, mt hmem.mpr hxy]
  rw [heq, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at h1
  exact h1.swap

/-- **Integrability of the isotropic collision operator on decaying profiles**:
for any `ε₁ > 0`, decay exponent `ν > 1`, constant `C ≥ 0`, and measurable profile `f : ℝ → ℝ`
satisfying `|f ε| ≤ C (ε + 1)^{-ν}` for all `ε ≥ 0`, `isotropicIntegrand f ε₁` is integrable over
`collisionDomain ε₁`. -/
theorem isotropicCollision_integrableOn_of_decay {ε₁ ν C : ℝ} (hε₁ : 0 < ε₁) (hν : 1 < ν)
    (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ ε ≥ 0, |f ε| ≤ C * (ε + 1) ^ (-ν)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ isotropicIntegrand f ε₁ p.1 p.2) (collisionDomain ε₁) := by
  have hsub : collisionDomain ε₁ ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := (mem_collisionDomain_iff ε₁ p).mp hp
    exact mk_mem_prod (mem_Ici.mpr hp1) (mem_Ici.mpr hp2)
  have hA : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + 1) ^ (-ν) * (p.2 + 1) ^ (-ν))
      (collisionDomain ε₁) :=
    (integrableOn_prod_add_one_rpow_Ici hν).mono_set hsub
  have hB : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))
      (collisionDomain ε₁) :=
    integrableOn_shifted_rpow_collisionDomain ε₁ hν
  have hC_int : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))
      (collisionDomain ε₁) :=
    integrableOn_shifted_rpow_symm_collisionDomain ε₁ hν
  let domBound : ℝ × ℝ → ℝ := fun p ↦
    C ^ 3 * (2 * ((p.1 + 1) ^ (-ν) * (p.2 + 1) ^ (-ν)) +
      (p.1 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν) +
      (p.2 + 1) ^ (-ν) * (p.1 + p.2 - ε₁ + 1) ^ (-ν))
  have hdom_int : IntegrableOn domBound (collisionDomain ε₁) :=
    (((hA.const_mul 2).add hB).add hC_int).const_mul (C ^ 3)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ isotropicIntegrand f ε₁ p.1 p.2)
      (volume.restrict (collisionDomain ε₁)) :=
    (measurable_isotropicIntegrand hf ε₁).aestronglyMeasurable
  have hle_C : ∀ {x : ℝ}, 0 ≤ x → |f x| ≤ C := by
    intro x hx
    have hle1 : (x + 1) ^ (-ν) ≤ 1 := by
      have hr : (x + 1) ^ (-ν) ≤ (1 : ℝ) ^ (-ν) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
      simpa using hr
    calc
      |f x| ≤ C * (x + 1) ^ (-ν) := hbound x hx
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hle1 hC
      _ = C := mul_one C
  refine hdom_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_collisionDomain ε₁)] with p hp
  obtain ⟨hp1, hp2, hp12⟩ := (mem_collisionDomain_iff ε₁ p).mp hp
  have hf1 : |f ε₁| ≤ C := hle_C (le_of_lt hε₁)
  have hf2 : |f (p.1 + p.2 - ε₁)| ≤ C := hle_C hp12
  have hb1 : |f p.1| ≤ C * (p.1 + 1) ^ (-ν) := hbound p.1 hp1
  have hb2 : |f p.2| ≤ C * (p.2 + 1) ^ (-ν) := hbound p.2 hp2
  have hb12 : |f (p.1 + p.2 - ε₁)| ≤ C * (p.1 + p.2 - ε₁ + 1) ^ (-ν) :=
    hbound (p.1 + p.2 - ε₁) hp12
  have hW : |isotropicKernel ε₁ p.1 p.2| ≤ 1 := by
    rw [abs_of_nonneg (isotropicKernel_nonneg ε₁ p.1 p.2)]
    exact isotropicKernel_le_one ε₁ p.1 p.2
  have hcubic :
      |(f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2 -
          (f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)| ≤ domBound p := by
    have htri :
        |(f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2 -
            (f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)| ≤
          (|f ε₁| + |f (p.1 + p.2 - ε₁)|) * |f p.1| * |f p.2| +
            (|f p.1| + |f p.2|) * |f ε₁| * |f (p.1 + p.2 - ε₁)| := by
      calc
        |(f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2 -
            (f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)|
          ≤ |(f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2| +
              |(f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)| := abs_sub _ _
        _ = |f ε₁ + f (p.1 + p.2 - ε₁)| * |f p.1| * |f p.2| +
              |f p.1 + f p.2| * |f ε₁| * |f (p.1 + p.2 - ε₁)| := by
            simp only [abs_mul]
        _ ≤ (|f ε₁| + |f (p.1 + p.2 - ε₁)|) * |f p.1| * |f p.2| +
              (|f p.1| + |f p.2|) * |f ε₁| * |f (p.1 + p.2 - ε₁)| := by
            gcongr <;> exact abs_add_le _ _
    have h1 : (|f ε₁| + |f (p.1 + p.2 - ε₁)|) * |f p.1| * |f p.2| ≤
        (C + C) * (C * (p.1 + 1) ^ (-ν)) * (C * (p.2 + 1) ^ (-ν)) := by
      gcongr
    have h2 : |f p.1| * |f ε₁| * |f (p.1 + p.2 - ε₁)| ≤
        (C * (p.1 + 1) ^ (-ν)) * C * (C * (p.1 + p.2 - ε₁ + 1) ^ (-ν)) := by
      gcongr
    have h3 : |f p.2| * |f ε₁| * |f (p.1 + p.2 - ε₁)| ≤
        (C * (p.2 + 1) ^ (-ν)) * C * (C * (p.1 + p.2 - ε₁ + 1) ^ (-ν)) := by
      gcongr
    have h4 : (|f p.1| + |f p.2|) * |f ε₁| * |f (p.1 + p.2 - ε₁)| =
        |f p.1| * |f ε₁| * |f (p.1 + p.2 - ε₁)| +
          |f p.2| * |f ε₁| * |f (p.1 + p.2 - ε₁)| := by
      ring
    have hsum :
        (C + C) * (C * (p.1 + 1) ^ (-ν)) * (C * (p.2 + 1) ^ (-ν)) +
          ((C * (p.1 + 1) ^ (-ν)) * C * (C * (p.1 + p.2 - ε₁ + 1) ^ (-ν)) +
            (C * (p.2 + 1) ^ (-ν)) * C * (C * (p.1 + p.2 - ε₁ + 1) ^ (-ν))) = domBound p := by
      dsimp only [domBound]
      ring
    linarith [htri, h1, h2, h3, h4, hsum]
  rw [Real.norm_eq_abs, isotropicIntegrand_def, abs_mul]
  calc
    |isotropicKernel ε₁ p.1 p.2| *
        |(f ε₁ + f (p.1 + p.2 - ε₁)) * f p.1 * f p.2 -
          (f p.1 + f p.2) * f ε₁ * f (p.1 + p.2 - ε₁)|
      ≤ 1 * domBound p := mul_le_mul hW hcubic (abs_nonneg _) zero_le_one
    _ = domBound p := one_mul _

/-- **Non-vacuity witness for `isotropicCollision`**: there exist a continuous, compactly
supported, nonnegative profile `f : ℝ → ℝ` and an energy `ε₁ > 0` such that
`isotropicIntegrand f ε₁` is integrable on `collisionDomain ε₁` and `0 < isotropicCollision f ε₁`
(hence `isotropicCollision f ε₁ ≠ 0`). -/
theorem exists_nonzero_isotropicCollision :
    ∃ (f : ℝ → ℝ) (ε₁ : ℝ),
      Continuous f ∧ HasCompactSupport f ∧ (∀ ε, 0 ≤ f ε) ∧ 0 < ε₁ ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ isotropicIntegrand f ε₁ p.1 p.2) (collisionDomain ε₁) ∧
      0 < isotropicCollision f ε₁ := by
  let f : ℝ → ℝ := fun ε ↦ max 0 (2 - |ε|)
  have hcont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hsupp : Function.support f ⊆ Icc (-2 : ℝ) 2 := by
    intro ε hε
    rw [Function.mem_support] at hε
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : 2 < |ε| := by
      rcases hnot with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs ε)
      · exact lt_of_lt_of_le h (le_abs_self ε)
    apply hε
    simp [f, max_eq_left_of_lt (sub_neg.mpr habs)]
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hnonneg_f : ∀ ε, 0 ≤ f ε := fun _ ↦ le_max_left _ _
  have hdecay : ∀ ε ≥ 0, |f ε| ≤ 18 * (ε + 1) ^ (-(2 : ℝ)) := by
    intro ε hε
    rw [abs_of_nonneg (hnonneg_f ε)]
    have hpow_pos : 0 < (ε + 1) ^ (2 : ℕ) := by positivity
    have hpow_eq : (ε + 1) ^ (-(2 : ℝ)) = ((ε + 1) ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
    by_cases h2 : 2 ≤ ε
    · have hf0 : f ε = 0 := by
        dsimp only [f]
        rw [abs_of_nonneg hε]
        exact max_eq_left (by linarith)
      rw [hf0]
      positivity
    · push Not at h2
      have hf_le : f ε ≤ 2 := by
        dsimp only [f]
        rw [abs_of_nonneg hε]
        exact max_le (by norm_num) (by linarith)
      have hsq : (ε + 1) ^ (2 : ℕ) ≤ 9 := by nlinarith
      have hinv : (9 : ℝ)⁻¹ ≤ ((ε + 1) ^ (2 : ℕ))⁻¹ := by
        rw [inv_le_inv₀ (by norm_num) hpow_pos]
        exact hsq
      rw [hpow_eq]
      linarith
  have hint :
      IntegrableOn (fun p : ℝ × ℝ ↦ isotropicIntegrand f 3 p.1 p.2) (collisionDomain 3) :=
    isotropicCollision_integrableOn_of_decay (ε₁ := 3) (ν := 2) (C := 18)
      (by norm_num) (by norm_num) (by norm_num) hcont.measurable hdecay
  have hf3 : f 3 = 0 := by norm_num [f]
  have hnonneg_int : ∀ p ∈ collisionDomain 3, 0 ≤ isotropicIntegrand f 3 p.1 p.2 := by
    intro p _
    rw [isotropicIntegrand_def, hf3]
    have hsimp : (0 + f (p.1 + p.2 - 3)) * f p.1 * f p.2 -
        (f p.1 + f p.2) * 0 * f (p.1 + p.2 - 3) = f (p.1 + p.2 - 3) * f p.1 * f p.2 := by
      ring
    rw [hsimp]
    exact mul_nonneg (isotropicKernel_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (hnonneg_f _) (hnonneg_f _)) (hnonneg_f _))
  let B : Set (ℝ × ℝ) := Ioo (3 / 2 : ℝ) 2 ×ˢ Ioo (3 / 2 : ℝ) 2
  have hB_sub : B ⊆
      Function.support (fun p : ℝ × ℝ ↦ isotropicIntegrand f 3 p.1 p.2) ∩
        collisionDomain 3 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [mem_Ioo] at hp1 hp2
    have hmem : p ∈ collisionDomain 3 :=
      (mem_collisionDomain_iff 3 p).mpr ⟨by linarith, by linarith, by linarith⟩
    have hf_pos : ∀ {x : ℝ}, 0 ≤ x → x < 2 → 0 < f x := fun hx h2 ↦ by
      dsimp only [f]
      rw [abs_of_nonneg hx]
      exact lt_max_of_lt_right (by linarith)
    have hW_pos : 0 < isotropicKernel 3 p.1 p.2 := by
      rw [isotropicKernel_def]
      refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ ?_)) <;>
        exact Real.sqrt_pos.mpr (by linarith)
    have hint_pos : 0 < isotropicIntegrand f 3 p.1 p.2 := by
      rw [isotropicIntegrand_def, hf3]
      have hsimp : (0 + f (p.1 + p.2 - 3)) * f p.1 * f p.2 -
          (f p.1 + f p.2) * 0 * f (p.1 + p.2 - 3) = f (p.1 + p.2 - 3) * f p.1 * f p.2 := by
        ring
      rw [hsimp]
      exact mul_pos hW_pos (mul_pos (mul_pos (hf_pos (by linarith) (by linarith))
        (hf_pos (by linarith) hp1.2)) (hf_pos (by linarith) hp2.2))
    exact ⟨Function.mem_support.mpr (ne_of_gt hint_pos), hmem⟩
  have hB_vol : 0 < (volume : Measure (ℝ × ℝ)) B := by
    dsimp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hsupp_pos : 0 < (volume : Measure (ℝ × ℝ))
      (Function.support (fun p : ℝ × ℝ ↦ isotropicIntegrand f 3 p.1 p.2) ∩
        collisionDomain 3) :=
    lt_of_lt_of_le hB_vol (measure_mono hB_sub)
  have hint_pos :
      0 < ∫ p in collisionDomain 3, isotropicIntegrand f 3 p.1 p.2 := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_collisionDomain 3) hnonneg_int) hint]
    exact hsupp_pos
  refine ⟨f, 3, hcont, hcomp, hnonneg_f, by norm_num, hint, ?_⟩
  rw [isotropicCollision_def]
  exact mul_pos gammaConst_pos hint_pos

end IsotropicCollision

/-! ### Self-similar blow-up ansatz and nonlinear eigenvalue problem -/

section SelfSimilarBlowUp

/-- Self-similar blow-up ansatz in the energy variable:
`f(ε, τ) = √(2β) (-τ)^{-α} φ(ε / (-τ)^{2β})` for `τ < 0`. -/
noncomputable def selfSimilarEnergyProfile (α β : ℝ) (φ : ℝ → ℝ) (ε τ : ℝ) : ℝ :=
  Real.sqrt (2 * β) * (-τ) ^ (-α) * φ (ε / (-τ) ^ (2 * β))

/-- Unfolding lemma for `selfSimilarEnergyProfile`. -/
theorem selfSimilarEnergyProfile_def (α β : ℝ) (φ : ℝ → ℝ) (ε τ : ℝ) :
    selfSimilarEnergyProfile α β φ ε τ =
      Real.sqrt (2 * β) * (-τ) ^ (-α) * φ (ε / (-τ) ^ (2 * β)) := by
  rw [selfSimilarEnergyProfile]

/-- Evaluation formula for `selfSimilarEnergyProfile`. -/
@[simp, grind =]
theorem selfSimilarEnergyProfile_apply (α β : ℝ) (φ : ℝ → ℝ) (ε τ : ℝ) :
    selfSimilarEnergyProfile α β φ ε τ =
      Real.sqrt (2 * β) * (-τ) ^ (-α) * φ (ε / (-τ) ^ (2 * β)) := by
  rw [selfSimilarEnergyProfile]

/-- The self-similarity eigenvalue parameter `ν = α / (2β)`. -/
noncomputable def selfSimilarNu (α β : ℝ) : ℝ :=
  α / (2 * β)

/-- Unfolding lemma for `selfSimilarNu`. -/
theorem selfSimilarNu_def (α β : ℝ) : selfSimilarNu α β = α / (2 * β) := by
  rw [selfSimilarNu]

/-- Evaluation formula for `selfSimilarNu`. -/
@[simp, grind =]
theorem selfSimilarNu_apply (α β : ℝ) : selfSimilarNu α β = α / (2 * β) := by
  rw [selfSimilarNu]

/-- Under `α - 2β = 1/2` and `β > 0`, `ν = (2β + 1/2) / (2β) = 1 + 1 / (4β) > 1`. -/
theorem selfSimilarNu_eq_of_scaling {α β : ℝ} (hβ : 0 < β) (hrel : α - 2 * β = 1 / 2) :
    selfSimilarNu α β = 1 + 1 / (4 * β) := by
  rw [selfSimilarNu_def]
  have hα : α = 2 * β + 1 / 2 := by linarith
  rw [hα]
  have hβne : β ≠ 0 := ne_of_gt hβ
  field_simp [hβne]
  ring

/-- Under `α - 2β = 1/2` and `β > 0`, `1 < ν`. -/
theorem one_lt_selfSimilarNu {α β : ℝ} (hβ : 0 < β) (hrel : α - 2 * β = 1 / 2) :
    1 < selfSimilarNu α β := by
  rw [selfSimilarNu_eq_of_scaling hβ hrel]
  have hpos : 0 < 1 / (4 * β) := by positivity
  linarith

/-- Expressing `β` in terms of `ν > 1` under `α - 2β = 1/2`: `β = 1 / (4 (ν - 1))`. -/
theorem beta_eq_of_selfSimilarNu {α β : ℝ} (hβ : 0 < β) (hrel : α - 2 * β = 1 / 2) :
    β = 1 / (4 * (selfSimilarNu α β - 1)) := by
  rw [selfSimilarNu_eq_of_scaling hβ hrel]
  have hβne : β ≠ 0 := ne_of_gt hβ
  field_simp [hβne]
  ring

/-- Expressing `α` in terms of `ν > 1` under `α - 2β = 1/2`: `α = ν / (2 (ν - 1))`. -/
theorem alpha_eq_of_selfSimilarNu {α β : ℝ} (hβ : 0 < β) (hrel : α - 2 * β = 1 / 2) :
    α = selfSimilarNu α β / (2 * (selfSimilarNu α β - 1)) := by
  set ν := selfSimilarNu α β
  have hβeq : β = 1 / (4 * (ν - 1)) := beta_eq_of_selfSimilarNu hβ hrel
  have hν : 1 < ν := one_lt_selfSimilarNu hβ hrel
  have hne : ν - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hν)
  have hα : α = ν * (2 * β) := by
    simp only [ν, selfSimilarNu_def]
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [hα, hβeq]
  field_simp [hne]
  ring

/-- **Exact time derivative of `selfSimilarEnergyProfile`**: for `τ < 0`, `β > 0`, and `φ`
differentiable at `ω = ε / (-τ)^{2β}`,
`∂_τ [√(2β) (-τ)^{-α} φ(ε / (-τ)^{2β})] = √(2β) (-τ)^{-α - 1} [α φ(ω) + 2β ω φ'(ω)]`. -/
theorem hasDerivAt_selfSimilarEnergyProfile (α : ℝ) {β : ℝ} {φ : ℝ → ℝ} {ε τ : ℝ}
    (hτ : τ < 0) (hφ : DifferentiableAt ℝ φ (ε / (-τ) ^ (2 * β))) :
    HasDerivAt (fun s ↦ selfSimilarEnergyProfile α β φ ε s)
      (Real.sqrt (2 * β) * (-τ) ^ (-α - 1) *
        (α * φ (ε / (-τ) ^ (2 * β)) +
          2 * β * (ε / (-τ) ^ (2 * β)) * deriv φ (ε / (-τ) ^ (2 * β)))) τ := by
  have hneg_pos : 0 < -τ := neg_pos.mpr hτ
  have hneg_ne : -τ ≠ 0 := ne_of_gt hneg_pos
  have hneg_deriv : HasDerivAt (fun s : ℝ ↦ -s) (-1) τ := (hasDerivAt_id τ).neg
  have hpow1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (-α)) ((-α) * (-τ) ^ (-α - 1) * (-1)) τ :=
    (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hneg_ne)).comp τ hneg_deriv
  have hpow2 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (2 * β))
      ((2 * β) * (-τ) ^ (2 * β - 1) * (-1)) τ :=
    (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hneg_ne)).comp τ hneg_deriv
  have hpow2_ne : (-τ) ^ (2 * β) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hneg_pos _)
  have harg : HasDerivAt (fun s : ℝ ↦ ε / (-s) ^ (2 * β))
      (2 * β * (ε / (-τ) ^ (2 * β)) * (-τ) ^ (-1 : ℝ)) τ := by
    have hdiv := (hasDerivAt_const τ ε).div hpow2 hpow2_ne
    convert hdiv using 1
    have hsplit : (-τ) ^ (2 * β - 1) = (-τ) ^ (2 * β) * (-τ) ^ (-1 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hneg_pos]
    rw [hsplit]
    field_simp [hpow2_ne]
    ring
  have hcomp : HasDerivAt (fun s : ℝ ↦ φ (ε / (-s) ^ (2 * β)))
      (deriv φ (ε / (-τ) ^ (2 * β)) * (2 * β * (ε / (-τ) ^ (2 * β)) * (-τ) ^ (-1 : ℝ))) τ :=
    hφ.hasDerivAt.comp τ harg
  have hmul := (hpow1.mul hcomp).const_mul (Real.sqrt (2 * β))
  have hfun : (fun s ↦ selfSimilarEnergyProfile α β φ ε s) =
      fun s ↦ Real.sqrt (2 * β) * ((-s) ^ (-α) * φ (ε / (-s) ^ (2 * β))) := by
    ext s
    rw [selfSimilarEnergyProfile_def, mul_assoc]
  rw [hfun]
  convert hmul using 1
  have hpow_comb : (-τ) ^ (-α) * (-τ) ^ (-1 : ℝ) = (-τ) ^ (-α - 1) := by
    rw [← Real.rpow_add hneg_pos, sub_eq_add_neg]
  calc
    Real.sqrt (2 * β) * (-τ) ^ (-α - 1) *
        (α * φ (ε / (-τ) ^ (2 * β)) +
          2 * β * (ε / (-τ) ^ (2 * β)) * deriv φ (ε / (-τ) ^ (2 * β)))
      = Real.sqrt (2 * β) *
          ((-α) * (-τ) ^ (-α - 1) * (-1) * φ (ε / (-τ) ^ (2 * β)) +
            (-τ) ^ (-α - 1) *
              (deriv φ (ε / (-τ) ^ (2 * β)) * (2 * β * (ε / (-τ) ^ (2 * β))))) := by
        ring
    _ = Real.sqrt (2 * β) *
          ((-α) * (-τ) ^ (-α - 1) * (-1) * φ (ε / (-τ) ^ (2 * β)) +
            (-τ) ^ (-α) *
              (deriv φ (ε / (-τ) ^ (2 * β)) *
                (2 * β * (ε / (-τ) ^ (2 * β)) * (-τ) ^ (-1 : ℝ)))) := by
        rw [← hpow_comb]
        ring

/-- **Self-similar reduction of the isotropic WT kinetic equation**:
under the dimensional relation `α - 2β = 1/2` with `β > 0`, `ε > 0`, and `τ < 0`,
`f(ε, τ) = √(2β) (-τ)^{-α} φ(ε / (-τ)^{2β})` satisfies `∂_τ f(ε, τ) = ℂ[f(·, τ)](ε)`
if and only if `φ` satisfies the integro-differential equation
`α φ(ω) + 2β ω φ'(ω) = 2β ℂ[φ](ω)` at `ω = ε / (-τ)^{2β}`. -/
theorem selfSimilarEnergyProfile_solves_iff {α β : ℝ} {φ : ℝ → ℝ} {ε τ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hτ : τ < 0) (hrel : α - 2 * β = 1 / 2)
    (hφ : DifferentiableAt ℝ φ (ε / (-τ) ^ (2 * β))) :
    deriv (fun s ↦ selfSimilarEnergyProfile α β φ ε s) τ =
        isotropicCollision (fun e ↦ selfSimilarEnergyProfile α β φ e τ) ε ↔
      α * φ (ε / (-τ) ^ (2 * β)) +
          2 * β * (ε / (-τ) ^ (2 * β)) * deriv φ (ε / (-τ) ^ (2 * β)) =
        2 * β * isotropicCollision φ (ε / (-τ) ^ (2 * β)) := by
  have hneg_pos : 0 < -τ := neg_pos.mpr hτ
  have hlam_pos : 0 < (-τ) ^ (2 * β) := Real.rpow_pos_of_pos hneg_pos _
  have hderiv := (hasDerivAt_selfSimilarEnergyProfile α hτ hφ).deriv
  have hcoll :
      isotropicCollision (fun e ↦ selfSimilarEnergyProfile α β φ e τ) ε =
        (Real.sqrt (2 * β) * (-τ) ^ (-α)) ^ 3 * ((-τ) ^ (2 * β)) ^ 2 *
          isotropicCollision φ (ε / (-τ) ^ (2 * β)) := by
    simpa [selfSimilarEnergyProfile_def] using
      isotropicCollision_scale (Real.sqrt (2 * β) * (-τ) ^ (-α)) hlam_pos hε φ
  have hpref :
      (Real.sqrt (2 * β) * (-τ) ^ (-α)) ^ 3 * ((-τ) ^ (2 * β)) ^ 2 =
        Real.sqrt (2 * β) * (-τ) ^ (-α - 1) * (2 * β) := by
    have hsq : Real.sqrt (2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
    have hcube : Real.sqrt (2 * β) ^ 3 = Real.sqrt (2 * β) * (2 * β) := by
      calc Real.sqrt (2 * β) ^ 3 = Real.sqrt (2 * β) * Real.sqrt (2 * β) ^ 2 := by ring
      _ = Real.sqrt (2 * β) * (2 * β) := by rw [hsq]
    have hexp : ((-τ) ^ (-α)) ^ 3 * ((-τ) ^ (2 * β)) ^ 2 = (-τ) ^ (-α - 1) := by
      rw [← Real.rpow_natCast ((-τ) ^ (-α)) 3, ← Real.rpow_mul (le_of_lt hneg_pos),
        ← Real.rpow_natCast ((-τ) ^ (2 * β)) 2, ← Real.rpow_mul (le_of_lt hneg_pos),
        ← Real.rpow_add hneg_pos]
      congr 1
      push_cast
      linarith
    calc
      (Real.sqrt (2 * β) * (-τ) ^ (-α)) ^ 3 * ((-τ) ^ (2 * β)) ^ 2
        = Real.sqrt (2 * β) ^ 3 * (((-τ) ^ (-α)) ^ 3 * ((-τ) ^ (2 * β)) ^ 2) := by ring
      _ = Real.sqrt (2 * β) * (2 * β) * (-τ) ^ (-α - 1) := by rw [hcube, hexp]
      _ = Real.sqrt (2 * β) * (-τ) ^ (-α - 1) * (2 * β) := by ring
  rw [hderiv, hcoll, hpref, mul_assoc (Real.sqrt (2 * β) * (-τ) ^ (-α - 1))]
  have hc_ne : Real.sqrt (2 * β) * (-τ) ^ (-α - 1) ≠ 0 := by
    refine mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) ?_
    exact ne_of_gt (Real.rpow_pos_of_pos hneg_pos _)
  exact mul_right_inj' hc_ne

/-- **Nonlinear eigenvalue problem equivalence**:
dividing by `2β > 0`, for `ε > 0` and `τ < 0`, the self-similar profile `φ` satisfies
`ν φ(ω) + ω φ'(ω) = ℂ[φ](ω)` with `ν = α / (2β)` if and only if `selfSimilarEnergyProfile α β φ`
solves the isotropic WT kinetic equation. -/
theorem selfSimilarEnergyProfile_solves_eigenvalue_iff {α β : ℝ} {φ : ℝ → ℝ} {ε τ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hτ : τ < 0) (hrel : α - 2 * β = 1 / 2)
    (hφ : DifferentiableAt ℝ φ (ε / (-τ) ^ (2 * β))) :
    deriv (fun s ↦ selfSimilarEnergyProfile α β φ ε s) τ =
        isotropicCollision (fun e ↦ selfSimilarEnergyProfile α β φ e τ) ε ↔
      selfSimilarNu α β * φ (ε / (-τ) ^ (2 * β)) +
          (ε / (-τ) ^ (2 * β)) * deriv φ (ε / (-τ) ^ (2 * β)) =
        isotropicCollision φ (ε / (-τ) ^ (2 * β)) := by
  rw [selfSimilarEnergyProfile_solves_iff hβ hε hτ hrel hφ]
  have h2β_ne : 2 * β ≠ 0 := ne_of_gt (by positivity)
  rw [selfSimilarNu_def]
  constructor
  · intro h
    have hdiv := congrArg (fun x ↦ x / (2 * β)) h
    field_simp [h2β_ne] at hdiv ⊢
    linarith
  · intro h
    have hmul := congrArg (fun x ↦ (2 * β) * x) h
    field_simp [h2β_ne] at hmul ⊢
    linarith

/-! ### Momentum-variable self-similar profile and asymptotic tail -/

/-- Momentum-variable self-similar profile: `Φ(z) = √(2β) φ(|z|² / 2)`. -/
noncomputable def selfSimilarMomentumProfile (β : ℝ) (φ : ℝ → ℝ)
    (z : Vec3) : ℝ :=
  Real.sqrt (2 * β) * φ (energyVar z)

/-- Unfolding lemma for `selfSimilarMomentumProfile`. -/
theorem selfSimilarMomentumProfile_def (β : ℝ) (φ : ℝ → ℝ)
    (z : Vec3) :
    selfSimilarMomentumProfile β φ z = Real.sqrt (2 * β) * φ (energyVar z) := by
  rw [selfSimilarMomentumProfile]

/-- Evaluation formula for `selfSimilarMomentumProfile`. -/
@[simp, grind =]
theorem selfSimilarMomentumProfile_apply (β : ℝ) (φ : ℝ → ℝ)
    (z : Vec3) :
    selfSimilarMomentumProfile β φ z = Real.sqrt (2 * β) * φ (energyVar z) := by
  rw [selfSimilarMomentumProfile]

/-- `selfSimilarMomentumProfile` is radially isotropic: it depends only on `‖z‖`. -/
theorem selfSimilarMomentumProfile_eq_of_norm_eq (β : ℝ) (φ : ℝ → ℝ)
    {z₁ z₂ : Vec3} (h : ‖z₁‖ = ‖z₂‖) :
    selfSimilarMomentumProfile β φ z₁ = selfSimilarMomentumProfile β φ z₂ := by
  simp only [selfSimilarMomentumProfile_def, energyVar_def, h]

/-- Momentum-variable self-similar blow-up density:
`n(k, τ) = (-τ)^{-2β - 1/2} Φ(k / (-τ)^β)`. -/
noncomputable def selfSimilarMomentumDensity (β : ℝ) (φ : ℝ → ℝ)
    (k : Vec3) (τ : ℝ) : ℝ :=
  (-τ) ^ (-2 * β - 1 / 2) * selfSimilarMomentumProfile β φ (((-τ) ^ (-β)) • k)

/-- Unfolding lemma for `selfSimilarMomentumDensity`. -/
theorem selfSimilarMomentumDensity_def (β : ℝ) (φ : ℝ → ℝ)
    (k : Vec3) (τ : ℝ) :
    selfSimilarMomentumDensity β φ k τ =
      (-τ) ^ (-2 * β - 1 / 2) * selfSimilarMomentumProfile β φ (((-τ) ^ (-β)) • k) := by
  rw [selfSimilarMomentumDensity]

/-- Evaluation formula for `selfSimilarMomentumDensity`. -/
@[simp, grind =]
theorem selfSimilarMomentumDensity_apply (β : ℝ) (φ : ℝ → ℝ)
    (k : Vec3) (τ : ℝ) :
    selfSimilarMomentumDensity β φ k τ =
      (-τ) ^ (-2 * β - 1 / 2) * selfSimilarMomentumProfile β φ (((-τ) ^ (-β)) • k) := by
  rw [selfSimilarMomentumDensity]

/-- **Exact identification of momentum- and energy-variable self-similar blow-up profiles**:
for `α - 2β = 1/2` and `τ < 0`, `n(k, τ) = f(|k|² / 2, τ)`. -/
theorem selfSimilarMomentumDensity_eq_energy {α β : ℝ} (φ : ℝ → ℝ)
    (k : Vec3) {τ : ℝ} (hτ : τ < 0) (hrel : α - 2 * β = 1 / 2) :
    selfSimilarMomentumDensity β φ k τ =
      selfSimilarEnergyProfile α β φ (energyVar k) τ := by
  have hneg_pos : 0 < -τ := neg_pos.mpr hτ
  rw [selfSimilarMomentumDensity_def, selfSimilarMomentumProfile_def,
    selfSimilarEnergyProfile_def, energyVar_smul]
  have hα : -2 * β - 1 / 2 = -α := by linarith
  have hpow : ((-τ) ^ (-β)) ^ 2 = ((-τ) ^ (2 * β))⁻¹ := by
    rw [← Real.rpow_natCast ((-τ) ^ (-β)) 2, ← Real.rpow_mul (le_of_lt hneg_pos),
      ← Real.rpow_neg (le_of_lt hneg_pos)]
    congr 1
    push_cast
    ring
  rw [hα, hpow, inv_mul_eq_div]
  ring

/-- **Stationary power-law tail at blow-up time**:
if `φ(ω) ~ A / ω^ν` as `ω → +∞` with `ν = (2β + 1/2) / (2β)` and `β > 0`, then for every
nonzero wave vector `k ≠ 0`, `n(k, τ)` converges as `τ → 0⁻` to the time-independent power law
`√(2β) A (|k|² / 2)^{-ν}`. -/
theorem tendsto_selfSimilarMomentumDensity_zero {α β A : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hrel : α - 2 * β = 1 / 2)
    (htail : Tendsto (fun ω : ℝ ↦ ω ^ selfSimilarNu α β * φ ω) atTop (𝓝 A))
    {k : Vec3} (hk : k ≠ 0) :
    Tendsto (fun τ : ℝ ↦ selfSimilarMomentumDensity β φ k τ) (𝓝[<] 0)
      (𝓝 (Real.sqrt (2 * β) * A * (energyVar k) ^ (-selfSimilarNu α β))) := by
  have hε_pos : 0 < energyVar k := by
    rw [energyVar_def]
    have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
    positivity
  have hneg_zero : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[<] 0) (𝓝[>] 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[<] 0) (𝓝 0) := by
      have hc : Tendsto (fun τ : ℝ ↦ -τ) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
        continuous_neg.continuousAt.tendsto
      simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
    exact neg_pos.mpr hτ
  have hrpow_zero : Tendsto (fun τ : ℝ ↦ (-τ) ^ (2 * β)) (𝓝[<] 0) (𝓝[>] 0) := by
    have h2β : 0 < 2 * β := by positivity
    have hcont : Tendsto (fun x : ℝ ↦ x ^ (2 * β)) (𝓝[>] 0) (𝓝 0) := by
      have hct := (Real.continuous_rpow_const (le_of_lt h2β)).tendsto 0
      simpa [Real.zero_rpow (ne_of_gt h2β)] using hct.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcont.comp hneg_zero) ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
    exact Real.rpow_pos_of_pos (neg_pos.mpr hτ) _
  have hω_top : Tendsto (fun τ : ℝ ↦ energyVar k / (-τ) ^ (2 * β)) (𝓝[<] 0) atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hε_pos (tendsto_inv_nhdsGT_zero.comp hrpow_zero)
  have hlim : Tendsto (fun τ : ℝ ↦
      Real.sqrt (2 * β) * (energyVar k) ^ (-selfSimilarNu α β) *
        ((energyVar k / (-τ) ^ (2 * β)) ^ selfSimilarNu α β *
          φ (energyVar k / (-τ) ^ (2 * β)))) (𝓝[<] 0)
      (𝓝 (Real.sqrt (2 * β) * (energyVar k) ^ (-selfSimilarNu α β) * A)) :=
    (htail.comp hω_top).const_mul _
  have heq : (fun τ : ℝ ↦ selfSimilarMomentumDensity β φ k τ) =ᶠ[𝓝[<] 0]
      fun τ : ℝ ↦ Real.sqrt (2 * β) * (energyVar k) ^ (-selfSimilarNu α β) *
        ((energyVar k / (-τ) ^ (2 * β)) ^ selfSimilarNu α β *
          φ (energyVar k / (-τ) ^ (2 * β))) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
    have hneg_pos : 0 < -τ := neg_pos.mpr hτ
    rw [selfSimilarMomentumDensity_eq_energy φ k hτ hrel, selfSimilarEnergyProfile_def]
    have hdiv_rpow :
        (energyVar k / (-τ) ^ (2 * β)) ^ selfSimilarNu α β =
          (energyVar k) ^ selfSimilarNu α β / ((-τ) ^ (2 * β)) ^ selfSimilarNu α β :=
      Real.div_rpow (le_of_lt hε_pos) (le_of_lt (Real.rpow_pos_of_pos hneg_pos _)) _
    have hpow_α : ((-τ) ^ (2 * β)) ^ selfSimilarNu α β = (-τ) ^ α := by
      rw [← Real.rpow_mul (le_of_lt hneg_pos), selfSimilarNu_def,
        mul_div_cancel₀ _ (ne_of_gt (by positivity))]
    have hcancel :
        (energyVar k) ^ (-selfSimilarNu α β) * (energyVar k) ^ selfSimilarNu α β = 1 := by
      rw [← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero]
    rw [hdiv_rpow, hpow_α, Real.rpow_neg (le_of_lt hneg_pos)]
    calc
      Real.sqrt (2 * β) * ((-τ) ^ α)⁻¹ * φ (energyVar k / (-τ) ^ (2 * β))
        = Real.sqrt (2 * β) *
            ((energyVar k) ^ (-selfSimilarNu α β) * (energyVar k) ^ selfSimilarNu α β) *
            ((-τ) ^ α)⁻¹ * φ (energyVar k / (-τ) ^ (2 * β)) := by rw [hcancel, mul_one]
      _ = Real.sqrt (2 * β) * (energyVar k) ^ (-selfSimilarNu α β) *
            ((energyVar k) ^ selfSimilarNu α β / (-τ) ^ α *
              φ (energyVar k / (-τ) ^ (2 * β))) := by
          rw [div_eq_mul_inv]
          ring
  have hlim' : Real.sqrt (2 * β) * (energyVar k) ^ (-selfSimilarNu α β) * A =
      Real.sqrt (2 * β) * A * (energyVar k) ^ (-selfSimilarNu α β) := by ring
  rw [← hlim']
  exact hlim.congr' heq.symm

/-- **Numerical table exponent check**:
in the tabulated exponents `(ν, α, β_table) = (1.234, 2.639, 2.139)`, `α - β_table = 1/2` holds
rather than `α - 2β = 1/2` (identifying `β_table` with the energy exponent `2β`), whereas the
momentum exponent is `β = 2.139 / 2 = 1.0695` (and `1 / (4 (1.234 - 1)) = 125 / 117 ∈ (1.068,
1.069)`). -/
theorem lacaze_table_beta_discrepancy :
    ((2.639 : ℝ) - 2 * 2.139 ≠ 1 / 2) ∧
    ((2.639 : ℝ) - 2.139 = 1 / 2) ∧
    (1.068 < (1 : ℝ) / (4 * (1.234 - 1)) ∧ (1 : ℝ) / (4 * (1.234 - 1)) < 1.069) := by
  constructor
  · norm_num
  · constructor <;> norm_num

end SelfSimilarBlowUp

end Papers.arxiv_2605_02540
