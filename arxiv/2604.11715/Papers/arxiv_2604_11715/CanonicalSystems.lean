module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghwan Cho, Richard Sowers, "Koopman
   Representations for Non-Vanishing Time Intervals: An Optimization Approach and Sampling
   Effects", arXiv:2604.11715 (v1), https://arxiv.org/abs/2604.11715. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11715.KoopmanFormulation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Dynamical Systems and Irregular Sampling Breaking Aliasing

This module formalizes Section V (*Numerical Results*) and the observable-level irregular-sampling
de-aliasing mechanism from Section IV of Cho and Sowers (`arXiv:2604.11715v1`):

1. **Section V.A — Klus nonlinear system under coarse sampling**:
   - The planar polynomial vector field `V(x₁, x₂) = (γ x₁, δ (x₂ - x₁²))` on
     `EuclideanSpace ℝ (Fin 2)` and its closed-form flow `Φ_t(x₁, x₂)` for `2 γ ≠ δ`: continuity,
     `IsDifferentialFlow`, `IsIntegralFlow`, `IsFlowGroup`, canonical
     `_root_.Flow` bundling, and integrating-factor ODE uniqueness (`eq_klusFlow_of_hasDerivAt`,
     `eq_klusFlow_of_isIntegralFlow`).
   - The linear Koopman eigenfunction `e₁(x) = x₁` (eigenvalue `γ`), the nonlinear eigenfunction
     `e₂(x) = ((2 γ - δ) / δ) x₂ + x₁²` (eigenvalue `δ`, line 444), monomial eigenfunctions
     `e₁(x)^n e₂(x)^m` (eigenvalues `n γ + m δ`, line 451), vanishing empirical Koopman loss along
     arbitrary sampled trajectories, the 14-element order-`4` dictionary `klusOrder4Dict` (its
     real-valuedness, `ℂ`-linear independence, and `λ_M = 0` at `n γ + m δ` for `n + 2 m ≤ 4`),
     and specialization to `(δ, γ) = (-7/10, -8/10)`.
2. **Section V.B — Harmonic oscillator and irregular sampling breaking aliasing**:
   - The harmonic oscillator vector field `V(x₁, x₂) = (-ω x₂, ω x₁)` on
     `EuclideanSpace ℝ (Fin 2)` and its rotation flow `Φ_t(x₁, x₂)`: continuity,
     `IsDifferentialFlow`, `IsIntegralFlow`, `IsFlowGroup`, canonical
     `_root_.Flow` bundling, global Lipschitz bound, and `ODE.globalSolution` uniqueness
     (`harmonicFlow_eq_globalSolution`).
   - The complex Koopman eigenfunctions `z₊(x) = x₁ + i x₂` (eigenvalue `i ω`) and
     `z₋(x) = x₁ - i x₂` (eigenvalue `-i ω`), flow invariance of `H(x) = (1/2)(x₁² + x₂²)`, and
     the conserved Hamiltonian eigenpair at eigenvalue `0` (line 466).
   - Zero-loss characterization along sampled harmonic oscillator trajectories, regular sampling
     aliasing at `β = ω + k (2π / δ)` (`k ∈ ℤ`), and strict loss positivity
     `0 < empiricalKoopmanLoss ...` at the coarse aliased frequency `β = ω + 2π / δ_coarse`
     when a fine sample interval `0 < δ_fine < δ_coarse` is included, specialized to `ω = 50`,
     `δ_coarse = 1/5`, `δ_fine = 1/100` (Section IV, line 435; Section V.B, lines 467–476).
     See `Papers.arxiv_2604_11715.HarmonicDeAliasing` for the `λ_M` dictionary theorems.

## Main declarations

- `Papers.arxiv_2604_11715.klusVectorField`, `Papers.arxiv_2604_11715.klusFlow`,
  `Papers.arxiv_2604_11715.isDifferentialFlow_klusFlow`,
  `Papers.arxiv_2604_11715.isIntegralFlow_klusFlow`,
  `Papers.arxiv_2604_11715.isFlowGroup_klusFlow`,
  `Papers.arxiv_2604_11715.klusContinuousFlow`,
  `Papers.arxiv_2604_11715.eq_klusFlow_of_isIntegralFlow`,
  `Papers.arxiv_2604_11715.klusLinearEigenfunction`,
  `Papers.arxiv_2604_11715.klusNonlinearEigenfunction`,
  `Papers.arxiv_2604_11715.klusOrder4Dict`,
  `Papers.arxiv_2604_11715.klusOrder4Dict_linearIndependent`,
  `Papers.arxiv_2604_11715.lambdaM_klusOrder4_eq_zero`,
  `Papers.arxiv_2604_11715.lambdaM_klusBenchmark_spectrum_zeros`.
- `Papers.arxiv_2604_11715.harmonicVectorField`, `Papers.arxiv_2604_11715.harmonicFlow`,
  `Papers.arxiv_2604_11715.isDifferentialFlow_harmonicFlow`,
  `Papers.arxiv_2604_11715.isIntegralFlow_harmonicFlow`,
  `Papers.arxiv_2604_11715.isFlowGroup_harmonicFlow`,
  `Papers.arxiv_2604_11715.harmonicContinuousFlow`,
  `Papers.arxiv_2604_11715.harmonicFlow_eq_globalSolution`,
  `Papers.arxiv_2604_11715.harmonicEigenfunctionPos`,
  `Papers.arxiv_2604_11715.harmonicEigenfunctionNeg`,
  `Papers.arxiv_2604_11715.harmonicHamiltonian`,
  `Papers.arxiv_2604_11715.harmonicHamiltonianObservable`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_harmonicEigenfunctionPos_regular_aliasing`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_irregular`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_fine_interval`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_harmonicBenchmark_pos`.
-/

public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ComplexConjugate Matrix NNReal Topology

/-! ### 1. Planar `EuclideanSpace ℝ (Fin 2)` Calculus and Scaling Helpers -/

/-- Two vectors in `EuclideanSpace ℝ (Fin 2)` are equal if their `0` and `1` coordinates agree. -/
private lemma euclideanFin2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Normalize any nonzero coefficient vector `a : Fin M → ℂ` to a unit vector `b` with `b† b = 1`
generating a nonzero scalar multiple `c • dictObservable G a`. -/
private lemma unitize_ne_zero {M : ℕ} {a : Fin M → ℂ} (ha : a ≠ 0) :
    ∃ (b : Fin M → ℂ) (c : ℂ), star b ⬝ᵥ b = 1 ∧ c ≠ 0 ∧
      ∀ (X : Type*) (G : X → Fin M → ℂ), dictObservable G b = c • dictObservable G a := by
  set s : ℝ := ∑ m : Fin M, ‖a m‖ ^ 2
  have hs_pos : 0 < s := by
    have hex : ∃ m : Fin M, a m ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨m₀, hm₀⟩
    have hterm : 0 < ‖a m₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖a m‖))
      (Finset.mem_univ m₀))
  set r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  refine ⟨c • a, c, ?_, Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne'), fun X G ↦ ?_⟩
  · have hc_star : star c = c := by simp [c]
    have hdot : star a ⬝ᵥ a = (s : ℂ) := by
      simp [dotProduct, Pi.star_apply, Complex.conj_mul', s]
    calc star (c • a) ⬝ᵥ (c • a)
        = (star c * c) * (star a ⬝ᵥ a) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (((r⁻¹) ^ 2 * s : ℝ) : ℂ) := by
            rw [hc_star, hdot]
            dsimp only [c]
            push_cast
            ring
      _ = 1 := by
            have hreal : (r⁻¹) ^ 2 * s = 1 := by
              rw [← hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
            rw [hreal, Complex.ofReal_one]
  · ext x
    have hc_star : star c = c := by simp [c]
    simp [dictObservable_apply, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      hc_star, Finset.mul_sum, mul_assoc]

/-- First standard basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
private def e0Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
private def e1Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Any vector `WithLp.toLp 2 ![a, b]` in `EuclideanSpace ℝ (Fin 2)` decomposes into a linear
combination of the standard basis vectors `e0Fin2` and `e1Fin2`. -/
private lemma toLp_fin2_eq_smul_add (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a • e0Fin2 + b • e1Fin2 := by
  apply euclideanFin2_ext <;> simp [e0Fin2, e1Fin2]

/-- Continuity of a map into `EuclideanSpace ℝ (Fin 2)` from continuity of its coordinates. -/
private lemma continuous_toLp_fin2 {X : Type*} [TopologicalSpace X] {f₀ f₁ : X → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f₀ x, f₁ x] : EuclideanSpace ℝ (Fin 2))) := by
  simp_rw [toLp_fin2_eq_smul_add]
  exact (hf₀.smul continuous_const).add (hf₁.smul continuous_const)

/-- Time derivative of `s ↦ c * s` on `ℝ`. -/
private lemma hasDerivAt_const_mul (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-- Time derivative of a planar curve `s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]` in
`EuclideanSpace ℝ (Fin 2)` from componentwise derivatives. -/
private lemma hasDerivAt_toLp_fin2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f₀', f₁']) t := by
  simp_rw [toLp_fin2_eq_smul_add]
  exact (h₀.smul_const e0Fin2).add (h₁.smul_const e1Fin2)

/-! ### 2. Section V.A: Klus Nonlinear System under Coarse Sampling -/

section KlusSystem

/-- The planar nonlinear vector field `V(x₁, x₂) = (γ x₁, δ (x₂ - x₁²))` from Section V.A
(lines 441–444). -/
@[nolint defsWithUnderscore]
def klusVectorField (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γ * x 0, δ * (x 1 - (x 0) ^ 2)]

/-- Definitional unfolding of `klusVectorField`. -/
lemma klusVectorField_def (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusVectorField γ δ x = WithLp.toLp 2 ![γ * x 0, δ * (x 1 - (x 0) ^ 2)] := by rfl

/-- First coordinate of `klusVectorField`: `V₁(x) = γ x₁`. -/
@[simp, grind =]
lemma klusVectorField_apply_zero (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusVectorField γ δ x 0 = γ * x 0 := by rfl

/-- Second coordinate of `klusVectorField`: `V₂(x) = δ (x₂ - x₁²)`. -/
@[simp, grind =]
lemma klusVectorField_apply_one (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusVectorField γ δ x 1 = δ * (x 1 - (x 0) ^ 2) := by rfl

/-- The Klus vector field `klusVectorField γ δ` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_klusVectorField (γ δ : ℝ) : Continuous (klusVectorField γ δ) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact continuous_toLp_fin2 (continuous_const.mul hc0)
    (continuous_const.mul (hc1.sub (hc0.pow 2)))

/-- Exact continuous-time flow `Φ_t(x₁, x₂)` of the Klus nonlinear system (Section V.A,
lines 441–444): `x₁(t) = e^{γ t} x₁(0)` and
`x₂(t) = e^{δ t} x₂(0) + (δ / (2 γ - δ)) (e^{δ t} - e^{2 γ t}) x₁(0)²`. -/
@[nolint defsWithUnderscore]
noncomputable def klusFlow (γ δ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (γ * t) * x 0,
    Real.exp (δ * t) * x 1 +
      (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * (x 0) ^ 2]

/-- Definitional unfolding of `klusFlow`. -/
lemma klusFlow_def (γ δ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusFlow γ δ t x = WithLp.toLp 2 ![Real.exp (γ * t) * x 0,
      Real.exp (δ * t) * x 1 +
        (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * (x 0) ^ 2] := by rfl

/-- First coordinate of `klusFlow`. -/
@[simp, grind =]
lemma klusFlow_apply_zero (γ δ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusFlow γ δ t x 0 = Real.exp (γ * t) * x 0 := by rfl

/-- Second coordinate of `klusFlow`. -/
@[simp, grind =]
lemma klusFlow_apply_one (γ δ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusFlow γ δ t x 1 = Real.exp (δ * t) * x 1 +
      (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * (x 0) ^ 2 := by rfl

/-- Initial condition `klusFlow γ δ 0 x = x`. -/
@[simp]
theorem klusFlow_zero (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusFlow γ δ 0 x = x := by
  apply euclideanFin2_ext <;> simp

/-- For `2 * γ ≠ δ`, `klusFlow γ δ` satisfies the differential flow equation
`d/dt Φ_t(x) = V(Φ_t(x))` with `Φ_0(x) = x` for `klusVectorField γ δ`. -/
theorem isDifferentialFlow_klusFlow {γ δ : ℝ} (hγδ : 2 * γ ≠ δ) :
    IsDifferentialFlow (klusVectorField γ δ) (klusFlow γ δ) := by
  rw [isDifferentialFlow_iff]
  have hsub : 2 * γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  intro x
  refine ⟨klusFlow_zero γ δ x, fun t ↦ ?_⟩
  have h0 : HasDerivAt (fun s ↦ Real.exp (γ * s) * x 0)
      (γ * (Real.exp (γ * t) * x 0)) t := by
    convert ((hasDerivAt_const_mul γ t).exp).mul_const (x 0) using 1; ring
  have h1 : HasDerivAt
      (fun s ↦ Real.exp (δ * s) * x 1 +
        (δ / (2 * γ - δ)) * (Real.exp (δ * s) - Real.exp (2 * γ * s)) * (x 0) ^ 2)
      (δ * ((Real.exp (δ * t) * x 1 +
        (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * (x 0) ^ 2) -
        (Real.exp (γ * t) * x 0) ^ 2)) t := by
    have hexp_δ := (hasDerivAt_const_mul δ t).exp
    have hexp_2γ := (hasDerivAt_const_mul (2 * γ) t).exp
    have hcomb := (hexp_δ.mul_const (x 1)).add
      (((hexp_δ.sub hexp_2γ).const_mul (δ / (2 * γ - δ))).mul_const ((x 0) ^ 2))
    convert hcomb using 1
    have hsq : (Real.exp (γ * t) * x 0) ^ 2 = Real.exp (2 * γ * t) * (x 0) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; field_simp [hsub]; ring
  exact hasDerivAt_toLp_fin2 h0 h1

/-- For `2 * γ ≠ δ`, `klusFlow γ δ` satisfies the integral flow equation Eq. (1) (`main.tex:128`)
for `klusVectorField γ δ`. -/
theorem isIntegralFlow_klusFlow {γ δ : ℝ} (hγδ : 2 * γ ≠ δ) :
    IsIntegralFlow (klusVectorField γ δ) (klusFlow γ δ) :=
  (isDifferentialFlow_klusFlow hγδ).isIntegralFlow (continuous_klusVectorField γ δ)

/-- The Klus flow `klusFlow γ δ` forms a one-parameter continuous-time flow group:
`Φ_0(x) = x` and `Φ_{s + t}(x) = Φ_s(Φ_t(x))`. -/
theorem isFlowGroup_klusFlow (γ δ : ℝ) : IsFlowGroup (klusFlow γ δ) := by
  rw [isFlowGroup_iff]
  refine ⟨klusFlow_zero γ δ, fun s t x ↦ ?_⟩
  apply euclideanFin2_ext
  · simp only [klusFlow_apply_zero, mul_add, Real.exp_add]; ring
  · simp only [klusFlow_apply_one, klusFlow_apply_zero]
    have hsq : (Real.exp (γ * t) * x 0) ^ 2 = Real.exp (2 * γ * t) * (x 0) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; simp only [mul_add, Real.exp_add]; ring

/-- The fundamental linear Koopman eigenfunction `e₁(x₁, x₂) = x₁` of the Klus system
with eigenvalue `γ` (Section V.A, line 442). -/
@[nolint defsWithUnderscore]
def klusLinearEigenfunction (x : EuclideanSpace ℝ (Fin 2)) : ℂ := (x 0 : ℂ)

/-- Definitional unfolding of `klusLinearEigenfunction`. -/
@[simp, grind =]
lemma klusLinearEigenfunction_apply (x : EuclideanSpace ℝ (Fin 2)) :
    klusLinearEigenfunction x = (x 0 : ℂ) := by rfl

/-- The nonlinear Koopman eigenfunction
`e₂(x₁, x₂) = ((2 γ - δ) / δ) x₂ + x₁²` of the Klus system with eigenvalue `δ`
(Section V.A, line 444). -/
@[nolint defsWithUnderscore]
noncomputable def klusNonlinearEigenfunction (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((2 * γ - δ) / δ : ℝ) : ℂ) * (x 1 : ℂ) + (x 0 : ℂ) ^ 2

/-- Definitional unfolding of `klusNonlinearEigenfunction`. -/
@[simp, grind =]
lemma klusNonlinearEigenfunction_apply (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusNonlinearEigenfunction γ δ x =
      (((2 * γ - δ) / δ : ℝ) : ℂ) * (x 1 : ℂ) + (x 0 : ℂ) ^ 2 := by rfl

/-- `(klusLinearEigenfunction, γ)` is a Koopman eigenpair of `klusFlow γ δ`. -/
theorem isKoopmanEigenpair_klusLinearEigenfunction (γ δ : ℝ) :
    IsKoopmanEigenpair (klusFlow γ δ) klusLinearEigenfunction (γ : ℂ) := by
  rw [isKoopmanEigenpair_iff]
  intro t x; simp [klusLinearEigenfunction]

/-- For `δ ≠ 0` and `2 * γ ≠ δ`, `(klusNonlinearEigenfunction γ δ, δ)` is a Koopman eigenpair of
`klusFlow γ δ`, verifying Section V.A, line 444. -/
theorem isKoopmanEigenpair_klusNonlinearEigenfunction {γ δ : ℝ} (hδ : δ ≠ 0) (hγδ : 2 * γ ≠ δ) :
    IsKoopmanEigenpair (klusFlow γ δ) (klusNonlinearEigenfunction γ δ) (δ : ℂ) := by
  rw [isKoopmanEigenpair_iff]
  have hsub : 2 * γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  intro t x
  have hreal : ((2 * γ - δ) / δ) * (klusFlow γ δ t x 1) + (klusFlow γ δ t x 0) ^ 2 =
      Real.exp (δ * t) * (((2 * γ - δ) / δ) * x 1 + (x 0) ^ 2) := by
    simp only [klusFlow_apply_one, klusFlow_apply_zero]
    have hsq : (Real.exp (γ * t) * x 0) ^ 2 = Real.exp (2 * γ * t) * (x 0) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; field_simp [hδ, hsub]; ring
  simpa [klusNonlinearEigenfunction] using congrArg (algebraMap ℝ ℂ) hreal

/-- For `δ ≠ 0`, `2 * γ ≠ δ`, and all `n, m ∈ ℕ`, the monomial combination
`x ↦ klusLinearEigenfunction x ^ n * klusNonlinearEigenfunction γ δ x ^ m` is a Koopman
eigenfunction of `klusFlow γ δ` with eigenvalue `n * γ + m * δ` (Section V.A, line 451). -/
theorem isKoopmanEigenpair_klusMonomialCombination {γ δ : ℝ} (hδ : δ ≠ 0) (hγδ : 2 * γ ≠ δ)
    (n m : ℕ) :
    IsKoopmanEigenpair (klusFlow γ δ)
      (fun x ↦ klusLinearEigenfunction x ^ n * klusNonlinearEigenfunction γ δ x ^ m)
      ((n : ℂ) * (γ : ℂ) + (m : ℂ) * (δ : ℂ)) :=
  (isKoopmanEigenpair_klusLinearEigenfunction γ δ).pow_mul_pow
    (isKoopmanEigenpair_klusNonlinearEigenfunction hδ hγδ) n m

/-- Along any trajectory `k ↦ klusFlow γ δ (t k) x₀` with arbitrary (coarse or irregular)
sampling times `t : Fin (N + 1) → ℝ`, the empirical Koopman loss of the `(n, m)` monomial
combination vanishes at eigenvalue `n * γ + m * δ` (Section V.A, lines 444–451). -/
theorem empiricalKoopmanLoss_klusMonomialCombination_eq_zero {N : ℕ} {γ δ : ℝ}
    (hδ : δ ≠ 0) (hγδ : 2 * γ ≠ δ) (n m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    empiricalKoopmanLoss (fun k ↦ klusFlow γ δ (t k) x₀) t
      (fun x ↦ klusLinearEigenfunction x ^ n * klusNonlinearEigenfunction γ δ x ^ m)
      ((n : ℂ) * (γ : ℂ) + (m : ℂ) * (δ : ℂ)) = 0 :=
  empiricalKoopmanLoss_eq_zero_of_trajectory (isFlowGroup_klusFlow γ δ)
    (isKoopmanEigenpair_klusMonomialCombination hδ hγδ n m) x₀ t

/-- The benchmark parameter `γ = -8/10 = -0.8` from Section V.A (line 444). -/
@[nolint defsWithUnderscore]
noncomputable def klusBenchmarkGamma : ℝ := -8 / 10

/-- Definitional unfolding of `klusBenchmarkGamma`. -/
lemma klusBenchmarkGamma_def : klusBenchmarkGamma = -8 / 10 := by rfl

/-- The benchmark parameter `δ = -7/10 = -0.7` from Section V.A (line 444). -/
@[nolint defsWithUnderscore]
noncomputable def klusBenchmarkDelta : ℝ := -7 / 10

/-- Definitional unfolding of `klusBenchmarkDelta`. -/
lemma klusBenchmarkDelta_def : klusBenchmarkDelta = -7 / 10 := by rfl

/-- At the benchmark parameters `(δ, γ) = (-7/10, -8/10)`, `δ ≠ 0`. -/
theorem klusBenchmarkDelta_ne_zero : klusBenchmarkDelta ≠ 0 := by norm_num [klusBenchmarkDelta]

/-- At the benchmark parameters `(δ, γ) = (-7/10, -8/10)`, `2 * γ ≠ δ` (`-1.6 ≠ -0.7`). -/
theorem klusBenchmark_two_mul_gamma_ne_delta :
    2 * klusBenchmarkGamma ≠ klusBenchmarkDelta := by
  norm_num [klusBenchmarkGamma, klusBenchmarkDelta]

/-- At the benchmark parameters `(δ, γ) = (-7/10, -8/10)`, `e₂(x₁, x₂) = (9/7) x₂ + x₁²` is an
exact Koopman eigenfunction with eigenvalue `-7/10` (Section V.A, line 444). -/
theorem isKoopmanEigenpair_klusBenchmarkNonlinear :
    IsKoopmanEigenpair (klusFlow klusBenchmarkGamma klusBenchmarkDelta)
      (klusNonlinearEigenfunction klusBenchmarkGamma klusBenchmarkDelta)
      (klusBenchmarkDelta : ℂ) :=
  isKoopmanEigenpair_klusNonlinearEigenfunction
    klusBenchmarkDelta_ne_zero klusBenchmark_two_mul_gamma_ne_delta

/-- At the benchmark parameters `(δ, γ) = (-7/10, -8/10)`, every monomial combination
`e₁(x)^n e₂(x)^m` has zero empirical Koopman loss at eigenvalue `n (-8/10) + m (-7/10)` for any
sampling schedule `t : Fin (N + 1) → ℝ`. -/
theorem empiricalKoopmanLoss_klusBenchmark_eq_zero {N : ℕ} (n m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    empiricalKoopmanLoss (fun k ↦ klusFlow klusBenchmarkGamma klusBenchmarkDelta (t k) x₀) t
      (fun x ↦ klusLinearEigenfunction x ^ n *
        klusNonlinearEigenfunction klusBenchmarkGamma klusBenchmarkDelta x ^ m)
      ((n : ℂ) * (klusBenchmarkGamma : ℂ) + (m : ℂ) * (klusBenchmarkDelta : ℂ)) = 0 :=
  empiricalKoopmanLoss_klusMonomialCombination_eq_zero
    klusBenchmarkDelta_ne_zero klusBenchmark_two_mul_gamma_ne_delta n m x₀ t

/-- The Klus flow `klusFlow γ δ` is jointly continuous in `(t, x)`. -/
theorem continuous_klusFlow (γ δ : ℝ) : Continuous (Function.uncurry (klusFlow γ δ)) := by
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  have heγ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (γ * p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have heδ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (δ * p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have he2γ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * γ * p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  exact continuous_toLp_fin2 (heγ.mul hc0)
    ((heδ.mul hc1).add ((continuous_const.mul (heδ.sub he2γ)).mul (hc0.pow 2)))

/-- Canonical `_root_.Flow ℝ (EuclideanSpace ℝ (Fin 2))` bundle for the Klus nonlinear system.
Note: `klusFlow γ δ` is the true flow of `klusVectorField γ δ` under the non-resonance assumption
`2 * γ ≠ δ`. -/
@[nolint defsWithUnderscore]
noncomputable def klusContinuousFlow (γ δ : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  toFlow (klusFlow γ δ) (isFlowGroup_klusFlow γ δ) (continuous_klusFlow γ δ)

/-- Evaluation of `klusContinuousFlow`. -/
@[simp, grind =]
lemma klusContinuousFlow_apply (γ δ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    klusContinuousFlow γ δ t x = klusFlow γ δ t x := by
  simp [klusContinuousFlow]

/-- `klusLinearEigenfunction` is a canonical `Flow.IsKoopmanEigenfunction` of
`klusContinuousFlow γ δ` with eigenvalue `γ`. -/
theorem isKoopmanEigenfunction_klusLinear (γ δ : ℝ) :
    (klusContinuousFlow γ δ).IsKoopmanEigenfunction klusLinearEigenfunction (γ : ℂ) := by
  refine (isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction
    (klusContinuousFlow γ δ) klusLinearEigenfunction (γ : ℂ)).mp ?_
  simp [isKoopmanEigenpair_iff, klusContinuousFlow_apply]

/-- For `δ ≠ 0` and `2 * γ ≠ δ`, `klusNonlinearEigenfunction γ δ` is a canonical
`Flow.IsKoopmanEigenfunction` of `klusContinuousFlow γ δ` with eigenvalue `δ`. -/
theorem isKoopmanEigenfunction_klusNonlinear {γ δ : ℝ} (hδ : δ ≠ 0) (hγδ : 2 * γ ≠ δ) :
    (klusContinuousFlow γ δ).IsKoopmanEigenfunction (klusNonlinearEigenfunction γ δ) (δ : ℂ) := by
  refine (isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction
    (klusContinuousFlow γ δ) (klusNonlinearEigenfunction γ δ) (δ : ℂ)).mp ?_
  simpa [isKoopmanEigenpair_iff, klusContinuousFlow_apply] using
    isKoopmanEigenpair_klusNonlinearEigenfunction hδ hγδ

/-- Uniqueness of differential solutions to the Klus nonlinear ODE for `2 * γ ≠ δ` via
integrating factors. -/
theorem eq_klusFlow_of_hasDerivAt {γ δ : ℝ} (hγδ : 2 * γ ≠ δ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = x₀) (hu : ∀ t : ℝ, HasDerivAt u (klusVectorField γ δ (u t)) t) (t : ℝ) :
    u t = klusFlow γ δ t x₀ := by
  have hsub : 2 * γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  have hu_coord0 (s : ℝ) : HasDerivAt (fun r ↦ u r 0) (γ * u s 0) s := by
    convert (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hu s)
      using 1
    · ext; rfl
    · simp [klusVectorField_apply_zero]
  have hu_coord1 (s : ℝ) : HasDerivAt (fun r ↦ u r 1) (δ * (u s 1 - (u s 0) ^ 2)) s := by
    convert (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hu s)
      using 1
    · ext; rfl
    · simp [klusVectorField_apply_one]
  let g0 : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * u s 0
  have hg0 (s : ℝ) : HasDerivAt g0 0 s := by
    have hexp := (hasDerivAt_const_mul (-γ) s).exp
    convert hexp.mul (hu_coord0 s) using 1
    ring
  have h0_const := is_const_of_deriv_eq_zero (fun s ↦ (hg0 s).differentiableAt)
    (fun s ↦ (hg0 s).deriv)
  have hcoord0 (s : ℝ) : u s 0 = Real.exp (γ * s) * x₀ 0 := by
    have hcs := h0_const s 0
    simp only [g0, mul_zero, Real.exp_zero, one_mul, hu0] at hcs
    calc u s 0 = Real.exp (γ * s) * (Real.exp (-γ * s) * u s 0) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (γ * s) * x₀ 0 := by rw [hcs]
  let g1 : ℝ → ℝ := fun s ↦
    Real.exp (-δ * s) * u s 1 + (δ / (2 * γ - δ)) * Real.exp ((2 * γ - δ) * s) * (x₀ 0) ^ 2
  have hg1 (s : ℝ) : HasDerivAt g1 0 s := by
    have hexp1 := (hasDerivAt_const_mul (-δ) s).exp
    have hexp2 := (hasDerivAt_const_mul (2 * γ - δ) s).exp
    have hd := (hexp1.mul (hu_coord1 s)).add
      (((hexp2.const_mul (δ / (2 * γ - δ))).mul_const ((x₀ 0) ^ 2)))
    convert hd using 1
    rw [hcoord0 s]
    have hsq : (Real.exp (γ * s) * x₀ 0) ^ 2 = Real.exp (2 * γ * s) * (x₀ 0) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hmul_exp : Real.exp (-δ * s) * Real.exp (2 * γ * s) = Real.exp ((2 * γ - δ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hstep : Real.exp (-δ * s) * -δ * u s 1 +
          Real.exp (-δ * s) * (δ * (u s 1 - Real.exp (2 * γ * s) * x₀ 0 ^ 2)) =
        -(δ * (Real.exp (-δ * s) * Real.exp (2 * γ * s)) * x₀ 0 ^ 2) := by ring
    calc (0 : ℝ) = -(δ * Real.exp ((2 * γ - δ) * s) * x₀ 0 ^ 2) +
          δ / (2 * γ - δ) * (Real.exp ((2 * γ - δ) * s) * (2 * γ - δ)) * x₀ 0 ^ 2 := by
            field_simp [hsub]; ring
      _ = _ := by rw [← hmul_exp, ← hstep]
  have h1_const := is_const_of_deriv_eq_zero (fun s ↦ (hg1 s).differentiableAt)
    (fun s ↦ (hg1 s).deriv)
  have hcoord1 : u t 1 = Real.exp (δ * t) * x₀ 1 +
      (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * (x₀ 0) ^ 2 := by
    have hcs := h1_const t 0
    simp only [g1, mul_zero, Real.exp_zero, one_mul, mul_one, hu0] at hcs
    have hterm : Real.exp (δ * t) * (Real.exp (-δ * t) * u t 1 +
        (δ / (2 * γ - δ)) * Real.exp ((2 * γ - δ) * t) * x₀ 0 ^ 2) =
        u t 1 + (δ / (2 * γ - δ)) * Real.exp (2 * γ * t) * x₀ 0 ^ 2 := by
      have he1 : Real.exp (δ * t) * Real.exp (-δ * t) = 1 := by
        rw [← Real.exp_add]; simp
      have he2 : Real.exp (δ * t) * Real.exp ((2 * γ - δ) * t) = Real.exp (2 * γ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (u t 1) * he1 + ((δ / (2 * γ - δ)) * x₀ 0 ^ 2) * he2
    have hrhs : Real.exp (δ * t) * (x₀ 1 + (δ / (2 * γ - δ)) * x₀ 0 ^ 2) -
        (δ / (2 * γ - δ)) * Real.exp (2 * γ * t) * x₀ 0 ^ 2 =
        Real.exp (δ * t) * x₀ 1 +
          (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * x₀ 0 ^ 2 := by ring
    calc u t 1 = (u t 1 + (δ / (2 * γ - δ)) * Real.exp (2 * γ * t) * x₀ 0 ^ 2) -
          (δ / (2 * γ - δ)) * Real.exp (2 * γ * t) * x₀ 0 ^ 2 := by ring
      _ = Real.exp (δ * t) * (x₀ 1 + (δ / (2 * γ - δ)) * x₀ 0 ^ 2) -
          (δ / (2 * γ - δ)) * Real.exp (2 * γ * t) * x₀ 0 ^ 2 := by rw [← hterm, hcs]
      _ = Real.exp (δ * t) * x₀ 1 +
          (δ / (2 * γ - δ)) * (Real.exp (δ * t) - Real.exp (2 * γ * t)) * x₀ 0 ^ 2 := hrhs
  exact euclideanFin2_ext (by simpa [klusFlow_apply_zero] using hcoord0 t)
    (by simpa [klusFlow_apply_one] using hcoord1)

/-- Uniqueness of integral flows Eq. (1) (`main.tex:128`) for the Klus nonlinear system when
`2 * γ ≠ δ`. -/
theorem eq_klusFlow_of_isIntegralFlow {γ δ : ℝ} (hγδ : 2 * γ ≠ δ)
    {Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ_cont : ∀ x, Continuous fun t ↦ Φ t x) (hΦ : IsIntegralFlow (klusVectorField γ δ) Φ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Φ t x = klusFlow γ δ t x := by
  have hdiff := isDifferentialFlow_iff.mp
    (hΦ.isDifferentialFlow (continuous_klusVectorField γ δ) hΦ_cont) x
  exact eq_klusFlow_of_hasDerivAt hγδ hdiff.1 hdiff.2 t

/-- Exponent pairs `(a, b)` of the 14 bivariate monomials `x₁^a x₂^b` with total degree
`1 ≤ a + b ≤ 4` (Section V.A, line 444: monomials up to order 4 without a constant term). -/
@[nolint defsWithUnderscore]
def klusOrder4Exponents : Fin 14 → ℕ × ℕ :=
  ![(1, 0), (0, 1),
    (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3),
    (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]

/-- Definitional unfolding of `klusOrder4Exponents`. -/
lemma klusOrder4Exponents_def :
    klusOrder4Exponents =
      ![(1, 0), (0, 1),
        (2, 0), (1, 1), (0, 2),
        (3, 0), (2, 1), (1, 2), (0, 3),
        (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)] := by rfl

/-- The 14-element dictionary `klusOrder4Dict` of planar monomials `x₁^a x₂^b` up to total degree 4
without a constant term used in Section V.A (line 444). -/
@[nolint defsWithUnderscore]
def klusOrder4Dict (x : EuclideanSpace ℝ (Fin 2)) : Fin 14 → ℂ :=
  fun k ↦ (x 0 : ℂ) ^ (klusOrder4Exponents k).1 * (x 1 : ℂ) ^ (klusOrder4Exponents k).2

/-- Definitional unfolding of `klusOrder4Dict`. -/
lemma klusOrder4Dict_def (x : EuclideanSpace ℝ (Fin 2)) :
    klusOrder4Dict x =
      fun k ↦ (x 0 : ℂ) ^ (klusOrder4Exponents k).1 * (x 1 : ℂ) ^ (klusOrder4Exponents k).2 := by
  rfl

/-- Componentwise evaluation of `klusOrder4Dict`. -/
@[simp, grind =]
lemma klusOrder4Dict_apply (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 14) :
    klusOrder4Dict x k =
      (x 0 : ℂ) ^ (klusOrder4Exponents k).1 * (x 1 : ℂ) ^ (klusOrder4Exponents k).2 := by
  rfl

/-- `klusOrder4Dict` is real-valued (`star (G x) = G x`). -/
theorem klusOrder4Dict_isReal (x : EuclideanSpace ℝ (Fin 2)) :
    star (klusOrder4Dict x) = klusOrder4Dict x := by
  ext k
  simp [klusOrder4Dict_apply]

private lemma sum_fin14 (f : Fin 14 → ℂ) :
    ∑ k : Fin 14, f k = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
      (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma quartic_vanish_of_real {a₀ a₁ a₂ a₃ a₄ : ℂ}
    (h : ∀ r : ℝ,
      a₀ + a₁ * (r : ℂ) + a₂ * (r : ℂ) ^ 2 + a₃ * (r : ℂ) ^ 3 + a₄ * (r : ℂ) ^ 4 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  have h0 := h 0; have h1 := h 1; have hn1 := h (-1)
  have h2 := h 2; have hn2 := h (-2)
  push_cast at h0 h1 hn1 h2 hn2
  norm_num at h0 h1 hn1 h2 hn2
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · linear_combination (8 * h1 - 8 * hn1 - h2 + hn2) / 12
  · linear_combination (16 * h1 + 16 * hn1 - h2 - hn2 - 30 * h0) / 24
  · linear_combination (h2 - hn2 - 2 * h1 + 2 * hn1) / 12
  · linear_combination (h2 + hn2 - 4 * h1 - 4 * hn1 + 6 * h0) / 24

/-- `klusOrder4Dict` is `ℂ`-linearly independent on `EuclideanSpace ℝ (Fin 2)`. -/
theorem klusOrder4Dict_linearIndependent :
    LinearIndependent ℂ (fun m (x : EuclideanSpace ℝ (Fin 2)) ↦ klusOrder4Dict x m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpt (r s : ℝ) :
      (c 1 * (s : ℂ) + c 4 * (s : ℂ) ^ 2 + c 8 * (s : ℂ) ^ 3 + c 13 * (s : ℂ) ^ 4) +
        (c 0 + c 3 * (s : ℂ) + c 7 * (s : ℂ) ^ 2 + c 12 * (s : ℂ) ^ 3) * (r : ℂ) +
        (c 2 + c 6 * (s : ℂ) + c 11 * (s : ℂ) ^ 2) * (r : ℂ) ^ 2 +
        (c 5 + c 10 * (s : ℂ)) * (r : ℂ) ^ 3 +
        c 9 * (r : ℂ) ^ 4 = 0 := by
    have hev := congrFun hc (WithLp.toLp 2 ![r, s])
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_fin14,
      klusOrder4Dict_apply, klusOrder4Exponents_def] at hev
    norm_num at hev
    linear_combination hev
  have hp0 (s : ℝ) :
      0 + c 1 * (s : ℂ) + c 4 * (s : ℂ) ^ 2 + c 8 * (s : ℂ) ^ 3 + c 13 * (s : ℂ) ^ 4 = 0 := by
    simpa only [zero_add] using (quartic_vanish_of_real (fun r ↦ hpt r s)).1
  have hp1 (s : ℝ) :
      c 0 + c 3 * (s : ℂ) + c 7 * (s : ℂ) ^ 2 + c 12 * (s : ℂ) ^ 3 + 0 * (s : ℂ) ^ 4 = 0 := by
    simpa only [zero_mul, add_zero] using (quartic_vanish_of_real (fun r ↦ hpt r s)).2.1
  have hp2 (s : ℝ) :
      c 2 + c 6 * (s : ℂ) + c 11 * (s : ℂ) ^ 2 + 0 * (s : ℂ) ^ 3 + 0 * (s : ℂ) ^ 4 = 0 := by
    simpa only [zero_mul, add_zero] using (quartic_vanish_of_real (fun r ↦ hpt r s)).2.2.1
  have hp3 (s : ℝ) :
      c 5 + c 10 * (s : ℂ) + 0 * (s : ℂ) ^ 2 + 0 * (s : ℂ) ^ 3 + 0 * (s : ℂ) ^ 4 = 0 := by
    simpa only [zero_mul, add_zero] using (quartic_vanish_of_real (fun r ↦ hpt r s)).2.2.2.1
  have hc9 : c 9 = 0 := (quartic_vanish_of_real (fun r ↦ hpt r 0)).2.2.2.2
  rcases quartic_vanish_of_real hp0 with ⟨_, hc1, hc4, hc8, hc13⟩
  rcases quartic_vanish_of_real hp1 with ⟨hc0, hc3, hc7, hc12, _⟩
  rcases quartic_vanish_of_real hp2 with ⟨hc2, hc6, hc11, _, _⟩
  rcases quartic_vanish_of_real hp3 with ⟨hc5, hc10, _, _, _⟩
  intro k
  fin_cases k <;> assumption

private lemma dictObservable_klusOrder4_apply (a : Fin 14 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    dictObservable klusOrder4Dict a x =
      star (a 0) * (x 0 : ℂ) + star (a 1) * (x 1 : ℂ) +
      star (a 2) * (x 0 : ℂ) ^ 2 + star (a 3) * (x 0 : ℂ) * (x 1 : ℂ) +
      star (a 4) * (x 1 : ℂ) ^ 2 +
      star (a 5) * (x 0 : ℂ) ^ 3 + star (a 6) * (x 0 : ℂ) ^ 2 * (x 1 : ℂ) +
      star (a 7) * (x 0 : ℂ) * (x 1 : ℂ) ^ 2 + star (a 8) * (x 1 : ℂ) ^ 3 +
      star (a 9) * (x 0 : ℂ) ^ 4 + star (a 10) * (x 0 : ℂ) ^ 3 * (x 1 : ℂ) +
      star (a 11) * (x 0 : ℂ) ^ 2 * (x 1 : ℂ) ^ 2 +
      star (a 12) * (x 0 : ℂ) * (x 1 : ℂ) ^ 3 + star (a 13) * (x 1 : ℂ) ^ 4 := by
  rw [dictObservable_apply, dotProduct, sum_fin14]
  change star (a 0) * ((x 0 : ℂ) ^ 1 * (x 1 : ℂ) ^ 0) +
    (star (a 1) * ((x 0 : ℂ) ^ 0 * (x 1 : ℂ) ^ 1) +
    (star (a 2) * ((x 0 : ℂ) ^ 2 * (x 1 : ℂ) ^ 0) +
    (star (a 3) * ((x 0 : ℂ) ^ 1 * (x 1 : ℂ) ^ 1) +
    (star (a 4) * ((x 0 : ℂ) ^ 0 * (x 1 : ℂ) ^ 2) +
    (star (a 5) * ((x 0 : ℂ) ^ 3 * (x 1 : ℂ) ^ 0) +
    (star (a 6) * ((x 0 : ℂ) ^ 2 * (x 1 : ℂ) ^ 1) +
    (star (a 7) * ((x 0 : ℂ) ^ 1 * (x 1 : ℂ) ^ 2) +
    (star (a 8) * ((x 0 : ℂ) ^ 0 * (x 1 : ℂ) ^ 3) +
    (star (a 9) * ((x 0 : ℂ) ^ 4 * (x 1 : ℂ) ^ 0) +
    (star (a 10) * ((x 0 : ℂ) ^ 3 * (x 1 : ℂ) ^ 1) +
    (star (a 11) * ((x 0 : ℂ) ^ 2 * (x 1 : ℂ) ^ 2) +
    (star (a 12) * ((x 0 : ℂ) ^ 1 * (x 1 : ℂ) ^ 3) +
    star (a 13) * ((x 0 : ℂ) ^ 0 * (x 1 : ℂ) ^ 4))))))))))))) = _
  ring

private lemma dictObservable_klusOrder4_sparse (c₁ c₂ c₃ c₄ c₅ c₆ c₉ : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dictObservable klusOrder4Dict ![0, c₁, c₂, c₃, c₄, c₅, c₆, 0, 0, c₉, 0, 0, 0, 0] x =
      star c₁ * (x 1 : ℂ) + star c₂ * (x 0 : ℂ) ^ 2 + star c₃ * (x 0 : ℂ) * (x 1 : ℂ) +
      star c₄ * (x 1 : ℂ) ^ 2 + star c₅ * (x 0 : ℂ) ^ 3 +
      star c₆ * (x 0 : ℂ) ^ 2 * (x 1 : ℂ) + star c₉ * (x 0 : ℂ) ^ 4 := by
  rw [dictObservable_klusOrder4_apply]
  change star 0 * (x 0 : ℂ) + star c₁ * (x 1 : ℂ) +
    star c₂ * (x 0 : ℂ) ^ 2 + star c₃ * (x 0 : ℂ) * (x 1 : ℂ) +
    star c₄ * (x 1 : ℂ) ^ 2 +
    star c₅ * (x 0 : ℂ) ^ 3 + star c₆ * (x 0 : ℂ) ^ 2 * (x 1 : ℂ) +
    star 0 * (x 0 : ℂ) * (x 1 : ℂ) ^ 2 + star 0 * (x 1 : ℂ) ^ 3 +
    star c₉ * (x 0 : ℂ) ^ 4 + star 0 * (x 0 : ℂ) ^ 3 * (x 1 : ℂ) +
    star 0 * (x 0 : ℂ) ^ 2 * (x 1 : ℂ) ^ 2 +
    star 0 * (x 0 : ℂ) * (x 1 : ℂ) ^ 3 + star 0 * (x 1 : ℂ) ^ 4 = _
  rw [star_zero]
  ring

private lemma exists_unit_coeff_klusMonomial_order4 (γ δ : ℝ) {n m : ℕ}
    (h1 : 1 ≤ n + m) (h2 : n + 2 * m ≤ 4) :
    ∃ (b : Fin 14 → ℂ) (c : ℂ), star b ⬝ᵥ b = 1 ∧ c ≠ 0 ∧
      dictObservable klusOrder4Dict b =
        c • (fun x ↦ klusLinearEigenfunction x ^ n * klusNonlinearEigenfunction γ δ x ^ m) := by
  set κ : ℝ := (2 * γ - δ) / δ
  have hstar_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  have hex : ∃ a : Fin 14 → ℂ, a ≠ 0 ∧
      dictObservable klusOrder4Dict a =
        fun x ↦ klusLinearEigenfunction x ^ n * klusNonlinearEigenfunction γ δ x ^ m := by
    have hm_le : m ≤ 2 := by omega
    have hn_le : n ≤ 4 := by omega
    interval_cases m <;> interval_cases n <;> try omega
    · refine ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext x; simp [dictObservable_apply, dotProduct, sum_fin14, klusOrder4Exponents_def]
    · refine ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 2, ?_⟩
      ext x; simp [dictObservable_apply, dotProduct, sum_fin14, klusOrder4Exponents_def]
    · refine ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 5, ?_⟩
      ext x; simp [dictObservable_apply, dotProduct, sum_fin14, klusOrder4Exponents_def]
    · refine ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 9, ?_⟩
      ext x; simp [dictObservable_apply, dotProduct, sum_fin14, klusOrder4Exponents_def]
    · refine ⟨![0, (κ : ℂ), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 2, ?_⟩
      ext x
      rw [dictObservable_klusOrder4_sparse, star_zero, star_one, hstar_real,
        klusLinearEigenfunction_apply, klusNonlinearEigenfunction_apply]
      dsimp only [κ]; push_cast; ring
    · refine ⟨![0, 0, 0, (κ : ℂ), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 5, ?_⟩
      ext x
      rw [dictObservable_klusOrder4_sparse, star_zero, star_one, hstar_real,
        klusLinearEigenfunction_apply, klusNonlinearEigenfunction_apply]
      dsimp only [κ]; push_cast; ring
    · refine ⟨![0, 0, 0, 0, 0, 0, (κ : ℂ), 0, 0, 1, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 9, ?_⟩
      ext x
      rw [dictObservable_klusOrder4_sparse, star_zero, star_one, hstar_real,
        klusLinearEigenfunction_apply, klusNonlinearEigenfunction_apply]
      dsimp only [κ]; push_cast; ring
    · refine ⟨![0, 0, 0, 0, ((κ ^ 2 : ℝ) : ℂ), 0, ((2 * κ : ℝ) : ℂ), 0, 0, 1, 0, 0, 0, 0],
        fun h ↦ by simpa using congrFun h 9, ?_⟩
      ext x
      rw [dictObservable_klusOrder4_sparse, star_zero, star_one, hstar_real, hstar_real,
        klusLinearEigenfunction_apply, klusNonlinearEigenfunction_apply]
      dsimp only [κ]; push_cast; ring
  rcases hex with ⟨a, ha, hobs_a⟩
  rcases unitize_ne_zero ha with ⟨b, c, hb, hc, hobs_b⟩
  exact ⟨b, c, hb, hc, by rw [hobs_b _ klusOrder4Dict, hobs_a]⟩

/-- **Section V.A dictionary eigenvalue zeros (`λ_M = 0`)**: for `δ ≠ 0`, `2 * γ ≠ δ`, and every
monomial combination `(n, m)` with `1 ≤ n + m` and `n + 2 * m ≤ 4`, `e₁^n e₂^m` lies in the
span of the 14-monomial dictionary `klusOrder4Dict`, so `λ_M(n γ + m δ, 0) = 0` along any
sampled trajectory of `klusFlow γ δ` (Section V.A, lines 444–451). -/
theorem lambdaM_klusOrder4_eq_zero {N : ℕ} {γ δ : ℝ} (hδ : δ ≠ 0) (hγδ : 2 * γ ≠ δ)
    {n m : ℕ} (h1 : 1 ≤ n + m) (h2 : n + 2 * m ≤ 4)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    lambdaM klusOrder4Dict (fun k ↦ klusFlow γ δ (t k) x₀) t
      ((n : ℝ) * γ + (m : ℝ) * δ) 0 = 0 := by
  rcases exists_unit_coeff_klusMonomial_order4 γ δ h1 h2 with ⟨b, c, hb, _, hobs⟩
  have heig : IsKoopmanEigenpair (klusFlow γ δ) (dictObservable klusOrder4Dict b)
      (complexEig ((n : ℝ) * γ + (m : ℝ) * δ) 0) := by
    rw [hobs, show complexEig ((n : ℝ) * γ + (m : ℝ) * δ) 0 =
      ((n : ℂ) * (γ : ℂ) + (m : ℂ) * (δ : ℂ)) by simp [complexEig_def]]
    exact (isKoopmanEigenpair_klusMonomialCombination hδ hγδ n m).smul c
  have hloss : paramLoss klusOrder4Dict (fun k ↦ klusFlow γ δ (t k) x₀) t
      ((n : ℝ) * γ + (m : ℝ) * δ) 0 b = 0 := by
    rw [paramLoss_def]
    exact empiricalKoopmanLoss_eq_zero_of_trajectory (isFlowGroup_klusFlow γ δ) heig x₀ t
  exact le_antisymm
    ((lambdaM_le_paramLoss_of_unit _ _ _ _ 0 hb).trans_eq hloss)
    (lambdaM_nonneg _ _ _ _ _)

/-- At the Section V.A benchmark `(δ, γ) = (-7/10, -8/10)`, `λ_M(n γ + m δ, 0) = 0` for all
`(n, m)` with `1 ≤ n + m` and `n + 2 * m ≤ 4`. -/
theorem lambdaM_klusBenchmark_eq_zero {N : ℕ} {n m : ℕ} (h1 : 1 ≤ n + m) (h2 : n + 2 * m ≤ 4)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    lambdaM klusOrder4Dict (fun k ↦ klusFlow klusBenchmarkGamma klusBenchmarkDelta (t k) x₀) t
      ((n : ℝ) * klusBenchmarkGamma + (m : ℝ) * klusBenchmarkDelta) 0 = 0 :=
  lambdaM_klusOrder4_eq_zero klusBenchmarkDelta_ne_zero klusBenchmark_two_mul_gamma_ne_delta
    h1 h2 x₀ t

/-- The eight exact benchmark Koopman eigenvalues
`{-0.7, -0.8, -1.4, -1.5, -1.6, -2.3, -2.4, -3.2}` of the degree-`1..4` Klus dictionary at
`(δ, γ) = (-7/10, -8/10)` (`Fig/spectrum_klus_combined.png`, Section V.A, lines 444–451; note that
the figure subplot titles display `Δt ∈ {0.05, 0.50, 1.00}` while `main.tex:444` states
`{0.05, 0.25, 0.5}`). -/
theorem lambdaM_klusBenchmark_spectrum_zeros {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    let traj := fun k ↦ klusFlow klusBenchmarkGamma klusBenchmarkDelta (t k) x₀
    lambdaM klusOrder4Dict traj t (-7 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-8 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-14 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-15 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-16 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-23 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-24 / 10) 0 = 0 ∧
      lambdaM klusOrder4Dict traj t (-32 / 10) 0 = 0 := by
  have hz (n m : ℕ) (h1 : 1 ≤ n + m) (h2 : n + 2 * m ≤ 4) :=
    lambdaM_klusBenchmark_eq_zero h1 h2 x₀ t
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hz 0 1 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 1 0 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 0 2 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 1 1 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 2 0 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 2 1 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 3 0 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]
  · convert hz 4 0 (by omega) (by omega) using 2
    norm_num [klusBenchmarkGamma_def, klusBenchmarkDelta_def]

end KlusSystem

/-! ### 3. Section V.B: Harmonic Oscillator and Conserved Hamiltonian -/

section HarmonicOscillator

/-- The planar harmonic oscillator vector field `V(x₁, x₂) = (-ω x₂, ω x₁)` from Section V.B
(lines 463–465). -/
@[nolint defsWithUnderscore]
def harmonicVectorField (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-ω * x 1, ω * x 0]

/-- Definitional unfolding of `harmonicVectorField`. -/
lemma harmonicVectorField_def (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicVectorField ω x = WithLp.toLp 2 ![-ω * x 1, ω * x 0] := by rfl

/-- First coordinate of `harmonicVectorField`: `V₁(x) = -ω x₂`. -/
@[simp, grind =]
lemma harmonicVectorField_apply_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicVectorField ω x 0 = -ω * x 1 := by rfl

/-- Second coordinate of `harmonicVectorField`: `V₂(x) = ω x₁`. -/
@[simp, grind =]
lemma harmonicVectorField_apply_one (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicVectorField ω x 1 = ω * x 0 := by rfl

/-- The harmonic oscillator vector field `harmonicVectorField ω` is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_harmonicVectorField (ω : ℝ) : Continuous (harmonicVectorField ω) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact continuous_toLp_fin2 (continuous_const.mul hc1) (continuous_const.mul hc0)

/-- Exact continuous-time rotation flow `Φ_t(x₁, x₂)` of the harmonic oscillator (Section V.B,
lines 463–466): `x₁(t) = cos(ω t) x₁(0) - sin(ω t) x₂(0)` and
`x₂(t) = sin(ω t) x₁(0) + cos(ω t) x₂(0)`. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicFlow (ω : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (ω * t) * x 0 - Real.sin (ω * t) * x 1,
    Real.sin (ω * t) * x 0 + Real.cos (ω * t) * x 1]

/-- Definitional unfolding of `harmonicFlow`. -/
lemma harmonicFlow_def (ω : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow ω t x = WithLp.toLp 2 ![Real.cos (ω * t) * x 0 - Real.sin (ω * t) * x 1,
      Real.sin (ω * t) * x 0 + Real.cos (ω * t) * x 1] := by rfl

/-- First coordinate of `harmonicFlow`. -/
@[simp, grind =]
lemma harmonicFlow_apply_zero (ω : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow ω t x 0 = Real.cos (ω * t) * x 0 - Real.sin (ω * t) * x 1 := by rfl

/-- Second coordinate of `harmonicFlow`. -/
@[simp, grind =]
lemma harmonicFlow_apply_one (ω : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow ω t x 1 = Real.sin (ω * t) * x 0 + Real.cos (ω * t) * x 1 := by rfl

/-- Initial condition `harmonicFlow ω 0 x = x`. -/
@[simp]
theorem harmonicFlow_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow ω 0 x = x := by
  apply euclideanFin2_ext <;> simp

/-- `harmonicFlow ω` satisfies the differential flow equation `d/dt Φ_t(x) = V(Φ_t(x))` with
`Φ_0(x) = x` for `harmonicVectorField ω`. -/
theorem isDifferentialFlow_harmonicFlow (ω : ℝ) :
    IsDifferentialFlow (harmonicVectorField ω) (harmonicFlow ω) := by
  rw [isDifferentialFlow_iff]
  intro x
  refine ⟨harmonicFlow_zero ω x, fun t ↦ ?_⟩
  have hcos := (hasDerivAt_const_mul ω t).cos
  have hsin := (hasDerivAt_const_mul ω t).sin
  have h0 : HasDerivAt (fun s ↦ Real.cos (ω * s) * x 0 - Real.sin (ω * s) * x 1)
      (-ω * (Real.sin (ω * t) * x 0 + Real.cos (ω * t) * x 1)) t := by
    convert (hcos.mul_const (x 0)).sub (hsin.mul_const (x 1)) using 1; ring
  have h1 : HasDerivAt (fun s ↦ Real.sin (ω * s) * x 0 + Real.cos (ω * s) * x 1)
      (ω * (Real.cos (ω * t) * x 0 - Real.sin (ω * t) * x 1)) t := by
    convert (hsin.mul_const (x 0)).add (hcos.mul_const (x 1)) using 1; ring
  exact hasDerivAt_toLp_fin2 h0 h1

/-- `harmonicFlow ω` satisfies the integral flow equation Eq. (1) (`main.tex:128`) for
`harmonicVectorField ω`. -/
theorem isIntegralFlow_harmonicFlow (ω : ℝ) :
    IsIntegralFlow (harmonicVectorField ω) (harmonicFlow ω) :=
  (isDifferentialFlow_harmonicFlow ω).isIntegralFlow (continuous_harmonicVectorField ω)

/-- The harmonic oscillator flow `harmonicFlow ω` forms a one-parameter continuous-time flow
group: `Φ_0(x) = x` and `Φ_{s + t}(x) = Φ_s(Φ_t(x))`. -/
theorem isFlowGroup_harmonicFlow (ω : ℝ) : IsFlowGroup (harmonicFlow ω) := by
  rw [isFlowGroup_iff]
  refine ⟨harmonicFlow_zero ω, fun s t x ↦ ?_⟩
  apply euclideanFin2_ext <;>
    (simp only [harmonicFlow_apply_zero, harmonicFlow_apply_one, mul_add,
      Real.cos_add, Real.sin_add]; ring)

/-- The positive-frequency complex Koopman eigenfunction `z₊(x₁, x₂) = x₁ + i x₂` of the harmonic
oscillator with eigenvalue `i ω` (Section V.B, line 466). -/
@[nolint defsWithUnderscore]
def harmonicEigenfunctionPos (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- Definitional unfolding of `harmonicEigenfunctionPos`. -/
@[simp, grind =]
lemma harmonicEigenfunctionPos_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicEigenfunctionPos x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by rfl

/-- The negative-frequency complex Koopman eigenfunction `z₋(x₁, x₂) = x₁ - i x₂` of the harmonic
oscillator with eigenvalue `-i ω` (Section V.B, line 466). -/
@[nolint defsWithUnderscore]
def harmonicEigenfunctionNeg (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) - Complex.I * (x 1 : ℂ)

/-- Definitional unfolding of `harmonicEigenfunctionNeg`. -/
@[simp, grind =]
lemma harmonicEigenfunctionNeg_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicEigenfunctionNeg x = (x 0 : ℂ) - Complex.I * (x 1 : ℂ) := by rfl

/-- The harmonic oscillator Hamiltonian `H(x₁, x₂) = (1/2) (x₁² + x₂²)` (Section V.B, line 466). -/
@[nolint defsWithUnderscore]
noncomputable def harmonicHamiltonian (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)

/-- Definitional unfolding of `harmonicHamiltonian`. -/
@[simp, grind =]
lemma harmonicHamiltonian_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicHamiltonian x = (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by rfl

/-- The complex-valued Hamiltonian observable `x ↦ (H(x) : ℂ)` of the harmonic oscillator
(Section V.B, line 466). -/
@[nolint defsWithUnderscore]
noncomputable def harmonicHamiltonianObservable (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (harmonicHamiltonian x : ℂ)

/-- Definitional unfolding of `harmonicHamiltonianObservable`. -/
@[simp, grind =]
lemma harmonicHamiltonianObservable_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicHamiltonianObservable x = (harmonicHamiltonian x : ℂ) := by rfl

/-- `(harmonicEigenfunctionPos, i ω)` is a Koopman eigenpair of `harmonicFlow ω`
(Section V.B, line 466). -/
theorem isKoopmanEigenpair_harmonicEigenfunctionPos (ω : ℝ) :
    IsKoopmanEigenpair (harmonicFlow ω) harmonicEigenfunctionPos (Complex.I * (ω : ℂ)) := by
  rw [isKoopmanEigenpair_iff]
  intro t x
  have hexp : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      Complex.cos ((ω : ℂ) * (t : ℂ)) + Complex.sin ((ω : ℂ) * (t : ℂ)) * Complex.I := by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω : ℂ) * (t : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
  simp only [harmonicEigenfunctionPos_apply, harmonicFlow_apply_zero, harmonicFlow_apply_one, hexp]
  push_cast
  linear_combination (-(Complex.sin ((ω : ℂ) * (t : ℂ)) * (x 1 : ℂ))) * Complex.I_sq

/-- `(harmonicEigenfunctionNeg, -i ω)` is a Koopman eigenpair of `harmonicFlow ω`
(Section V.B, line 466). -/
theorem isKoopmanEigenpair_harmonicEigenfunctionNeg (ω : ℝ) :
    IsKoopmanEigenpair (harmonicFlow ω) harmonicEigenfunctionNeg (-Complex.I * (ω : ℂ)) := by
  rw [isKoopmanEigenpair_iff]
  intro t x
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
      Complex.cos ((ω : ℂ) * (t : ℂ)) - Complex.sin ((ω : ℂ) * (t : ℂ)) * Complex.I := by
    rw [show -Complex.I * (ω : ℂ) * (t : ℂ) = (-((ω : ℂ) * (t : ℂ))) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  simp only [harmonicEigenfunctionNeg_apply, harmonicFlow_apply_zero, harmonicFlow_apply_one, hexp]
  push_cast
  linear_combination (-(Complex.sin ((ω : ℂ) * (t : ℂ)) * (x 1 : ℂ))) * Complex.I_sq

/-- The Hamiltonian `H(x₁, x₂) = (1/2) (x₁² + x₂²)` is conserved along `harmonicFlow ω`
(Section V.B, line 466). -/
theorem harmonicHamiltonian_comp_flow (ω t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicHamiltonian (harmonicFlow ω t x) = harmonicHamiltonian x := by
  simp only [harmonicHamiltonian_apply, harmonicFlow_apply_zero, harmonicFlow_apply_one]
  linear_combination ((1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * Real.sin_sq_add_cos_sq (ω * t)

/-- The Hamiltonian observable `harmonicHamiltonianObservable` is a Koopman eigenfunction of
`harmonicFlow ω` with eigenvalue `0` (Section V.B, line 466). -/
theorem isKoopmanEigenpair_harmonicHamiltonianObservable (ω : ℝ) :
    IsKoopmanEigenpair (harmonicFlow ω) harmonicHamiltonianObservable 0 := by
  rw [isKoopmanEigenpair_iff]
  intro t x
  simp only [harmonicHamiltonianObservable_apply, harmonicHamiltonian_comp_flow, zero_mul,
    Complex.exp_zero, one_mul]

/-- The harmonic oscillator flow `harmonicFlow ω` is jointly continuous in `(t, x)`. -/
theorem continuous_harmonicFlow (ω : ℝ) :
    Continuous (Function.uncurry (harmonicFlow ω)) := by
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  have hcos : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.cos (ω * p.1)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_fst)
  have hsin : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin (ω * p.1)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_fst)
  exact continuous_toLp_fin2
    ((hcos.mul hc0).sub (hsin.mul hc1)) ((hsin.mul hc0).add (hcos.mul hc1))

/-- Canonical `_root_.Flow ℝ (EuclideanSpace ℝ (Fin 2))` bundle for the harmonic oscillator. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicContinuousFlow (ω : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  toFlow (harmonicFlow ω) (isFlowGroup_harmonicFlow ω) (continuous_harmonicFlow ω)

/-- Evaluation of `harmonicContinuousFlow`. -/
@[simp, grind =]
lemma harmonicContinuousFlow_apply (ω t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicContinuousFlow ω t x = harmonicFlow ω t x := by
  simp [harmonicContinuousFlow]

/-- `harmonicEigenfunctionPos` is a canonical `Flow.IsKoopmanEigenfunction` of
`harmonicContinuousFlow ω` with eigenvalue `i ω`. -/
theorem isKoopmanEigenfunction_harmonicPos (ω : ℝ) :
    (harmonicContinuousFlow ω).IsKoopmanEigenfunction
      harmonicEigenfunctionPos (Complex.I * (ω : ℂ)) := by
  refine (isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction
    (harmonicContinuousFlow ω) harmonicEigenfunctionPos (Complex.I * (ω : ℂ))).mp ?_
  simpa [isKoopmanEigenpair_iff, harmonicContinuousFlow_apply] using
    isKoopmanEigenpair_harmonicEigenfunctionPos ω

/-- `harmonicEigenfunctionNeg` is a canonical `Flow.IsKoopmanEigenfunction` of
`harmonicContinuousFlow ω` with eigenvalue `-i ω`. -/
theorem isKoopmanEigenfunction_harmonicNeg (ω : ℝ) :
    (harmonicContinuousFlow ω).IsKoopmanEigenfunction
      harmonicEigenfunctionNeg (-Complex.I * (ω : ℂ)) := by
  refine (isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction
    (harmonicContinuousFlow ω) harmonicEigenfunctionNeg (-Complex.I * (ω : ℂ))).mp ?_
  simpa [isKoopmanEigenpair_iff, harmonicContinuousFlow_apply] using
    isKoopmanEigenpair_harmonicEigenfunctionNeg ω

/-- `harmonicHamiltonianObservable` is a canonical `Flow.IsKoopmanEigenfunction` of
`harmonicContinuousFlow ω` with eigenvalue `0`. -/
theorem isKoopmanEigenfunction_harmonicHamiltonian (ω : ℝ) :
    (harmonicContinuousFlow ω).IsKoopmanEigenfunction harmonicHamiltonianObservable 0 := by
  refine (isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction
    (harmonicContinuousFlow ω) harmonicHamiltonianObservable 0).mp ?_
  simpa [isKoopmanEigenpair_iff, harmonicContinuousFlow_apply] using
    isKoopmanEigenpair_harmonicHamiltonianObservable ω

/-- The harmonic oscillator vector field `harmonicVectorField ω` is globally Lipschitz with
constant `‖ω‖₊`. -/
theorem lipschitzWith_harmonicVectorField (ω : ℝ) :
    LipschitzWith ‖ω‖₊ (harmonicVectorField ω) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hsq : dist (harmonicVectorField ω x) (harmonicVectorField ω y) ^ 2 ≤
      ((‖ω‖₊ : ℝ) * dist x y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, harmonicVectorField_apply_zero, harmonicVectorField_apply_one,
      Real.norm_eq_abs, sq_abs, coe_nnNorm]
    ring_nf; rfl
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mp hsq

/-- Uniqueness via `ODE.globalSolution`: `harmonicFlow ω t x` equals the unique global ODE
solution of `harmonicVectorField ω` starting at `x`. -/
theorem harmonicFlow_eq_globalSolution (ω t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow ω t x =
      ODE.globalSolution (harmonicVectorField ω) (lipschitzWith_harmonicVectorField ω) x t :=
  eq_globalSolution_of_isIntegralFlow (lipschitzWith_harmonicVectorField ω)
    (fun _ ↦ (continuous_harmonicFlow ω).comp (continuous_id.prodMk continuous_const))
    (isIntegralFlow_harmonicFlow ω) t x

/-! ### 4. Irregular Sampling Breaking Aliasing on the Harmonic Oscillator -/

/-- Along any trajectory `t ↦ harmonicFlow ω t x₀` with `harmonicEigenfunctionPos x₀ ≠ 0`,
`harmonicEigenfunctionPos` never vanishes. -/
theorem harmonicEigenfunctionPos_flow_ne_zero (ω : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : harmonicEigenfunctionPos x₀ ≠ 0) (t : ℝ) :
    harmonicEigenfunctionPos (harmonicFlow ω t x₀) ≠ 0 := by
  rw [isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionPos ω) t x₀]
  exact mul_ne_zero (Complex.exp_ne_zero _) hx₀

/-- Pointwise sample residual identity for `harmonicEigenfunctionPos` along a sampled trajectory
`k ↦ harmonicFlow ω (t k) x₀`. -/
theorem harmonicEigenfunctionPos_sample_step {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) (n : Fin N) :
    harmonicEigenfunctionPos (harmonicFlow ω (t n.succ) x₀) =
      Complex.exp (complexEig 0 ω * (timeInterval t n : ℂ)) *
        harmonicEigenfunctionPos (harmonicFlow ω (t n.castSucc) x₀) := by
  have hstep := (isFlowGroup_harmonicFlow ω).step_sub (t n.castSucc) (t n.succ) x₀
  rw [← hstep, ← timeInterval_def,
    isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionPos ω)]
  congr 2; simp [complexEig_def, mul_comm]

/-- Exact zero-loss characterization for `harmonicEigenfunctionPos` along a sampled harmonic
oscillator trajectory `x_k = Φ_{t_k}(x₀)` with `z₊(x₀) ≠ 0`: for `N > 0`,
`L(z₊, α + i β) = 0` if and only if `e^{(α + i (β - ω)) Δt_n} = 1` for every sample interval
`Δt_n = t_{n+1} - t_n` (Section IV, lines 270–279; Section V.B, lines 466–476). -/
theorem empiricalKoopmanLoss_harmonicEigenfunctionPos_eq_zero_iff {N : ℕ} [NeZero N]
    {ω : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : harmonicEigenfunctionPos x₀ ≠ 0)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    empiricalKoopmanLoss (fun k ↦ harmonicFlow ω (t k) x₀) t
        harmonicEigenfunctionPos (complexEig α β) = 0 ↔
      ∀ n : Fin N, Complex.exp (complexEig α (β - ω) * (timeInterval t n : ℂ)) = 1 := by
  rw [empiricalKoopmanLoss_eq_zero_iff]
  refine forall_congr' fun n ↦ ?_
  have hne := harmonicEigenfunctionPos_flow_ne_zero ω hx₀ (t n.castSucc)
  rw [harmonicEigenfunctionPos_sample_step, mul_cancel_right_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hne)]
  have hsplit : complexEig α β * (timeInterval t n : ℂ) =
      complexEig α (β - ω) * (timeInterval t n : ℂ) +
        complexEig 0 ω * (timeInterval t n : ℂ) := by
    simp only [complexEig_def]; push_cast; ring
  rw [hsplit, Complex.exp_add]
  have hexp_ne := Complex.exp_ne_zero (complexEig 0 ω * (timeInterval t n : ℂ))
  exact ⟨fun h ↦ mul_right_cancel₀ hexp_ne (by simpa [one_mul] using h.symm),
    fun h ↦ by rw [h, one_mul]⟩

/-- **Aliasing under regular sampling** (Section IV, Proposition 2 & line 433; Section V.B,
lines 467–476): when all sampling intervals equal `δ ≠ 0` (`Δt_n = δ`), every integer shift
`β = ω + k (2π / δ)` (`k ∈ ℤ`) has zero empirical Koopman loss
`L(z₊, i (ω + k (2π / δ))) = 0`, making `ω + k (2π / δ)` indistinguishable from `ω`. -/
theorem empiricalKoopmanLoss_harmonicEigenfunctionPos_regular_aliasing {N : ℕ}
    (ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) (hreg : ∀ n : Fin N, timeInterval t n = δ) (k : ℤ) :
    empiricalKoopmanLoss (fun j ↦ harmonicFlow ω (t j) x₀) t
      harmonicEigenfunctionPos (complexEig 0 (ω + (k : ℝ) * (2 * Real.pi / δ))) = 0 := by
  rw [empiricalKoopmanLoss_def]
  have hsum : ∑ n : Fin N, ‖harmonicEigenfunctionPos (harmonicFlow ω (t n.succ) x₀) -
      Complex.exp (complexEig 0 (ω + (k : ℝ) * (2 * Real.pi / δ)) * (timeInterval t n : ℂ)) *
        harmonicEigenfunctionPos (harmonicFlow ω (t n.castSucc) x₀)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [harmonicEigenfunctionPos_sample_step, hreg n]
    have hreal : (ω + (k : ℝ) * (2 * Real.pi / δ)) * δ = ω * δ + (k : ℝ) * (2 * Real.pi) := by
      field_simp [hδ]
    have harg : complexEig 0 (ω + (k : ℝ) * (2 * Real.pi / δ)) * (δ : ℂ) =
        complexEig 0 ω * (δ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simpa [complexEig_def, add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      sub_self, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

/-- **Irregular sampling breaks aliasing — general criterion** (Section IV, line 435;
Section V.B, lines 467–476): if `z₊(x₀) ≠ 0` and there exists `n₀ : Fin N` such that
`e^{(α + i (β - ω)) Δt_{n₀}} ≠ 1`, then `0 < L(z₊, α + i β)`. -/
theorem empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_irregular {N : ℕ}
    {ω : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : harmonicEigenfunctionPos x₀ ≠ 0)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (n₀ : Fin N)
    (hn₀ : Complex.exp (complexEig α (β - ω) * (timeInterval t n₀ : ℂ)) ≠ 1) :
    0 < empiricalKoopmanLoss (fun j ↦ harmonicFlow ω (t j) x₀) t
      harmonicEigenfunctionPos (complexEig α β) := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos n₀)⟩
  refine lt_of_le_of_ne (empiricalKoopmanLoss_nonneg _ _ _ _) fun hzero ↦
    hn₀ ((empiricalKoopmanLoss_harmonicEigenfunctionPos_eq_zero_iff hx₀ t α β).mp hzero.symm n₀)

/-- For any ratio `0 < r < 1`, `e^{i 2π r} ≠ 1`. -/
private lemma exp_two_pi_mul_I_ne_one_of_pos_of_lt_one {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) :
    Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hm_im := congrArg Complex.im hm
  simp only [Complex.mul_I_im, Complex.ofReal_re,
    show ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re]] at hm_im
  have hrm : r = (m : ℝ) := mul_left_cancel₀ hpi (by linarith)
  have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp (hrm ▸ hr_pos)
  have hm_lt : m < 1 := Int.cast_lt.mp (by simpa [hrm] using hr_lt)
  omega

/-- **Irregular sampling breaks coarse-grid aliasing** (Section IV, line 435; Section V.B,
lines 467–476): any sampling schedule `t` that contains at least one finer step
`Δt_{n₀} = δ_fine` with `0 < δ_fine < δ_coarse` makes the empirical Koopman loss at the first
coarse aliased frequency `β = ω + 2π / δ_coarse` strictly positive. -/
theorem empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_fine_interval {N : ℕ}
    {ω : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : harmonicEigenfunctionPos x₀ ≠ 0)
    (t : Fin (N + 1) → ℝ) {δ_coarse δ_fine : ℝ}
    (hf_pos : 0 < δ_fine) (hf_lt : δ_fine < δ_coarse)
    (n₀ : Fin N) (hn₀ : timeInterval t n₀ = δ_fine) :
    0 < empiricalKoopmanLoss (fun j ↦ harmonicFlow ω (t j) x₀) t
      harmonicEigenfunctionPos (complexEig 0 (ω + 2 * Real.pi / δ_coarse)) := by
  have hc_pos : 0 < δ_coarse := lt_trans hf_pos hf_lt
  refine empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_irregular hx₀ t 0
    (ω + 2 * Real.pi / δ_coarse) n₀ ?_
  rw [hn₀, show complexEig 0 (ω + 2 * Real.pi / δ_coarse - ω) * (δ_fine : ℂ) =
      ((2 * Real.pi * (δ_fine / δ_coarse) : ℝ) : ℂ) * Complex.I by
    simp only [complexEig_def]; push_cast; ring]
  exact exp_two_pi_mul_I_ne_one_of_pos_of_lt_one
    (div_pos hf_pos hc_pos) ((div_lt_one hc_pos).mpr hf_lt)

/-- The benchmark harmonic oscillator frequency `ω = 50` from Section V.B (line 467). -/
@[nolint defsWithUnderscore]
def harmonicBenchmarkOmega : ℝ := 50

/-- Definitional unfolding of `harmonicBenchmarkOmega`. -/
lemma harmonicBenchmarkOmega_def : harmonicBenchmarkOmega = 50 := by rfl

/-- The coarse sampling interval `δ_coarse = 1/5 = 0.2` from Section V.B (line 467). -/
@[nolint defsWithUnderscore]
noncomputable def harmonicBenchmarkCoarseStep : ℝ := 1 / 5

/-- Definitional unfolding of `harmonicBenchmarkCoarseStep`. -/
lemma harmonicBenchmarkCoarseStep_def : harmonicBenchmarkCoarseStep = 1 / 5 := by rfl

/-- The fine sampling interval `δ_fine = 1/100 = 0.01` from Section V.B (line 467). -/
@[nolint defsWithUnderscore]
noncomputable def harmonicBenchmarkFineStep : ℝ := 1 / 100

/-- Definitional unfolding of `harmonicBenchmarkFineStep`. -/
lemma harmonicBenchmarkFineStep_def : harmonicBenchmarkFineStep = 1 / 100 := by rfl

/-- Under regular coarse sampling `Δt_n = 1/5 = 0.2` at `ω = 50`, every integer shift
`β = 50 + 10 π k` (`k ∈ ℤ`) has zero empirical Koopman loss (Section V.B, lines 467–476). -/
theorem empiricalKoopmanLoss_harmonicBenchmark_regular_aliasing {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ)
    (hreg : ∀ n : Fin N, timeInterval t n = harmonicBenchmarkCoarseStep) (k : ℤ) :
    empiricalKoopmanLoss (fun j ↦ harmonicFlow harmonicBenchmarkOmega (t j) x₀) t
      harmonicEigenfunctionPos (complexEig 0 (harmonicBenchmarkOmega +
        (k : ℝ) * (2 * Real.pi / harmonicBenchmarkCoarseStep))) = 0 :=
  empiricalKoopmanLoss_harmonicEigenfunctionPos_regular_aliasing
    harmonicBenchmarkOmega x₀ t (by norm_num [harmonicBenchmarkCoarseStep]) hreg k

/-- Under irregular sampling containing at least one fine interval `Δt_{n₀} = 1/100 = 0.01`, the
coarse aliased frequency `β = 50 + 10 π = ω + 2π / δ_coarse` has strictly positive empirical
Koopman loss `0 < L(z₊, i (50 + 10 π))` (Section V.B, lines 467–476). -/
theorem empiricalKoopmanLoss_harmonicBenchmark_pos {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : harmonicEigenfunctionPos x₀ ≠ 0)
    (t : Fin (N + 1) → ℝ) (n₀ : Fin N)
    (hn₀ : timeInterval t n₀ = harmonicBenchmarkFineStep) :
    0 < empiricalKoopmanLoss (fun j ↦ harmonicFlow harmonicBenchmarkOmega (t j) x₀) t
      harmonicEigenfunctionPos
      (complexEig 0 (harmonicBenchmarkOmega + 2 * Real.pi / harmonicBenchmarkCoarseStep)) :=
  empiricalKoopmanLoss_harmonicEigenfunctionPos_pos_of_fine_interval hx₀ t
    (by norm_num [harmonicBenchmarkFineStep])
    (by norm_num [harmonicBenchmarkFineStep, harmonicBenchmarkCoarseStep]) n₀ hn₀

end HarmonicOscillator

end Papers.arxiv_2604_11715
