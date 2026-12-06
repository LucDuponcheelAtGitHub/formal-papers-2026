module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar, "Sustainable and Optimal
   Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model
   with Bang-Bang and Singular Control", arXiv:2601.20563, https://arxiv.org/abs/2601.20563.
   Original paper copyright (c) 2026 Dinesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Two-Patch Within-Season Fishery ODE Model and Closed-Form Survival Factor

This module formalizes the continuous-time within-season two-patch population dynamics of
Dinesh Kumar, *Sustainable and Optimal Harvesting in a Seasonally Harvested Fishery with a
Marine Protected Area: A Two-Patch Model with Bang-Bang and Singular Control* (`arXiv:2601.20563`,
Sections 2–3), coupling a harvestable fishery patch (`x₁`) and a no-take reserve patch (`x₂`)
over each harvesting season `[k - T, k]`.

## Main declarations

- `harvestMatrix`: the `2 × 2` linear dynamics matrix `A` encoding natural mortality `c`,
  harvesting effort `q * E`, symmetric dispersal `m`, and reserve fraction `R`.
- `reserveProportionVec`, `withinSeasonTrajectory`: the initial spatial allocation vector
  `((1 - R), R)` and matrix-exponential solution `X(t) = exp((t - (k - T)) • A) *ᵥ (J • v_R)`.
- `withinSeasonTrajectory_initial`, `withinSeasonTrajectory_hasDerivAt`,
  `withinSeasonTrajectory_end`: verification of the initial condition, coupled ODE system,
  and season-end state `X(k) = exp(T • A) *ᵥ (J • v_R)`.
- `discriminant`, `eigenvalue1`, `eigenvalue2`, `eigenvectorMatrix`, `survivalFactor`:
  eigen-decomposition of `T • A` and explicit within-season survival factor `F(c, q, E, m, R, T)`.
- `exp_harvestMatrix_diagonalized`, `total_population_end_eq_survivalFactor`:
  diagonalization of `exp(T • A)` and reduction `x₁(k) + x₂(k) = F * J`.
- `nonHarvested_total_ode`, `nonHarvested_end_eq`, `survivalFactor_zero_effort`,
  `survivalFactor_pos`, `survivalFactor_lt_nonHarvested`: non-harvested baseline (`E = 0`)
  comparison showing `0 < F < exp(-c * T)` for positive harvesting effort.

## Source correspondence

- `\label{mpaModel}` (Section 2, lines 94–108): `harvestMatrix`, `withinSeasonTrajectory`,
  `withinSeasonTrajectory_initial`, `withinSeasonTrajectory_hasDerivAt`.
- `\label{mpaMatrixVector}`, `\label{mpaDiagonalized}` (Section 2, lines 140–183):
  `discriminant`, `eigenvalue1`, `eigenvalue2`, `eigenvectorMatrix`,
  `harvestMatrix_mul_eigenvectorMatrix`, `exp_harvestMatrix_diagonalized`, `survivalFactor`,
  `total_population_end_eq_survivalFactor`.
- `\label{nonHarvested}`, `\label{nonHarvested_Solution}`
  (Section 3, lines 234–267): `nonHarvested_total_ode`, `nonHarvested_end_eq`,
  `survivalFactor_zero_effort`, `survivalFactor_lt_nonHarvested`.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2601_20563

/-! ### Harvested two-patch coefficient matrix and within-season trajectory -/

/-- The `2 × 2` coefficient matrix `A` governing within-season adult biomass dynamics in the
fishery patch (`0`) and no-take marine reserve (`1`) with natural mortality `c`, catchability `q`,
harvesting effort `E`, dispersal coefficient `m`, and reserve area fraction `R`. -/
noncomputable def harvestMatrix (c q E m R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-c - q * E - m * R, m * (1 - R);
     m * R, -c - m * (1 - R)]

/-- Unfolding definition of `harvestMatrix`. -/
theorem harvestMatrix_def (c q E m R : ℝ) :
    harvestMatrix c q E m R =
      !![-c - q * E - m * R, m * (1 - R);
         m * R, -c - m * (1 - R)] := rfl

/-- Entrywise evaluation of `harvestMatrix`. -/
@[simp, grind =]
theorem harvestMatrix_apply_00 (c q E m R : ℝ) :
    harvestMatrix c q E m R 0 0 = -c - q * E - m * R := rfl

/-- Entrywise evaluation of `harvestMatrix`. -/
@[simp, grind =]
theorem harvestMatrix_apply_01 (c q E m R : ℝ) :
    harvestMatrix c q E m R 0 1 = m * (1 - R) := rfl

/-- Entrywise evaluation of `harvestMatrix`. -/
@[simp, grind =]
theorem harvestMatrix_apply_10 (c q E m R : ℝ) :
    harvestMatrix c q E m R 1 0 = m * R := rfl

/-- Entrywise evaluation of `harvestMatrix`. -/
@[simp, grind =]
theorem harvestMatrix_apply_11 (c q E m R : ℝ) :
    harvestMatrix c q E m R 1 1 = -c - m * (1 - R) := rfl

/-- Spatial allocation vector `((1 - R), R)` distributing post-reproduction biomass between the
harvestable zone (`0`) and reserve zone (`1`). -/
noncomputable def reserveProportionVec (R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - R, R]

/-- Component `0` (fishery zone) of `reserveProportionVec R`. -/
@[simp, grind =]
theorem reserveProportionVec_apply_0 (R : ℝ) : reserveProportionVec R 0 = 1 - R := rfl

/-- Component `1` (reserve zone) of `reserveProportionVec R`. -/
@[simp, grind =]
theorem reserveProportionVec_apply_1 (R : ℝ) : reserveProportionVec R 1 = R := rfl

/-- Within-season state trajectory `X(t) = (x₁(t), x₂(t))` on `[k - T, k]` starting from initial
recruitment `J_prev` distributed according to `reserveProportionVec R`. -/
noncomputable def withinSeasonTrajectory (c q E m R k T J_prev t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin
    (NormedSpace.exp ((t - (k - T)) • harvestMatrix c q E m R))
    (J_prev • reserveProportionVec R)

/-- Unfolding definition of `withinSeasonTrajectory`. -/
theorem withinSeasonTrajectory_def (c q E m R k T J_prev t : ℝ) :
    withinSeasonTrajectory c q E m R k T J_prev t =
      Matrix.toEuclideanLin
        (NormedSpace.exp ((t - (k - T)) • harvestMatrix c q E m R))
        (J_prev • reserveProportionVec R) := rfl

/-- At the start `t = k - T` of the harvesting season, `withinSeasonTrajectory` satisfies the
initial condition `(x₁(k - T), x₂(k - T)) = ((1 - R) * J_prev, R * J_prev)`. -/
@[simp]
theorem withinSeasonTrajectory_initial (c q E m R k T J_prev : ℝ) :
    withinSeasonTrajectory c q E m R k T J_prev (k - T) = J_prev • reserveProportionVec R := by
  simp [withinSeasonTrajectory]

/-- Componentwise initial condition at `t = k - T`. -/
theorem withinSeasonTrajectory_initial_components (c q E m R k T J_prev : ℝ) :
    withinSeasonTrajectory c q E m R k T J_prev (k - T) 0 = (1 - R) * J_prev ∧
      withinSeasonTrajectory c q E m R k T J_prev (k - T) 1 = R * J_prev := by
  simp [smul_eq_mul, mul_comm]

/-- At the end `t = k` of the harvesting season, `withinSeasonTrajectory` equals
`exp(T • A) *ᵥ (J_prev • v_R)`. -/
@[simp]
theorem withinSeasonTrajectory_end (c q E m R k T J_prev : ℝ) :
    withinSeasonTrajectory c q E m R k T J_prev k =
      Matrix.toEuclideanLin (NormedSpace.exp (T • harvestMatrix c q E m R))
        (J_prev • reserveProportionVec R) := by
  simp [withinSeasonTrajectory]

/-- `withinSeasonTrajectory` solves the linear vector ODE `X'(t) = A X(t)` for every `t : ℝ`. -/
theorem withinSeasonTrajectory_hasDerivAt (c q E m R k T J_prev t : ℝ) :
    HasDerivAt (withinSeasonTrajectory c q E m R k T J_prev)
      (Matrix.toEuclideanLin (harvestMatrix c q E m R)
        (withinSeasonTrajectory c q E m R k T J_prev t)) t := by
  let A := harvestMatrix c q E m R
  let v₀ := J_prev • reserveProportionVec R
  have h1 : HasDerivAt (fun s : ℝ ↦ s - (k - T)) 1 t := (hasDerivAt_id t).sub_const (k - T)
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp ((t - (k - T)) • A)) (t - (k - T)) :=
    hasDerivAt_exp_smul_const' A (t - (k - T))
  have h2' := by
    simpa [one_smul] using h2.scomp t h1
  let evalV₀ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).toLinearMap.flip
      v₀).toContinuousLinearMap
  have h3 := evalV₀.hasFDerivAt.comp_hasDerivAt t h2'
  convert h3 using 1
  · ext s i
    simp [withinSeasonTrajectory, evalV₀, A, v₀]
  · ext i
    exact congr_fun (Matrix.mulVec_mulVec v₀.ofLp A (NormedSpace.exp ((t - (k - T)) • A))) i

/-- Componentwise differential equations satisfied by `withinSeasonTrajectory`:
`x₁' = -c x₁ - q E x₁ + m ((1 - R) x₂ - R x₁)` and `x₂' = -c x₂ + m (R x₁ - (1 - R) x₂)`. -/
theorem withinSeasonTrajectory_component_odes (c q E m R k T J_prev t : ℝ) :
    HasDerivAt (fun s ↦ withinSeasonTrajectory c q E m R k T J_prev s 0)
      (-c * withinSeasonTrajectory c q E m R k T J_prev t 0 -
        q * E * withinSeasonTrajectory c q E m R k T J_prev t 0 +
        m * ((1 - R) * withinSeasonTrajectory c q E m R k T J_prev t 1 -
          R * withinSeasonTrajectory c q E m R k T J_prev t 0)) t ∧
    HasDerivAt (fun s ↦ withinSeasonTrajectory c q E m R k T J_prev s 1)
      (-c * withinSeasonTrajectory c q E m R k T J_prev t 1 +
        m * (R * withinSeasonTrajectory c q E m R k T J_prev t 0 -
          (1 - R) * withinSeasonTrajectory c q E m R k T J_prev t 1)) t := by
  have h := withinSeasonTrajectory_hasDerivAt c q E m R k T J_prev t
  have hc0 : HasDerivAt (fun s ↦ withinSeasonTrajectory c q E m R k T J_prev s 0)
      ((Matrix.toEuclideanLin (harvestMatrix c q E m R)
        (withinSeasonTrajectory c q E m R k T J_prev t)) 0) t :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t h
  have hc1 : HasDerivAt (fun s ↦ withinSeasonTrajectory c q E m R k T J_prev s 1)
      ((Matrix.toEuclideanLin (harvestMatrix c q E m R)
        (withinSeasonTrajectory c q E m R k T J_prev t)) 1) t :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨?_, ?_⟩
  · convert hc0 using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · convert hc1 using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-! ### Eigen-decomposition of `T • A` and closed-form survival factor `F` -/

/-- Characteristic discriminant `δ = √((m - q E)² + 4 m q E R)` of the two-patch system. -/
noncomputable def discriminant (q E m R : ℝ) : ℝ :=
  Real.sqrt ((m - q * E) ^ 2 + 4 * m * q * E * R)

/-- Unfolding definition of `discriminant`. -/
theorem discriminant_def (q E m R : ℝ) :
    discriminant q E m R = Real.sqrt ((m - q * E) ^ 2 + 4 * m * q * E * R) := rfl

private lemma discriminant_arg_nonneg {q E m R : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 ≤ m) (hR : 0 ≤ R) :
    0 ≤ (m - q * E) ^ 2 + 4 * m * q * E * R := by
  positivity

/-- Square of `discriminant` under nonnegativity assumptions. -/
theorem discriminant_sq {q E m R : ℝ} (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 ≤ m) (hR : 0 ≤ R) :
    discriminant q E m R ^ 2 = (m - q * E) ^ 2 + 4 * m * q * E * R :=
  Real.sq_sqrt (discriminant_arg_nonneg hq hE hm hR)

/-- `discriminant` is nonneg unconditionally. -/
theorem discriminant_nonneg (q E m R : ℝ) : 0 ≤ discriminant q E m R :=
  Real.sqrt_nonneg _

/-- `discriminant` is strictly positive whenever `m > 0`, `q ≥ 0`, `E ≥ 0`, `0 ≤ R`, and either
`R > 0` and `q * E > 0` or `m ≠ q * E`. -/
theorem discriminant_pos {q E m R : ℝ} (hm : 0 < m) (hq : 0 ≤ q) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (h : (0 < R ∧ 0 < q * E) ∨ m ≠ q * E) :
    0 < discriminant q E m R := by
  rw [discriminant, Real.sqrt_pos]
  rcases h with ⟨hR_pos, hqE_pos⟩ | hne
  · have h1 : 0 ≤ (m - q * E) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * m * q * E * R := by
      have : 0 < 4 * m * (q * E) * R := by positivity
      linarith
    linarith
  · have h1 : 0 < (m - q * E) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have h2 : 0 ≤ 4 * m * q * E * R := by positivity
    linarith

/-- First eigenvalue `λ₁ = -(T / 2) * (2 c + m + q E + δ)` of `T • A`. -/
noncomputable def eigenvalue1 (c q E m R T : ℝ) : ℝ :=
  -(T / 2) * (2 * c + m + q * E + discriminant q E m R)

/-- Second eigenvalue `λ₂ = -(T / 2) * (2 c + m + q E - δ)` of `T • A`. -/
noncomputable def eigenvalue2 (c q E m R T : ℝ) : ℝ :=
  -(T / 2) * (2 * c + m + q * E - discriminant q E m R)

/-- Unfolding definition of `eigenvalue1`. -/
theorem eigenvalue1_def (c q E m R T : ℝ) :
    eigenvalue1 c q E m R T = -(T / 2) * (2 * c + m + q * E + discriminant q E m R) := rfl

/-- Unfolding definition of `eigenvalue2`. -/
theorem eigenvalue2_def (c q E m R T : ℝ) :
    eigenvalue2 c q E m R T = -(T / 2) * (2 * c + m + q * E - discriminant q E m R) := rfl

/-- `λ₁ ≤ λ₂` whenever `T ≥ 0`. -/
theorem eigenvalue1_le_eigenvalue2 (c q E m R T : ℝ) (hT : 0 ≤ T) :
    eigenvalue1 c q E m R T ≤ eigenvalue2 c q E m R T := by
  have hδ : 0 ≤ discriminant q E m R := discriminant_nonneg q E m R
  rw [eigenvalue1_def, eigenvalue2_def]
  nlinarith

/-- Eigenvector matrix `P` of `T • A` from equation (`\label{mpaDiagonalized}`, line 174). -/
noncomputable def eigenvectorMatrix (c q E m R T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-m * (1 - R) * T, -m * (1 - R) * T;
     -(c + q * E + m * R) * T - eigenvalue1 c q E m R T,
     -(c + q * E + m * R) * T - eigenvalue2 c q E m R T]

/-- Determinant of `eigenvectorMatrix` equals `m * (1 - R) * T ^ 2 * δ`. -/
theorem det_eigenvectorMatrix (c q E m R T : ℝ) :
    (eigenvectorMatrix c q E m R T).det =
      m * (1 - R) * T ^ 2 * discriminant q E m R := by
  simp [eigenvectorMatrix, Matrix.det_fin_two, eigenvalue1_def, eigenvalue2_def]
  ring

/-- `eigenvectorMatrix` is invertible whenever `m ≠ 0`, `R ≠ 1`, `T ≠ 0`, and `δ ≠ 0`. -/
theorem isUnit_eigenvectorMatrix {c q E m R T : ℝ}
    (hm : m ≠ 0) (hR : R ≠ 1) (hT : T ≠ 0) (hδ : discriminant q E m R ≠ 0) :
    IsUnit (eigenvectorMatrix c q E m R T) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eigenvectorMatrix, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm (sub_ne_zero.mpr hR.symm)) (pow_ne_zero 2 hT)) hδ

/-- Eigenvalue equation `(T • A) * P = P * diag(λ₁, λ₂)`. -/
theorem smul_harvestMatrix_mul_eigenvectorMatrix {c q E m R T : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 ≤ m) (hR : 0 ≤ R) :
    (T • harvestMatrix c q E m R) * eigenvectorMatrix c q E m R T =
      eigenvectorMatrix c q E m R T *
        Matrix.diagonal ![eigenvalue1 c q E m R T, eigenvalue2 c q E m R T] := by
  have hδ2 := discriminant_sq hq hE hm hR
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenvectorMatrix, harvestMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      eigenvalue1_def, eigenvalue2_def]
  · ring
  · ring
  · linear_combination (T ^ 2 / 4) * hδ2
  · linear_combination (T ^ 2 / 4) * hδ2

/-- Similarity diagonalization of `exp(T • A)` (`\label{mpaDiagonalized}`, line 165):
`exp(T • A) = P * diag(exp λ₁, exp λ₂) * P⁻¹`. -/
theorem exp_harvestMatrix_diagonalized {c q E m R T : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R ≠ 1)
    (hT : T ≠ 0) (hδ : discriminant q E m R ≠ 0) :
    NormedSpace.exp (T • harvestMatrix c q E m R) =
      eigenvectorMatrix c q E m R T *
        Matrix.diagonal ![Real.exp (eigenvalue1 c q E m R T),
          Real.exp (eigenvalue2 c q E m R T)] *
        (eigenvectorMatrix c q E m R T)⁻¹ := by
  have hu : IsUnit (eigenvectorMatrix c q E m R T) :=
    isUnit_eigenvectorMatrix hm.ne' hR1 hT hδ
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  have hconj : T • harvestMatrix c q E m R =
      (u : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![eigenvalue1 c q E m R T, eigenvalue2 c q E m R T] *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [eq_comm, Units.mul_inv_eq_iff_eq_mul, eq_comm, hu_eq]
    exact smul_harvestMatrix_mul_eigenvectorMatrix hq hE hm.le hR0
  have hexp_conj : NormedSpace.exp
      ((u : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![eigenvalue1 c q E m R T, eigenvalue2 c q E m R T] *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) =
      (u : Matrix (Fin 2) (Fin 2) ℝ) *
        NormedSpace.exp (Matrix.diagonal ![eigenvalue1 c q E m R T, eigenvalue2 c q E m R T]) *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedSpace.exp_units_conj u _
  rw [hconj, hexp_conj, Matrix.exp_diagonal]
  have hdiag : NormedSpace.exp (![eigenvalue1 c q E m R T, eigenvalue2 c q E m R T]) =
      ![Real.exp (eigenvalue1 c q E m R T), Real.exp (eigenvalue2 c q E m R T)] := by
    ext i
    fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hdiag, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]

/-- Within-season survival factor `F(c, q, E, m, R, T)` from Section 2 (line 182):
`F = exp(λ₁) + (1 / (4 m δ)) * (exp(λ₂) - exp(λ₁)) * ((m + δ)² - q² E²)`. -/
noncomputable def survivalFactor (c q E m R T : ℝ) : ℝ :=
  let lam1 := eigenvalue1 c q E m R T
  let lam2 := eigenvalue2 c q E m R T
  let del := discriminant q E m R
  Real.exp lam1 + (1 / (4 * m * del)) * (Real.exp lam2 - Real.exp lam1) *
    ((m + del) ^ 2 - q ^ 2 * E ^ 2)

/-- Unfolding definition of `survivalFactor`. -/
theorem survivalFactor_def (c q E m R T : ℝ) :
    survivalFactor c q E m R T =
      Real.exp (eigenvalue1 c q E m R T) +
        (1 / (4 * m * discriminant q E m R)) *
          (Real.exp (eigenvalue2 c q E m R T) - Real.exp (eigenvalue1 c q E m R T)) *
          ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) := rfl

/-- Equivalent factored form `(m + q E + δ) * (m - q E + δ)` appearing on line 182. -/
theorem survivalFactor_eq_factored (c q E m R T : ℝ) :
    survivalFactor c q E m R T =
      Real.exp (eigenvalue1 c q E m R T) +
        (1 / (4 * m * discriminant q E m R)) *
          (Real.exp (eigenvalue2 c q E m R T) - Real.exp (eigenvalue1 c q E m R T)) *
          (m + q * E + discriminant q E m R) * (m - q * E + discriminant q E m R) := by
  simp only [survivalFactor]
  ring

/-- Symmetric convex-combination representation of `survivalFactor`:
`F = w₁ * exp(λ₁) + w₂ * exp(λ₂)` where `w₁ = (q² E² - (m - δ)²) / (4 m δ)` and
`w₂ = ((m + δ)² - q² E²) / (4 m δ)` satisfy `w₁ + w₂ = 1`. -/
theorem survivalFactor_eq_weighted_sum {c q E m R T : ℝ} (hm : m ≠ 0)
    (hδ : discriminant q E m R ≠ 0) :
    survivalFactor c q E m R T =
      ((q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) / (4 * m * discriminant q E m R)) *
        Real.exp (eigenvalue1 c q E m R T) +
      (((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) / (4 * m * discriminant q E m R)) *
        Real.exp (eigenvalue2 c q E m R T) := by
  simp only [survivalFactor]
  have hden : 4 * m * discriminant q E m R ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Sum of the two spectral weights in `survivalFactor` equals `1`. -/
theorem survivalFactor_weights_sum {q E m R : ℝ} (hm : m ≠ 0) (hδ : discriminant q E m R ≠ 0) :
    ((q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) / (4 * m * discriminant q E m R)) +
      (((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) / (4 * m * discriminant q E m R)) = 1 := by
  have hden : 4 * m * discriminant q E m R ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Both spectral weights in `survivalFactor` are nonnegative for `q, E, m ≥ 0` and `0 ≤ R ≤ 1`. -/
theorem survivalFactor_weights_nonneg {q E m R : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 ≤ (q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) / (4 * m * discriminant q E m R) ∧
      0 ≤ ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) / (4 * m * discriminant q E m R) := by
  have hδ_nonneg : 0 ≤ discriminant q E m R := discriminant_nonneg q E m R
  have hδ_sq : discriminant q E m R ^ 2 = (m - q * E) ^ 2 + 4 * m * q * E * R :=
    discriminant_sq hq hE hm.le hR0
  have hδ_le : discriminant q E m R ≤ m + q * E :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hm.le (mul_nonneg hq hE)]⟩
  have hδ_ge : m - q * E ≤ discriminant q E m R :=
    Real.le_sqrt_of_sq_le (by linarith [mul_nonneg hm.le (mul_nonneg hq (mul_nonneg hE hR0))])
  have hnum1 : 0 ≤ q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2 := by
    nlinarith [mul_nonneg hq hE]
  have hnum2 : 0 ≤ (m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2 := by
    have : (m + discriminant q E m R) ^ 2 =
        m ^ 2 + 2 * m * discriminant q E m R + discriminant q E m R ^ 2 := by ring
    rw [this, hδ_sq]
    have h4 : 0 ≤ 4 * m * q * E * R := by positivity
    nlinarith [mul_nonneg hm.le hδ_nonneg]
  refine ⟨div_nonneg hnum1 (by positivity), div_nonneg hnum2 (by positivity)⟩

/-- Total season-end biomass `x₁(k) + x₂(k)` equals `F(c, q, E, m, R, T) * J_prev` (`line 180`). -/
theorem total_population_end_eq_survivalFactor {c q E m R k T J_prev : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R ≠ 1)
    (hT : T ≠ 0) (hδ : discriminant q E m R ≠ 0) :
    withinSeasonTrajectory c q E m R k T J_prev k 0 +
      withinSeasonTrajectory c q E m R k T J_prev k 1 =
      survivalFactor c q E m R T * J_prev := by
  rw [withinSeasonTrajectory_end, exp_harvestMatrix_diagonalized hq hE hm hR0 hR1 hT hδ]
  set P := eigenvectorMatrix c q E m R T
  set D := Matrix.diagonal ![Real.exp (eigenvalue1 c q E m R T),
    Real.exp (eigenvalue2 c q E m R T)]
  have hPinv : P⁻¹ = (m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ • P.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, det_eigenvectorMatrix]
  rw [survivalFactor_eq_weighted_sum hm.ne' hδ]
  have h0 : (Matrix.toEuclideanLin (P * D * P⁻¹) (J_prev • reserveProportionVec R)) 0 =
      ((P * D * P⁻¹) *ᵥ (J_prev • reserveProportionVec R).ofLp) 0 := rfl
  have h1 : (Matrix.toEuclideanLin (P * D * P⁻¹) (J_prev • reserveProportionVec R)) 1 =
      ((P * D * P⁻¹) *ᵥ (J_prev • reserveProportionVec R).ofLp) 1 := rfl
  rw [h0, h1, hPinv]
  have hcoord : ((P * D * ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ • P.adjugate)) *ᵥ
      (J_prev • reserveProportionVec R).ofLp) 0 +
      ((P * D * ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ • P.adjugate)) *ᵥ
      (J_prev • reserveProportionVec R).ofLp) 1 =
      ((-m * (1 - R) * T * Real.exp (eigenvalue1 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ *
            (-(c + q * E + m * R) * T - eigenvalue2 c q E m R T)) +
        -m * (1 - R) * T * Real.exp (eigenvalue2 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ *
            -(-(c + q * E + m * R) * T - eigenvalue1 c q E m R T))) *
        (J_prev * (1 - R)) +
      (-m * (1 - R) * T * Real.exp (eigenvalue1 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ * -(-m * (1 - R) * T)) +
        -m * (1 - R) * T * Real.exp (eigenvalue2 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ * (-m * (1 - R) * T))) *
        (J_prev * R)) +
      (((-(c + q * E + m * R) * T - eigenvalue1 c q E m R T) *
          Real.exp (eigenvalue1 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ *
            (-(c + q * E + m * R) * T - eigenvalue2 c q E m R T)) +
        (-(c + q * E + m * R) * T - eigenvalue2 c q E m R T) *
          Real.exp (eigenvalue2 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ *
            -(-(c + q * E + m * R) * T - eigenvalue1 c q E m R T))) *
        (J_prev * (1 - R)) +
      ((-(c + q * E + m * R) * T - eigenvalue1 c q E m R T) *
          Real.exp (eigenvalue1 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ * -(-m * (1 - R) * T)) +
        (-(c + q * E + m * R) * T - eigenvalue2 c q E m R T) *
          Real.exp (eigenvalue2 c q E m R T) *
          ((m * (1 - R) * T ^ 2 * discriminant q E m R)⁻¹ * (-m * (1 - R) * T))) *
        (J_prev * R)) := by
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      P, D, eigenvectorMatrix, reserveProportionVec]
    ring
  rw [hcoord, eigenvalue1_def, eigenvalue2_def]
  have hden1 : m * (1 - R) * T ^ 2 * discriminant q E m R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm.ne' (sub_ne_zero.mpr hR1.symm)) (pow_ne_zero 2 hT)) hδ
  have hden2 : 4 * m * discriminant q E m R ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-! ### Non-harvested baseline (`E = 0`) and strict region containment -/

/-- Total population `x(t) = x₁(t) + x₂(t)` in the non-harvested model (`E = 0`) satisfies the
scalar ODE `x'(t) = -c * x(t)`. -/
theorem nonHarvested_total_ode (c q m R k T J_prev t : ℝ) :
    HasDerivAt (fun s ↦ withinSeasonTrajectory c q 0 m R k T J_prev s 0 +
      withinSeasonTrajectory c q 0 m R k T J_prev s 1)
      (-c * (withinSeasonTrajectory c q 0 m R k T J_prev t 0 +
        withinSeasonTrajectory c q 0 m R k T J_prev t 1)) t := by
  obtain ⟨h0, h1⟩ := withinSeasonTrajectory_component_odes c q 0 m R k T J_prev t
  convert h0.add h1 using 1
  ring

/-- In the non-harvested model (`E = 0`), `F(c, q, 0, m, R, T) = exp(-c * T)` (`line 265`). -/
theorem survivalFactor_zero_effort {c q m R T : ℝ} (hm : 0 < m) :
    survivalFactor c q 0 m R T = Real.exp (-c * T) := by
  have hδ : discriminant q 0 m R = m := by
    simp [discriminant, Real.sqrt_sq hm.le]
  have h1 : eigenvalue1 c q 0 m R T = -(c + m) * T := by
    rw [eigenvalue1_def, hδ]
    ring
  have h2 : eigenvalue2 c q 0 m R T = -c * T := by
    rw [eigenvalue2_def, hδ]
    ring
  simp only [survivalFactor, hδ, h1, h2]
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]
  ring

/-- For `E = 0`, `m > 0`, `R ≠ 1`, `T ≠ 0`, total season-end biomass equals
`exp(-c * T) * J_prev` (`\label{nonHarvested_Solution}`, line 254). -/
theorem nonHarvested_end_eq {c q m R k T J_prev : ℝ}
    (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R ≠ 1) (hT : T ≠ 0) :
    withinSeasonTrajectory c q 0 m R k T J_prev k 0 +
      withinSeasonTrajectory c q 0 m R k T J_prev k 1 =
      Real.exp (-c * T) * J_prev := by
  have hA : harvestMatrix c q 0 m R = harvestMatrix c 0 0 m R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [harvestMatrix]
  have htraj : withinSeasonTrajectory c q 0 m R k T J_prev =
      withinSeasonTrajectory c 0 0 m R k T J_prev := by
    ext t i
    simp [withinSeasonTrajectory, hA]
  have hδ : discriminant 0 0 m R ≠ 0 := by
    rw [discriminant]
    simp [Real.sqrt_sq hm.le, hm.ne']
  rw [htraj, total_population_end_eq_survivalFactor le_rfl le_rfl hm hR0 hR1 hT hδ,
    survivalFactor_zero_effort hm]

/-- `survivalFactor` is strictly positive whenever `m > 0`, `q ≥ 0`, `E ≥ 0`, `0 ≤ R ≤ 1`,
and `δ > 0`. -/
theorem survivalFactor_pos {c q E m R T : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hδ : 0 < discriminant q E m R) :
    0 < survivalFactor c q E m R T := by
  rw [survivalFactor_eq_weighted_sum hm.ne' hδ.ne']
  obtain ⟨hw1, hw2⟩ := survivalFactor_weights_nonneg hq hE hm hR0 hR1
  have hsum := survivalFactor_weights_sum hm.ne' hδ.ne'
  have he1 : 0 < Real.exp (eigenvalue1 c q E m R T) := Real.exp_pos _
  have he2 : 0 < Real.exp (eigenvalue2 c q E m R T) := Real.exp_pos _
  by_cases hw1_pos : 0 < (q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) /
      (4 * m * discriminant q E m R)
  · linarith [mul_pos hw1_pos he1, mul_nonneg hw2 he2.le]
  · have hw1_zero : (q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) /
        (4 * m * discriminant q E m R) = 0 := le_antisymm (not_lt.mp hw1_pos) hw1
    have hw2_one : ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) /
        (4 * m * discriminant q E m R) = 1 := by linarith
    rw [hw1_zero, hw2_one, zero_mul, one_mul, zero_add]
    exact he2

/-- Strictly smaller survival under positive harvesting (`Section 3.1`, line 287): for `q > 0`,
`E > 0`, `m > 0`, `0 ≤ R < 1`, `T > 0`, we have `F(c, q, E, m, R, T) < exp(-c * T)`. -/
theorem survivalFactor_lt_nonHarvested {c q E m R T : ℝ}
    (hq : 0 < q) (hE : 0 < E) (hm : 0 < m) (hR0 : 0 ≤ R) (hR1 : R < 1) (hT : 0 < T)
    (hδ : 0 < discriminant q E m R) :
    survivalFactor c q E m R T < Real.exp (-c * T) := by
  rw [survivalFactor_eq_weighted_sum hm.ne' hδ.ne']
  obtain ⟨hw1, hw2⟩ := survivalFactor_weights_nonneg hq.le hE.le hm hR0 hR1.le
  have hsum := survivalFactor_weights_sum hm.ne' hδ.ne'
  have hδ_sq : discriminant q E m R ^ 2 = (m - q * E) ^ 2 + 4 * m * q * E * R :=
    discriminant_sq hq.le hE.le hm.le hR0
  have hδ_lt : discriminant q E m R < m + q * E := by
    have hsq_lt : discriminant q E m R ^ 2 < (m + q * E) ^ 2 := by
      rw [hδ_sq]
      nlinarith [mul_pos hm (mul_pos hq hE)]
    have hsum_pos : 0 < (m + q * E) + discriminant q E m R :=
      add_pos_of_pos_of_nonneg (by positivity) (discriminant_nonneg q E m R)
    have hdiff_pos : 0 < ((m + q * E) - discriminant q E m R) *
        ((m + q * E) + discriminant q E m R) := by
      linarith [show ((m + q * E) - discriminant q E m R) *
        ((m + q * E) + discriminant q E m R) = (m + q * E) ^ 2 - discriminant q E m R ^ 2 by ring]
    exact sub_pos.mp (pos_of_mul_pos_left hdiff_pos hsum_pos.le)
  have hlam2_lt : eigenvalue2 c q E m R T < -c * T := by
    rw [eigenvalue2_def]
    nlinarith
  have hlam1_le : eigenvalue1 c q E m R T ≤ eigenvalue2 c q E m R T :=
    eigenvalue1_le_eigenvalue2 c q E m R T hT.le
  have he2_lt : Real.exp (eigenvalue2 c q E m R T) < Real.exp (-c * T) :=
    Real.exp_lt_exp.mpr hlam2_lt
  have he1_le : Real.exp (eigenvalue1 c q E m R T) ≤ Real.exp (eigenvalue2 c q E m R T) :=
    Real.exp_le_exp.mpr hlam1_le
  set w1 := (q ^ 2 * E ^ 2 - (m - discriminant q E m R) ^ 2) / (4 * m * discriminant q E m R)
  set w2 := ((m + discriminant q E m R) ^ 2 - q ^ 2 * E ^ 2) / (4 * m * discriminant q E m R)
  calc
    w1 * Real.exp (eigenvalue1 c q E m R T) + w2 * Real.exp (eigenvalue2 c q E m R T)
      ≤ w1 * Real.exp (eigenvalue2 c q E m R T) + w2 * Real.exp (eigenvalue2 c q E m R T) := by
          gcongr
    _ = (w1 + w2) * Real.exp (eigenvalue2 c q E m R T) := by ring
    _ = Real.exp (eigenvalue2 c q E m R T) := by rw [hsum, one_mul]
    _ < Real.exp (-c * T) := he2_lt

end Papers.arxiv_2601_20563
