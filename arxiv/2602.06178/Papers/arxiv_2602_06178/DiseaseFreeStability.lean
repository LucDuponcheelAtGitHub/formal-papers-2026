module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178 (v1), https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06178.EcologicalInvariant
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disease-Free Jacobians, Nonlinear Instability, and 5D Lyapunov Stability (`arXiv:2602.06178v1`)

This module formalizes the Jacobian linearizations, next-generation threshold matrices, nonlinear
trajectory instability, variation-of-constants host control, and full 5D Lyapunov stability of the
disease-free equilibria $E_1 = (1, 0, 0, 0, 0)$ and $E_2 = (1, 0, 1, 0, 1)$ in Section 3.2
(`\label{local stability}`, `\label{Stability}`) of Rocio Balderrama, Ignacio Ceresa Dussel, and
Constanza Sanchez de la Vega, *"Optimal Control Strategies for Epidemic Dynamics: Integrating
SIR-SI and Lotka--Volterra Models"*, `arXiv:2602.06178v1`:

## Main declarations

- `Papers.«arxiv-2602.06178».reorderedState`, `Papers.«arxiv-2602.06178».reorderedDimlessField`,
  `Papers.«arxiv-2602.06178».jacobianBarE1`, `Papers.«arxiv-2602.06178».jacobianBarE2`,
  `Papers.«arxiv-2602.06178».jacobianBarEe`,
  `Papers.«arxiv-2602.06178».hasFDerivAt_reorderedDimlessField`: reordered `(I_h, I_v, S_h, S_v, D)`
  dynamics and exact Fréchet derivatives at $\bar{E}_1$, $\bar{E}_2$, and $\bar{E}_e$.
- `Papers.«arxiv-2602.06178».ngmF`, `Papers.«arxiv-2602.06178».ngmV`,
  `Papers.«arxiv-2602.06178».ngmFSubV`, `Papers.«arxiv-2602.06178».blockJ4`,
  `Papers.«arxiv-2602.06178».ngmFSubV_isHurwitzStable_iff`: next-generation matrices and Hurwitz
  threshold $R_0 < 1$.
- `Papers.«arxiv-2602.06178».nonlinear_instability_eqOne`,
  `Papers.«arxiv-2602.06178».not_isLyapunovStable_eqOne`,
  `Papers.«arxiv-2602.06178».jacobianBarE2_exists_pos_eigenvalue`,
  `Papers.«arxiv-2602.06178».nonlinear_instability_eqTwo`,
  `Papers.«arxiv-2602.06178».not_isLyapunovStable_eqTwo_of_one_lt_R0`: linear and nonlinear ODE
  trajectory instability of $E_1$ (for all positive parameters) and of $E_2$ inside
  $\Omega^+_{k_0} \subseteq \mathbb{R}^5_+$ when $R_0 > 1$.
- `Papers.«arxiv-2602.06178».dimless_Sh_sub_one_eq`,
  `Papers.«arxiv-2602.06178».abs_Sh_sub_one_le_of_exp_decay_on_Icc`,
  `Papers.«arxiv-2602.06178».isLyapunovStable_eqTwo_of_R0_lt_one`,
  `Papers.«arxiv-2602.06178».isLyapunovStable_eqTwo_iff_of_R0_ne_one`: variation-of-constants
  formula for $S_h(t) - 1$, quadratic infective Lyapunov functional
  $V_{\mathrm{inf}}(I_h, I_v) = B_v I_h^2 + B_h I_v^2$, and full 5D Lyapunov stability of $E_2$
  when $R_0 < 1$.

## Source correspondence

- `SIRSILV.tex` (compiled lines 324--415, `arXiv:2602.06178v1`):
  - `\label{local stability}`: `jacobianBarE1_zero_and_one_eigenvalues`,
    `nonlinear_instability_eqOne`, `not_isLyapunovStable_eqOne`, `ngmFSubV_isHurwitzStable_iff`,
    `jacobianBarE2_exists_pos_eigenvalue`, `nonlinear_instability_eqTwo`,
    `not_isLyapunovStable_eqTwo_of_one_lt_R0`, `isLyapunovStable_eqTwo_of_R0_lt_one`,
    `isLyapunovStable_eqTwo_iff_of_R0_ne_one`.

-/

@[expose] public section

open Filter intervalIntegral Matrix MeasureTheory Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Reordered State `(I_h, I_v, S_h, S_v, D)` and Jacobian Matrices -/

section Jacobians

/-- Reorder state coordinates from `(S_h, I_h, S_v, I_v, D)` to `(I_h, I_v, S_h, S_v, D)`. -/
noncomputable def reorderedState (X : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  vec5 (X 1) (X 3) (X 0) (X 2) (X 4)

/-- Inverse coordinate permutation from `(I_h, I_v, S_h, S_v, D)` to `(S_h, I_h, S_v, I_v, D)`. -/
noncomputable def unreorderState (Y : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  vec5 (Y 2) (Y 0) (Y 3) (Y 1) (Y 4)

@[simp] theorem unreorderState_reorderedState (X : EuclideanSpace ℝ (Fin 5)) :
    unreorderState (reorderedState X) = X := by
  ext i; fin_cases i <;> rfl

@[simp] theorem reorderedState_unreorderState (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedState (unreorderState Y) = Y := by
  ext i; fin_cases i <;> rfl

/-- The dimensionless vector field `(3.3)` in reordered coordinates `(I_h, I_v, S_h, S_v, D)`. -/
noncomputable def reorderedDimlessField (p : DimlessParameters)
    (Y : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  reorderedState (dimlessField p (unreorderState Y))

@[simp] theorem reorderedDimlessField_0 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedDimlessField p Y 0 = p.B_h * Y 2 * Y 1 - (p.γ + p.μ_h) * Y 0 := rfl

@[simp] theorem reorderedDimlessField_1 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedDimlessField p Y 1 = p.B_v * Y 3 * Y 0 - Y 4 * Y 1 := rfl

@[simp] theorem reorderedDimlessField_2 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedDimlessField p Y 2 = p.μ_h * (1 - Y 2) - p.B_h * Y 2 * Y 1 := rfl

@[simp] theorem reorderedDimlessField_3 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedDimlessField p Y 3 = (Y 3 + Y 1) - p.B_v * Y 0 * Y 3 - Y 4 * Y 3 := by
  simp only [reorderedDimlessField, reorderedState, unreorderState, vec5_1, vec5_2,
    vec5_3, vec5_4, dimlessField_2]
  ring

@[simp] theorem reorderedDimlessField_4 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    reorderedDimlessField p Y 4 = (Y 3 + Y 1 - 1) * p.μ_D * Y 4 := by
  simp only [reorderedDimlessField, reorderedState, unreorderState, vec5_2,
    vec5_3, vec5_4, dimlessField_4]
  ring

/-- Reordered trivial disease-free equilibrium `Ē₁ = (0, 0, 1, 0, 0)`. -/
noncomputable def barE1 : EuclideanSpace ℝ (Fin 5) := reorderedState eqOne

/-- Reordered non-trivial disease-free equilibrium `Ē₂ = (0, 0, 1, 1, 1)`. -/
noncomputable def barE2 : EuclideanSpace ℝ (Fin 5) := reorderedState eqTwo

/-- Reordered endemic equilibrium `Ēₑ = (I_h*, I_v*, S_h*, S_v*, 1)`. -/
noncomputable def barEe (p : DimlessParameters) : EuclideanSpace ℝ (Fin 5) :=
  reorderedState (eqEndemic p)

/-- General `5 × 5` Jacobian matrix of `reorderedDimlessField p` at
`Y = (I_h, I_v, S_h, S_v, D)`. -/
noncomputable def reorderedJacobian (p : DimlessParameters)
    (Y : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h * Y 2
    | 0, 2 => p.B_h * Y 1
    | 1, 0 => p.B_v * Y 3
    | 1, 1 => -Y 4
    | 1, 3 => p.B_v * Y 0
    | 1, 4 => -Y 1
    | 2, 1 => -p.B_h * Y 2
    | 2, 2 => -p.μ_h - p.B_h * Y 1
    | 3, 0 => -p.B_v * Y 3
    | 3, 1 => 1
    | 3, 3 => 1 - p.B_v * Y 0 - Y 4
    | 3, 4 => -Y 3
    | 4, 1 => p.μ_D * Y 4
    | 4, 3 => p.μ_D * Y 4
    | 4, 4 => (Y 3 + Y 1 - 1) * p.μ_D
    | _, _ => 0

/-- The `5 × 5` Jacobian matrix `DF(Ē₁)` displayed in Section 3.2 of the paper. -/
def jacobianBarE1 (p : DimlessParameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h
    | 2, 1 => -p.B_h
    | 2, 2 => -p.μ_h
    | 3, 1 => 1
    | 3, 3 => 1
    | 4, 4 => -p.μ_D
    | _, _ => 0

/-- The `5 × 5` Jacobian matrix `DF(Ē₂)` displayed in Section 3.2 of the paper. -/
def jacobianBarE2 (p : DimlessParameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h
    | 1, 0 => p.B_v
    | 1, 1 => -1
    | 2, 1 => -p.B_h
    | 2, 2 => -p.μ_h
    | 3, 0 => -p.B_v
    | 3, 1 => 1
    | 3, 4 => -1
    | 4, 1 => p.μ_D
    | 4, 3 => p.μ_D
    | _, _ => 0

/-- The `5 × 5` Jacobian matrix `DF(Ēₑ)` displayed in Section 3.2 of the paper. -/
noncomputable def jacobianBarEe (p : DimlessParameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h * eqEndemic p 0
    | 0, 2 => p.B_h * eqEndemic p 3
    | 1, 0 => p.B_v * eqEndemic p 2
    | 1, 1 => -1
    | 1, 3 => p.B_v * eqEndemic p 1
    | 1, 4 => -eqEndemic p 3
    | 2, 1 => -p.B_h * eqEndemic p 0
    | 2, 2 => -p.μ_h - p.B_h * eqEndemic p 3
    | 3, 0 => -p.B_v * eqEndemic p 2
    | 3, 1 => 1
    | 3, 3 => -p.B_v * eqEndemic p 1
    | 3, 4 => -eqEndemic p 2
    | 4, 1 => p.μ_D
    | 4, 3 => p.μ_D
    | _, _ => 0

/-- Entrywise characterization of `jacobianBarEe p`. -/
theorem jacobianBarEe_apply (p : DimlessParameters) (i j : Fin 5) :
    jacobianBarEe p i j =
      match i, j with
      | 0, 0 => -(p.γ + p.μ_h)
      | 0, 1 => p.B_h * eqEndemic p 0
      | 0, 2 => p.B_h * eqEndemic p 3
      | 1, 0 => p.B_v * eqEndemic p 2
      | 1, 1 => -1
      | 1, 3 => p.B_v * eqEndemic p 1
      | 1, 4 => -eqEndemic p 3
      | 2, 1 => -p.B_h * eqEndemic p 0
      | 2, 2 => -p.μ_h - p.B_h * eqEndemic p 3
      | 3, 0 => -p.B_v * eqEndemic p 2
      | 3, 1 => 1
      | 3, 3 => -p.B_v * eqEndemic p 1
      | 3, 4 => -eqEndemic p 2
      | 4, 1 => p.μ_D
      | 4, 3 => p.μ_D
      | _, _ => 0 := rfl

theorem reorderedJacobian_barE1 (p : DimlessParameters) :
    reorderedJacobian p barE1 = jacobianBarE1 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reorderedJacobian, jacobianBarE1, barE1, reorderedState]

theorem reorderedJacobian_barE2 (p : DimlessParameters) :
    reorderedJacobian p barE2 = jacobianBarE2 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reorderedJacobian, jacobianBarE2, barE2, reorderedState]

theorem reorderedJacobian_barEe {p : DimlessParameters} (hp : p.IsPositive) :
    reorderedJacobian p (barEe p) = jacobianBarEe p := by
  have hsum := eqEndemic_sv_add_iv hp
  simp only [eqEndemic_2, eqEndemic_3] at hsum
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [reorderedJacobian, jacobianBarEe, barEe, reorderedState, Matrix.of_apply,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, eqEndemic_0, eqEndemic_1, eqEndemic_2, eqEndemic_3,
      eqEndemic_4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | ring1 | (rw [hsum]; ring)

private lemma toEuclideanLin_clm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap v i = ∑ j : Fin n, M i j * v j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Exact Fréchet derivative of `reorderedDimlessField p` at every point `Y ∈ ℝ⁵`. -/
theorem hasFDerivAt_reorderedDimlessField (p : DimlessParameters)
    (Y : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (reorderedDimlessField p)
      (Matrix.toEuclideanLin (reorderedJacobian p Y)).toContinuousLinearMap Y := by
  let pr (k : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hd (k : Fin 5) : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z k) (pr k) Y :=
    (pr k).hasFDerivAt
  let d0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (p.B_h * Y 1) • pr 2 + (p.B_h * Y 2) • pr 1 - (p.γ + p.μ_h) • pr 0
  let d1 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (p.B_v * Y 0) • pr 3 + (p.B_v * Y 3) • pr 0 - (Y 1 • pr 4 + Y 4 • pr 1)
  let d2 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (-p.μ_h) • pr 2 - ((p.B_h * Y 1) • pr 2 + (p.B_h * Y 2) • pr 1)
  let d3 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (pr 3 + pr 1) - ((p.B_v * Y 3) • pr 0 + (p.B_v * Y 0) • pr 3) -
      (Y 3 • pr 4 + Y 4 • pr 3)
  let d4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (p.μ_D * Y 4) • (pr 3 + pr 1) + ((Y 3 + Y 1 - 1) * p.μ_D) • pr 4
  have hc0 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ reorderedDimlessField p Z 0) d0 Y := by
    simp only [reorderedDimlessField_0]
    have hmul := ((hd 2).const_mul p.B_h).mul (hd 1)
    have hlin := (hd 0).const_mul (p.γ + p.μ_h)
    refine (hmul.sub hlin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d0, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]
    ring
  have hc1 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ reorderedDimlessField p Z 1) d1 Y := by
    simp only [reorderedDimlessField_1]
    have h1 := ((hd 3).const_mul p.B_v).mul (hd 0)
    have h2 := (hd 4).mul (hd 1)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d1, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]
    ring
  have hc2 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ reorderedDimlessField p Z 2) d2 Y := by
    simp only [reorderedDimlessField_2]
    have h1 := ((hasFDerivAt_const (1 : ℝ) Y).sub (hd 2)).const_mul p.μ_h
    have h2 := ((hd 2).const_mul p.B_h).mul (hd 1)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d2, add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul, pr]
    ring
  have hc3 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ reorderedDimlessField p Z 3) d3 Y := by
    simp only [reorderedDimlessField_3]
    have h1 := (hd 3).add (hd 1)
    have h2 := ((hd 3).const_mul p.B_v).mul (hd 0)
    have h3 := (hd 4).mul (hd 3)
    have hfn : (((fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z 3) + (fun Z ↦ Z 1)) -
        ((fun y : EuclideanSpace ℝ (Fin 5) ↦ p.B_v * y 3) * (fun Z ↦ Z 0))) -
        ((fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z 4) * (fun Z ↦ Z 3)) =
        fun Z ↦ Z 3 + Z 1 - p.B_v * Z 0 * Z 3 - Z 4 * Z 3 := by
      ext Z; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
    rw [← hfn]
    refine ((h1.sub h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d3, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]
    ring
  have hc4 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ reorderedDimlessField p Z 4) d4 Y := by
    simp only [reorderedDimlessField_4]
    have h1 := (((hd 3).add (hd 1)).mul_const p.μ_D).mul (hd 4)
    have h2 := (hd 4).const_mul p.μ_D
    have hfn : ((fun y : EuclideanSpace ℝ (Fin 5) ↦
          ((fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z 3) +
            (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z 1)) y * p.μ_D) *
          (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z 4)) -
        (fun y : EuclideanSpace ℝ (Fin 5) ↦ p.μ_D * y 4) =
        fun Z ↦ (Z 3 + Z 1 - 1) * p.μ_D * Z 4 := by
      ext Z; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring
    rw [← hfn]
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d4, add_apply, sub_apply, Pi.add_apply, smul_apply, smul_eq_mul, pr]
    ring
  let rowCLM : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := ![d0, d1, d2, d3, d4]
  have hpi : HasFDerivAt
      (fun Z : EuclideanSpace ℝ (Fin 5) ↦ fun i : Fin 5 ↦ reorderedDimlessField p Z i)
      (ContinuousLinearMap.pi rowCLM) Y := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
  refine (e.hasFDerivAt.comp Y hpi).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  rw [toEuclideanLin_clm_apply]
  fin_cases i <;>
    simp [e, rowCLM, d0, d1, d2, d3, d4, pr, reorderedJacobian, Fin.sum_univ_five] <;>
    ring

/-- Fréchet derivative of `reorderedDimlessField p` at `barE1`. -/
theorem hasFDerivAt_reorderedDimlessField_barE1 (p : DimlessParameters) :
    HasFDerivAt (reorderedDimlessField p)
      (Matrix.toEuclideanLin (jacobianBarE1 p)).toContinuousLinearMap barE1 := by
  rw [← reorderedJacobian_barE1]; exact hasFDerivAt_reorderedDimlessField p barE1

/-- Fréchet derivative of `reorderedDimlessField p` at `barE2`. -/
theorem hasFDerivAt_reorderedDimlessField_barE2 (p : DimlessParameters) :
    HasFDerivAt (reorderedDimlessField p)
      (Matrix.toEuclideanLin (jacobianBarE2 p)).toContinuousLinearMap barE2 := by
  rw [← reorderedJacobian_barE2]; exact hasFDerivAt_reorderedDimlessField p barE2

/-- Fréchet derivative of `reorderedDimlessField p` at `barEe p`. -/
theorem hasFDerivAt_reorderedDimlessField_barEe {p : DimlessParameters} (hp : p.IsPositive) :
    HasFDerivAt (reorderedDimlessField p)
      (Matrix.toEuclideanLin (jacobianBarEe p)).toContinuousLinearMap (barEe p) := by
  rw [← reorderedJacobian_barEe hp]; exact hasFDerivAt_reorderedDimlessField p (barEe p)

end Jacobians

/-! ## 2. Next-Generation Matrices and Nonlinear Instability of `E₁` and `E₂` -/

section NextGenerationAndInstability

/-- Next-generation transmission matrix `F`. -/
def ngmF (p : DimlessParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 1 => p.B_h
    | 1, 0 => p.B_v
    | _, _ => 0

/-- Next-generation transition matrix `V`. -/
def ngmV (p : DimlessParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => p.γ + p.μ_h
    | 1, 1 => 1
    | _, _ => 0

/-- Inverse of the transition matrix `V⁻¹ = diag((γ + μ_h)⁻¹, 1)`. -/
noncomputable def ngmVInv (p : DimlessParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (p.γ + p.μ_h)⁻¹
    | 1, 1 => 1
    | _, _ => 0

/-- Next-generation difference matrix `F - V`. -/
def ngmFSubV (p : DimlessParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h
    | 1, 0 => p.B_v
    | 1, 1 => -1

/-- Non-infective `3 × 3` diagonal block `J₄` of `DF(Ē₂)`. -/
def blockJ4 (p : DimlessParameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -p.μ_h
    | 1, 2 => -1
    | 2, 1 => p.μ_D
    | _, _ => 0

theorem ngmF_sub_ngmV_eq (p : DimlessParameters) : ngmF p - ngmV p = ngmFSubV p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ngmF, ngmV, ngmFSubV]

theorem ngmV_mul_ngmVInv {p : DimlessParameters} (hp : p.IsPositive) :
    ngmV p * ngmVInv p = 1 := by
  have hgm := hp.gamma_add_mu_h_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmV, ngmVInv, Matrix.mul_apply, Fin.sum_univ_two, hgm]

/-- `(F V⁻¹)² = R₀² I₂` (`R₀ = ρ(F V⁻¹)`). -/
theorem ngmF_mul_ngmVInv_sq {p : DimlessParameters} (hp : p.IsPositive) :
    (ngmF p * ngmVInv p) ^ 2 = (basicReproNumber p ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sq, basicReproNumber_sq hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmF, ngmVInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- `DF(Ē₁)` has eigenvalues `0` and `1` (hence is non-hyperbolic and linearly unstable). -/
theorem jacobianBarE1_zero_and_one_eigenvalues {p : DimlessParameters} (hp : p.IsPositive) :
    (∃ v₀ : EuclideanSpace ℝ (Fin 5), v₀ ≠ 0 ∧
      (Matrix.toEuclideanLin (jacobianBarE1 p)).toContinuousLinearMap v₀ = 0) ∧
    (∃ v₁ : EuclideanSpace ℝ (Fin 5), v₁ ≠ 0 ∧
      (Matrix.toEuclideanLin (jacobianBarE1 p)).toContinuousLinearMap v₁ = (1 : ℝ) • v₁) := by
  have hgm := hp.gamma_add_mu_h_pos.ne'
  have hμh := hp.1.ne'
  refine ⟨⟨vec5 (p.B_h / (p.γ + p.μ_h)) 1 (-p.B_h / p.μ_h) (-1) 0, ?_, ?_⟩,
    ⟨vec5 0 0 0 1 0, ?_, ?_⟩⟩
  · intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 1
    simp at this
  · ext i
    rw [toEuclideanLin_clm_apply]
    fin_cases i <;>
      simp [jacobianBarE1, Fin.sum_univ_five] <;>
      field_simp <;> ring
  · intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 3
    simp at this
  · ext i
    rw [toEuclideanLin_clm_apply]
    fin_cases i <;>
      simp [jacobianBarE1, Fin.sum_univ_five]

/-- Nonlinear trajectory instability of `E₁ = (1, 0, 0, 0, 0)` in `ℝ⁵₊`: arbitrarily small
perturbations `(1, 0, δ, 0, 0) ∈ ℝ⁵₊` grow exponentially to distance `≥ 1` from `E₁`. -/
theorem nonlinear_instability_eqOne {p : DimlessParameters} (hp : p.IsPositive)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ ∈ ODE.nonnegOrthant (Fin 5), ‖X₀ - eqOne‖ ≤ δ ∧
      ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
        ∃ t ∈ Ici 0, 1 ≤ ‖X t - eqOne‖ := by
  let X₀ := vec5 1 0 δ 0 0
  have hX0_nn : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    vec5_mem_nonnegOrthant_iff.mpr ⟨zero_le_one, le_rfl, hδ.le, le_rfl, le_rfl⟩
  have hnorm0 : ‖X₀ - eqOne‖ ≤ δ := by
    rw [← sq_le_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_five, X₀]
  obtain ⟨X, hX, _⟩ := existsUnique_globalForwardODESol_dimlessField hp hX0_nn
  have hX0_eq : X 0 = X₀ := hX.apply_zero
  have hX' : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X := hX0_eq ▸ hX
  have hX0'_nn : X 0 ∈ ODE.nonnegOrthant (Fin 5) := hX0_eq ▸ hX0_nn
  let T := max 0 (Real.log (2 / δ))
  have hT_nn : 0 ≤ T := le_max_left _ _
  refine ⟨X₀, hX0_nn, hnorm0, X, hX, T, hT_nn, ?_⟩
  have hD_all : ∀ s ∈ Icc 0 T, X s 4 = 0 := by
    intro s hs
    rw [dimless_D_eq_init_mul_exp_Ici hX' s hs.1]
    simp [hX0_eq, X₀]
  have hNv_T : X T 2 + X T 3 = δ * Real.exp T := by
    rw [dimless_Nv_eq_init_mul_exp hT_nn (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) T ⟨hT_nn, le_rfl⟩]
    have hint : (∫ s in (0 : ℝ)..T, (1 - X s 4)) = T := by
      have hcongr : ∀ s ∈ uIcc (0 : ℝ) T, 1 - X s 4 = 1 := fun s hs ↦ by
        rw [uIcc_of_le hT_nn] at hs; rw [hD_all s hs, sub_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_one]
    simp [hX0_eq, X₀, hint]
  have hexp_ge : 2 / δ ≤ Real.exp T := by
    have hlog : Real.log (2 / δ) ≤ T := le_max_right _ _
    calc 2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
  have hNv_ge : 2 ≤ X T 2 + X T 3 := by
    rw [hNv_T]
    have := mul_le_mul_of_nonneg_left hexp_ge hδ.le
    have hcancel : δ * (2 / δ) = 2 := by field_simp
    linarith
  have hnn_T := dimlessSol_mem_nonnegOrthant_on_Ici hp hX' hX0'_nn T hT_nn
  have hmax_coord : 1 ≤ X T 2 ∨ 1 ≤ X T 3 := by
    by_cases h2 : 1 ≤ X T 2
    · exact Or.inl h2
    · refine Or.inr ?_
      push Not at h2
      by_contra h3
      push Not at h3
      have hsum_le : (2 : ℝ) ≤ (1 : ℝ) + 1 := hNv_ge.trans (add_le_add h2.le h3.le)
      linarith
  rcases hmax_coord with h2 | h3
  · have hcoord : |(X T - eqOne) 2| ≤ ‖X T - eqOne‖ := PiLp.norm_apply_le (X T - eqOne) 2
    have hval : (X T - eqOne) 2 = X T 2 := by simp
    rw [hval, abs_of_nonneg (hnn_T 2)] at hcoord
    exact h2.trans hcoord
  · have hcoord : |(X T - eqOne) 3| ≤ ‖X T - eqOne‖ := PiLp.norm_apply_le (X T - eqOne) 3
    have hval : (X T - eqOne) 3 = X T 3 := by simp
    rw [hval, abs_of_nonneg (hnn_T 3)] at hcoord
    exact h3.trans hcoord

/-- The trivial disease-free equilibrium `E₁` is not Lyapunov stable (`\label{local stability}`). -/
theorem not_isLyapunovStable_eqOne {p : DimlessParameters} (hp : p.IsPositive) :
    ¬ ODE.IsLyapunovStable (dimlessField p) eqOne := by
  intro hstab
  obtain ⟨δ, hδ, hnorm⟩ := hstab.norm_lt_of_global (ε := 1) zero_lt_one
  obtain ⟨X₀, _, hX0_le, X, hX, t, ht, hge⟩ := nonlinear_instability_eqOne hp (half_pos hδ)
  have hX0_lt : ‖X 0 - eqOne‖ < δ := by
    rw [hX.apply_zero]
    exact hX0_le.trans_lt (half_lt_self hδ)
  exact not_le_of_gt (hnorm X (hX.apply_zero ▸ hX) hX0_lt t ht) hge

/-- `F - V` (`ngmFSubV p`) is Hurwitz stable if and only if `R₀ < 1`. -/
theorem ngmFSubV_isHurwitzStable_iff {p : DimlessParameters} (hp : p.IsPositive) :
    (ngmFSubV p).IsHurwitzStable ↔ basicReproNumber p < 1 := by
  have hR0_iff : basicReproNumber p < 1 ↔ p.B_h * p.B_v < p.γ + p.μ_h := by
    rw [lt_iff_not_ge, ← condicionEE_iff_one_le_basicReproNumber hp, not_le]
  rw [Matrix.isHurwitzStable_fin_two_iff, hR0_iff]
  have htr : (ngmFSubV p).trace < 0 := by
    simp [Matrix.trace_fin_two, ngmFSubV]
    linarith [hp.gamma_add_mu_h_pos]
  have hdet : (ngmFSubV p).det = (p.γ + p.μ_h) - p.B_h * p.B_v := by
    simp [Matrix.det_fin_two, ngmFSubV]
  rw [hdet]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨htr, by linarith⟩⟩

/-- When `R₀ > 1`, `DF(Ē₂)` (`jacobianBarE2 p`) has a strictly positive real eigenvalue. -/
theorem jacobianBarE2_exists_pos_eigenvalue {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    ∃ (lam : ℝ) (v : EuclideanSpace ℝ (Fin 5)),
      0 < lam ∧ v ≠ 0 ∧
      (Matrix.toEuclideanLin (jacobianBarE2 p)).toContinuousLinearMap v = lam • v := by
  have hcond : p.γ + p.μ_h < p.B_h * p.B_v :=
    (strict_condicionEE_iff_one_lt_basicReproNumber hp).mpr hR0
  obtain ⟨hμh, _, hBh, hBv, hμD⟩ := hp
  let b := p.γ + p.μ_h + 1
  let disc := b ^ 2 + 4 * (p.B_h * p.B_v - (p.γ + p.μ_h))
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hdisc_gt : b ^ 2 < disc := by dsimp [disc]; linarith
  have hdisc_pos : 0 < disc := lt_trans (sq_pos_of_pos hb_pos) hdisc_gt
  let lam := (-b + Real.sqrt disc) / 2
  have hlam_pos : 0 < lam := by
    have hsqrt_gt : b < Real.sqrt disc := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_pos.le).symm
        _ < Real.sqrt disc := Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
    dsimp [lam]; linarith
  have hchar : lam ^ 2 + b * lam - (p.B_h * p.B_v - (p.γ + p.μ_h)) = 0 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    dsimp [lam, disc] at hsq ⊢
    linear_combination (1 / 4 : ℝ) * hsq
  let w₁ := lam + p.γ + p.μ_h
  let w₀ := p.B_h
  let v₂ := -(p.B_h * w₁) / (p.μ_h + lam)
  let v₃ := (lam * (w₁ - p.B_v * w₀) - p.μ_D * w₁) / (lam ^ 2 + p.μ_D)
  let v₄ := p.μ_D * (w₁ + v₃) / lam
  refine ⟨lam, vec5 w₀ w₁ v₂ v₃ v₄, hlam_pos, ?_, ?_⟩
  · intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [vec5_0, WithLp.ofLp_zero, Pi.zero_apply, w₀] at hcoord
    exact hBh.ne' hcoord
  · have hμh_lam : p.μ_h + lam ≠ 0 := by linarith
    have hlam2_μD : lam ^ 2 + p.μ_D ≠ 0 := by positivity
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    ext i
    rw [toEuclideanLin_clm_apply]
    fin_cases i
    · simp [jacobianBarE2, Fin.sum_univ_five, w₀, w₁]
      ring
    · simp [jacobianBarE2, Fin.sum_univ_five, w₀, w₁]
      dsimp [b] at hchar
      linear_combination -hchar
    · simp [jacobianBarE2, Fin.sum_univ_five, v₂]
      field_simp; ring
    · simp [jacobianBarE2, Fin.sum_univ_five, v₄, v₃]
      field_simp
      ring
    · simp [jacobianBarE2, Fin.sum_univ_five, v₄]
      field_simp

/-- The non-infective `3 × 3` diagonal block `J₄` of `DF(Ē₂)` has characteristic polynomial
`(X + C μ_h) * (X ^ 2 + C μ_D)` and is not Hurwitz stable. -/
theorem blockJ4_charpoly_and_not_isHurwitzStable (p : DimlessParameters) :
    (blockJ4 p).charpoly = (X + C p.μ_h) * (X ^ 2 + C p.μ_D) ∧
    ¬ (blockJ4 p).IsHurwitzStable := by
  have hchar : (blockJ4 p).charpoly = (X + C p.μ_h) * (X ^ 2 + C p.μ_D) := by
    rw [Matrix.charpoly_fin_three_eq]
    simp only [Matrix.trace_fin_three, Matrix.det_fin_three, blockJ4, Matrix.of_apply,
      map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    ring
  refine ⟨hchar, ?_⟩
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly (a₁ := p.μ_h) (a₂ := p.μ_D)
    (a₃ := p.μ_h * p.μ_D) (by rw [hchar]; simp only [map_mul]; ring)]
  rintro ⟨_, _, _, hprod⟩
  linarith

/-- `eqTwo = (1, 0, 1, 0, 1)` belongs to `omegaPlus μ_D k₀` whenever `k₀ ≤ -(μ_D + 1)`. -/
theorem eqTwo_mem_omegaPlus {μ_D k₀ : ℝ} (hk₀ : k₀ ≤ -(μ_D + 1)) :
    eqTwo ∈ omegaPlus μ_D k₀ := by
  refine ⟨eqTwo_mem_nonnegOrthant, by simp, by simp, by simp, ?_⟩
  have hval : lvEnergy μ_D (eqTwo 2 + eqTwo 3) (eqTwo 4) = -(μ_D + 1) := by
    rw [lvEnergy_def, lvScalarPot_def, lvScalarPot_def]
    simp only [eqTwo_2, eqTwo_3, eqTwo_4, add_zero, Real.log_one]
    ring
  linarith

/-- Pointwise exponential growth inequality along `dimlessField p` near `eqTwo` when `R₀ > 1`. -/
private lemma exists_instability_linear_growth {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    ∃ ε₀ w₁ w₂ μ : ℝ, 0 < ε₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < μ ∧
      ∀ Y : EuclideanSpace ℝ (Fin 5), Y ∈ ODE.nonnegOrthant (Fin 5) → ‖Y - eqTwo‖ ≤ ε₀ →
        μ * (w₁ * Y 1 + w₂ * Y 3) ≤ w₁ * dimlessField p Y 1 + w₂ * dimlessField p Y 3 := by
  have hcond : p.γ + p.μ_h < p.B_h * p.B_v :=
    (strict_condicionEE_iff_one_lt_basicReproNumber hp).mpr hR0
  have hgm : 0 < p.γ + p.μ_h := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, _⟩ := hp
  let Δ : ℝ := p.B_h * p.B_v - (p.γ + p.μ_h)
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let denom : ℝ := 2 * (3 * p.B_h * p.B_v + (p.γ + p.μ_h))
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let ε₀ : ℝ := min (1 / 2) (Δ / denom)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (div_pos hΔ hdenom)
  have hε₀_denom : ε₀ * denom ≤ Δ := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  let w₁ : ℝ := 2 * p.B_v
  let w₂ : ℝ := p.B_h * p.B_v + (p.γ + p.μ_h)
  have hw₁ : 0 < w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 < w₂ := by dsimp [w₂]; positivity
  let μ : ℝ := min (Δ / 4) ((Δ / 2) / w₂)
  have hμ : 0 < μ := lt_min (by positivity) (div_pos (by positivity) hw₂)
  refine ⟨ε₀, w₁, w₂, μ, hε₀, hw₁, hw₂, hμ, fun Y hY_nn hY ↦ ?_⟩
  have h0 : 1 - ε₀ ≤ Y 0 := by
    have hc := (PiLp.norm_apply_le (Y - eqTwo) 0).trans hY
    rw [PiLp.sub_apply, eqTwo_0] at hc; linarith [(abs_le.mp hc).1]
  have h2 : 1 - ε₀ ≤ Y 2 := by
    have hc := (PiLp.norm_apply_le (Y - eqTwo) 2).trans hY
    rw [PiLp.sub_apply, eqTwo_2] at hc; linarith [(abs_le.mp hc).1]
  have h4 : Y 4 ≤ 1 + ε₀ := by
    have hc := (PiLp.norm_apply_le (Y - eqTwo) 4).trans hY
    rw [PiLp.sub_apply, eqTwo_4] at hc; linarith [(abs_le.mp hc).2]
  have hs1_nn : 0 ≤ Y 1 := hY_nn 1
  have hs3_nn : 0 ≤ Y 3 := hY_nn 3
  rw [dimlessField_1, dimlessField_3]
  have hp1 : w₁ * (p.B_h * (1 - ε₀) * Y 3) ≤ w₁ * (p.B_h * Y 0 * Y 3) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hBh.le) hs3_nn) hw₁.le
  have hp2 : w₂ * (p.B_v * (1 - ε₀) * Y 1) ≤ w₂ * (p.B_v * Y 2 * Y 1) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hBv.le) hs1_nn) hw₂.le
  have hp4 : -(w₂ * ((1 + ε₀) * Y 3)) ≤ -(w₂ * (Y 4 * Y 3)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hs3_nn) hw₂.le)
  have hc1 : μ * w₁ ≤ w₂ * p.B_v * (1 - ε₀) - w₁ * (p.γ + p.μ_h) := by
    have hμ1 : μ ≤ Δ / 4 := min_le_left _ _
    have hε_part : ε₀ * (p.B_h * p.B_v + (p.γ + p.μ_h)) ≤ Δ / 2 := by
      dsimp [denom] at hε₀_denom; nlinarith [mul_pos hBh hBv, hgm, hε₀]
    dsimp [w₁, w₂, Δ] at hε_part ⊢; nlinarith
  have hc3 : μ * w₂ ≤ w₁ * p.B_h * (1 - ε₀) - w₂ * (1 + ε₀) := by
    have hμ2 : μ * w₂ ≤ Δ / 2 := (le_div_iff₀ hw₂).mp (min_le_right _ _)
    dsimp [w₁, w₂, Δ, denom] at hε₀_denom hμ2 ⊢; linarith
  have hcomb1 := mul_le_mul_of_nonneg_right hc1 hs1_nn
  have hcomb3 := mul_le_mul_of_nonneg_right hc3 hs3_nn
  linarith

/-- Nonlinear ODE trajectory instability of `E₂ = (1, 0, 1, 0, 1)` inside `Ω⁺_{k₀} ⊆ ℝ⁵₊`
whenever `R₀ > 1` (`\label{local stability}`): there exists an exit radius `ε₀ > 0` such that for
every `δ > 0` and every `k₀ ≤ -(p.μ_D + 1)`, some initial condition `X₀ ∈ omegaPlus p.μ_D k₀` with
`‖X₀ - eqTwo‖ < δ` generates a global forward trajectory escaping to `ε₀ ≤ ‖X t - eqTwo‖`. -/
theorem nonlinear_instability_eqTwo {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    ∃ ε₀ > 0, ∀ {δ k₀ : ℝ}, 0 < δ → k₀ ≤ -(p.μ_D + 1) →
      ∃ X₀ ∈ omegaPlus p.μ_D k₀, ‖X₀ - eqTwo‖ < δ ∧
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
          ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
          ∃ t ∈ Ici 0, ε₀ ≤ ‖X t - eqTwo‖ := by
  obtain ⟨ε₀, w₁, w₂, μ, hε₀, hw₁, hw₂, hμ, hgrowth⟩ := exists_instability_linear_growth hp hR0
  refine ⟨ε₀, hε₀, fun {δ k₀} hδ hk₀ ↦ ?_⟩
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  let X₀ : EuclideanSpace ℝ (Fin 5) := vec5 1 0 (1 - η) η 1
  have hX0_nn : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    vec5_mem_nonnegOrthant_iff.mpr ⟨zero_le_one, le_rfl, by linarith, hη_pos.le, zero_le_one⟩
  have hX0_om : X₀ ∈ omegaPlus p.μ_D k₀ := by
    refine ⟨hX0_nn, by simp [X₀], by simp [X₀], by simp [X₀], ?_⟩
    have hE : lvEnergy p.μ_D (X₀ 2 + X₀ 3) (X₀ 4) = -(p.μ_D + 1) := by
      rw [lvEnergy_def, lvScalarPot_def, lvScalarPot_def]
      simp only [X₀, vec5_2, vec5_3, vec5_4, sub_add_cancel, Real.log_one]
      ring
    linarith
  have hX0_norm : ‖X₀ - eqTwo‖ < δ := by
    have hsq : ‖X₀ - eqTwo‖ ^ 2 < (2 * η) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_five, PiLp.sub_apply, X₀, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
        eqTwo_0, eqTwo_1, eqTwo_2, eqTwo_3, eqTwo_4]
      nlinarith [sq_pos_of_pos hη_pos]
    have hlt2η : ‖X₀ - eqTwo‖ < 2 * η := by nlinarith [norm_nonneg (X₀ - eqTwo), hη_pos]
    linarith [min_le_left (δ / 3) (1 / 2)]
  obtain ⟨X, hX, hX_nn, _⟩ := existsUnique_globalForwardODESol_dimlessField hp hX0_nn
  refine ⟨X₀, hX0_om, hX0_norm, X, hX, ?_⟩
  by_contra hstay
  push Not at hstay
  let L : ℝ → ℝ := fun t ↦ w₁ * X t 1 + w₂ * X t 3
  have hL0 : L 0 = w₂ * η := by dsimp [L]; rw [hX.apply_zero]; simp [X₀]
  have hL0_pos : 0 < L 0 := by rw [hL0]; positivity
  have hL_ub : ∀ t ∈ Ici 0, L t ≤ (w₁ + w₂) * ε₀ := by
    intro t ht
    have hlt := hstay t ht
    have h1 : X t 1 ≤ ε₀ := by
      simpa [abs_of_nonneg (hX_nn t ht 1)] using (PiLp.norm_apply_le (X t - eqTwo) 1).trans hlt.le
    have h3 : X t 3 ≤ ε₀ := by
      simpa [abs_of_nonneg (hX_nn t ht 3)] using (PiLp.norm_apply_le (X t - eqTwo) 3).trans hlt.le
    dsimp [L]; nlinarith
  have hL_deriv : ∀ s ∈ Ioi 0, HasDerivAt L
      (w₁ * dimlessField p (X s) 1 + w₂ * dimlessField p (X s) 3) s ∧
      μ * L s ≤ w₁ * dimlessField p (X s) 1 + w₂ * dimlessField p (X s) 3 := by
    intro s hs
    have hd1 := (EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt hs)
    have hd3 := (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt hs)
    exact ⟨(hd1.const_mul w₁).add (hd3.const_mul w₂),
      hgrowth (X s) (hX_nn s hs.le) (hstay s hs.le).le⟩
  let T : ℝ := ((w₁ + w₂) * ε₀ / L 0 + 1) / μ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let g : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * L s
  have hc_coord (i : Fin 5) : ContinuousOn (fun s ↦ X s i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hX.continuousOn.mono Icc_subset_Ici_self)
  have hL_cont : ContinuousOn L (Icc 0 T) :=
    (continuousOn_const.mul (hc_coord 1)).add (continuousOn_const.mul (hc_coord 3))
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hL_cont
  have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 T)) := by
    rw [interior_Icc]
    intro s hs
    exact (((hasDerivAt_id s).const_mul (-μ)).exp.differentiableAt.mul
      (hL_deriv s hs.1).1.differentiableAt).differentiableWithinAt
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hg_cont hg_diff fun s hs ↦ ?_
    rw [interior_Icc] at hs
    obtain ⟨hdL, hineq⟩ := hL_deriv s hs.1
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-μ * r)) (-μ * Real.exp (-μ * s)) s :=
      ((Real.hasDerivAt_exp (-μ * s)).comp s ((hasDerivAt_id s).const_mul (-μ))).congr_deriv
        (by ring)
    have hdg : HasDerivAt g (-μ * Real.exp (-μ * s) * L s +
        Real.exp (-μ * s) * (w₁ * dimlessField p (X s) 1 + w₂ * dimlessField p (X s) 3)) s :=
      hd_exp.mul hdL
    rw [hdg.deriv]
    have hrew : -μ * Real.exp (-μ * s) * L s +
        Real.exp (-μ * s) * (w₁ * dimlessField p (X s) 1 + w₂ * dimlessField p (X s) 3) =
        Real.exp (-μ * s) *
          ((w₁ * dimlessField p (X s) 1 + w₂ * dimlessField p (X s) 3) - μ * L s) := by ring
    rw [hrew]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hineq)
  have hg_le : L 0 ≤ Real.exp (-μ * T) * L T := by
    simpa [g] using hg_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  have hLT_ge : L 0 * Real.exp (μ * T) ≤ L T := by
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (μ * T)).le
    calc L 0 * Real.exp (μ * T) ≤ (Real.exp (-μ * T) * L T) * Real.exp (μ * T) := hmul
      _ = L T * (Real.exp (-μ * T) * Real.exp (μ * T)) := by ring
      _ = L T := by rw [← Real.exp_add, show -μ * T + μ * T = 0 by ring, Real.exp_zero, mul_one]
  have hexp_T : (w₁ + w₂) * ε₀ + L 0 ≤ L 0 * Real.exp (μ * T) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ * T)) hL0_pos.le
    have hcalc : L 0 * (μ * T + 1) = (w₁ + w₂) * ε₀ + 2 * L 0 := by
      dsimp [T]
      field_simp [hμ.ne', hL0_pos.ne']
      ring
    linarith
  linarith [hL_ub T hT_pos.le]

/-- Nonlinear ODE trajectory instability of `E₂` in `ODE.nonnegOrthant (Fin 5)` when `R₀ > 1`. -/
theorem nonlinear_instability_eqTwo_nonnegOrthant {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    ∃ ε₀ > 0, ∀ {δ : ℝ}, 0 < δ →
      ∃ X₀ ∈ ODE.nonnegOrthant (Fin 5), ‖X₀ - eqTwo‖ < δ ∧
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
          ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
          ∃ t ∈ Ici 0, ε₀ ≤ ‖X t - eqTwo‖ := by
  obtain ⟨ε₀, hε₀, hexit⟩ := nonlinear_instability_eqTwo hp hR0
  refine ⟨ε₀, hε₀, fun {δ} hδ ↦ ?_⟩
  obtain ⟨X₀, hX0_om, hnorm, X, hX, hex⟩ := hexit hδ le_rfl
  exact ⟨X₀, hX0_om.1, hnorm, X, hX, hex⟩

/-- When `R₀ > 1`, `E₂` is not Lyapunov stable (`\label{local stability}`). -/
theorem not_isLyapunovStable_eqTwo_of_one_lt_R0 {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    ¬ ODE.IsLyapunovStable (dimlessField p) eqTwo := by
  intro hstab
  obtain ⟨ε₀, hε₀, hexit⟩ := nonlinear_instability_eqTwo hp hR0
  obtain ⟨δ, hδ, hnorm⟩ := hstab.norm_lt_of_global hε₀
  obtain ⟨X₀, _, hX0_lt, X, hX, t, ht, hge⟩ := hexit hδ le_rfl
  have hX0' : ‖X 0 - eqTwo‖ < δ := by rwa [hX.apply_zero]
  exact not_le_of_gt (hnorm X (hX.apply_zero ▸ hX) hX0' t ht) hge

end NextGenerationAndInstability

/-! ## 3. Variation of Constants for `S_h - 1` and Full 5D Lyapunov Stability of `E₂` -/

section VariationOfConstantsAndLocalStability

/-- Superlevel trapping of `lvEnergy μ_D` near `(N_v, D) = (1, 1)`: for every `ε ∈ (0, 1)`,
there exist `k₀ < -(μ_D + 1)` and `δ_LV > 0` such that `k₀ ≤ lvEnergy μ_D N_v D` traps both `N_v`
and `D` in `[1 - ε, 1 + ε]`, and `‖X - eqTwo‖ < δ_LV` guarantees membership in that superlevel. -/
theorem lvEnergy_superlevel_bounds {μ_D ε : ℝ} (hμD : 0 < μ_D)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ k₀ < -(μ_D + 1),
      (∀ {Nv D : ℝ}, 0 < Nv → 0 < D → k₀ ≤ lvEnergy μ_D Nv D →
        1 - ε ≤ Nv ∧ Nv ≤ 1 + ε ∧ 1 - ε ≤ D ∧ D ≤ 1 + ε) ∧
      ∃ δ_LV > 0, ∀ {X : EuclideanSpace ℝ (Fin 5)}, ‖X - eqTwo‖ < δ_LV →
        0 < X 2 + X 3 ∧ 0 < X 4 ∧ k₀ < lvEnergy μ_D (X 2 + X 3) (X 4) := by
  have ha_pos : 0 < 1 - ε := by linarith
  have hpot_one : lvScalarPot 1 = -1 := (lvScalarPot_eq_neg_one_iff zero_lt_one).mpr rfl
  have hpot_lo : lvScalarPot (1 - ε) < -1 := by
    rw [← hpot_one]
    exact lvScalarPot_strictMonoOn_Ioc ⟨ha_pos, by linarith⟩ ⟨zero_lt_one, le_rfl⟩ (by linarith)
  have hpot_hi : lvScalarPot (1 + ε) < -1 := by
    rw [← hpot_one]
    exact lvScalarPot_strictAntiOn_Ici le_rfl (by linarith : (1 : ℝ) ≤ 1 + ε)
      (by linarith : (1 : ℝ) < 1 + ε)
  let c₀ := max (lvScalarPot (1 - ε)) (lvScalarPot (1 + ε))
  have hc₀_lt : c₀ < -1 := max_lt hpot_lo hpot_hi
  let k₀ := max (μ_D * c₀ - 1) (-μ_D + c₀)
  have hk₀_lt : k₀ < -(μ_D + 1) := by
    refine max_lt ?_ (by linarith [hc₀_lt])
    have : μ_D * c₀ < -μ_D := by nlinarith [hc₀_lt, hμD]
    linarith
  have htrap : ∀ {Nv D : ℝ}, 0 < Nv → 0 < D → k₀ ≤ lvEnergy μ_D Nv D →
      1 - ε ≤ Nv ∧ Nv ≤ 1 + ε ∧ 1 - ε ≤ D ∧ D ≤ 1 + ε := by
    intro Nv D hNv hD hk
    have hpotNv := lvScalarPot_le_neg_one hNv
    have hpotD := lvScalarPot_le_neg_one hD
    have hcNv : c₀ ≤ lvScalarPot Nv := by
      have : μ_D * c₀ - 1 ≤ lvEnergy μ_D Nv D := (le_max_left _ _).trans hk
      rw [lvEnergy_def] at this; nlinarith
    have hcD : c₀ ≤ lvScalarPot D := by
      have : -μ_D + c₀ ≤ lvEnergy μ_D Nv D := (le_max_right _ _).trans hk
      rw [lvEnergy_def] at this; nlinarith
    have hlo_chk : ∀ {x : ℝ}, 0 < x → c₀ ≤ lvScalarPot x → 1 - ε ≤ x := by
      intro x hx hcx
      by_contra hlt; push Not at hlt
      have hstrict := lvScalarPot_strictMonoOn_Ioc ⟨hx, by linarith⟩ ⟨ha_pos, by linarith⟩ hlt
      have hmax : lvScalarPot (1 - ε) ≤ c₀ := le_max_left _ _
      linarith
    have hhi_chk : ∀ {x : ℝ}, c₀ ≤ lvScalarPot x → x ≤ 1 + ε := by
      intro x hcx
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
      have hx1 : (1 : ℝ) ≤ x := by linarith
      have hstrict := lvScalarPot_strictAntiOn_Ici h1 hx1 hgt
      have hmax : lvScalarPot (1 + ε) ≤ c₀ := le_max_right _ _
      linarith
    exact ⟨hlo_chk hNv hcNv, hhi_chk hcNv, hlo_chk hD hcD, hhi_chk hcD⟩
  have hc (i : Fin 5) : Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦ X i) :=
    (EuclideanSpace.proj i).continuous
  have hcont_E : ContinuousAt (fun X : EuclideanSpace ℝ (Fin 5) ↦
      lvEnergy μ_D (X 2 + X 3) (X 4)) eqTwo := by
    have h1 : ContinuousAt (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvScalarPot (X 2 + X 3)) eqTwo := by
      simp only [lvScalarPot_def]
      exact (((hc 2).add (hc 3)).continuousAt.log (show eqTwo 2 + eqTwo 3 ≠ 0 by simp)).sub
        ((hc 2).add (hc 3)).continuousAt
    have h2 : ContinuousAt (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvScalarPot (X 4)) eqTwo := by
      simp only [lvScalarPot_def]
      exact ((hc 4).continuousAt.log (show eqTwo 4 ≠ 0 by simp)).sub (hc 4).continuousAt
    simp only [lvEnergy_def]
    exact (continuousAt_const.mul h1).add h2
  have hE_eqTwo : lvEnergy μ_D (eqTwo 2 + eqTwo 3) (eqTwo 4) = -(μ_D + 1) := by
    rw [lvEnergy_def, lvScalarPot_def, lvScalarPot_def]
    simp only [eqTwo_2, eqTwo_3, eqTwo_4, add_zero, Real.log_one]
    ring
  have hnhds1 : ∀ᶠ X in 𝓝 eqTwo, 0 < X 2 + X 3 :=
    ((hc 2).add (hc 3)).continuousAt.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < eqTwo 2 + eqTwo 3 by simp))
  have hnhds2 : ∀ᶠ X in 𝓝 eqTwo, 0 < X 4 :=
    (hc 4).continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) < eqTwo 4 by simp))
  have hnhds3 : ∀ᶠ X in 𝓝 eqTwo, k₀ < lvEnergy μ_D (X 2 + X 3) (X 4) :=
    hcont_E.eventually (Ioi_mem_nhds (by dsimp only; rw [hE_eqTwo]; exact hk₀_lt))
  obtain ⟨δ_LV, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hnhds1.and (hnhds2.and hnhds3))
  exact ⟨k₀, hk₀_lt, htrap, δ_LV, hδ_pos, fun hdist ↦ hball (by rwa [dist_eq_norm])⟩

/-- Exact variation-of-constants identity for `S_h(t) - 1` along any solution of `(3.3)` on
`[0, T]`: `S_h(t) - 1 = (S_h(0) - 1) e^{-μ_h t} - B_h e^{-μ_h t} ∫₀ᵗ e^{μ_h s} S_h(s) I_v(s) ds`. -/
theorem dimless_Sh_sub_one_eq {p : DimlessParameters} {T : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      X t 0 - 1 = (X 0 0 - 1) * Real.exp (-p.μ_h * t) -
        p.B_h * Real.exp (-p.μ_h * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  let g : ℝ → ℝ := fun s ↦ Real.exp (p.μ_h * s) * (X s 0 - 1)
  let rhs : ℝ → ℝ := fun s ↦ -p.B_h * (Real.exp (p.μ_h * s) * X s 0 * X s 3)
  have hc (i : Fin 5) : ContinuousOn (fun s ↦ X s i) (Icc 0 t) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hX_cont.mono (Icc_subset_Icc_right ht.2))
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (p.μ_h * s)) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hexp_c.mul ((hc 0).sub continuousOn_const)
  have hrhs_cont : ContinuousOn rhs (Icc 0 t) :=
    continuousOn_const.mul ((hexp_c.mul (hc 0)).mul (hc 3))
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (rhs s) s := by
    intro s hs
    have hs_nhds : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
    have hdX : HasDerivAt X (dimlessField p (X s)) s :=
      (hX_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt hs_nhds
    have hd0 : HasDerivAt (fun r ↦ X r 0) (dimlessField p (X s) 0) s :=
      (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        |>.hasFDerivAt.comp_hasDerivAt s hdX
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (p.μ_h * r)) (p.μ_h * Real.exp (p.μ_h * s)) s :=
      ((Real.hasDerivAt_exp (p.μ_h * s)).comp s ((hasDerivAt_id s).const_mul p.μ_h)).congr_deriv
        (by ring)
    refine (hd_exp.mul (hd0.sub_const 1)).congr_deriv ?_
    dsimp only [rhs]; rw [dimlessField_0]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hg_cont hg_deriv
    (hrhs_cont.intervalIntegrable_of_Icc ht_pos.le)
  have hpull : (∫ s in (0 : ℝ)..t, rhs s) =
      -p.B_h * ∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3 := by
    dsimp [rhs]; rw [intervalIntegral.integral_const_mul]
  rw [hpull] at hftc
  have hg0 : g 0 = X 0 0 - 1 := by simp [g]
  rw [hg0] at hftc
  have hmul := congrArg (· * Real.exp (-p.μ_h * t)) hftc.symm
  have hcancel : g t * Real.exp (-p.μ_h * t) = X t 0 - 1 := by
    dsimp [g]
    calc Real.exp (p.μ_h * t) * (X t 0 - 1) * Real.exp (-p.μ_h * t)
      _ = (X t 0 - 1) * (Real.exp (p.μ_h * t) * Real.exp (-p.μ_h * t)) := by ring
      _ = X t 0 - 1 := by
          rw [← Real.exp_add, show p.μ_h * t + -p.μ_h * t = 0 by ring, Real.exp_zero, mul_one]
  linarith

/-- Variation-of-constants exponential decay bound for `|S_h(t) - 1|` on `[0, T]` whenever
`|S_h(s)| ≤ M_h` and `|I_v(s)| ≤ C e^{-α s} I₀` on `[0, T]`. -/
theorem abs_Sh_sub_one_le_of_exp_decay_on_Icc {p : DimlessParameters} (hp : p.IsPositive)
    {T M_h C α I₀ : ℝ} (hMh : 0 ≤ M_h) (hC : 0 ≤ C) (hα : 0 < α) (hI₀ : 0 ≤ I₀)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t)
    (hSh_le : ∀ s ∈ Icc 0 T, |X s 0| ≤ M_h)
    (hIv_le : ∀ s ∈ Icc 0 T, |X s 3| ≤ C * Real.exp (-α * s) * I₀) :
    let β := min (p.μ_h / 2) α
    ∀ t ∈ Icc 0 T,
      |X t 0 - 1| ≤
        (|X 0 0 - 1| + p.B_h * M_h * C / (p.μ_h - β) * I₀) * Real.exp (-β * t) := by
  intro β t ht
  have hμh : 0 < p.μ_h := hp.1
  have hBh : 0 < p.B_h := hp.2.2.1
  have hβ_pos : 0 < β := lt_min (half_pos hμh) hα
  have hβ_le_half : β ≤ p.μ_h / 2 := min_le_left _ _
  have hβ_le_α : β ≤ α := min_le_right _ _
  have ha_pos : 0 < p.μ_h - β := by linarith
  rw [dimless_Sh_sub_one_eq hX_cont hX_deriv t ht]
  let a : ℝ := p.μ_h - β
  have hint_exp : (∫ s in (0 : ℝ)..t, Real.exp (a * s)) = (Real.exp (a * t) - 1) / a := by
    have hderiv_F : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun r ↦ Real.exp (a * r) / a) (Real.exp (a * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r ↦ a * r) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      exact (hlin.exp.div_const a).congr_deriv (mul_div_cancel_right₀ _ ha_pos.ne')
    have hint_c : IntervalIntegrable (fun s ↦ Real.exp (a * s)) volume 0 t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hint_c]
    simp [sub_div]
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3‖ ≤
      M_h * C * I₀ * (Real.exp (a * t) / a) := by
    have hbound : ∀ s ∈ Ioc 0 t,
        ‖Real.exp (p.μ_h * s) * X s 0 * X s 3‖ ≤ (M_h * C * I₀) * Real.exp (a * s) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-α * s) ≤ Real.exp (-β * s) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      calc Real.exp (p.μ_h * s) * |X s 0| * |X s 3|
        _ ≤ Real.exp (p.μ_h * s) * M_h * (C * Real.exp (-α * s) * I₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hSh_le s hsT) (Real.exp_pos _).le)
              (hIv_le s hsT) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hMh)
        _ ≤ Real.exp (p.μ_h * s) * M_h * (C * Real.exp (-β * s) * I₀) := by gcongr
        _ = (M_h * C * I₀) * (Real.exp (p.μ_h * s) * Real.exp (-β * s)) := by ring
        _ = (M_h * C * I₀) * Real.exp (a * s) := by
            rw [← Real.exp_add]; congr 2; dsimp [a]; ring
    have hg_ii : IntervalIntegrable (fun s ↦ (M_h * C * I₀) * Real.exp (a * s)) volume 0 t :=
      ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall
      fun s ↦ hbound s) hg_ii
    rw [intervalIntegral.integral_const_mul, hint_exp] at h1
    have hsub_le : (Real.exp (a * t) - 1) / a ≤ Real.exp (a * t) / a :=
      div_le_div_of_nonneg_right (by linarith) ha_pos.le
    calc ‖∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3‖
      _ ≤ M_h * C * I₀ * ((Real.exp (a * t) - 1) / a) := h1
      _ ≤ M_h * C * I₀ * (Real.exp (a * t) / a) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
  rw [Real.norm_eq_abs] at hnorm_int
  have hexp_t1 : Real.exp (-p.μ_h * t) ≤ Real.exp (-β * t) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hexp_prod : Real.exp (-p.μ_h * t) * Real.exp (a * t) = Real.exp (-β * t) := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  calc |(X 0 0 - 1) * Real.exp (-p.μ_h * t) -
        p.B_h * Real.exp (-p.μ_h * t) * ∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3|
    _ ≤ |(X 0 0 - 1) * Real.exp (-p.μ_h * t)| +
        |p.B_h * Real.exp (-p.μ_h * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3| := abs_sub _ _
    _ = |X 0 0 - 1| * Real.exp (-p.μ_h * t) +
        p.B_h * Real.exp (-p.μ_h * t) *
          |∫ s in (0 : ℝ)..t, Real.exp (p.μ_h * s) * X s 0 * X s 3| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hBh]
    _ ≤ |X 0 0 - 1| * Real.exp (-β * t) +
        p.B_h * Real.exp (-p.μ_h * t) * (M_h * C * I₀ * (Real.exp (a * t) / a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_t1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hnorm_int (by positivity))
    _ = |X 0 0 - 1| * Real.exp (-β * t) +
        (p.B_h * M_h * C / a * I₀) * (Real.exp (-p.μ_h * t) * Real.exp (a * t)) := by ring
    _ = (|X 0 0 - 1| + p.B_h * M_h * C / (p.μ_h - β) * I₀) * Real.exp (-β * t) := by
        rw [hexp_prod]; dsimp [a]; ring

/-- Along any global nonnegative trajectory `X` with bounded `S_h(s) ≤ M_h` and exponentially
decaying `I_v(s) ≤ C e^{-α s} I₀`, the susceptible host density converges to `1` as `t → ∞`
(`SIRSILV.tex`, line 411). -/
theorem tendsto_Sh_one_of_Iv_exp_decay {p : DimlessParameters} (hp : p.IsPositive)
    {M_h C α I₀ : ℝ} (hMh : 0 ≤ M_h) (hC : 0 ≤ C) (hα : 0 < α) (hI₀ : 0 ≤ I₀)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X)
    (hX0_nn : X 0 ∈ ODE.nonnegOrthant (Fin 5))
    (hSh_le : ∀ s ∈ Ici 0, X s 0 ≤ M_h)
    (hIv_le : ∀ s ∈ Ici 0, X s 3 ≤ C * Real.exp (-α * s) * I₀) :
    Tendsto (fun t ↦ X t 0) atTop (𝓝 1) := by
  have hnn := dimlessSol_mem_nonnegOrthant_on_Ici hp hX hX0_nn
  let β := min (p.μ_h / 2) α
  have hβ_pos : 0 < β := lt_min (half_pos hp.1) hα
  let K_0 : ℝ := |X 0 0 - 1| + p.B_h * M_h * C / (p.μ_h - β) * I₀
  have hdist_zero : Tendsto (fun t ↦ |X t 0 - 1|) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ K_0 * Real.exp (-β * t))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact abs_Sh_sub_one_le_of_exp_decay_on_Icc hp hMh hC hα hI₀
        (hX.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ (hX.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self)
        (fun s hs ↦ by rw [abs_of_nonneg (hnn s hs.1 0)]; exact hSh_le s hs.1)
        (fun s hs ↦ by rw [abs_of_nonneg (hnn s hs.1 3)]; exact hIv_le s hs.1) t ⟨ht, le_rfl⟩
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ_pos))
      simpa [mul_zero] using hexp.const_mul K_0
  rwa [tendsto_iff_dist_tendsto_zero, show (fun t ↦ dist (X t 0) 1) = fun t ↦ |X t 0 - 1| from
    funext fun _ ↦ Real.dist_eq _ _]

/-- Quadratic infective dissipation step: when `R₀ < 1`, there exist `ρ₀ ∈ (0, 1/4]` and
`lamV > 0` such that along `dimlessField p` at any state `Y` with `‖Y - eqTwo‖ ≤ ρ₀`, the quadratic
Lyapunov form `V_inf(Y) = B_v Y₁² + B_h Y₃²` satisfies
`2 B_v Y₁ f₁(Y) + 2 B_h Y₃ f₃(Y) ≤ -lamV (B_v Y₁² + B_h Y₃²)`. -/
private lemma exists_infective_quad_dissipation {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : basicReproNumber p < 1) :
    ∃ ρ₀ lamV : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < lamV ∧
      ∀ Y : EuclideanSpace ℝ (Fin 5), ‖Y - eqTwo‖ ≤ ρ₀ →
        2 * p.B_v * Y 1 * dimlessField p Y 1 + 2 * p.B_h * Y 3 * dimlessField p Y 3 ≤
          -lamV * (p.B_v * (Y 1) ^ 2 + p.B_h * (Y 3) ^ 2) := by
  have hcond : p.B_h * p.B_v < p.γ + p.μ_h := by
    by_contra hge; push Not at hge
    linarith [(condicionEE_iff_one_le_basicReproNumber hp).mp hge]
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, _⟩ := hp
  let gap : ℝ := (p.γ + p.μ_h) - p.B_h * p.B_v
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let S : ℝ := (p.γ + p.μ_h) + p.B_h * p.B_v
  have hS : 0 < S := by dsimp [S]; positivity
  let q : ℝ := S / (2 * p.B_h)
  have hq : 0 < q := div_pos hS (by positivity)
  have h2Bhq : 2 * p.B_h * q = S := by dsimp [q]; field_simp [hBh.ne']
  let ρ₀ : ℝ := min (1 / 4) (min (gap / (2 * S)) (gap / (2 * p.B_h * (2 * p.B_v + 2 * q))))
  have hρ₀_pos : 0 < ρ₀ :=
    lt_min (by norm_num) (lt_min (div_pos hgap (by positivity)) (div_pos hgap (by positivity)))
  let lamV : ℝ := min (gap / 2) (gap / S)
  have hlam_pos : 0 < lamV := lt_min (half_pos hgap) (div_pos hgap hS)
  refine ⟨ρ₀, lamV, hρ₀_pos, min_le_left _ _, hlam_pos, fun Y hY ↦ ?_⟩
  have hc0 := (PiLp.norm_apply_le (Y - eqTwo) 0).trans hY
  have hc2 := (PiLp.norm_apply_le (Y - eqTwo) 2).trans hY
  have hc4 := (PiLp.norm_apply_le (Y - eqTwo) 4).trans hY
  rw [PiLp.sub_apply, eqTwo_0] at hc0
  rw [PiLp.sub_apply, eqTwo_2] at hc2
  rw [PiLp.sub_apply, eqTwo_4] at hc4
  have hρ_quarter : ρ₀ ≤ 1 / 4 := min_le_left _ _
  have hY02_nn : 0 ≤ Y 0 + Y 2 := by
    linarith [(abs_le.mp hc0).1, (abs_le.mp hc2).1]
  have hY02_le : Y 0 + Y 2 ≤ 2 * (1 + ρ₀) := by
    linarith [(abs_le.mp hc0).2, (abs_le.mp hc2).2]
  have hY4_ge : 1 - ρ₀ ≤ Y 4 := by linarith [(abs_le.mp hc4).1]
  have hyoung : 2 * (Y 1 * Y 3) ≤ q * (Y 1) ^ 2 + (Y 3) ^ 2 / q := by
    have hmul : 2 * (Y 1 * Y 3) * q ≤ (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) * q := by
      have hrhs : (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) * q = q ^ 2 * (Y 1) ^ 2 + (Y 3) ^ 2 := by
        field_simp [hq.ne']
      nlinarith [sq_nonneg (q * Y 1 - Y 3)]
    exact le_of_mul_le_mul_right hmul hq
  have hcross : 2 * p.B_h * p.B_v * (Y 0 + Y 2) * Y 1 * Y 3 ≤
      2 * p.B_h * p.B_v * (1 + ρ₀) * (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) := by
    have hnn_rhs : 0 ≤ q * (Y 1) ^ 2 + (Y 3) ^ 2 / q := by positivity
    rcases le_or_gt 0 (Y 1 * Y 3) with hprod | hprod
    · calc 2 * p.B_h * p.B_v * (Y 0 + Y 2) * Y 1 * Y 3
        _ = (p.B_h * p.B_v * (Y 0 + Y 2)) * (2 * (Y 1 * Y 3)) := by ring
        _ ≤ (p.B_h * p.B_v * (2 * (1 + ρ₀))) * (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hY02_le (by positivity)) hyoung
              (by linarith) (by positivity)
        _ = 2 * p.B_h * p.B_v * (1 + ρ₀) * (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) := by ring
    · have hle0 : 2 * p.B_h * p.B_v * (Y 0 + Y 2) * Y 1 * Y 3 ≤ 0 := by
        have h1 : 0 ≤ 2 * p.B_h * p.B_v * (Y 0 + Y 2) := by positivity
        nlinarith
      exact hle0.trans (by positivity)
  have h1_coeff : 2 * p.B_h * p.B_v * (1 + ρ₀) * q - 2 * p.B_v * (p.γ + p.μ_h) ≤
      -lamV * p.B_v := by
    have hρ1 : ρ₀ * (2 * S) ≤ gap :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hlam1 : lamV ≤ gap / 2 := min_le_left _ _
    have hid : 2 * p.B_h * p.B_v * (1 + ρ₀) * q - 2 * p.B_v * (p.γ + p.μ_h) =
        p.B_v * (-gap + ρ₀ * S) := by
      have hq' : 2 * p.B_h * q = S := h2Bhq
      dsimp [gap, S] at hq' ⊢
      linear_combination p.B_v * (1 + ρ₀) * hq'
    rw [hid]
    nlinarith
  have h3_coeff : 2 * p.B_h * p.B_v * (1 + ρ₀) / q - 2 * p.B_h * (1 - ρ₀) ≤
      -lamV * p.B_h := by
    have hρ2 : ρ₀ * (2 * p.B_h * (2 * p.B_v + 2 * q)) ≤ gap :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hlam2 : lamV ≤ gap / S := min_le_right _ _
    rw [div_sub' hq.ne', div_le_iff₀ hq]
    have hnum : 2 * p.B_h * p.B_v * (1 + ρ₀) - q * (2 * p.B_h * (1 - ρ₀)) =
        -gap + ρ₀ * (2 * p.B_h * p.B_v + 2 * p.B_h * q) := by
      have hq' : 2 * p.B_h * q = S := h2Bhq
      dsimp [gap, S] at hq' ⊢
      linear_combination -hq'
    rw [hnum]
    have hlamq : lamV * p.B_h * q ≤ gap / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlam2 (by positivity : 0 ≤ p.B_h * q)
      have hrhs : gap / S * (p.B_h * q) = gap / 2 := by
        rw [← h2Bhq]; field_simp [hBh.ne', hq.ne']
      linarith
    nlinarith
  rw [dimlessField_1, dimlessField_3]
  have hexp_lhs : 2 * p.B_v * Y 1 * (p.B_h * Y 0 * Y 3 - (p.γ + p.μ_h) * Y 1) +
      2 * p.B_h * Y 3 * (p.B_v * Y 2 * Y 1 - Y 4 * Y 3) =
      -2 * p.B_v * (p.γ + p.μ_h) * (Y 1) ^ 2 +
        2 * p.B_h * p.B_v * (Y 0 + Y 2) * Y 1 * Y 3 -
        2 * p.B_h * Y 4 * (Y 3) ^ 2 := by ring
  rw [hexp_lhs]
  have hd_term : -2 * p.B_h * Y 4 * (Y 3) ^ 2 ≤ -2 * p.B_h * (1 - ρ₀) * (Y 3) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY4_ge (by positivity : 0 ≤ 2 * p.B_h)) (sq_nonneg (Y 3))
    linarith only [h]
  have h1_mul := mul_le_mul_of_nonneg_right h1_coeff (sq_nonneg (Y 1))
  have h3_mul := mul_le_mul_of_nonneg_right h3_coeff (sq_nonneg (Y 3))
  have hcross_exp : 2 * p.B_h * p.B_v * (1 + ρ₀) * (q * (Y 1) ^ 2 + (Y 3) ^ 2 / q) =
      (2 * p.B_h * p.B_v * (1 + ρ₀) * q) * (Y 1) ^ 2 +
        (2 * p.B_h * p.B_v * (1 + ρ₀) / q) * (Y 3) ^ 2 := by ring
  linarith only [hcross, hcross_exp, hd_term, h1_mul, h3_mul]

/-- Exponential decay of `|I_h|` and `|I_v|` on `[0, t₁]` along any local solution remaining inside
`{Y | ‖Y - eqTwo‖ ≤ ρ₀}`. -/
private lemma infective_quad_decay_on_Icc {p : DimlessParameters} (hp : p.IsPositive)
    {T t₁ ρ₀ lamV : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    (hdiss : ∀ Y : EuclideanSpace ℝ (Fin 5), ‖Y - eqTwo‖ ≤ ρ₀ →
      2 * p.B_v * Y 1 * dimlessField p Y 1 + 2 * p.B_h * Y 3 * dimlessField p Y 3 ≤
        -lamV * (p.B_v * (Y 1) ^ 2 + p.B_h * (Y 3) ^ 2))
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsLocalForwardODESol (dimlessField p) univ (X 0) T X)
    (hstay : ∀ s ∈ Icc 0 t₁, ‖X s - eqTwo‖ ≤ ρ₀) :
    let C_V := Real.sqrt ((p.B_v + p.B_h) / min p.B_v p.B_h)
    ∀ s ∈ Icc 0 t₁,
      |X s 1| ≤ C_V * Real.exp (-(lamV / 2) * s) * ‖X 0 - eqTwo‖ ∧
      |X s 3| ≤ C_V * Real.exp (-(lamV / 2) * s) * ‖X 0 - eqTwo‖ := by
  intro C_V s hs
  have ⟨_, _, hBh, hBv, _⟩ := hp
  let b_min : ℝ := min p.B_v p.B_h
  have hb_min_pos : 0 < b_min := lt_min hBv hBh
  have hCV_pos : 0 < C_V := Real.sqrt_pos.mpr (div_pos (by positivity) hb_min_pos)
  have hc (i : Fin 5) : ContinuousOn (fun τ ↦ X τ i) (Icc 0 t₁) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hX.continuousOn.mono (Icc_subset_Icc_right ht₁.2))
  let gV : ℝ → ℝ := fun τ ↦ Real.exp (lamV * τ) * (p.B_v * (X τ 1) ^ 2 + p.B_h * (X τ 3) ^ 2)
  have hgV_cont : ContinuousOn gV (Icc 0 t₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuousOn_const.mul ((hc 1).pow 2)).add (continuousOn_const.mul ((hc 3).pow 2)))
  let dgV : ℝ → ℝ := fun τ ↦
    lamV * Real.exp (lamV * τ) * (p.B_v * (X τ 1) ^ 2 + p.B_h * (X τ 3) ^ 2) +
      Real.exp (lamV * τ) * (2 * p.B_v * X τ 1 * dimlessField p (X τ) 1 +
        2 * p.B_h * X τ 3 * dimlessField p (X τ) 3)
  have hgV_anti : AntitoneOn gV (Icc 0 t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := dgV) (convex_Icc 0 t₁) hgV_cont
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [interior_Icc] at hτ
      have hτT : Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 (hτ.2.trans_le ht₁.2)
      have hdX := (hX.hasDerivWithinAt ⟨hτ.1.le, hτ.2.le.trans ht₁.2⟩).hasDerivAt hτT
      have hd1 : HasDerivAt (fun u ↦ X u 1) (dimlessField p (X τ) 1) τ :=
        (EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
          |>.hasFDerivAt.comp_hasDerivAt τ hdX
      have hd3 : HasDerivAt (fun u ↦ X u 3) (dimlessField p (X τ) 3) τ :=
        (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
          |>.hasFDerivAt.comp_hasDerivAt τ hdX
      have hd_quad : HasDerivAt (fun u ↦ p.B_v * (X u 1) ^ 2 + p.B_h * (X u 3) ^ 2)
          (2 * p.B_v * X τ 1 * dimlessField p (X τ) 1 +
            2 * p.B_h * X τ 3 * dimlessField p (X τ) 3) τ :=
        (((hd1.pow 2).const_mul p.B_v).add ((hd3.pow 2).const_mul p.B_h)).congr_deriv
          (by simp; ring)
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (lamV * u)) (lamV * Real.exp (lamV * τ)) τ :=
        ((Real.hasDerivAt_exp (lamV * τ)).comp τ ((hasDerivAt_id τ).const_mul lamV)).congr_deriv
          (by ring)
      exact (hd_exp.mul hd_quad).hasDerivWithinAt
    · rw [interior_Icc] at hτ
      dsimp only [dgV]
      have hq_le := hdiss (X τ) (hstay τ ⟨hτ.1.le, hτ.2.le⟩)
      have hrew : lamV * Real.exp (lamV * τ) * (p.B_v * (X τ 1) ^ 2 + p.B_h * (X τ 3) ^ 2) +
          Real.exp (lamV * τ) * (2 * p.B_v * X τ 1 * dimlessField p (X τ) 1 +
            2 * p.B_h * X τ 3 * dimlessField p (X τ) 3) =
          Real.exp (lamV * τ) * ((2 * p.B_v * X τ 1 * dimlessField p (X τ) 1 +
            2 * p.B_h * X τ 3 * dimlessField p (X τ) 3) +
            lamV * (p.B_v * (X τ 1) ^ 2 + p.B_h * (X τ 3) ^ 2)) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hgs : gV s ≤ gV 0 := hgV_anti ⟨le_rfl, ht₁.1⟩ hs hs.1
  have hg0_le : gV 0 ≤ (p.B_v + p.B_h) * ‖X 0 - eqTwo‖ ^ 2 := by
    dsimp [gV]; rw [mul_zero, Real.exp_zero, one_mul]
    have h1 : (X 0 1) ^ 2 ≤ ‖X 0 - eqTwo‖ ^ 2 := by
      have := PiLp.norm_apply_le (X 0 - eqTwo) 1
      rw [PiLp.sub_apply, eqTwo_1, sub_zero] at this
      simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    have h3 : (X 0 3) ^ 2 ≤ ‖X 0 - eqTwo‖ ^ 2 := by
      have := PiLp.norm_apply_le (X 0 - eqTwo) 3
      rw [PiLp.sub_apply, eqTwo_3, sub_zero] at this
      simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    nlinarith
  have hquad_s : b_min * ((X s 1) ^ 2 + (X s 3) ^ 2) ≤
      (p.B_v + p.B_h) * ‖X 0 - eqTwo‖ ^ 2 * Real.exp (-lamV * s) := by
    have hb1 : b_min ≤ p.B_v := min_le_left _ _
    have hb3 : b_min ≤ p.B_h := min_le_right _ _
    have hlow : Real.exp (lamV * s) * (b_min * ((X s 1) ^ 2 + (X s 3) ^ 2)) ≤ gV s := by
      dsimp [gV]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (X s 1), sq_nonneg (X s 3)]) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans (hgs.trans hg0_le))
      (Real.exp_pos (-lamV * s)).le
    calc b_min * ((X s 1) ^ 2 + (X s 3) ^ 2)
      _ = Real.exp (lamV * s) * (b_min * ((X s 1) ^ 2 + (X s 3) ^ 2)) *
          Real.exp (-lamV * s) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
            show lamV * s + -lamV * s = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (p.B_v + p.B_h) * ‖X 0 - eqTwo‖ ^ 2 * Real.exp (-lamV * s) := hmul
  have hsq_rhs : (X s 1) ^ 2 + (X s 3) ^ 2 ≤
      (C_V * Real.exp (-(lamV / 2) * s) * ‖X 0 - eqTwo‖) ^ 2 := by
    have hdiv : (X s 1) ^ 2 + (X s 3) ^ 2 ≤
        ((p.B_v + p.B_h) / b_min) * ‖X 0 - eqTwo‖ ^ 2 * Real.exp (-lamV * s) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hb_min_pos]; linarith
    have hCV_sq : C_V ^ 2 = (p.B_v + p.B_h) / b_min :=
      Real.sq_sqrt (div_pos (by positivity) hb_min_pos).le
    have hexp_sq : (Real.exp (-(lamV / 2) * s)) ^ 2 = Real.exp (-lamV * s) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (X s 1) ^ 2 + (X s 3) ^ 2
      _ ≤ ((p.B_v + p.B_h) / b_min) * ‖X 0 - eqTwo‖ ^ 2 * Real.exp (-lamV * s) := hdiv
      _ = (C_V * Real.exp (-(lamV / 2) * s) * ‖X 0 - eqTwo‖) ^ 2 := by
          rw [mul_pow, mul_pow, hCV_sq, hexp_sq]; ring
  have hpos_r : 0 ≤ C_V * Real.exp (-(lamV / 2) * s) * ‖X 0 - eqTwo‖ := by positivity
  exact ⟨by nlinarith [sq_abs (X s 1), sq_nonneg (X s 3), abs_nonneg (X s 1)],
    by nlinarith [sq_abs (X s 3), sq_nonneg (X s 1), abs_nonneg (X s 3)]⟩

/-- Bootstrap exit-time lemma on `[0, T]`: any continuous `φ : ℝ → ℝ` satisfying `φ 0 < r` and the
a-priori strict improvement `(∀ s ∈ [0, t₁], φ s ≤ r) → φ t₁ < r` stays strictly below `r`. -/
private lemma continuousOn_lt_of_apriori_Icc {T r : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 T)) (h0 : φ 0 < r)
    (hapriori : ∀ t₁ ∈ Icc 0 T, (∀ s ∈ Icc 0 t₁, φ s ≤ r) → φ t₁ < r) :
    ∀ t ∈ Icc 0 T, φ t < r := by
  by_contra hex
  push Not at hex
  obtain ⟨t₀, ht₀, hge_r⟩ := hex
  let S_exit : Set ℝ := {t ∈ Icc 0 T | r ≤ φ t}
  have hS_ne : S_exit.Nonempty := ⟨t₀, ht₀, hge_r⟩
  have hS_bdd : BddBelow S_exit := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S_exit :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf S_exit
  have ht₁_mem : t₁ ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h_eq ↦
    not_le_of_gt h0 (h_eq ▸ ht₁_mem.2)
  have ht₁_le_r : φ t₁ ≤ r := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ_t, hδ_t, hnhd⟩ :=
      (nhdsWithin_hasBasis (nhds_basis_Ioo_pos t₁) (Icc 0 T)).eventually_iff.mp
        ((hcont t₁ ht₁_mem.1).eventually (Ioi_mem_nhds hgt))
    let s := t₁ - min (t₁ / 2) (δ_t / 2)
    have hmin_pos : 0 < min (t₁ / 2) (δ_t / 2) := lt_min (half_pos ht₁_pos) (half_pos hδ_t)
    have hs_lt : s < t₁ := by dsimp [s]; linarith
    have hs_Icc : s ∈ Icc 0 T :=
      ⟨by dsimp [s]; linarith [min_le_left (t₁ / 2) (δ_t / 2)], hs_lt.le.trans ht₁_mem.1.2⟩
    have hs_Ioo : s ∈ Ioo (t₁ - δ_t) (t₁ + δ_t) :=
      ⟨by dsimp [s]; linarith [min_le_right (t₁ / 2) (δ_t / 2)], by dsimp [s]; linarith⟩
    exact not_lt_of_ge (csInf_le hS_bdd ⟨hs_Icc, (hnhd ⟨hs_Ioo, hs_Icc⟩).le⟩) hs_lt
  have hstay_t₁ : ∀ s ∈ Icc 0 t₁, φ s ≤ r := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hslt
    · exact ht₁_le_r
    · by_contra hgt; push Not at hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans ht₁_mem.1.2⟩, hgt.le⟩) hslt
  exact not_le_of_gt (hapriori t₁ ht₁_mem.1 hstay_t₁) ht₁_mem.2

/-- **Full 5D Lyapunov stability of `E₂ = (1, 0, 1, 0, 1)` when `R₀ < 1`**
(`\label{local stability}`, `\label{Stability}`):
Whenever `R₀ < 1`, `eqTwo` is Lyapunov stable for `dimlessField p` in `ℝ⁵` (and therefore also
in `ODE.nonnegOrthant (Fin 5)` and in every `omegaPlus p.μ_D k₀`). -/
theorem isLyapunovStable_eqTwo_of_R0_lt_one {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : basicReproNumber p < 1) :
    ODE.IsLyapunovStable (dimlessField p) eqTwo := by
  refine ⟨dimlessField_eqTwo p, fun ε hε ↦ ?_⟩
  obtain ⟨ρ₀, lamV, hρ₀_pos, hρ₀_qtr, hlam_pos, hdiss⟩ := exists_infective_quad_dissipation hp hR0
  have ⟨hμh, _, hBh, hBv, hμD⟩ := hp
  let r : ℝ := min ε ρ₀
  have hr_pos : 0 < r := lt_min hε hρ₀_pos
  let η : ℝ := min (1 / 4) (r / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨k_η, _, htrap_LV, δ_LV, hδ_LV_pos, hball_LV⟩ :=
    lvEnergy_superlevel_bounds hμD hη_pos hη_lt1
  let b_min : ℝ := min p.B_v p.B_h
  have hb_min_pos : 0 < b_min := lt_min hBv hBh
  let C_V : ℝ := Real.sqrt ((p.B_v + p.B_h) / b_min)
  have hCV_pos : 0 < C_V := Real.sqrt_pos.mpr (div_pos (by positivity) hb_min_pos)
  let α_V : ℝ := lamV / 2
  have hαV_pos : 0 < α_V := half_pos hlam_pos
  let β : ℝ := min (p.μ_h / 2) α_V
  have hμh_sub_β : 0 < p.μ_h - β := by dsimp [β]; linarith [min_le_left (p.μ_h / 2) α_V]
  let K_Sh : ℝ := 1 + p.B_h * 2 * C_V / (p.μ_h - β)
  have hKSh_pos : 0 < K_Sh := by dsimp [K_Sh]; positivity
  let δ : ℝ := min δ_LV (min (η / C_V) (η / K_Sh))
  have hδ_pos : 0 < δ :=
    lt_min hδ_LV_pos (lt_min (div_pos hη_pos hCV_pos) (div_pos hη_pos hKSh_pos))
  refine ⟨δ, hδ_pos, fun T hT X hX hX0_lt ↦ ?_⟩
  have hLV0 := hball_LV (hX0_lt.trans_le (min_le_left _ _))
  have hNv_pos : ∀ s ∈ Icc 0 T, 0 < X s 2 + X s 3 := fun s hs ↦ by
    rw [dimless_Nv_eq_init_mul_exp hT hX.continuousOn (fun _ hr ↦ hX.hasDerivWithinAt hr) s hs]
    exact mul_pos hLV0.1 (Real.exp_pos _)
  have hD_pos : ∀ s ∈ Icc 0 T, 0 < X s 4 := fun s hs ↦ by
    rw [dimless_D_eq_init_mul_exp hT hX.continuousOn (fun _ hr ↦ hX.hasDerivWithinAt hr) s hs]
    exact mul_pos hLV0.2.1 (Real.exp_pos _)
  have hLV_all : ∀ s ∈ Icc 0 T,
      |(X s 2 + X s 3) - 1| ≤ η ∧ |X s 4 - 1| ≤ η := by
    intro s hs
    have hE_const : lvEnergy p.μ_D (X s 2 + X s 3) (X s 4) =
        lvEnergy p.μ_D (X 0 2 + X 0 3) (X 0 4) := by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rfl
      · have hdE : ∀ u ∈ Icc 0 s,
            HasDerivWithinAt (fun τ ↦ lvEnergy p.μ_D (X τ 2 + X τ 3) (X τ 4)) 0 (Icc 0 s) u :=
          fun u hu ↦ (hasDerivWithinAt_paperLVEnergy_and_lvEnergy
            (fun τ hτ ↦ (hX.hasDerivWithinAt ⟨hτ.1, hτ.2.trans hs.2⟩).mono
              (Icc_subset_Icc_right hs.2))
            hu (hNv_pos u ⟨hu.1, hu.2.trans hs.2⟩) (hD_pos u ⟨hu.1, hu.2.trans hs.2⟩)).2
        exact (convex_Icc (0 : ℝ) s).is_const_of_fderivWithin_eq_zero
          (fun u hu ↦ (hdE u hu).differentiableWithinAt)
          (fun u hu ↦ by ext; exact (hdE u hu).derivWithin (uniqueDiffOn_Icc hs_pos u hu))
          ⟨hs_pos.le, le_rfl⟩ ⟨le_rfl, hs_pos.le⟩
    have hb := htrap_LV (hNv_pos s hs) (hD_pos s hs) (hE_const ▸ hLV0.2.2.le)
    exact ⟨abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2.1]⟩,
      abs_le.mpr ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩⟩
  have h0_lt_r : ‖X 0 - eqTwo‖ < r := by
    have hδ_lt_η : δ ≤ η / K_Sh := (min_le_right _ _).trans (min_le_right _ _)
    have hK_ge1 : 1 ≤ K_Sh := le_add_of_nonneg_right (by positivity)
    have hη_div_le : η / K_Sh ≤ η := div_le_self hη_pos.le hK_ge1
    have hη_r : η ≤ r / 4 := min_le_right _ _
    linarith only [hX0_lt, hδ_lt_η, hη_div_le, hη_r, hr_pos]
  have hall_lt_r : ∀ t ∈ Icc 0 T, ‖X t - eqTwo‖ < r := by
    refine continuousOn_lt_of_apriori_Icc
      (continuous_norm.comp_continuousOn (hX.continuousOn.sub continuousOn_const))
      h0_lt_r fun t₁ ht₁ hstay ↦ ?_
    have hinf_decay : ∀ s ∈ Icc 0 t₁,
        |X s 1| ≤ C_V * Real.exp (-α_V * s) * ‖X 0 - eqTwo‖ ∧
        |X s 3| ≤ C_V * Real.exp (-α_V * s) * ‖X 0 - eqTwo‖ :=
      infective_quad_decay_on_Icc hp ht₁ hdiss hX
        (fun s hs ↦ (hstay s hs).trans (min_le_right _ _))
    have hSh_le2 : ∀ s ∈ Icc 0 t₁, |X s 0| ≤ 2 := by
      intro s hs
      have hc0 := (PiLp.norm_apply_le (X s - eqTwo) 0).trans
        ((hstay s hs).trans ((min_le_right _ _).trans hρ₀_qtr))
      rw [PiLp.sub_apply, eqTwo_0, Real.norm_eq_abs] at hc0
      rw [abs_le] at hc0 ⊢; constructor <;> linarith only [hc0]
    have hSh_t₁ := abs_Sh_sub_one_le_of_exp_decay_on_Icc hp (by norm_num : (0 : ℝ) ≤ 2)
      hCV_pos.le hαV_pos (norm_nonneg (X 0 - eqTwo))
      (hX.continuousOn.mono (Icc_subset_Icc_right ht₁.2))
      (fun s hs ↦ (hX.hasDerivWithinAt ⟨hs.1, hs.2.trans ht₁.2⟩).mono
        (Icc_subset_Icc_right ht₁.2))
      hSh_le2 (fun s hs ↦ (hinf_decay s hs).2) t₁ ⟨ht₁.1, le_rfl⟩
    have hexp_le1 : Real.exp (-β * t₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hβ_nn : 0 ≤ β := (lt_min (half_pos hμh) hαV_pos).le
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ_nn) ht₁.1)
    have hc0_init : |X 0 0 - 1| ≤ ‖X 0 - eqTwo‖ := by
      simpa using PiLp.norm_apply_le (X 0 - eqTwo) 0
    have hb0 : |X t₁ 0 - 1| ≤ η := by
      have h1 : |X t₁ 0 - 1| ≤ K_Sh * ‖X 0 - eqTwo‖ := by
        have hbase : 0 ≤ |X 0 0 - 1| + p.B_h * 2 * C_V / (p.μ_h - β) * ‖X 0 - eqTwo‖ := by
          positivity
        have hsum_le : |X 0 0 - 1| + p.B_h * 2 * C_V / (p.μ_h - β) * ‖X 0 - eqTwo‖ ≤
            K_Sh * ‖X 0 - eqTwo‖ := by
          have hid : K_Sh * ‖X 0 - eqTwo‖ =
              ‖X 0 - eqTwo‖ + p.B_h * 2 * C_V / (p.μ_h - β) * ‖X 0 - eqTwo‖ := by
            dsimp [K_Sh]; ring
          linarith only [hc0_init, hid]
        calc |X t₁ 0 - 1|
          _ ≤ (|X 0 0 - 1| + p.B_h * 2 * C_V / (p.μ_h - β) * ‖X 0 - eqTwo‖) * 1 :=
              hSh_t₁.trans (mul_le_mul_of_nonneg_left hexp_le1 hbase)
          _ ≤ K_Sh * ‖X 0 - eqTwo‖ := by linarith only [hsum_le]
      have hlt_K : ‖X 0 - eqTwo‖ < η / K_Sh :=
        hX0_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact h1.trans ((lt_div_iff₀' hKSh_pos).mp hlt_K).le
    have hlt_CV : C_V * ‖X 0 - eqTwo‖ ≤ η :=
      ((lt_div_iff₀' hCV_pos).mp
        (hX0_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hexp_α : Real.exp (-α_V * t₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hαV_pos.le) ht₁.1)
    have hb1 : |X t₁ 1| ≤ η := by
      calc |X t₁ 1| ≤ C_V * Real.exp (-α_V * t₁) * ‖X 0 - eqTwo‖ :=
            (hinf_decay t₁ ⟨ht₁.1, le_rfl⟩).1
        _ ≤ C_V * 1 * ‖X 0 - eqTwo‖ := by gcongr
        _ ≤ η := by linarith only [hlt_CV]
    have hb3 : |X t₁ 3| ≤ η := by
      calc |X t₁ 3| ≤ C_V * Real.exp (-α_V * t₁) * ‖X 0 - eqTwo‖ :=
            (hinf_decay t₁ ⟨ht₁.1, le_rfl⟩).2
        _ ≤ C_V * 1 * ‖X 0 - eqTwo‖ := by gcongr
        _ ≤ η := by linarith only [hlt_CV]
    have hLV_t₁ := hLV_all t₁ ht₁
    have hb2 : |X t₁ 2 - 1| ≤ 2 * η := by
      have hid : X t₁ 2 - 1 = ((X t₁ 2 + X t₁ 3) - 1) - X t₁ 3 := by ring
      have hlv1 := hLV_t₁.1
      rw [hid]; exact (abs_sub _ _).trans (by linarith only [hlv1, hb3])
    have hb4 : |X t₁ 4 - 1| ≤ η := hLV_t₁.2
    have hsq_sum : ‖X t₁ - eqTwo‖ ^ 2 ≤ (3 * η) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_five, PiLp.sub_apply, eqTwo_0, eqTwo_1, eqTwo_2, eqTwo_3, eqTwo_4,
        sub_zero]
      have s0 : (X t₁ 0 - 1) ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hη_pos.le])
      have s1 : (X t₁ 1) ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hη_pos.le])
      have s2 : (X t₁ 2 - 1) ^ 2 ≤ 4 * η ^ 2 := by
        have h := sq_le_sq.mpr (show |X t₁ 2 - 1| ≤ |2 * η| by
          rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * η)])
        linarith only [h, show (2 * η) ^ 2 = 4 * η ^ 2 by ring]
      have s3 : (X t₁ 3) ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hη_pos.le])
      have s4 : (X t₁ 4 - 1) ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hη_pos.le])
      have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
      have h9 : (3 * η) ^ 2 = 9 * η ^ 2 := by ring
      linarith only [s0, s1, s2, s3, s4, hη2, h9]
    have hnorm_le : ‖X t₁ - eqTwo‖ ≤ 3 * η := by
      have habs := sq_le_sq.mp hsq_sum
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 3 * η)] at habs
    have hη_r : η ≤ r / 4 := min_le_right _ _
    linarith only [hnorm_le, hη_r, hr_pos]
  exact fun t ht ↦ (hall_lt_r t ht).trans_le (min_le_left _ _)

/-- Sharp non-critical Lyapunov stability characterization of `E₂`: whenever `R₀ ≠ 1`,
`E₂` is Lyapunov stable if and only if `R₀ < 1`. -/
theorem isLyapunovStable_eqTwo_iff_of_R0_ne_one {p : DimlessParameters} (hp : p.IsPositive)
    (hne : basicReproNumber p ≠ 1) :
    ODE.IsLyapunovStable (dimlessField p) eqTwo ↔ basicReproNumber p < 1 := by
  refine ⟨fun hstab ↦ ?_, isLyapunovStable_eqTwo_of_R0_lt_one hp⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact False.elim (not_isLyapunovStable_eqTwo_of_one_lt_R0 hp hgt hstab)

end VariationOfConstantsAndLocalStability

end Papers.arxiv_2602_06178
