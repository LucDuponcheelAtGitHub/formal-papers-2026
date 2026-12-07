module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2607_15802.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Frequency-Domain State-Space System and Transfer Functions

Formalization of Subsection 2.1 of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `coeffA`, `coeffB`, `coeffC`, `systemMatrix`: coefficients `a(s), b, c(s)` and the `4 × 4`
  first-order spatial ODE system matrix `\mathcal{A}(s)` (`Preprint.tex:221-227`).
- `stateTransition`: matrix exponential propagator `\mathcal{E}^x = e^{x \mathcal{A}(s)}`, with
  semigroup and spatial differentiation laws (`hasDerivAt_stateTransition`, `stateTransition_add`).
- `boundaryMatrix`, `regularFreqSet`: the `4 × 4` boundary-interface matrix `\mathcal{M}(s)`
  (`Preprint.tex:243-251`) and the regular frequency set
  `S = {s ∈ ℂ | \det(\mathcal{M}(s)) ≠ 0}`.
- `laplaceBVPOfBoundaryVec`, `laplaceBVP_boundaryVec_eq`,
  `existsUnique_laplaceBVP_of_mem_regularFreqSet`, `mem_regularFreqSet_of_unique_laplaceBVP`:
  complete equivalence between solutions of the Laplace boundary-value problem
  (`Preprint.tex:175-190`) and `\mathcal{M}(s) η = (0, 0, 0, U)ᵀ` (see `ResolventOperator.lean`
  for the concrete unbounded Hilbert-space operator realization of Remark 2.1).
- `transferFunction₁`, `transferFunction₂`, `laplaceBVP_output₁_eq`, `laplaceBVP_output₂_eq`:
  Proposition 2.1 (`Preprint.tex:309-323`), expressing `Y₁(s) = H₁(s) U(s)` and
  `Y₂(s) = H₂(s) U(s)` for all `s ∈ S`.

## Source correspondence

- `Preprint.tex:215-237` (Eq. (2.9)): `coeffA`, `coeffB`, `coeffC`, `systemMatrix`,
  `stateTransition`.
- `Preprint.tex:239-255` (Eqs. (2.10)–(2.11)): `boundaryMatrix`, `laplaceBVP_boundaryVec_eq`,
  `mem_regularFreqSet_of_unique_laplaceBVP`.
- `Preprint.tex:292-323` (Proposition 2.1): `regularFreqSet`, `laplaceBVPSolution`,
  `existsUnique_laplaceBVP_of_mem_regularFreqSet`, `transferFunction₁`, `transferFunction₂`,
  `laplaceBVP_output₁_eq`, `laplaceBVP_output₂_eq`.

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open Matrix NormedSpace Set

section MatrixODE

/-- First-order ODE coefficient `a(s) = ρ s² / K` (`Preprint.tex:227`). -/
noncomputable def coeffA (P : TimoshenkoBeamParams) (s : ℂ) : ℂ :=
  (P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness

theorem coeffA_def (P : TimoshenkoBeamParams) (s : ℂ) :
    coeffA P s = (P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness :=
  (by unfold coeffA; rfl : coeffA P s = _)

/-- First-order ODE coefficient `b = -K / (EI)` (`Preprint.tex:227`). -/
noncomputable def coeffB (P : TimoshenkoBeamParams) : ℂ :=
  -(P.shearStiffness : ℂ) / P.bendingStiffness

theorem coeffB_def (P : TimoshenkoBeamParams) :
    coeffB P = -(P.shearStiffness : ℂ) / P.bendingStiffness :=
  (by unfold coeffB; rfl : coeffB P = _)

/-- First-order ODE coefficient `c(s) = I_ρ s² / (EI) - b` (`Preprint.tex:227`). -/
noncomputable def coeffC (P : TimoshenkoBeamParams) (s : ℂ) : ℂ :=
  (P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness - coeffB P

theorem coeffC_def (P : TimoshenkoBeamParams) (s : ℂ) :
    coeffC P s = (P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness - coeffB P :=
  (by unfold coeffC; rfl : coeffC P s = _)

/-- Spatial state-space matrix `\mathcal{A}(s) ∈ ℂ^{4×4}` for `\bar{W}' = \mathcal{A}(s) \bar{W}`
with `\bar{W} = (W, W', Ψ, Ψ')ᵀ` (`Preprint.tex:221-226`). -/
noncomputable def systemMatrix (P : TimoshenkoBeamParams) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![0, 1, 0, 0],
    ![coeffA P s, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, coeffB P, coeffC P s, 0]]

theorem systemMatrix_def (P : TimoshenkoBeamParams) (s : ℂ) :
    systemMatrix P s =
      ![![0, 1, 0, 0],
        ![coeffA P s, 0, 0, 1],
        ![0, 0, 0, 1],
        ![0, coeffB P, coeffC P s, 0]] :=
  (by unfold systemMatrix; rfl : systemMatrix P s = _)

/-- Matrix exponential state transition propagator `\mathcal{E}^x = \exp(x \mathcal{A}(s))`
(`Preprint.tex:230`). -/
noncomputable def stateTransition (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  exp ((x : ℂ) • systemMatrix P s)

theorem stateTransition_def (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    stateTransition P s x = exp ((x : ℂ) • systemMatrix P s) :=
  (by unfold stateTransition; rfl : stateTransition P s x = _)

@[simp]
theorem stateTransition_zero (P : TimoshenkoBeamParams) (s : ℂ) :
    stateTransition P s 0 = 1 := by
  simp [stateTransition_def P s 0]

theorem stateTransition_add (P : TimoshenkoBeamParams) (s : ℂ) (x y : ℝ) :
    stateTransition P s (x + y) = stateTransition P s x * stateTransition P s y := by
  rw [stateTransition_def, stateTransition_def, stateTransition_def, Complex.ofReal_add, add_smul]
  refine Matrix.exp_add_of_commute _ _ ?_
  exact ((Commute.refl (systemMatrix P s)).smul_left _).smul_right _

theorem stateTransition_neg_mul (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    stateTransition P s (-x) * stateTransition P s x = 1 := by
  rw [← stateTransition_add P s (-x) x, neg_add_cancel, stateTransition_zero P s]

theorem stateTransition_mul_neg (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    stateTransition P s x * stateTransition P s (-x) = 1 := by
  rw [← stateTransition_add P s x (-x), add_neg_cancel, stateTransition_zero P s]

theorem hasDerivAt_stateTransition (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ stateTransition P s y)
      (systemMatrix P s * stateTransition P s x) x := by
  open scoped Norms.Operator in
  have h1 : HasDerivAt (fun y : ℝ ↦ exp (y • systemMatrix P s))
      (systemMatrix P s * exp (x • systemMatrix P s)) x :=
    hasDerivAt_exp_smul_const' (systemMatrix P s) x
  simpa [stateTransition_def, Complex.real_smul] using h1

theorem hasDerivAt_stateTransition_right (P : TimoshenkoBeamParams) (s : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ stateTransition P s y)
      (stateTransition P s x * systemMatrix P s) x := by
  open scoped Norms.Operator in
  have h1 : HasDerivAt (fun y : ℝ ↦ exp (y • systemMatrix P s))
      (exp (x • systemMatrix P s) * systemMatrix P s) x :=
    hasDerivAt_exp_smul_const (systemMatrix P s) x
  simpa [stateTransition_def, Complex.real_smul] using h1

theorem hasDerivAt_stateTransition_entry (P : TimoshenkoBeamParams) (s : ℂ)
    (i j : Fin 4) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ stateTransition P s y i j)
      ((systemMatrix P s * stateTransition P s x) i j) x := by
  open scoped Norms.Operator in
  have h := hasDerivAt_stateTransition P s x
  let f : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact f.hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_stateTransition_mulVec (P : TimoshenkoBeamParams) (s : ℂ)
    (x₀ : ℝ) (v : Fin 4 → ℂ) (i : Fin 4) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (stateTransition P s (y - x₀)).mulVec v i)
      ((systemMatrix P s).mulVec ((stateTransition P s (x - x₀)).mulVec v) i) x := by
  have hshift : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have hsum :
      HasDerivAt (fun y : ℝ ↦ ∑ j : Fin 4, stateTransition P s (y - x₀) i j * v j)
        (∑ j : Fin 4,
          (((1 : ℝ) • (systemMatrix P s * stateTransition P s (x - x₀)) i j) * v j +
            stateTransition P s (x - x₀) i j * 0)) x := by
    refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℂ) (u := (Finset.univ : Finset (Fin 4))) fun j _ ↦ ?_
    have hg := (hasDerivAt_stateTransition_entry P s i j (x - x₀)).scomp x hshift
    exact hg.mul (hasDerivAt_const x (v j))
  refine hsum.congr_deriv ?_
  calc
    ∑ j : Fin 4,
        (((1 : ℝ) • (systemMatrix P s * stateTransition P s (x - x₀)) i j) * v j +
          stateTransition P s (x - x₀) i j * 0)
      = ∑ j : Fin 4, ∑ k : Fin 4,
          systemMatrix P s i k * stateTransition P s (x - x₀) k j * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_smul, mul_zero, add_zero, Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ k : Fin 4, ∑ j : Fin 4,
          systemMatrix P s i k * stateTransition P s (x - x₀) k j * v j :=
          Finset.sum_comm
    _ = (systemMatrix P s).mulVec ((stateTransition P s (x - x₀)).mulVec v) i := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma ode_firstOrder_unique (P : TimoshenkoBeamParams) (s : ℂ) {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (Y : ℝ → Fin 4 → ℂ)
    (hY : ∀ x ∈ Icc a b, ∀ i : Fin 4,
      HasDerivAt (fun y ↦ Y y i) ((systemMatrix P s).mulVec (Y x) i) x) :
    ∀ x ∈ Icc a b, Y x = (stateTransition P s (x - x₀)).mulVec (Y x₀) := by
  let Z : ℝ → Fin 4 → ℂ := fun x ↦ (stateTransition P s (x₀ - x)).mulVec (Y x)
  have hZ_deriv : ∀ i : Fin 4, ∀ x ∈ Icc a b, HasDerivAt (fun y ↦ Z y i) 0 x := by
    intro i x hx
    have hshift : HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) x := (hasDerivAt_id x).const_sub x₀
    have hterm :
        HasDerivAt (fun y : ℝ ↦ ∑ j : Fin 4, stateTransition P s (x₀ - y) i j * Y y j)
          (∑ j : Fin 4,
            (((-1 : ℝ) • (systemMatrix P s * stateTransition P s (x₀ - x)) i j) * Y x j +
              stateTransition P s (x₀ - x) i j * (systemMatrix P s).mulVec (Y x) j)) x := by
      refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℂ) (u := (Finset.univ : Finset (Fin 4))) fun j _ ↦ ?_
      have hg : HasDerivAt (fun y : ℝ ↦ stateTransition P s (x₀ - y) i j)
          ((-1 : ℝ) • (systemMatrix P s * stateTransition P s (x₀ - x)) i j) x :=
        (hasDerivAt_stateTransition_entry P s i j (x₀ - x)).scomp x hshift
      exact hg.mul (hY x hx j)
    refine hterm.congr_deriv ?_
    have hcommA :
        systemMatrix P s * stateTransition P s (x₀ - x) =
          stateTransition P s (x₀ - x) * systemMatrix P s := by
      rw [stateTransition_def]
      exact (((Commute.refl (systemMatrix P s)).smul_right ((x₀ - x : ℝ) : ℂ)).exp_right)
    have hentry : ∀ j : Fin 4,
        (systemMatrix P s * stateTransition P s (x₀ - x)) i j =
          (stateTransition P s (x₀ - x) * systemMatrix P s) i j := fun j ↦
      congrFun (congrFun hcommA i) j
    calc
      ∑ j : Fin 4,
          (((-1 : ℝ) • (systemMatrix P s * stateTransition P s (x₀ - x)) i j) * Y x j +
            stateTransition P s (x₀ - x) i j * (systemMatrix P s).mulVec (Y x) j)
        = (∑ j : Fin 4, -((systemMatrix P s * stateTransition P s (x₀ - x)) i j * Y x j)) +
          (∑ j : Fin 4, stateTransition P s (x₀ - x) i j * (systemMatrix P s).mulVec (Y x) j) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [neg_one_smul, neg_mul]
      _ = (∑ j : Fin 4, -((systemMatrix P s * stateTransition P s (x₀ - x)) i j * Y x j)) +
            (∑ k : Fin 4, (stateTransition P s (x₀ - x) * systemMatrix P s) i k * Y x k) := by
          congr 1
          simp only [mulVec, dotProduct]
          have hmul : ∀ j : Fin 4,
              stateTransition P s (x₀ - x) i j * (∑ k : Fin 4, systemMatrix P s j k * Y x k) =
                ∑ k : Fin 4, stateTransition P s (x₀ - x) i j * (systemMatrix P s j k * Y x k) :=
            fun j ↦ Finset.mul_sum _ _ _
          simp_rw [hmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (0 : ℂ) := by
          simp_rw [hentry]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun j _ ↦ by ring
  have hZ_const : ∀ x ∈ Icc a b, Z x = Z x₀ := by
    intro x hx
    ext i
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun y ↦ Z y i) (C := 0)
      (fun y hy ↦ (hZ_deriv i y hy).differentiableAt)
      (fun y hy ↦ by simp [(hZ_deriv i y hy).deriv]) (convex_Icc a b) hx₀ hx
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  intro x hx
  have hZx := hZ_const x hx
  have hZx₀ : Z x₀ = Y x₀ := by
    simp [Z, stateTransition_zero]
  rw [hZx₀] at hZx
  calc
    Y x = (1 : Matrix (Fin 4) (Fin 4) ℂ).mulVec (Y x) := (one_mulVec _).symm
    _ = (stateTransition P s (x - x₀) * stateTransition P s (x₀ - x)).mulVec (Y x) := by
          rw [← stateTransition_add]
          have : (x - x₀) + (x₀ - x) = 0 := by ring
          rw [this, stateTransition_zero]
    _ = (stateTransition P s (x - x₀)).mulVec (Z x) := by
          rw [← mulVec_mulVec]
    _ = (stateTransition P s (x - x₀)).mulVec (Y x₀) := by rw [hZx]

private lemma scalar_ode_iff_firstOrder (P : TimoshenkoBeamParams) (s : ℂ) {a b : ℝ}
    (w wx wxx ψ ψx ψxx : ℝ → ℂ)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (wx x) x)
    (hwx : ∀ x ∈ Icc a b, HasDerivAt wx (wxx x) x)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ Icc a b, HasDerivAt ψx (ψxx x) x)
    (hode_w : ∀ x ∈ Icc a b,
      (P.shearStiffness : ℂ) * (wxx x - ψx x) - (P.linearDensity : ℂ) * s ^ 2 * w x = 0)
    (hode_ψ : ∀ x ∈ Icc a b,
      (P.bendingStiffness : ℂ) * ψxx x + (P.shearStiffness : ℂ) * (wx x - ψ x) -
        (P.rotaryInertia : ℂ) * s ^ 2 * ψ x = 0) :
    ∀ x ∈ Icc a b, ∀ i : Fin 4,
      HasDerivAt (fun y ↦ (![w y, wx y, ψ y, ψx y] : Fin 4 → ℂ) i)
        ((systemMatrix P s).mulVec ![w x, wx x, ψ x, ψx x] i) x := by
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  intro x hx i
  fin_cases i
  · simp only [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine (hw x hx).congr_deriv ?_
    ring
  · simp only [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hwxx : wxx x = coeffA P s * w x + ψx x := by
      have h1 := hode_w x hx
      unfold coeffA
      field_simp [hK] at h1 ⊢
      linear_combination h1
    refine (hwx x hx).congr_deriv ?_
    rw [hwxx]
    ring
  · simp only [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine (hψ x hx).congr_deriv ?_
    ring
  · simp only [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hψxx : ψxx x = coeffB P * wx x + coeffC P s * ψ x := by
      have h2 := hode_ψ x hx
      unfold coeffC coeffB
      field_simp [hEI] at h2 ⊢
      linear_combination h2
    refine (hψx x hx).congr_deriv ?_
    rw [hψxx]
    ring

end MatrixODE

section BoundaryMatrix

/-- Boundary-interface matrix `\mathcal{M}(s) ∈ ℂ^{4×4}` enforcing eq. `(2.7)` on the general
solution of eqs. `(2.5)`–`(2.6)` (eq. `(2.11)`, `Preprint.tex:244-251`). -/
noncomputable def boundaryMatrix (P : TimoshenkoBeamParams) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let EL := stateTransition P s P.shakerPos
  let ER := stateTransition P s (P.shakerPos - P.length)
  let z := (P.shakerMass : ℂ) * s ^ 2 + (P.springStiffness : ℂ) + (P.dampingCoeff : ℂ) * s
  ![![EL 0 1, EL 0 2, -ER 0 1, -ER 0 2],
    ![EL 2 1, EL 2 2, -ER 2 1, -ER 2 2],
    ![EL 3 1, EL 3 2, -ER 3 1, -ER 3 2],
    ![(P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1,
      (P.shearStiffness : ℂ) * EL 1 2 + z * EL 0 2,
      -(P.shearStiffness : ℂ) * ER 1 1,
      -(P.shearStiffness : ℂ) * ER 1 2]]

theorem boundaryMatrix_def (P : TimoshenkoBeamParams) (s : ℂ) :
    boundaryMatrix P s =
      let EL := stateTransition P s P.shakerPos
      let ER := stateTransition P s (P.shakerPos - P.length)
      let z := (P.shakerMass : ℂ) * s ^ 2 + (P.springStiffness : ℂ) + (P.dampingCoeff : ℂ) * s
      ![![EL 0 1, EL 0 2, -ER 0 1, -ER 0 2],
        ![EL 2 1, EL 2 2, -ER 2 1, -ER 2 2],
        ![EL 3 1, EL 3 2, -ER 3 1, -ER 3 2],
        ![(P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1,
          (P.shearStiffness : ℂ) * EL 1 2 + z * EL 0 2,
          -(P.shearStiffness : ℂ) * ER 1 1,
          -(P.shearStiffness : ℂ) * ER 1 2]] := by
  unfold boundaryMatrix
  rfl

/-- Set `S = {s ∈ ℂ | \det(\mathcal{M}(s)) ≠ 0}` of regular Laplace frequencies
(`Preprint.tex:310`). -/
def regularFreqSet (P : TimoshenkoBeamParams) : Set ℂ :=
  {s : ℂ | (boundaryMatrix P s).det ≠ 0}

@[simp]
theorem mem_regularFreqSet_iff (P : TimoshenkoBeamParams) (s : ℂ) :
    s ∈ regularFreqSet P ↔ (boundaryMatrix P s).det ≠ 0 :=
  (by unfold regularFreqSet; rfl : s ∈ regularFreqSet P ↔ _)

/-- Construct a `LaplaceBVP P s U` from any boundary data vector
`η = (W₁⁰, Ψ₀⁰, W₁ˡ, Ψ₀ˡ)ᵀ` solving `\mathcal{M}(s) η = (0, 0, 0, U)ᵀ`
(`Preprint.tex:232-241, 294-304`). -/
noncomputable def laplaceBVPOfBoundaryVec (P : TimoshenkoBeamParams) (s U : ℂ)
    (η : Fin 4 → ℂ) (hη : (boundaryMatrix P s).mulVec η = ![0, 0, 0, U]) :
    LaplaceBVP P s U :=
  let vL : Fin 4 → ℂ := ![0, η 0, η 1, 0]
  let vR : Fin 4 → ℂ := ![0, η 2, η 3, 0]
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have hrow0 : (boundaryMatrix P s).mulVec η 0 = 0 := by
    simpa using congrFun hη 0
  have hrow1 : (boundaryMatrix P s).mulVec η 1 = 0 := by
    simpa using congrFun hη 1
  have hrow2 : (boundaryMatrix P s).mulVec η 2 = 0 := by
    simpa using congrFun hη 2
  have hrow3 : (boundaryMatrix P s).mulVec η 3 = U := by
    simpa using congrFun hη 3
  { wL := fun x ↦ (stateTransition P s x).mulVec vL 0
    wxL := fun x ↦ (stateTransition P s x).mulVec vL 1
    wxxL := fun x ↦ (systemMatrix P s).mulVec ((stateTransition P s x).mulVec vL) 1
    ψL := fun x ↦ (stateTransition P s x).mulVec vL 2
    ψxL := fun x ↦ (stateTransition P s x).mulVec vL 3
    ψxxL := fun x ↦ (systemMatrix P s).mulVec ((stateTransition P s x).mulVec vL) 3
    wR := fun x ↦ (stateTransition P s (x - P.length)).mulVec vR 0
    wxR := fun x ↦ (stateTransition P s (x - P.length)).mulVec vR 1
    wxxR := fun x ↦ (systemMatrix P s).mulVec ((stateTransition P s (x - P.length)).mulVec vR) 1
    ψR := fun x ↦ (stateTransition P s (x - P.length)).mulVec vR 2
    ψxR := fun x ↦ (stateTransition P s (x - P.length)).mulVec vR 3
    ψxxR := fun x ↦ (systemMatrix P s).mulVec ((stateTransition P s (x - P.length)).mulVec vR) 3
    hasDerivAt_wL := fun x _ ↦ by
      convert hasDerivAt_stateTransition_mulVec P s 0 vL 0 x using 1
      · simp
      · simp [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    hasDerivAt_wxL := fun x _ ↦ by
      simpa using hasDerivAt_stateTransition_mulVec P s 0 vL 1 x
    hasDerivAt_ψL := fun x _ ↦ by
      convert hasDerivAt_stateTransition_mulVec P s 0 vL 2 x using 1
      · simp
      · simp [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    hasDerivAt_ψxL := fun x _ ↦ by
      simpa using hasDerivAt_stateTransition_mulVec P s 0 vL 3 x
    hasDerivAt_wR := fun x _ ↦ by
      convert hasDerivAt_stateTransition_mulVec P s P.length vR 0 x using 1
      simp [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    hasDerivAt_wxR := fun x _ ↦ hasDerivAt_stateTransition_mulVec P s P.length vR 1 x
    hasDerivAt_ψR := fun x _ ↦ by
      convert hasDerivAt_stateTransition_mulVec P s P.length vR 2 x using 1
      simp [systemMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    hasDerivAt_ψxR := fun x _ ↦ hasDerivAt_stateTransition_mulVec P s P.length vR 3 x
    ode_wL := fun x _ ↦ by
      simp [systemMatrix, coeffA, mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [hK]
      ring
    ode_ψL := fun x _ ↦ by
      simp [systemMatrix, coeffB, coeffC, mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [hEI]
      ring
    ode_wR := fun x _ ↦ by
      simp [systemMatrix, coeffA, mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [hK]
      ring
    ode_ψR := fun x _ ↦ by
      simp [systemMatrix, coeffB, coeffC, mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [hEI]
      ring
    bc_w_zero := by simp [vL]
    bc_ψx_zero := by simp [vL]
    bc_w_length := by simp [vR]
    bc_ψx_length := by simp [vR]
    ifc_w := by
      simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, vL, vR] at hrow0 ⊢
      linear_combination hrow0
    ifc_ψ := by
      simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, vL, vR] at hrow1 ⊢
      linear_combination hrow1
    ifc_ψx := by
      simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, vL, vR] at hrow2 ⊢
      linear_combination hrow2
    ifc_force := by
      simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, vL, vR] at hrow3 ⊢
      linear_combination hrow3 }

/-- Every solution `sol : LaplaceBVP P s U` is uniquely determined by its boundary vector
`η = (W'(0, s), Ψ(0, s), W'(ℓ, s), Ψ(ℓ, s))ᵀ`, which satisfies
`\mathcal{M}(s) η = (0, 0, 0, U)ᵀ` (`Preprint.tex:232-241`). -/
theorem laplaceBVP_boundaryVec_eq (P : TimoshenkoBeamParams) (s U : ℂ) (sol : LaplaceBVP P s U) :
    let η : Fin 4 → ℂ := ![sol.wxL 0, sol.ψL 0, sol.wxR P.length, sol.ψR P.length]
    (boundaryMatrix P s).mulVec η = ![0, 0, 0, U] ∧
      (∀ x ∈ Icc 0 P.shakerPos,
        ![sol.wL x, sol.wxL x, sol.ψL x, sol.ψxL x] =
          (stateTransition P s x).mulVec ![0, η 0, η 1, 0]) ∧
      (∀ x ∈ Icc P.shakerPos P.length,
        ![sol.wR x, sol.wxR x, sol.ψR x, sol.ψxR x] =
          (stateTransition P s (x - P.length)).mulVec ![0, η 2, η 3, 0]) := by
  have h0_le : (0 : ℝ) ≤ P.shakerPos := le_of_lt P.shakerPos_pos
  have hl_le : P.shakerPos ≤ P.length := le_of_lt P.shakerPos_lt_length
  have hL_ode := scalar_ode_iff_firstOrder P s sol.wL sol.wxL sol.wxxL sol.ψL sol.ψxL sol.ψxxL
    sol.hasDerivAt_wL sol.hasDerivAt_wxL sol.hasDerivAt_ψL sol.hasDerivAt_ψxL
    sol.ode_wL sol.ode_ψL
  have hR_ode := scalar_ode_iff_firstOrder P s sol.wR sol.wxR sol.wxxR sol.ψR sol.ψxR sol.ψxxR
    sol.hasDerivAt_wR sol.hasDerivAt_wxR sol.hasDerivAt_ψR sol.hasDerivAt_ψxR
    sol.ode_wR sol.ode_ψR
  have hL_sol : ∀ x ∈ Icc 0 P.shakerPos,
      ![sol.wL x, sol.wxL x, sol.ψL x, sol.ψxL x] =
        (stateTransition P s x).mulVec ![0, sol.wxL 0, sol.ψL 0, 0] := by
    intro x hx
    have huniq := ode_firstOrder_unique P s ⟨le_rfl, h0_le⟩
      (fun y ↦ ![sol.wL y, sol.wxL y, sol.ψL y, sol.ψxL y]) hL_ode x hx
    simpa [sol.bc_w_zero, sol.bc_ψx_zero] using huniq
  have hR_sol : ∀ x ∈ Icc P.shakerPos P.length,
      ![sol.wR x, sol.wxR x, sol.ψR x, sol.ψxR x] =
        (stateTransition P s (x - P.length)).mulVec ![0, sol.wxR P.length, sol.ψR P.length, 0] := by
    intro x hx
    have huniq := ode_firstOrder_unique P s ⟨hl_le, le_rfl⟩
      (fun y ↦ ![sol.wR y, sol.wxR y, sol.ψR y, sol.ψxR y]) hR_ode x hx
    simpa [sol.bc_w_length, sol.bc_ψx_length] using huniq
  have hL_at := hL_sol P.shakerPos ⟨h0_le, le_rfl⟩
  have hR_at := hR_sol P.shakerPos ⟨le_rfl, hl_le⟩
  have hwL_at : sol.wL P.shakerPos =
      (stateTransition P s P.shakerPos).mulVec ![0, sol.wxL 0, sol.ψL 0, 0] 0 :=
    congrFun hL_at 0
  have hwxL_at : sol.wxL P.shakerPos =
      (stateTransition P s P.shakerPos).mulVec ![0, sol.wxL 0, sol.ψL 0, 0] 1 :=
    congrFun hL_at 1
  have hψL_at : sol.ψL P.shakerPos =
      (stateTransition P s P.shakerPos).mulVec ![0, sol.wxL 0, sol.ψL 0, 0] 2 :=
    congrFun hL_at 2
  have hψxL_at : sol.ψxL P.shakerPos =
      (stateTransition P s P.shakerPos).mulVec ![0, sol.wxL 0, sol.ψL 0, 0] 3 :=
    congrFun hL_at 3
  have hwR_at : sol.wR P.shakerPos =
      (stateTransition P s (P.shakerPos - P.length)).mulVec
        ![0, sol.wxR P.length, sol.ψR P.length, 0] 0 :=
    congrFun hR_at 0
  have hwxR_at : sol.wxR P.shakerPos =
      (stateTransition P s (P.shakerPos - P.length)).mulVec
        ![0, sol.wxR P.length, sol.ψR P.length, 0] 1 :=
    congrFun hR_at 1
  have hψR_at : sol.ψR P.shakerPos =
      (stateTransition P s (P.shakerPos - P.length)).mulVec
        ![0, sol.wxR P.length, sol.ψR P.length, 0] 2 :=
    congrFun hR_at 2
  have hψxR_at : sol.ψxR P.shakerPos =
      (stateTransition P s (P.shakerPos - P.length)).mulVec
        ![0, sol.wxR P.length, sol.ψR P.length, 0] 3 :=
    congrFun hR_at 3
  refine ⟨?_, hL_sol, hR_sol⟩
  ext i
  fin_cases i
  · have h := sol.ifc_w
    rw [hwL_at, hwR_at] at h
    simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at h ⊢
    linear_combination h
  · have h := sol.ifc_ψ
    rw [hψL_at, hψR_at] at h
    simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at h ⊢
    linear_combination h
  · have h := sol.ifc_ψx
    rw [hψxL_at, hψxR_at] at h
    simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at h ⊢
    linear_combination h
  · have h := sol.ifc_force
    rw [hwL_at, hwxL_at, hwxR_at] at h
    simp [boundaryMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at h ⊢
    linear_combination h

/-- Unique explicit solution of `LaplaceBVP P s U` for `s ∈ S` (`Preprint.tex:292-304`). -/
noncomputable def laplaceBVPSolution (P : TimoshenkoBeamParams) (s U : ℂ)
    (hs : s ∈ regularFreqSet P) : LaplaceBVP P s U :=
  let Minv := (boundaryMatrix P s)⁻¹
  let η : Fin 4 → ℂ := ![Minv 0 3 * U, Minv 1 3 * U, Minv 2 3 * U, Minv 3 3 * U]
  laplaceBVPOfBoundaryVec P s U η (by
    have hmul : (boundaryMatrix P s * Minv).mulVec ![0, 0, 0, U] = ![0, 0, 0, U] := by
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs), one_mulVec]
    convert hmul using 1
    rw [← mulVec_mulVec]
    congr 1
    ext i
    fin_cases i <;>
      simp [η, Minv, mulVec, dotProduct, Fin.sum_univ_four])

/-- Existence and uniqueness of solutions to eqs. `(2.5)`–`(2.7)` for all regular
frequencies `s ∈ S` (`Preprint.tex:292`). -/
theorem existsUnique_laplaceBVP_of_mem_regularFreqSet (P : TimoshenkoBeamParams)
    {s : ℂ} (hs : s ∈ regularFreqSet P) (U : ℂ) :
    ∃ sol : LaplaceBVP P s U, ∀ sol' : LaplaceBVP P s U,
      (∀ x ∈ Icc 0 P.shakerPos, sol'.wL x = sol.wL x ∧ sol'.ψL x = sol.ψL x) ∧
      (∀ x ∈ Icc P.shakerPos P.length, sol'.wR x = sol.wR x ∧ sol'.ψR x = sol.ψR x) := by
  refine ⟨laplaceBVPSolution P s U hs, fun sol' ↦ ?_⟩
  obtain ⟨hη', hL', hR'⟩ := laplaceBVP_boundaryVec_eq P s U sol'
  obtain ⟨hη, hL, hR⟩ := laplaceBVP_boundaryVec_eq P s U (laplaceBVPSolution P s U hs)
  have hdet : IsUnit (boundaryMatrix P s).det := isUnit_iff_ne_zero.mpr hs
  have heq_η :
      (![sol'.wxL 0, sol'.ψL 0, sol'.wxR P.length, sol'.ψR P.length] : Fin 4 → ℂ) =
        ![(laplaceBVPSolution P s U hs).wxL 0, (laplaceBVPSolution P s U hs).ψL 0,
          (laplaceBVPSolution P s U hs).wxR P.length,
          (laplaceBVPSolution P s U hs).ψR P.length] := by
    have h1 := congrArg ((boundaryMatrix P s)⁻¹.mulVec) (hη'.trans hη.symm)
    rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, one_mulVec] at h1
    exact h1
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hLx' := hL' x hx
    have hLx := hL x hx
    rw [heq_η] at hLx'
    exact ⟨congrFun (hLx'.trans hLx.symm) 0, congrFun (hLx'.trans hLx.symm) 2⟩
  · have hRx' := hR' x hx
    have hRx := hR x hx
    rw [heq_η] at hRx'
    exact ⟨congrFun (hRx'.trans hRx.symm) 0, congrFun (hRx'.trans hRx.symm) 2⟩

/-- Converse uniqueness criterion (`Preprint.tex:254-255`): if the homogeneous Laplace BVP at `s`
has only the trivial boundary trace, then `\det(\mathcal{M}(s)) ≠ 0`, i.e., `s ∈ S`. -/
theorem mem_regularFreqSet_of_unique_laplaceBVP (P : TimoshenkoBeamParams) (s : ℂ)
    (huniq : ∀ sol : LaplaceBVP P s 0,
      sol.wxL 0 = 0 ∧ sol.ψL 0 = 0 ∧ sol.wxR P.length = 0 ∧ sol.ψR P.length = 0) :
    s ∈ regularFreqSet P := by
  rw [mem_regularFreqSet_iff]
  intro hdet
  obtain ⟨η, hη_ne, hη_ker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  let sol := laplaceBVPOfBoundaryVec P s 0 η (by
    ext i
    fin_cases i <;> exact congrFun hη_ker _)
  have htriv := huniq sol
  apply hη_ne
  ext i
  fin_cases i
  · simpa [sol, laplaceBVPOfBoundaryVec, mulVec, dotProduct, Fin.sum_univ_four] using htriv.1
  · simpa [sol, laplaceBVPOfBoundaryVec, mulVec, dotProduct, Fin.sum_univ_four] using htriv.2.1
  · simpa [sol, laplaceBVPOfBoundaryVec, mulVec, dotProduct, Fin.sum_univ_four] using htriv.2.2.1
  · simpa [sol, laplaceBVPOfBoundaryVec, mulVec, dotProduct, Fin.sum_univ_four] using htriv.2.2.2

end BoundaryMatrix

section TransferFunctions

/-- Analytical transfer function `H₁(s) = Y₁(s) / U(s)` for transversal deflection
`y₁(t) = w(ℓₖ, t)` (Proposition 2.1, `Preprint.tex:313-316`). -/
noncomputable def transferFunction₁ (P : TimoshenkoBeamParams) (s : ℂ) : ℂ :=
  let Minv := (boundaryMatrix P s)⁻¹
  if P.sensorPos ≤ P.shakerPos then
    let Ek := stateTransition P s P.sensorPos
    Ek 0 1 * Minv 0 3 + Ek 0 2 * Minv 1 3
  else
    let Ekl := stateTransition P s (P.sensorPos - P.length)
    Ekl 0 1 * Minv 2 3 + Ekl 0 2 * Minv 3 3

/-- Unfolding equation for `transferFunction₁`. -/
theorem transferFunction₁_def (P : TimoshenkoBeamParams) (s : ℂ) :
    transferFunction₁ P s =
      let Minv := (boundaryMatrix P s)⁻¹
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s P.sensorPos
        Ek 0 1 * Minv 0 3 + Ek 0 2 * Minv 1 3
      else
        let Ekl := stateTransition P s (P.sensorPos - P.length)
        Ekl 0 1 * Minv 2 3 + Ekl 0 2 * Minv 3 3 := by
  unfold transferFunction₁
  rfl

/-- Analytical transfer function `H₂(s) = Y₂(s) / U(s)` for flexural curvature
`y₂(t) = ψ'(ℓₖ, t)` (Proposition 2.1, `Preprint.tex:317-320`). -/
noncomputable def transferFunction₂ (P : TimoshenkoBeamParams) (s : ℂ) : ℂ :=
  let Minv := (boundaryMatrix P s)⁻¹
  if P.sensorPos ≤ P.shakerPos then
    let Ek := stateTransition P s P.sensorPos
    Ek 3 1 * Minv 0 3 + Ek 3 2 * Minv 1 3
  else
    let Ekl := stateTransition P s (P.sensorPos - P.length)
    Ekl 3 1 * Minv 2 3 + Ekl 3 2 * Minv 3 3

/-- Unfolding equation for `transferFunction₂`. -/
theorem transferFunction₂_def (P : TimoshenkoBeamParams) (s : ℂ) :
    transferFunction₂ P s =
      let Minv := (boundaryMatrix P s)⁻¹
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s P.sensorPos
        Ek 3 1 * Minv 0 3 + Ek 3 2 * Minv 1 3
      else
        let Ekl := stateTransition P s (P.sensorPos - P.length)
        Ekl 3 1 * Minv 2 3 + Ekl 3 2 * Minv 3 3 := by
  unfold transferFunction₂
  rfl

/-- Proposition 2.1 (deflection output, `Preprint.tex:313-316`): for every
`s ∈ S = {s ∈ ℂ | \det(\mathcal{M}(s)) ≠ 0}` and any solution of eqs. `(2.5)`–`(2.7)`,
`Y₁(s) = H₁(s) U`. -/
theorem laplaceBVP_output₁_eq (P : TimoshenkoBeamParams) {s : ℂ} (hs : s ∈ regularFreqSet P)
    (U : ℂ) (sol : LaplaceBVP P s U) :
    sol.output₁ = transferFunction₁ P s * U := by
  obtain ⟨hη, hL, hR⟩ := laplaceBVP_boundaryVec_eq P s U sol
  have hdet : IsUnit (boundaryMatrix P s).det := isUnit_iff_ne_zero.mpr hs
  have hsol_η :
      (![sol.wxL 0, sol.ψL 0, sol.wxR P.length, sol.ψR P.length] : Fin 4 → ℂ) =
        (boundaryMatrix P s)⁻¹.mulVec ![0, 0, 0, U] := by
    have h1 := congrArg ((boundaryMatrix P s)⁻¹.mulVec) hη
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h1
    exact h1
  have hη0 : sol.wxL 0 = (boundaryMatrix P s)⁻¹ 0 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 0
  have hη1 : sol.ψL 0 = (boundaryMatrix P s)⁻¹ 1 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 1
  have hη2 : sol.wxR P.length = (boundaryMatrix P s)⁻¹ 2 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 2
  have hη3 : sol.ψR P.length = (boundaryMatrix P s)⁻¹ 3 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 3
  rw [LaplaceBVP.output₁_def]
  unfold transferFunction₁
  split_ifs with hk
  · have hwL := congrFun (hL P.sensorPos ⟨P.sensorPos_nonneg, hk⟩) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at hwL
    calc
      sol.wL P.sensorPos =
          (![sol.wL P.sensorPos, sol.wxL P.sensorPos, sol.ψL P.sensorPos, sol.ψxL P.sensorPos] :
            Fin 4 → ℂ) 0 := rfl
      _ = _ := hwL
      _ = (stateTransition P s P.sensorPos 0 1 * (boundaryMatrix P s)⁻¹ 0 3 +
            stateTransition P s P.sensorPos 0 2 * (boundaryMatrix P s)⁻¹ 1 3) * U := by
          rw [hη0, hη1]
          change stateTransition P s P.sensorPos 0 0 * 0 +
              stateTransition P s P.sensorPos 0 1 * ((boundaryMatrix P s)⁻¹ 0 3 * U) +
              stateTransition P s P.sensorPos 0 2 * ((boundaryMatrix P s)⁻¹ 1 3 * U) +
              stateTransition P s P.sensorPos 0 3 * 0 = _
          ring
  · push Not at hk
    have hwR := congrFun (hR P.sensorPos ⟨le_of_lt hk, P.sensorPos_le_length⟩) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at hwR
    calc
      sol.wR P.sensorPos =
          (![sol.wR P.sensorPos, sol.wxR P.sensorPos, sol.ψR P.sensorPos, sol.ψxR P.sensorPos] :
            Fin 4 → ℂ) 0 := rfl
      _ = _ := hwR
      _ = (stateTransition P s (P.sensorPos - P.length) 0 1 * (boundaryMatrix P s)⁻¹ 2 3 +
            stateTransition P s (P.sensorPos - P.length) 0 2 * (boundaryMatrix P s)⁻¹ 3 3) * U := by
          rw [hη2, hη3]
          change stateTransition P s (P.sensorPos - P.length) 0 0 * 0 +
              stateTransition P s (P.sensorPos - P.length) 0 1 * ((boundaryMatrix P s)⁻¹ 2 3 * U) +
              stateTransition P s (P.sensorPos - P.length) 0 2 * ((boundaryMatrix P s)⁻¹ 3 3 * U) +
              stateTransition P s (P.sensorPos - P.length) 0 3 * 0 = _
          ring

/-- Proposition 2.1 (curvature output, `Preprint.tex:317-320`): for every
`s ∈ S = {s ∈ ℂ | \det(\mathcal{M}(s)) ≠ 0}` and any solution of eqs. `(2.5)`–`(2.7)`,
`Y₂(s) = H₂(s) U`. -/
theorem laplaceBVP_output₂_eq (P : TimoshenkoBeamParams) {s : ℂ} (hs : s ∈ regularFreqSet P)
    (U : ℂ) (sol : LaplaceBVP P s U) :
    sol.output₂ = transferFunction₂ P s * U := by
  obtain ⟨hη, hL, hR⟩ := laplaceBVP_boundaryVec_eq P s U sol
  have hdet : IsUnit (boundaryMatrix P s).det := isUnit_iff_ne_zero.mpr hs
  have hsol_η :
      (![sol.wxL 0, sol.ψL 0, sol.wxR P.length, sol.ψR P.length] : Fin 4 → ℂ) =
        (boundaryMatrix P s)⁻¹.mulVec ![0, 0, 0, U] := by
    have h1 := congrArg ((boundaryMatrix P s)⁻¹.mulVec) hη
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h1
    exact h1
  have hη0 : sol.wxL 0 = (boundaryMatrix P s)⁻¹ 0 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 0
  have hη1 : sol.ψL 0 = (boundaryMatrix P s)⁻¹ 1 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 1
  have hη2 : sol.wxR P.length = (boundaryMatrix P s)⁻¹ 2 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 2
  have hη3 : sol.ψR P.length = (boundaryMatrix P s)⁻¹ 3 3 * U := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hsol_η 3
  rw [LaplaceBVP.output₂_def]
  unfold transferFunction₂
  split_ifs with hk
  · have hψxL := congrFun (hL P.sensorPos ⟨P.sensorPos_nonneg, hk⟩) 3
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at hψxL
    calc
      sol.ψxL P.sensorPos =
          (![sol.wL P.sensorPos, sol.wxL P.sensorPos, sol.ψL P.sensorPos, sol.ψxL P.sensorPos] :
            Fin 4 → ℂ) 3 := rfl
      _ = _ := hψxL
      _ = (stateTransition P s P.sensorPos 3 1 * (boundaryMatrix P s)⁻¹ 0 3 +
            stateTransition P s P.sensorPos 3 2 * (boundaryMatrix P s)⁻¹ 1 3) * U := by
          rw [hη0, hη1]
          change stateTransition P s P.sensorPos 3 0 * 0 +
              stateTransition P s P.sensorPos 3 1 * ((boundaryMatrix P s)⁻¹ 0 3 * U) +
              stateTransition P s P.sensorPos 3 2 * ((boundaryMatrix P s)⁻¹ 1 3 * U) +
              stateTransition P s P.sensorPos 3 3 * 0 = _
          ring
  · push Not at hk
    have hψxR := congrFun (hR P.sensorPos ⟨le_of_lt hk, P.sensorPos_le_length⟩) 3
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at hψxR
    calc
      sol.ψxR P.sensorPos =
          (![sol.wR P.sensorPos, sol.wxR P.sensorPos, sol.ψR P.sensorPos, sol.ψxR P.sensorPos] :
            Fin 4 → ℂ) 3 := rfl
      _ = _ := hψxR
      _ = (stateTransition P s (P.sensorPos - P.length) 3 1 * (boundaryMatrix P s)⁻¹ 2 3 +
            stateTransition P s (P.sensorPos - P.length) 3 2 * (boundaryMatrix P s)⁻¹ 3 3) * U := by
          rw [hη2, hη3]
          change stateTransition P s (P.sensorPos - P.length) 3 0 * 0 +
              stateTransition P s (P.sensorPos - P.length) 3 1 * ((boundaryMatrix P s)⁻¹ 2 3 * U) +
              stateTransition P s (P.sensorPos - P.length) 3 2 * ((boundaryMatrix P s)⁻¹ 3 3 * U) +
              stateTransition P s (P.sensorPos - P.length) 3 3 * 0 = _
          ring

end TransferFunctions

end Papers.arxiv_2607_15802

end
