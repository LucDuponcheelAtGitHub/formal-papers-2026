module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiahua Jiang and Carmeliza Navasca, "Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation", arXiv:2605.21885, https://arxiv.org/abs/2605.21885. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_21885.OptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# SDRE Stability Counterexample and Sharp Repaired Theorems (Section 2.2)

Formalization of the Section 2.2 stability statement discrepancy in Jiang and Navasca (2026),
`main.tex` (`arXiv:2605.21885`, dated 2026-05-21, lines 199-200):

Section 2.2 asserts that pointwise Hurwitz stability of `A(x) + B K(x)` (all eigenvalues having
strictly negative real part) implies `x(t) → 0` as `t → ∞`. While this holds for constant-matrix
ARE systems and under a common constant quadratic Lyapunov certificate, it fails for general
smooth state-dependent SDRE systems, even when `Q, R, Π(x)` are globally positive definite, `A`
and `Π` are `C^∞`, and `Π(x)` solves the SDRE identically at every state `x ∈ ℝ²`.

## Main declarations

* Explicit counterexample matrices and trajectory: `SDREErrata.rotScale`, `SDREErrata.swapMat`,
  `SDREErrata.skewJ`, `SDREErrata.piErrata`, `SDREErrata.sErrata`, `SDREErrata.mErrata`,
  `SDREErrata.aErrata`, `SDREErrata.bErrata`, `SDREErrata.qErrata`, `SDREErrata.rErrata`,
  `SDREErrata.kErrata`, `SDREErrata.xErrata`.
* Positive definiteness, smoothness, and SDRE verification: `SDREErrata.qErrata_posDef`,
  `SDREErrata.rErrata_posDef`, `SDREErrata.piErrata_isSymm`, `SDREErrata.piErrata_posDef`,
  `SDREErrata.piErrata_contDiff`, `SDREErrata.mErrata_contDiff`, `SDREErrata.aErrata_contDiff`,
  `SDREErrata.kErrata_contDiff`, `SDREErrata.sdreResidual_piErrata_eq_zero`,
  `SDREErrata.closedLoop_eq_mErrata`, `SDREErrata.closedLoop_isHurwitzStable`.
* Periodic non-decaying closed-loop solution and bundled counterexample:
  `SDREErrata.hasDerivAt_xErrata`, `SDREErrata.xErrata_dot_self`,
  `SDREErrata.xErrata_not_tendsto_zero`, `SDREErrata.section_two_two_stability_counterexample`.
* Sharp repaired theorems and sharpness diagnostics:
  `SDREErrata.repaired_sdre_constant_decay`, `SDREErrata.repaired_sdre_common_lyapunov_decay`,
  `SDREErrata.repaired_sdre_common_solution_decay`, `SDREErrata.frozen_errata_closedLoop_decay`,
  `SDREErrata.aErrata_nonconstant`, `SDREErrata.piErrata_nonconstant`,
  `SDREErrata.no_common_lyapunov_for_errata`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.21885`, dated 2026-05-21),
Section 2.2 (SDRE, lines 188-200).

See `README.md` for formalization notes.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2605_21885.SDREErrata

/-! ### 1. Explicit `2 × 2` SDRE Counterexample Construction -/

section CounterexampleDefs

/-- Rotation-scaling matrix `[[y 0, -y 1], [y 1, y 0]]` on `Fin 2 → ℝ`. -/
def rotScale (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then y 0 else -y 1) else (if j = 0 then y 1 else y 0)

theorem rotScale_def (y : Fin 2 → ℝ) :
    rotScale y = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then y 0 else -y 1) else (if j = 0 then y 1 else y 0) := (rfl)

@[simp, grind =] theorem rotScale_apply (y : Fin 2 → ℝ) (i j : Fin 2) :
    rotScale y i j =
      if i = 0 then (if j = 0 then y 0 else -y 1) else (if j = 0 then y 1 else y 0) := (rfl)

/-- Coordinate-swap matrix `[[0, 1], [1, 0]]`. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem swapMat_def : swapMat = Matrix.of fun i j ↦ if i = j then 0 else 1 := (rfl)

@[simp, grind =] theorem swapMat_apply (i j : Fin 2) :
    swapMat i j = if i = j then 0 else 1 := (rfl)

/-- Skew-symmetric rotation generator `[[0, 1], [-1, 0]]`. -/
def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1

theorem skewJ_def :
    skewJ = Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1 := (rfl)

@[simp, grind =] theorem skewJ_apply (i j : Fin 2) :
    skewJ i j = if i = j then 0 else if i = 0 then 1 else -1 := (rfl)

/-- State-dependent positive-definite Riccati solution
`(1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) • 1 + rotScale y * swapMat * (rotScale y)ᵀ`. -/
def piErrata (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    rotScale y * swapMat * (rotScale y)ᵀ

theorem piErrata_def (y : Fin 2 → ℝ) :
    piErrata y = (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      rotScale y * swapMat * (rotScale y)ᵀ := (rfl)

@[simp, grind =] theorem piErrata_zero_zero (y : Fin 2 → ℝ) :
    piErrata y 0 0 = 1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2 - 2 * y 0 * y 1 := by
  simp only [piErrata_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    rotScale_apply, swapMat_apply, ↓reduceIte, Fin.reduceEq]
  ring

@[simp, grind =] theorem piErrata_zero_one (y : Fin 2 → ℝ) :
    piErrata y 0 1 = y 0 ^ 2 - y 1 ^ 2 := by
  simp only [piErrata_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, zero_add,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    rotScale_apply, swapMat_apply, ↓reduceIte, Fin.reduceEq]
  ring

@[simp, grind =] theorem piErrata_one_zero (y : Fin 2 → ℝ) :
    piErrata y 1 0 = y 0 ^ 2 - y 1 ^ 2 := by
  simp only [piErrata_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, zero_add,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    rotScale_apply, swapMat_apply, ↓reduceIte, Fin.reduceEq]
  ring

@[simp, grind =] theorem piErrata_one_one (y : Fin 2 → ℝ) :
    piErrata y 1 1 = 1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 2 * y 0 * y 1 := by
  simp only [piErrata_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    rotScale_apply, swapMat_apply, ↓reduceIte, Fin.reduceEq]
  ring

/-- Auxiliary matrix `-(1 / 2) • (piErrata y * piErrata y + 3 • 1) + 6 • skewJ`. -/
noncomputable def sErrata (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 / 2 : ℝ) • (piErrata y * piErrata y + (3 : ℝ) • 1) + (6 : ℝ) • skewJ

theorem sErrata_def (y : Fin 2 → ℝ) :
    sErrata y = -(1 / 2 : ℝ) • (piErrata y * piErrata y + (3 : ℝ) • 1) + (6 : ℝ) • skewJ := (rfl)

/-- Closed-loop matrix `(piErrata y)⁻¹ * sErrata y`. -/
noncomputable def mErrata (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (piErrata y)⁻¹ * sErrata y

theorem mErrata_def (y : Fin 2 → ℝ) : mErrata y = (piErrata y)⁻¹ * sErrata y := (rfl)

/-- Open-loop drift matrix `mErrata y + piErrata y`. -/
noncomputable def aErrata (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mErrata y + piErrata y

theorem aErrata_def (y : Fin 2 → ℝ) : aErrata y = mErrata y + piErrata y := (rfl)

/-- Constant input matrix `fun _ ↦ 1`. -/
def bErrata : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

theorem bErrata_def : bErrata = fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

@[simp, grind =] theorem bErrata_apply (y : Fin 2 → ℝ) : bErrata y = 1 := (rfl)

/-- Positive-definite state-cost matrix `(3 : ℝ) • 1`. -/
def qErrata : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1

theorem qErrata_def : qErrata = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

/-- Positive-definite control-cost matrix `1`. -/
def rErrata : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem rErrata_def : rErrata = (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

/-- State-dependent SDRE feedback gain `-rErrata⁻¹ * (bErrata y)ᵀ * piErrata y`. -/
noncomputable def kErrata (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -rErrata⁻¹ * (bErrata y)ᵀ * piErrata y

theorem kErrata_def (y : Fin 2 → ℝ) :
    kErrata y = -rErrata⁻¹ * (bErrata y)ᵀ * piErrata y := (rfl)

@[simp, grind =] theorem kErrata_eq (y : Fin 2 → ℝ) : kErrata y = -piErrata y := by
  rw [kErrata_def, rErrata_def, bErrata_apply]
  simp only [inv_one, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul]

/-- Unit-circle periodic trajectory `t ↦ ![Real.cos (4 * t), -Real.sin (4 * t)]`. -/
noncomputable def xErrata : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos (4 * t), -Real.sin (4 * t)]

theorem xErrata_def : xErrata = fun t ↦ ![Real.cos (4 * t), -Real.sin (4 * t)] := (rfl)

@[simp, grind =] theorem xErrata_zero (t : ℝ) : xErrata t 0 = Real.cos (4 * t) := (rfl)

@[simp, grind =] theorem xErrata_one (t : ℝ) : xErrata t 1 = -Real.sin (4 * t) := (rfl)

end CounterexampleDefs

/-! ### 2. Positive Definiteness, Explicit Inverse, and `C^∞` Smoothness -/

section PosDefAndSmoothness

private lemma matrix_fin_two_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩,
    Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)

private lemma skewJ_transpose : skewJᵀ = -skewJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ_apply]

/-- `qErrata` is positive definite. -/
theorem qErrata_posDef : qErrata.PosDef := by
  rw [qErrata_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- `rErrata` is positive definite. -/
theorem rErrata_posDef : rErrata.PosDef := by
  rw [rErrata_def]
  exact Matrix.PosDef.one

/-- `piErrata y` is symmetric for every `y : Fin 2 → ℝ`. -/
theorem piErrata_isSymm (y : Fin 2 → ℝ) : (piErrata y).IsSymm := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.transpose_apply, piErrata_zero_zero, piErrata_zero_one,
      piErrata_one_zero, piErrata_one_one]

/-- `piErrata y` is positive definite for every `y : Fin 2 → ℝ`. -/
theorem piErrata_posDef (y : Fin 2 → ℝ) : (piErrata y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (piErrata_isSymm y)) fun v hv ↦ ?_
  have hv_ne : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  set s : ℝ := y 0 ^ 2 + y 1 ^ 2
  set w0 : ℝ := y 0 * v 0 + y 1 * v 1
  set w1 : ℝ := -y 1 * v 0 + y 0 * v 1
  have hid : star v ⬝ᵥ (piErrata y *ᵥ v) =
      ((s - 1 / 2) ^ 2 + 3 / 4) * (v 0 ^ 2 + v 1 ^ 2) + (w0 + w1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      piErrata_zero_zero, piErrata_zero_one, piErrata_one_zero, piErrata_one_one]
    dsimp only [s, w0, w1]
    ring
  rw [hid]
  have hsq1 : 0 ≤ (s - 1 / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (w0 + w1) ^ 2 := sq_nonneg _
  nlinarith

private noncomputable def piDet (y : Fin 2 → ℝ) : ℝ :=
  1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2 + (y 0 ^ 2 + y 1 ^ 2) ^ 4

private lemma piDet_pos (y : Fin 2 → ℝ) : 0 < piDet y := by
  dsimp only [piDet]
  positivity

private def piAdj (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then piErrata y 1 1 else -piErrata y 0 1)
    else (if j = 0 then -piErrata y 1 0 else piErrata y 0 0)

private lemma piErrata_inv_eq (y : Fin 2 → ℝ) :
    (piErrata y)⁻¹ = (piDet y)⁻¹ • piAdj y := by
  refine Matrix.inv_eq_left_inv ?_
  have hdet : piDet y ≠ 0 := (piDet_pos y).ne'
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
      piAdj, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq]
  · rw [piErrata_zero_zero, piErrata_zero_one, piErrata_one_zero, piErrata_one_one]
    field_simp [hdet]; dsimp only [piDet]; ring
  · rw [piErrata_zero_one, piErrata_one_one]
    field_simp [hdet]; dsimp only [piDet]; ring
  · rw [piErrata_zero_zero, piErrata_one_zero]
    field_simp [hdet]; dsimp only [piDet]; ring
  · rw [piErrata_zero_zero, piErrata_zero_one, piErrata_one_zero, piErrata_one_one]
    field_simp [hdet]; dsimp only [piDet]; ring

private lemma contDiff_coord (k : Fin 2) : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff

private lemma contDiff_piErrata_entry (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ piErrata y i j) := by
  have hc0 := contDiff_coord 0
  have hc1 := contDiff_coord 1
  have hs : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ 1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) :=
    contDiff_const.add (((hc0.pow 2).add (hc1.pow 2)).pow 2)
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [piErrata_zero_zero]
    exact hs.sub ((contDiff_const.mul hc0).mul hc1)
  · simp only [piErrata_zero_one]
    exact (hc0.pow 2).sub (hc1.pow 2)
  · simp only [piErrata_one_zero]
    exact (hc0.pow 2).sub (hc1.pow 2)
  · simp only [piErrata_one_one]
    exact hs.add ((contDiff_const.mul hc0).mul hc1)

private lemma contDiff_matrix_add {F G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ i j, ContDiff ℝ ⊤ fun y ↦ F y i j)
    (hG : ∀ i j, ContDiff ℝ ⊤ fun y ↦ G y i j) :
    ∀ i j, ContDiff ℝ ⊤ fun y ↦ (F y + G y) i j := fun i j ↦
  (hF i j).add (hG i j)

private lemma contDiff_matrix_mul {F G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ i j, ContDiff ℝ ⊤ fun y ↦ F y i j)
    (hG : ∀ i j, ContDiff ℝ ⊤ fun y ↦ G y i j) :
    ∀ i j, ContDiff ℝ ⊤ fun y ↦ (F y * G y) i j := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hF i 0).mul (hG 0 j)).add ((hF i 1).mul (hG 1 j))

private lemma contDiff_matrix_smul {c : (Fin 2 → ℝ) → ℝ}
    {F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hc : ContDiff ℝ ⊤ c)
    (hF : ∀ i j, ContDiff ℝ ⊤ fun y ↦ F y i j) :
    ∀ i j, ContDiff ℝ ⊤ fun y ↦ (c y • F y) i j := fun i j ↦
  hc.mul (hF i j)

private lemma contDiff_sErrata_entry (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ sErrata y i j) := by
  have hpi2 := contDiff_matrix_mul contDiff_piErrata_entry contDiff_piErrata_entry
  have hq :
      ∀ r c, ContDiff ℝ ⊤ fun _ : Fin 2 → ℝ ↦ ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r c :=
    fun _ _ ↦ contDiff_const
  have hj : ∀ r c, ContDiff ℝ ⊤ fun _ : Fin 2 → ℝ ↦ ((6 : ℝ) • skewJ) r c :=
    fun _ _ ↦ contDiff_const
  exact (contDiff_matrix_add
    (contDiff_matrix_smul contDiff_const (contDiff_matrix_add hpi2 hq)) hj) i j

private lemma contDiff_piErrata_inv_entry (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ (piErrata y)⁻¹ i j) := by
  simp_rw [piErrata_inv_eq]
  have hc0 := contDiff_coord 0
  have hc1 := contDiff_coord 1
  have hr2 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) := (hc0.pow 2).add (hc1.pow 2)
  have hdet : ContDiff ℝ ⊤ piDet :=
    (contDiff_const.add (hr2.pow 2)).add (hr2.pow 4)
  have hdet_inv : ContDiff ℝ ⊤ (fun y ↦ (piDet y)⁻¹) :=
    hdet.inv fun y ↦ (piDet_pos y).ne'
  have hadj : ∀ r c, ContDiff ℝ ⊤ fun y : Fin 2 → ℝ ↦ piAdj y r c := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · simpa only [piAdj, Matrix.of_apply, ↓reduceIte] using contDiff_piErrata_entry 1 1
    · simpa only [piAdj, Matrix.of_apply, ↓reduceIte, Fin.reduceEq] using
        (contDiff_piErrata_entry 0 1).neg
    · simpa only [piAdj, Matrix.of_apply, Fin.reduceEq, ↓reduceIte] using
        (contDiff_piErrata_entry 1 0).neg
    · simpa only [piAdj, Matrix.of_apply, Fin.reduceEq, ↓reduceIte] using
        contDiff_piErrata_entry 0 0
  exact contDiff_matrix_smul hdet_inv hadj i j

open scoped Matrix.Norms.Elementwise in
/-- `piErrata` is `C^∞` smooth on `Fin 2 → ℝ`. -/
theorem piErrata_contDiff : ContDiff ℝ ⊤ piErrata :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_piErrata_entry i j

open scoped Matrix.Norms.Elementwise in
/-- `sErrata` is `C^∞` smooth on `Fin 2 → ℝ`. -/
theorem sErrata_contDiff : ContDiff ℝ ⊤ sErrata :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_sErrata_entry i j

open scoped Matrix.Norms.Elementwise in
/-- `mErrata` is `C^∞` smooth on `Fin 2 → ℝ`. -/
theorem mErrata_contDiff : ContDiff ℝ ⊤ mErrata :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
    (contDiff_matrix_mul contDiff_piErrata_inv_entry contDiff_sErrata_entry) i j

open scoped Matrix.Norms.Elementwise in
/-- `aErrata` is `C^∞` smooth on `Fin 2 → ℝ`. -/
theorem aErrata_contDiff : ContDiff ℝ ⊤ aErrata :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
    (contDiff_matrix_add
      (contDiff_matrix_mul contDiff_piErrata_inv_entry contDiff_sErrata_entry)
      contDiff_piErrata_entry) i j

open scoped Matrix.Norms.Elementwise in
/-- `kErrata` is `C^∞` smooth on `Fin 2 → ℝ`. -/
theorem kErrata_contDiff : ContDiff ℝ ⊤ kErrata := by
  have hk : kErrata = fun y ↦ -piErrata y := funext kErrata_eq
  rw [hk]
  exact piErrata_contDiff.neg

end PosDefAndSmoothness

/-! ### 3. Exact Global SDRE Solution and Pointwise Hurwitz Stability -/

section SDREAndHurwitz

private lemma piErrata_mul_inv (y : Fin 2 → ℝ) : piErrata y * (piErrata y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (piErrata_posDef y).isUnit)

private lemma piErrata_inv_mul (y : Fin 2 → ℝ) : (piErrata y)⁻¹ * piErrata y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (piErrata_posDef y).isUnit)

private lemma piErrata_mul_mErrata (y : Fin 2 → ℝ) : piErrata y * mErrata y = sErrata y := by
  rw [mErrata_def, ← Matrix.mul_assoc, piErrata_mul_inv, Matrix.one_mul]

private lemma mErrata_transpose_mul_piErrata (y : Fin 2 → ℝ) :
    (mErrata y)ᵀ * piErrata y = (sErrata y)ᵀ := by
  rw [mErrata_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    (piErrata_isSymm y).eq, Matrix.mul_assoc, piErrata_inv_mul, Matrix.mul_one]

private lemma sErrata_transpose_add_sErrata (y : Fin 2 → ℝ) :
    (sErrata y)ᵀ + sErrata y = -(piErrata y * piErrata y + (3 : ℝ) • 1) := by
  rw [sErrata_def]
  have hpi2 : (piErrata y * piErrata y)ᵀ = piErrata y * piErrata y := by
    rw [Matrix.transpose_mul, (piErrata_isSymm y).eq]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, hpi2, skewJ_transpose]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- `piErrata y` solves the state-dependent Riccati equation identically at every
`y : Fin 2 → ℝ`. -/
theorem sdreResidual_piErrata_eq_zero (y : Fin 2 → ℝ) :
    OptimalControl.sdreResidual aErrata bErrata qErrata rErrata (piErrata y) y = 0 := by
  rw [OptimalControl.sdreResidual_def, aErrata_def, bErrata_apply, qErrata_def, rErrata_def]
  simp only [inv_one, Matrix.transpose_one, Matrix.mul_one]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, (piErrata_isSymm y).eq,
    mErrata_transpose_mul_piErrata, piErrata_mul_mErrata]
  have hss := sErrata_transpose_add_sErrata y
  ext i j
  have hij := congr_fun₂ hss i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul] at hij ⊢
  linarith

/-- The closed-loop matrix `aErrata y + bErrata y * kErrata y` simplifies to `mErrata y`. -/
theorem closedLoop_eq_mErrata (y : Fin 2 → ℝ) :
    aErrata y + bErrata y * kErrata y = mErrata y := by
  rw [aErrata_def, bErrata_apply, kErrata_eq, Matrix.one_mul, add_neg_cancel_right]

/-- `aErrata y + bErrata y * kErrata y` is Hurwitz stable at every state `y : Fin 2 → ℝ`. -/
theorem closedLoop_isHurwitzStable (y : Fin 2 → ℝ) :
    (aErrata y + bErrata y * kErrata y).IsHurwitzStable := by
  refine OptimalControl.isHurwitzStable_of_lyapunov (piErrata_posDef y) ?_
  have hlyap : -((aErrata y + bErrata y * kErrata y)ᵀ * piErrata y +
      piErrata y * (aErrata y + bErrata y * kErrata y)) =
      piErrata y * piErrata y + (3 : ℝ) • 1 := by
    rw [closedLoop_eq_mErrata, mErrata_transpose_mul_piErrata, piErrata_mul_mErrata,
      sErrata_transpose_add_sErrata, neg_neg]
  rw [hlyap]
  have hsq_psd : (piErrata y * piErrata y).PosSemidef := by
    have hmul : piErrata y * piErrata y = (piErrata y)ᴴ * piErrata y := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (piErrata_isSymm y).eq]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self (piErrata y)
  rw [add_comm]
  exact qErrata_posDef.add_posSemidef hsq_psd

end SDREAndHurwitz

/-! ### 4. Periodic Non-Decaying Closed-Loop Trajectory -/

section NonDecayingTrajectory

private lemma vec_fin_two_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

private lemma piErrata_xErrata_zero_zero (t : ℝ) :
    piErrata (xErrata t) 0 0 = 2 + 2 * Real.cos (4 * t) * Real.sin (4 * t) := by
  rw [piErrata_zero_zero, xErrata_zero, xErrata_one]
  have hcs : Real.cos (4 * t) ^ 2 + (-Real.sin (4 * t)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.cos_sq_add_sin_sq (4 * t)
  rw [hcs]
  ring

private lemma piErrata_xErrata_one_one (t : ℝ) :
    piErrata (xErrata t) 1 1 = 2 - 2 * Real.cos (4 * t) * Real.sin (4 * t) := by
  rw [piErrata_one_one, xErrata_zero, xErrata_one]
  have hcs : Real.cos (4 * t) ^ 2 + (-Real.sin (4 * t)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.cos_sq_add_sin_sq (4 * t)
  rw [hcs]
  ring

private lemma piErrata_mulVec_xErrata (t : ℝ) :
    piErrata (xErrata t) *ᵥ xErrata t = (2 : ℝ) • xErrata t - skewJ *ᵥ xErrata t := by
  have hcs : Real.cos (4 * t) ^ 2 + Real.sin (4 * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (4 * t)
  refine vec_fin_two_ext ?_ ?_
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, piErrata_xErrata_zero_zero, piErrata_zero_one, skewJ_apply,
      ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
    linear_combination Real.sin (4 * t) * hcs
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, piErrata_one_zero, piErrata_xErrata_one_one, skewJ_apply,
      ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
    linear_combination Real.cos (4 * t) * hcs

private lemma piErrata_mulVec_skewJ_xErrata (t : ℝ) :
    piErrata (xErrata t) *ᵥ (skewJ *ᵥ xErrata t) = (2 : ℝ) • (skewJ *ᵥ xErrata t) - xErrata t := by
  have hcs : Real.cos (4 * t) ^ 2 + Real.sin (4 * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (4 * t)
  refine vec_fin_two_ext ?_ ?_
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, piErrata_xErrata_zero_zero, piErrata_zero_one, skewJ_apply,
      ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
    linear_combination -Real.cos (4 * t) * hcs
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, piErrata_one_zero, piErrata_xErrata_one_one, skewJ_apply,
      ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
    linear_combination Real.sin (4 * t) * hcs

/-- `xErrata` satisfies the closed-loop SDRE ODE globally on `ℝ`. -/
theorem hasDerivAt_xErrata (t : ℝ) :
    HasDerivAt xErrata
      ((aErrata (xErrata t) + bErrata (xErrata t) * kErrata (xErrata t)) *ᵥ xErrata t) t := by
  have hdx : HasDerivAt xErrata ((4 : ℝ) • (skewJ *ᵥ xErrata t)) t := by
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine ((Real.hasDerivAt_cos (4 * t)).comp t
        ((hasDerivAt_id t).const_mul (4 : ℝ))).congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, skewJ_apply, ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
      ring
    · refine (((Real.hasDerivAt_sin (4 * t)).comp t
        ((hasDerivAt_id t).const_mul (4 : ℝ))).neg).congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, skewJ_apply, ↓reduceIte, Fin.reduceEq, xErrata_zero, xErrata_one]
      ring
  have hpi2 : (piErrata (xErrata t) * piErrata (xErrata t)) *ᵥ xErrata t =
      (5 : ℝ) • xErrata t - (4 : ℝ) • (skewJ *ᵥ xErrata t) := by
    rw [← Matrix.mulVec_mulVec, piErrata_mulVec_xErrata, Matrix.mulVec_sub, Matrix.mulVec_smul,
      piErrata_mulVec_xErrata, piErrata_mulVec_skewJ_xErrata]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs_eq : sErrata (xErrata t) *ᵥ xErrata t =
      piErrata (xErrata t) *ᵥ ((4 : ℝ) • (skewJ *ᵥ xErrata t)) := by
    calc sErrata (xErrata t) *ᵥ xErrata t
        = -(1 / 2 : ℝ) • ((piErrata (xErrata t) * piErrata (xErrata t)) *ᵥ xErrata t +
            (3 : ℝ) • xErrata t) + (6 : ℝ) • (skewJ *ᵥ xErrata t) := by
            rw [sErrata_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
              Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      _ = -(1 / 2 : ℝ) • (((5 : ℝ) • xErrata t - (4 : ℝ) • (skewJ *ᵥ xErrata t)) +
            (3 : ℝ) • xErrata t) + (6 : ℝ) • (skewJ *ᵥ xErrata t) := by
            rw [hpi2]
      _ = (4 : ℝ) • ((2 : ℝ) • (skewJ *ᵥ xErrata t) - xErrata t) := by
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = piErrata (xErrata t) *ᵥ ((4 : ℝ) • (skewJ *ᵥ xErrata t)) := by
            rw [Matrix.mulVec_smul, piErrata_mulVec_skewJ_xErrata]
  have hode : (4 : ℝ) • (skewJ *ᵥ xErrata t) =
      (aErrata (xErrata t) + bErrata (xErrata t) * kErrata (xErrata t)) *ᵥ xErrata t := by
    rw [closedLoop_eq_mErrata, mErrata_def, ← Matrix.mulVec_mulVec, hs_eq,
      Matrix.mulVec_mulVec, piErrata_inv_mul, Matrix.one_mulVec]
  rw [← hode]
  exact hdx

/-- `xErrata t` remains on the unit circle for all `t : ℝ`. -/
theorem xErrata_dot_self (t : ℝ) : xErrata t ⬝ᵥ xErrata t = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, xErrata_zero, xErrata_one]
  have hcs := Real.cos_sq_add_sin_sq (4 * t)
  linear_combination hcs

/-- `xErrata` does not converge to `0` as `t → ∞`. -/
theorem xErrata_not_tendsto_zero : ¬ Tendsto xErrata atTop (𝓝 0) := by
  intro hlim
  have h0 : Tendsto (fun t : ℝ ↦ xErrata t 0) atTop (𝓝 0) :=
    (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hlim
  have h1 : Tendsto (fun t : ℝ ↦ xErrata t 1) atTop (𝓝 0) :=
    (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hlim
  have hdot : Tendsto (fun t : ℝ ↦ xErrata t ⬝ᵥ xErrata t) atTop (𝓝 0) := by
    simpa only [dotProduct, Fin.sum_univ_two, Fin.isValue, mul_zero, add_zero] using
      (h0.mul h0).add (h1.mul h1)
  have hconst : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [xErrata_dot_self] using hdot
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

open scoped Matrix.Norms.Elementwise in
/-- **Complete SDRE counterexample to Section 2.2 (lines 199-200)**: even when `Q, R, Π(y)` are
globally positive definite, `A, Π, K` are `C^∞`, `Π(y)` solves `sdreResidual = 0` everywhere,
and `A(y) + B(y) K(y)` is Hurwitz stable at every `y`, the closed-loop SDRE trajectory `xErrata`
remains on the unit circle and fails to converge to `0`. -/
theorem section_two_two_stability_counterexample :
    qErrata.PosDef ∧ rErrata.PosDef ∧ (∀ y : Fin 2 → ℝ, (piErrata y).PosDef) ∧
      ContDiff ℝ ⊤ aErrata ∧ ContDiff ℝ ⊤ piErrata ∧ ContDiff ℝ ⊤ kErrata ∧
      (∀ y : Fin 2 → ℝ,
        OptimalControl.sdreResidual aErrata bErrata qErrata rErrata (piErrata y) y = 0) ∧
      (∀ y : Fin 2 → ℝ, (aErrata y + bErrata y * kErrata y).IsHurwitzStable) ∧
      (∀ t : ℝ, HasDerivAt xErrata
        ((aErrata (xErrata t) + bErrata (xErrata t) * kErrata (xErrata t)) *ᵥ xErrata t) t) ∧
      (∀ t : ℝ, xErrata t ⬝ᵥ xErrata t = 1) ∧ xErrata 0 ≠ 0 ∧ ¬ Tendsto xErrata atTop (𝓝 0) := by
  refine ⟨qErrata_posDef, rErrata_posDef, piErrata_posDef, aErrata_contDiff, piErrata_contDiff,
    kErrata_contDiff, sdreResidual_piErrata_eq_zero, closedLoop_isHurwitzStable, hasDerivAt_xErrata,
    xErrata_dot_self, ?_, xErrata_not_tendsto_zero⟩
  intro h0
  have hdot := xErrata_dot_self 0
  rw [h0, zero_dotProduct] at hdot
  exact zero_ne_one hdot

end NonDecayingTrajectory

/-! ### 5. Sharp Repaired Theorems and Non-Applicability Diagnostics -/

section RepairedTheorems

/-- **Repaired Section 2.2 theorem (constant-matrix case)**: when constant `(A, B)` and positive
definite `Q, R, P` satisfy `sdreResidual (fun _ ↦ A) (fun _ ↦ B) Q R P y = 0`, the closed-loop
matrix `A + B * (-R⁻¹ * Bᵀ * P)` is Hurwitz stable and every forward trajectory on `[0, ∞)`
converges to `0`. -/
theorem repaired_sdre_constant_decay {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hsdre : ∀ y : n → ℝ, OptimalControl.sdreResidual (fun _ ↦ A) (fun _ ↦ B) Q R P y = 0) :
    (A + B * (-R⁻¹ * Bᵀ * P)).IsHurwitzStable ∧
      ∀ x : ℝ → n → ℝ,
        (∀ t ≥ (0 : ℝ), HasDerivAt x ((A + B * (-R⁻¹ * Bᵀ * P)) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0) := by
  have hare : OptimalControl.areResidual A B Q R P = 0 := by
    simpa only [OptimalControl.sdreResidual_eq_areResidual] using hsdre 0
  exact ⟨OptimalControl.isHurwitzStable_closedLoop_of_areResidual A B hQ hR hP hare,
    fun x hx ↦ OptimalControl.tendsto_zero_closedLoop_of_areResidual A B hQ hR hP hare hx⟩

/-- **Repaired Section 2.2 theorem (state-dependent common Lyapunov certificate)**: when the
closed-loop matrix field `v ↦ A v + B v * K v` admits a common constant `P.PosDef` with uniform
dissipation margin `c > 0`, `A v + B v * K v` is pointwise Hurwitz stable and every forward
closed-loop trajectory converges to `0`. -/
theorem repaired_sdre_common_lyapunov_decay {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (K : (n → ℝ) → Matrix m n ℝ) {P : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hP : P.PosDef)
    (hlyap : ∀ v : n → ℝ,
      (-(A v + B v * K v)ᵀ * P - P * (A v + B v * K v) - c • (1 : Matrix n n ℝ)).PosSemidef) :
    (∀ v : n → ℝ, (A v + B v * K v).IsHurwitzStable) ∧
      ∀ x : ℝ → n → ℝ,
        (∀ t ≥ (0 : ℝ), HasDerivAt x ((A (x t) + B (x t) * K (x t)) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0) := by
  refine ⟨fun v ↦ OptimalControl.isHurwitzStable_of_lyapunov hP ?_,
    fun x hx ↦ OptimalControl.tendsto_zero_sdre_of_common_lyapunov A B K hc hP hlyap hx⟩
  have hid : -((A v + B v * K v)ᵀ * P + P * (A v + B v * K v)) =
      c • (1 : Matrix n n ℝ) +
        (-(A v + B v * K v)ᵀ * P - P * (A v + B v * K v) - c • (1 : Matrix n n ℝ)) := by
    simp only [neg_add, Matrix.neg_mul, sub_eq_add_neg, add_assoc]
    abel
  rw [hid]
  exact (Matrix.PosDef.one.smul hc).add_posSemidef (hlyap v)

/-- **State-dependent SDRE repair via a common constant Riccati solution**: if `Q.PosDef`,
`R.PosDef`, and a constant `P.PosDef` satisfies `sdreResidual A B Q R P v = 0` for all `v`, then
every forward trajectory of `x'(t) = (A(x t) + B(x t) * (-R⁻¹ * (B(x t))ᵀ * P)) *ᵥ x t`
converges to `0`. -/
theorem repaired_sdre_common_solution_decay {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hsdre : ∀ v : n → ℝ, OptimalControl.sdreResidual A B Q R P v = 0) :
    (∀ v : n → ℝ, (A v + B v * (-R⁻¹ * (B v)ᵀ * P)).IsHurwitzStable) ∧
      ∀ x : ℝ → n → ℝ,
        (∀ t ≥ (0 : ℝ),
          HasDerivAt x ((A (x t) + B (x t) * (-R⁻¹ * (B (x t))ᵀ * P)) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0) := by
  obtain ⟨c, _, hc, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hQc : (Q - c • (1 : Matrix n n ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hQ_symm.sub (Matrix.isSymm_one.smul c))) fun v ↦ ?_
    have hlow := (hbds () (WithLp.toLp 2 v)).1
    rw [Matrix.toQuadraticForm'_apply] at hlow
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      simpa only [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
    rw [hnorm] at hlow
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  refine repaired_sdre_common_lyapunov_decay A B (fun v ↦ -R⁻¹ * (B v)ᵀ * P) hc hP fun v ↦ ?_
  have hare_v : OptimalControl.areResidual (A v) (B v) Q R P = 0 := by
    simpa only [OptimalControl.sdreResidual_eq_areResidual] using hsdre v
  have hid := OptimalControl.are_lyapunov_identity (A v) (B v) Q hP_symm hR_symm hare_v
  have hsplit : -(A v + B v * (-R⁻¹ * (B v)ᵀ * P))ᵀ * P -
      P * (A v + B v * (-R⁻¹ * (B v)ᵀ * P)) - c • (1 : Matrix n n ℝ) =
      (Q - c • (1 : Matrix n n ℝ)) +
        ((B v)ᵀ * P)ᴴ * R⁻¹ * ((B v)ᵀ * P) := by
    have hneg_id : -(A v + B v * (-R⁻¹ * (B v)ᵀ * P))ᵀ * P -
        P * (A v + B v * (-R⁻¹ * (B v)ᵀ * P)) =
        -((A v + B v * (-R⁻¹ * (B v)ᵀ * P))ᵀ * P + P * (A v + B v * (-R⁻¹ * (B v)ᵀ * P))) := by
      simp only [Matrix.neg_mul]; abel
    rw [hneg_id, hid, neg_neg, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP_symm.eq]
    simp only [Matrix.mul_assoc]
    abel
  rw [hsplit]
  exact hQc.add (hR.inv.posSemidef.conjTranspose_mul_mul_same _)

/-- At any frozen state `y₀ : Fin 2 → ℝ`, the constant-coefficient system
`(aErrata y₀, bErrata y₀, qErrata, rErrata, piErrata y₀)` satisfies
`repaired_sdre_constant_decay`, so every frozen closed-loop trajectory converges to `0`. -/
theorem frozen_errata_closedLoop_decay (y₀ : Fin 2 → ℝ) {z : ℝ → Fin 2 → ℝ}
    (hz : ∀ t ≥ (0 : ℝ), HasDerivAt z ((aErrata y₀ + bErrata y₀ * kErrata y₀) *ᵥ z t) t) :
    Tendsto z atTop (𝓝 0) := by
  have hsdre : ∀ _y : Fin 2 → ℝ, OptimalControl.sdreResidual (fun _ ↦ aErrata y₀)
      (fun _ ↦ bErrata y₀) qErrata rErrata (piErrata y₀) _y = 0 := fun _ ↦ by
    rw [OptimalControl.sdreResidual_eq_areResidual,
      ← OptimalControl.sdreResidual_eq_areResidual aErrata bErrata qErrata rErrata (piErrata y₀) y₀]
    exact sdreResidual_piErrata_eq_zero y₀
  have hrep := (repaired_sdre_constant_decay (aErrata y₀) (bErrata y₀)
    qErrata_posDef rErrata_posDef (piErrata_posDef y₀) hsdre).2 z
  have hk : -rErrata⁻¹ * (bErrata y₀)ᵀ * piErrata y₀ = kErrata y₀ := (kErrata_def y₀).symm
  rw [hk] at hrep
  exact hrep hz

/-- `piErrata` is genuinely state-dependent (`piErrata 0 ≠ piErrata ![1, 0]`). -/
theorem piErrata_nonconstant : piErrata 0 ≠ piErrata ![1, 0] := by
  intro h
  have h00 := congr_fun₂ h 0 0
  simp only [piErrata_zero_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, one_pow, mul_zero, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00
  norm_num at h00

/-- `aErrata` is genuinely state-dependent (`aErrata 0 ≠ aErrata ![1, 0]`), so the
constant-coefficient hypothesis of `repaired_sdre_constant_decay` does not apply to the coupled
counterexample. -/
theorem aErrata_nonconstant : aErrata 0 ≠ aErrata ![1, 0] := by
  intro h
  have h01 := congr_fun₂ h 0 1
  have hlhs : aErrata 0 0 1 = 6 := by
    rw [aErrata_def, mErrata_def, sErrata_def, piErrata_inv_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, piAdj, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, piErrata_zero_zero,
      piErrata_zero_one, piErrata_one_zero, piErrata_one_one, Pi.zero_apply, piDet,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), skewJ_apply,
      smul_eq_mul]
    norm_num
  have hrhs : aErrata ![1, 0] 0 1 = 5 := by
    rw [aErrata_def, mErrata_def, sErrata_def, piErrata_inv_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, piAdj, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, piErrata_zero_zero,
      piErrata_zero_one, piErrata_one_zero, piErrata_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, piDet, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), skewJ_apply, smul_eq_mul]
    norm_num
  rw [hlhs, hrhs] at h01
  norm_num at h01

/-- The counterexample `(aErrata, bErrata, kErrata)` admits no common constant quadratic Lyapunov
certificate `P₀.PosDef` with uniform dissipation margin `c > 0`, showing sharpness of
`repaired_sdre_common_lyapunov_decay`. -/
theorem no_common_lyapunov_for_errata :
    ¬ ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ), 0 < c ∧ P₀.PosDef ∧
      ∀ v : Fin 2 → ℝ,
        (-(aErrata v + bErrata v * kErrata v)ᵀ * P₀ -
          P₀ * (aErrata v + bErrata v * kErrata v) -
          c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  rintro ⟨P₀, c, hc, hP₀, hlyap⟩
  have hlim := (repaired_sdre_common_lyapunov_decay aErrata bErrata kErrata hc hP₀ hlyap).2
    xErrata fun t _ ↦ hasDerivAt_xErrata t
  exact xErrata_not_tendsto_zero hlim

end RepairedTheorems

end Papers.arxiv_2605_21885.SDREErrata
