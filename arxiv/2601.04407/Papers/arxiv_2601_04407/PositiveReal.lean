module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positive-Real Admittances, Schur Complement Reduction, and Boundary Conditions

Formalizes positive-real scalar and matrix admittances, Schur complement reduction and
positive-real preservation for passive multiport networks, spectral equivalence for inductively
terminated ports, the quarter-wave resonator admittance formula, and the spatially dependent
transmission-line boundary value problem.

## Main declarations

- `IsPositiveReal`, `IsPositiveRealMatrix`, `isPositiveRealMatrix_finOne_iff`
- `scalarSchurComplement`, `schurComplement_elim`,
  `posSemidef_add_conjTranspose_schurComplement`, `isUnit_of_posDef_add_conjTranspose`,
  `positiveRealMatrix_schurComplement`, `positiveReal_scalarSchurComplement`
- `terminatedAdmittance`, `boundaryCondition_equiv_det_zero`,
  `boundaryCondition_equiv_exists_nontrivial_voltage`, `boundaryCondition_equiv_imagAxis`,
  `quarterWaveAdmittanceMatrix`, `quarterWave_scalarSchurComplement`
- `tlineSpatialAdmittance`, `tlineLeftMode`, `tlineRightMode`, `tlineLeftMode_ode`,
  `tlineRightMode_ode`, `tlineSpatial_boundaryCondition_iff`
- `twoPortLCAdmittance`, `twoPortLCAdmittance_isPositiveRealMatrix`,
  `twoPortLCAdmittance_mode_at_I`

## Source correspondence

Corresponds to `arXiv:2601.04407v3`:
- `\label{def:positive_real}`: `IsPositiveReal`, `isPositiveReal_const_of_nonneg`,
  `isPositiveReal_mul_id`, `isPositiveReal_inv_mul_id`, `isPositiveReal_add`,
  `isPositiveReal_inv_of_ne_zero`, `isPositiveReal_seriesLC`, `IsPositiveRealMatrix`,
  `isPositiveRealMatrix_finOne_iff`.
- `\label{eq:schur_complement}`, `\label{prop:pr_preservation}`: `scalarSchurComplement`,
  `schurComplement_elim`, `posSemidef_add_conjTranspose_schurComplement`,
  `isUnit_of_posDef_add_conjTranspose`, `positiveRealMatrix_schurComplement`,
  `positiveReal_scalarSchurComplement`.
- `\label{thm:bc_equivalence}`, `\label{eq:schur_example}`: `terminatedAdmittance`,
  `boundaryCondition_equiv_det_zero`, `boundaryCondition_equiv_exists_nontrivial_voltage`,
  `boundaryCondition_equiv_imagAxis`, `quarterWaveAdmittanceMatrix`,
  `quarterWave_scalarSchurComplement`.
- `\label{eq:Yin_tline_explicit}`, `\label{thm:bc_spatial}`: `tlineSpatialAdmittance`,
  `tlineLeftMode`, `tlineRightMode`, `tlineLeftMode_ode`, `tlineLeftMode_zero`,
  `tlineRightMode_ode`, `deriv_tlineRightMode_ell`, `tlineSpatial_boundaryCondition_iff`.

## Formalization Notes

In `arXiv:2601.04407v3`, `\label{prop:pr_preservation}` omits invertibility of `Y.toBlocks₂₂` on
`Complex.openRightHalfPlane` (guaranteed when `Y.toBlocks₂₂ + (Y.toBlocks₂₂)ᴴ` is positive
definite, shown in `isUnit_of_posDef_add_conjTranspose`), and its informal proof identifies
`Y_in + Y_inᴴ` with the Schur complement of `Y + Yᴴ`. Here `positiveRealMatrix_schurComplement`
requires `∀ s ∈ Complex.openRightHalfPlane, IsUnit (Y s).toBlocks₂₂` and proves
`(S + Sᴴ).PosSemidef` directly via `dotProduct_add_conjTranspose_schurLift`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Matrix
open scoped ComplexOrder

/-! ### Section 1: Positive-Real Functions and Matrices -/

private lemma conj_mem_openRightHalfPlane {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    starRingEnd ℂ s ∈ Complex.openRightHalfPlane := by
  simpa [Complex.mem_openRightHalfPlane_iff] using hs

private lemma ne_zero_of_mem_openRightHalfPlane {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    s ≠ 0 := by
  rintro rfl; exact lt_irrefl 0 (Complex.mem_openRightHalfPlane_iff.mp hs)

/-- A function `Y : ℂ → ℂ` is positive-real if it is differentiable on
`Complex.openRightHalfPlane`, satisfies `Y(s*) = Y(s)*`, and has nonnegative real part on
`Complex.openRightHalfPlane`. -/
def IsPositiveReal (Y : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Y Complex.openRightHalfPlane ∧
    (∀ s ∈ Complex.openRightHalfPlane, Y (starRingEnd ℂ s) = starRingEnd ℂ (Y s)) ∧
    (∀ s ∈ Complex.openRightHalfPlane, 0 ≤ (Y s).re)

theorem isPositiveReal_def (Y : ℂ → ℂ) :
    IsPositiveReal Y ↔ DifferentiableOn ℂ Y Complex.openRightHalfPlane ∧
      (∀ s ∈ Complex.openRightHalfPlane, Y (starRingEnd ℂ s) = starRingEnd ℂ (Y s)) ∧
      (∀ s ∈ Complex.openRightHalfPlane, 0 ≤ (Y s).re) := Iff.rfl

@[simp]
theorem isPositiveReal_iff {Y : ℂ → ℂ} :
    IsPositiveReal Y ↔ DifferentiableOn ℂ Y Complex.openRightHalfPlane ∧
      (∀ s ∈ Complex.openRightHalfPlane, Y (starRingEnd ℂ s) = starRingEnd ℂ (Y s)) ∧
      (∀ s ∈ Complex.openRightHalfPlane, 0 ≤ (Y s).re) := Iff.rfl

/-- Positive-realness is preserved under pointwise equality on `Complex.openRightHalfPlane`. -/
theorem IsPositiveReal.congr {Y₁ Y₂ : ℂ → ℂ} (h₁ : IsPositiveReal Y₁)
    (heq : ∀ s ∈ Complex.openRightHalfPlane, Y₂ s = Y₁ s) : IsPositiveReal Y₂ :=
  ⟨h₁.1.congr heq, fun s hs ↦ by
      rw [heq (starRingEnd ℂ s) (conj_mem_openRightHalfPlane hs), heq s hs]; exact h₁.2.1 s hs,
    fun s hs ↦ by rw [heq s hs]; exact h₁.2.2 s hs⟩

/-- A nonnegative real constant admittance (conductance) is positive-real. -/
theorem isPositiveReal_const_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveReal (fun _ ↦ (c : ℂ)) :=
  ⟨differentiableOn_const _, fun _ _ ↦ by simp, fun _ _ ↦ by simpa using hc⟩

/-- A shunt capacitor admittance `s ↦ s * C` with `C ≥ 0` is positive-real. -/
theorem isPositiveReal_mul_id {C : ℝ} (hC : 0 ≤ C) : IsPositiveReal (fun s ↦ s * (C : ℂ)) :=
  ⟨differentiableOn_id.mul_const _, fun _ _ ↦ by simp, fun _ hs ↦ by
    simpa using mul_nonneg (Complex.mem_openRightHalfPlane_iff.mp hs).le hC⟩

/-- An inductive admittance `s ↦ (s * L)⁻¹` with `L > 0` is positive-real. -/
theorem isPositiveReal_inv_mul_id {L : ℝ} (hL : 0 < L) :
    IsPositiveReal (fun s ↦ (s * (L : ℂ))⁻¹) :=
  ⟨(differentiableOn_id.mul_const _).inv fun s hs ↦
      mul_ne_zero (ne_zero_of_mem_openRightHalfPlane hs) (Complex.ofReal_ne_zero.mpr hL.ne'),
    fun _ _ ↦ by simp, fun s hs ↦ by
      rw [Complex.inv_re]
      exact div_nonneg
        (by simpa using mul_nonneg (Complex.mem_openRightHalfPlane_iff.mp hs).le hL.le)
        (Complex.normSq_nonneg _)⟩

/-- The parallel sum of two positive-real admittances is positive-real. -/
theorem isPositiveReal_add {Y₁ Y₂ : ℂ → ℂ} (h₁ : IsPositiveReal Y₁) (h₂ : IsPositiveReal Y₂) :
    IsPositiveReal (fun s ↦ Y₁ s + Y₂ s) :=
  ⟨h₁.1.add h₂.1, fun s hs ↦ by dsimp only; rw [h₁.2.1 s hs, h₂.2.1 s hs, map_add],
    fun s hs ↦ by dsimp only; rw [Complex.add_re]; exact add_nonneg (h₁.2.2 s hs) (h₂.2.2 s hs)⟩

/-- The reciprocal of a positive-real function nonvanishing on `Complex.openRightHalfPlane` is
positive-real. -/
theorem isPositiveReal_inv_of_ne_zero {Y : ℂ → ℂ} (hY : IsPositiveReal Y)
    (hne : ∀ s ∈ Complex.openRightHalfPlane, Y s ≠ 0) : IsPositiveReal (fun s ↦ (Y s)⁻¹) :=
  ⟨hY.1.inv hne, fun s hs ↦ by dsimp only; rw [hY.2.1 s hs, map_inv₀],
    fun s hs ↦ by
      dsimp only; rw [Complex.inv_re]
      exact div_nonneg (hY.2.2 s hs) (Complex.normSq_nonneg _)⟩

/-- A series LC Foster branch `s ↦ s * C * ω^2 / (s^2 + ω^2)` (`C ≥ 0`, `ω > 0`) is
positive-real. -/
theorem isPositiveReal_seriesLC {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 < ω) :
    IsPositiveReal (fun s ↦ s * (C : ℂ) * (ω : ℂ) ^ 2 / (s ^ 2 + (ω : ℂ) ^ 2)) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · exact (isPositiveReal_const_of_nonneg le_rfl).congr fun _ _ ↦ by simp
  · let a : ℝ := (C * ω ^ 2)⁻¹
    let Z : ℂ → ℂ := fun s ↦ s * (a : ℂ) + (s * (C : ℂ))⁻¹
    have ha : 0 < a := inv_pos.mpr (mul_pos hCpos (sq_pos_of_pos hω))
    have hZne : ∀ s ∈ Complex.openRightHalfPlane, Z s ≠ 0 := fun s hs hZ0 ↦ by
      have h1 : 0 < (s * (a : ℂ)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_pos (Complex.mem_openRightHalfPlane_iff.mp hs) ha
      have h2 : 0 ≤ ((s * (C : ℂ))⁻¹).re := (isPositiveReal_inv_mul_id hCpos).2.2 s hs
      have hre : 0 < (Z s).re := by
        change 0 < (s * (a : ℂ) + (s * (C : ℂ))⁻¹).re; rw [Complex.add_re]; linarith
      rw [hZ0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    refine (isPositiveReal_inv_of_ne_zero
      (isPositiveReal_add (isPositiveReal_mul_id ha.le) (isPositiveReal_inv_mul_id hCpos))
      hZne).congr fun s hs ↦ ?_
    have hsne : s ≠ 0 := ne_zero_of_mem_openRightHalfPlane hs
    have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCpos.ne'
    have hωne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hZeq : s * (a : ℂ) + (s * (C : ℂ))⁻¹ =
        (s ^ 2 + (ω : ℂ) ^ 2) / (s * (C : ℂ) * (ω : ℂ) ^ 2) := by
      change s * (((C * ω ^ 2)⁻¹ : ℝ) : ℂ) + (s * (C : ℂ))⁻¹ = _; push_cast; field_simp
    rw [hZeq, inv_div]

/-- A matrix admittance `Y : ℂ → Matrix ι ι ℂ` is positive-real if its entries are differentiable
on `Complex.openRightHalfPlane`, `Y(s*) = Y(s)*` entrywise, and `Y(s) + Y(s)ᴴ` is positive
semidefinite on `Complex.openRightHalfPlane`. -/
def IsPositiveRealMatrix {ι : Type*} (Y : ℂ → Matrix ι ι ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (fun s ↦ Y s i j) Complex.openRightHalfPlane) ∧
    (∀ s ∈ Complex.openRightHalfPlane, Y (starRingEnd ℂ s) = (Y s).map (starRingEnd ℂ)) ∧
    (∀ s ∈ Complex.openRightHalfPlane, (Y s + (Y s)ᴴ).PosSemidef)

@[simp]
theorem isPositiveRealMatrix_iff {ι : Type*} {Y : ℂ → Matrix ι ι ℂ} :
    IsPositiveRealMatrix Y ↔
      (∀ i j, DifferentiableOn ℂ (fun s ↦ Y s i j) Complex.openRightHalfPlane) ∧
      (∀ s ∈ Complex.openRightHalfPlane, Y (starRingEnd ℂ s) = (Y s).map (starRingEnd ℂ)) ∧
      (∀ s ∈ Complex.openRightHalfPlane, (Y s + (Y s)ᴴ).PosSemidef) := Iff.rfl

private lemma isHermitian_add_conjTranspose {ι : Type*} (M : Matrix ι ι ℂ) :
    (M + Mᴴ).IsHermitian := by
  change (M + Mᴴ)ᴴ = M + Mᴴ; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

private lemma posSemidef_add_conjTranspose_unique_iff {ι : Type*} [Unique ι]
    (M : Matrix ι ι ℂ) : (M + Mᴴ).PosSemidef ↔ 0 ≤ (M default default).re := by
  have hquad : ∀ x : ι → ℂ, star x ⬝ᵥ ((M + Mᴴ) *ᵥ x) =
      ((2 * (M default default).re : ℝ) : ℂ) * (star (x default) * x default) := fun x ↦ by
    simp only [dotProduct, mulVec, Fintype.sum_unique, Pi.star_apply, Matrix.add_apply,
      conjTranspose_apply, Complex.star_def, Complex.add_conj]
    push_cast; ring
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpsd⟩ ↦ ?_, fun hre ↦ ⟨isHermitian_add_conjTranspose M, fun x ↦ ?_⟩⟩
  · have h0 := hpsd (fun _ ↦ 1)
    rw [hquad, star_one, mul_one, mul_one, Complex.zero_le_real] at h0; linarith
  · rw [hquad]
    exact mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg _)

/-- For a one-element index type, matrix positive-realness is equivalent to scalar
positive-realness of the unique entry. -/
theorem isPositiveRealMatrix_unique_iff {ι : Type*} [Unique ι] (Y : ℂ → Matrix ι ι ℂ) :
    IsPositiveRealMatrix Y ↔ IsPositiveReal (fun s ↦ Y s default default) := by
  simp only [isPositiveRealMatrix_iff, isPositiveReal_iff,
    posSemidef_add_conjTranspose_unique_iff]
  refine ⟨fun ⟨hd, hconj, hre⟩ ↦ ⟨hd default default, fun s hs ↦ by
      simpa using congr_fun (congr_fun (hconj s hs) default) default, hre⟩,
    fun ⟨hd, hconj, hre⟩ ↦
      ⟨fun i j ↦ by rw [Unique.eq_default i, Unique.eq_default j]; exact hd,
        fun s hs ↦ by
          ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simpa using hconj s hs,
        hre⟩⟩

/-- Matrix positive-realness on `Fin 1` is equivalent to scalar positive-realness of `(0, 0)`. -/
theorem isPositiveRealMatrix_finOne_iff (Y : ℂ → Matrix (Fin 1) (Fin 1) ℂ) :
    IsPositiveRealMatrix Y ↔ IsPositiveReal (fun s ↦ Y s 0 0) :=
  isPositiveRealMatrix_unique_iff Y

/-! ### Section 2: Schur Complement and Positive-Real Preservation -/

/-- Scalar driving-point admittance eliminating all ports `β` except a designated port `Unit`.
-/
noncomputable def scalarSchurComplement {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) : ℂ :=
  Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹ () ()

theorem scalarSchurComplement_def {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) :
    scalarSchurComplement Y =
      Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹
        () () :=
  rfl

/-- Algebraic elimination of unexcited internal ports: when `Y.toBlocks₂₂` is invertible and
internal port currents vanish, `v₂ = -(Y₂₂)⁻¹ *ᵥ (Y₂₁ *ᵥ v₁)` and external port currents equal
`Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹ *ᵥ v₁`.
-/
theorem schurComplement_elim {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Y : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hY₂₂ : IsUnit Y.toBlocks₂₂)
    (v₁ : α → ℂ) (v₂ : β → ℂ) (hint : (Y *ᵥ Sum.elim v₁ v₂) ∘ Sum.inr = 0) :
    v₂ = -(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁) ∧
      (Y *ᵥ Sum.elim v₁ v₂) ∘ Sum.inl =
        Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
          (Y.toBlocks₂₂)⁻¹ *ᵥ v₁ := by
  have hdet : IsUnit Y.toBlocks₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hY₂₂
  have hblk : Y *ᵥ Sum.elim v₁ v₂ =
      Sum.elim (Y.toBlocks₁₁ *ᵥ v₁ + Y.toBlocks₁₂ *ᵥ v₂)
        (Y.toBlocks₂₁ *ᵥ v₁ + Y.toBlocks₂₂ *ᵥ v₂) := by
    conv_lhs => arg 1; rw [← Matrix.fromBlocks_toBlocks Y]
    rw [Matrix.fromBlocks_mulVec]; rfl
  have h2 : Y.toBlocks₂₁ *ᵥ v₁ + Y.toBlocks₂₂ *ᵥ v₂ = 0 := by simpa [hblk] using hint
  have hv2 : v₂ = -(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁) := by
    calc v₂ = ((Y.toBlocks₂₂)⁻¹ * Y.toBlocks₂₂) *ᵥ v₂ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₂ *ᵥ v₂) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Y.toBlocks₂₂)⁻¹ *ᵥ (-(Y.toBlocks₂₁ *ᵥ v₁)) := by rw [eq_neg_of_add_eq_zero_right h2]
      _ = -(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁) := by
          rw [Matrix.mulVec_neg, Matrix.neg_mulVec]
  refine ⟨hv2, ?_⟩
  rw [hblk, Sum.elim_comp_inl, hv2, Matrix.neg_mulVec, Matrix.mulVec_neg, ← sub_eq_add_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]; rfl

/-- Evaluating `Y` on `Sum.elim v₁ (-(Y₂₂)⁻¹ *ᵥ (Y₂₁ *ᵥ v₁))` yields the `(2,2)` Schur
complement applied to `v₁` on external ports and zero on internal ports. -/
theorem mulVec_schurLift {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Y : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hY₂₂ : IsUnit Y.toBlocks₂₂) (v₁ : α → ℂ) :
    Y *ᵥ Sum.elim v₁ (-(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁)) =
      Sum.elim
        (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
          (Y.toBlocks₂₂)⁻¹ *ᵥ v₁)
        0 := by
  have hdet : IsUnit Y.toBlocks₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hY₂₂
  conv_lhs => arg 1; rw [← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.fromBlocks_mulVec]; congr 1
  · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.mulVec_neg,
      ← sub_eq_add_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]; rfl
  · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_neg_cancel]

private lemma star_dotProduct_mulVec_eq_conjTranspose {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
  symm; rw [star_dotProduct, star_star, star_mulVec, dotProduct_mulVec]

/-- Quadratic-form lift identity: for `v = Sum.elim v₁ (-(Y₂₂)⁻¹ *ᵥ (Y₂₁ *ᵥ v₁))`,
`star v ⬝ᵥ (Y + Yᴴ) *ᵥ v = star v₁ ⬝ᵥ (S + Sᴴ) *ᵥ v₁` where
`S = Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹`. -/
theorem dotProduct_add_conjTranspose_schurLift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (Y : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hY₂₂ : IsUnit Y.toBlocks₂₂) (v₁ : α → ℂ) :
    let v := Sum.elim v₁ (-(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁))
    star v ⬝ᵥ ((Y + Yᴴ) *ᵥ v) =
      star v₁ ⬝ᵥ
        ((Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹ +
          (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
            (Y.toBlocks₂₂)⁻¹)ᴴ) *ᵥ v₁) := by
  intro v
  have hstar : star v = Sum.elim (star v₁)
      (star (-(Y.toBlocks₂₂)⁻¹ *ᵥ (Y.toBlocks₂₁ *ᵥ v₁))) := by ext x; cases x <;> rfl
  have hY : star v ⬝ᵥ (Y *ᵥ v) =
      star v₁ ⬝ᵥ
        (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
          (Y.toBlocks₂₂)⁻¹ *ᵥ v₁) := by
    rw [mulVec_schurLift Y hY₂₂ v₁, hstar, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.add_mulVec, dotProduct_add,
    star_dotProduct_mulVec_eq_conjTranspose Y v,
    star_dotProduct_mulVec_eq_conjTranspose _ v₁, hY]

/-- If `Y + Yᴴ` is positive semidefinite and `Y.toBlocks₂₂` is invertible, then the Hermitian part
`S + Sᴴ` of
`S = Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹` is
positive semidefinite. -/
theorem posSemidef_add_conjTranspose_schurComplement {α β : Type*} [Finite α] [Fintype β]
    [DecidableEq β] (Y : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hpsd : (Y + Yᴴ).PosSemidef)
    (hY₂₂ : IsUnit Y.toBlocks₂₂) :
    (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ (Y.toBlocks₂₂)⁻¹ +
      (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
        (Y.toBlocks₂₂)⁻¹)ᴴ).PosSemidef := by
  let _ := Fintype.ofFinite α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_add_conjTranspose _) fun v₁ ↦ ?_
  rw [← dotProduct_add_conjTranspose_schurLift Y hY₂₂ v₁]
  exact hpsd.dotProduct_mulVec_nonneg _

/-- Any square complex matrix whose Hermitian part `M + Mᴴ` is positive definite is invertible. -/
theorem isUnit_of_posDef_add_conjTranspose {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix β β ℂ) (hM : (M + Mᴴ).PosDef) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : star v ⬝ᵥ ((M + Mᴴ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, star_dotProduct_mulVec_eq_conjTranspose, hMv,
      dotProduct_zero, star_zero, add_zero]
  have hpos := hM.re_dotProduct_pos hv0
  rw [hzero, map_zero] at hpos; exact lt_irrefl 0 hpos

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (U : Set ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_det {β : Type*} [Fintype β] [DecidableEq β]
    (A : ℂ → Matrix β β ℂ) (U : Set ℂ) (hA : ∀ i j, DifferentiableOn ℂ (fun s ↦ A s i j) U) :
    DifferentiableOn ℂ (fun s ↦ (A s).det) U := by
  have hdet : (fun s ↦ (A s).det) =
      ∑ σ : Equiv.Perm β, fun s ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A s (σ i) i :=
    funext fun s ↦ by rw [Matrix.det_apply', Finset.sum_apply]
  rw [hdet]
  exact DifferentiableOn.sum fun σ _ ↦
    (differentiableOn_finset_prod Finset.univ (fun i s ↦ A s (σ i) i) U
      fun i _ ↦ hA (σ i) i).const_mul _

private lemma differentiableOn_inv_entry {β : Type*} [Fintype β] [DecidableEq β]
    (A : ℂ → Matrix β β ℂ) (U : Set ℂ) (hA : ∀ i j, DifferentiableOn ℂ (fun s ↦ A s i j) U)
    (hunit : ∀ s ∈ U, IsUnit (A s)) (i j : β) :
    DifferentiableOn ℂ (fun s ↦ (A s)⁻¹ i j) U := by
  have hdet_ne : ∀ s ∈ U, (A s).det ≠ 0 := fun s hs ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hunit s hs))
  have hadj : DifferentiableOn ℂ (fun s ↦ (A s).adjugate i j) U := by
    have heq : (fun s ↦ (A s).adjugate i j) = fun s ↦ ((A s).updateRow j (Pi.single i 1)).det :=
      funext fun s ↦ Matrix.adjugate_apply (A s) i j
    rw [heq]
    refine differentiableOn_det (fun s ↦ (A s).updateRow j (Pi.single i 1)) U fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hA r c
  have hinv : (fun s ↦ (A s)⁻¹ i j) = fun s ↦ (A s).det⁻¹ * (A s).adjugate i j :=
    funext fun s ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv]; exact ((differentiableOn_det A U hA).inv hdet_ne).mul hadj

private lemma differentiableOn_mul_entry {m k n : Type*} [Fintype k]
    (A : ℂ → Matrix m k ℂ) (B : ℂ → Matrix k n ℂ) (U : Set ℂ)
    (hA : ∀ i r, DifferentiableOn ℂ (fun s ↦ A s i r) U)
    (hB : ∀ r j, DifferentiableOn ℂ (fun s ↦ B s r j) U) (i : m) (j : n) :
    DifferentiableOn ℂ (fun s ↦ (A s * B s) i j) U := by
  have heq : (fun s ↦ (A s * B s) i j) = ∑ r : k, fun s ↦ A s i r * B s r j :=
    funext fun s ↦ by simp [Matrix.mul_apply]
  rw [heq]; exact DifferentiableOn.sum fun r _ ↦ (hA i r).mul (hB r j)

private lemma map_genSchurComplement₂₂_ringHom {α β : Type*} [Fintype β] [DecidableEq β]
    (f : ℂ →+* ℂ) (Y : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    Matrix.genSchurComplement₂₂ (Y.map f).toBlocks₁₁ (Y.map f).toBlocks₁₂ (Y.map f).toBlocks₂₁
      ((Y.map f).toBlocks₂₂)⁻¹ =
      (Matrix.genSchurComplement₂₂ Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁
        (Y.toBlocks₂₂)⁻¹).map f := by
  have hinv : (Y.toBlocks₂₂.map f)⁻¹ = Y.toBlocks₂₂⁻¹.map f := by
    ext i j
    have hmap : Y.toBlocks₂₂.map f = f.mapMatrix Y.toBlocks₂₂ := rfl
    rw [hmap, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← f.map_det, ← f.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.map_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      map_mul, map_inv₀]
  change Y.toBlocks₁₁.map f -
      Y.toBlocks₁₂.map f * (Y.toBlocks₂₂.map f)⁻¹ * Y.toBlocks₂₁.map f = _
  rw [hinv, Matrix.genSchurComplement₂₂_def]
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul, map_sub]

/-- Preservation of matrix positive-realness under Schur complement reduction: if `Y` is
positive-real and `Y.toBlocks₂₂` is invertible on `Complex.openRightHalfPlane`, then
`fun s ↦ Matrix.genSchurComplement₂₂ (Y s).toBlocks₁₁ (Y s).toBlocks₁₂ (Y s).toBlocks₂₁
((Y s).toBlocks₂₂)⁻¹` is positive-real. -/
theorem positiveRealMatrix_schurComplement {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (Y : ℂ → Matrix (α ⊕ β) (α ⊕ β) ℂ) (hY : IsPositiveRealMatrix Y)
    (hY₂₂ : ∀ s ∈ Complex.openRightHalfPlane, IsUnit (Y s).toBlocks₂₂) :
    IsPositiveRealMatrix (fun s ↦
      Matrix.genSchurComplement₂₂ (Y s).toBlocks₁₁ (Y s).toBlocks₁₂ (Y s).toBlocks₂₁
        ((Y s).toBlocks₂₂)⁻¹) := by
  refine ⟨fun i j ↦ ?_,
    fun s hs ↦ by dsimp only; rw [hY.2.1 s hs, map_genSchurComplement₂₂_ringHom],
    fun s hs ↦ posSemidef_add_conjTranspose_schurComplement (Y s) (hY.2.2 s hs) (hY₂₂ s hs)⟩
  have hinv := differentiableOn_inv_entry (fun s ↦ (Y s).toBlocks₂₂)
    Complex.openRightHalfPlane (fun r c ↦ hY.1 (Sum.inr r) (Sum.inr c)) hY₂₂
  have hmul₁ := differentiableOn_mul_entry (fun s ↦ (Y s).toBlocks₁₂)
    (fun s ↦ ((Y s).toBlocks₂₂)⁻¹) Complex.openRightHalfPlane
    (fun r c ↦ hY.1 (Sum.inl r) (Sum.inr c)) hinv
  have hmul₂ := differentiableOn_mul_entry (fun s ↦ (Y s).toBlocks₁₂ * ((Y s).toBlocks₂₂)⁻¹)
    (fun s ↦ (Y s).toBlocks₂₁) Complex.openRightHalfPlane hmul₁
    (fun r c ↦ hY.1 (Sum.inr r) (Sum.inl c)) i j
  exact (hY.1 (Sum.inl i) (Sum.inl j)).sub hmul₂

/-- Scalar positive-realness of `scalarSchurComplement (Y s)` for a positive-real multiport
admittance matrix with invertible internal block on `Complex.openRightHalfPlane`. -/
theorem positiveReal_scalarSchurComplement {β : Type*} [Fintype β] [DecidableEq β]
    (Y : ℂ → Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) (hY : IsPositiveRealMatrix Y)
    (hY₂₂ : ∀ s ∈ Complex.openRightHalfPlane, IsUnit (Y s).toBlocks₂₂) :
    IsPositiveReal (fun s ↦ scalarSchurComplement (Y s)) :=
  (isPositiveRealMatrix_unique_iff (fun s ↦
    Matrix.genSchurComplement₂₂ (Y s).toBlocks₁₁ (Y s).toBlocks₁₂ (Y s).toBlocks₂₁
      ((Y s).toBlocks₂₂)⁻¹)).mp
    (positiveRealMatrix_schurComplement Y hY hY₂₂)

/-! ### Section 3: Junction Termination Boundary Condition and Quarter-Wave Example -/

/-- Nodal admittance matrix obtained by terminating the `Unit` port with an inductance `LJ`. -/
noncomputable def terminatedAdmittance {β : Type*}
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) (LJ : ℝ) (s : ℂ) : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
  Y + Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s * (LJ : ℂ))⁻¹) 0 0 0

theorem terminatedAdmittance_def {β : Type*} (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ)
    (LJ : ℝ) (s : ℂ) : terminatedAdmittance Y LJ s =
      Y + Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s * (LJ : ℂ))⁻¹) 0 0 0 := rfl

/-- Equivalence between vanishing determinant of `terminatedAdmittance Y LJ s` and the scalar
boundary condition `s * scalarSchurComplement Y + LJ⁻¹ = 0`. -/
theorem boundaryCondition_equiv_det_zero {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) (LJ : ℝ) (s : ℂ)
    (hs : s ≠ 0) (hLJ : LJ ≠ 0) (hY₂₂ : IsUnit Y.toBlocks₂₂) :
    (terminatedAdmittance Y LJ s).det = 0 ↔ s * scalarSchurComplement Y + (LJ : ℂ)⁻¹ = 0 := by
  have hdet_unit : IsUnit Y.toBlocks₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hY₂₂
  have hdet₂₂ : Y.toBlocks₂₂.det ≠ 0 := isUnit_iff_ne_zero.mp hdet_unit
  have hB : Y.toBlocks₁₂ * (Y.toBlocks₂₂)⁻¹ * Y.toBlocks₂₂ = Y.toBlocks₁₂ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.mul_one]
  have hterm : terminatedAdmittance Y LJ s =
      Matrix.fromBlocks (Y.toBlocks₁₁ + Matrix.of fun _ _ ↦ (s * (LJ : ℂ))⁻¹)
        Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ := by
    rw [terminatedAdmittance_def]; conv_lhs => arg 1; rw [← Matrix.fromBlocks_toBlocks Y]
    rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
  have hdet : (terminatedAdmittance Y LJ s).det =
      Y.toBlocks₂₂.det * (scalarSchurComplement Y + (s * (LJ : ℂ))⁻¹) := by
    rw [hterm, Matrix.det_fromBlocks_of_mul_eq_left₂₂ _ _ hB]
    congr 1; rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, scalarSchurComplement_def,
      Matrix.genSchurComplement₂₂_apply]
    ring
  have hLJ' : (LJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLJ
  have hscale : s * (scalarSchurComplement Y + (s * (LJ : ℂ))⁻¹) =
      s * scalarSchurComplement Y + (LJ : ℂ)⁻¹ := by field_simp [hs, hLJ']
  rw [hdet, mul_eq_zero, or_iff_right hdet₂₂, ← hscale, mul_eq_zero, or_iff_right hs]

/-- Equivalence between existence of a nontrivial zero-current voltage mode for the terminated
network and the scalar boundary condition `s * scalarSchurComplement Y + LJ⁻¹ = 0`. -/
theorem boundaryCondition_equiv_exists_nontrivial_voltage {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) (LJ : ℝ) (s : ℂ)
    (hs : s ≠ 0) (hLJ : LJ ≠ 0) (hY₂₂ : IsUnit Y.toBlocks₂₂) :
    (∃ V : Unit ⊕ β → ℂ, V ≠ 0 ∧ terminatedAdmittance Y LJ s *ᵥ V = 0) ↔
      s * scalarSchurComplement Y + (LJ : ℂ)⁻¹ = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff]
  exact boundaryCondition_equiv_det_zero Y LJ s hs hLJ hY₂₂

/-- Harmonic specialization of the boundary condition equivalence at `s = I * ω` (`ω ≠ 0`). -/
theorem boundaryCondition_equiv_imagAxis {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) (LJ ω : ℝ)
    (hω : ω ≠ 0) (hLJ : LJ ≠ 0) (hY₂₂ : IsUnit Y.toBlocks₂₂) :
    (∃ V : Unit ⊕ β → ℂ, V ≠ 0 ∧ terminatedAdmittance Y LJ (Complex.I * (ω : ℂ)) *ᵥ V = 0) ↔
      (Complex.I * (ω : ℂ)) * scalarSchurComplement Y + (LJ : ℂ)⁻¹ = 0 :=
  boundaryCondition_equiv_exists_nontrivial_voltage Y LJ (Complex.I * (ω : ℂ))
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)) hLJ hY₂₂

/-- Two-node admittance matrix for a junction capacitor `CJ` coupled via `Cg` to a resonator port
with admittance `Yr`. -/
def quarterWaveAdmittanceMatrix (CJ Cg : ℝ) (Yr s : ℂ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s * ((CJ : ℂ) + (Cg : ℂ)))
    (Matrix.of fun _ _ ↦ -(s * (Cg : ℂ))) (Matrix.of fun _ _ ↦ -(s * (Cg : ℂ)))
    (Matrix.of fun _ _ ↦ Yr + s * (Cg : ℂ))

private lemma inv_matrix_unit (d : ℂ) :
    (Matrix.of fun (_ _ : Unit) ↦ d)⁻¹ = Matrix.of fun _ _ ↦ d⁻¹ := by
  ext i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.det_unique,
    Matrix.of_apply, Matrix.adjugate_apply, Matrix.det_unique]
  simp [Matrix.updateRow_self]

/-- Quarter-wave resonator Schur complement: eliminating the resonator port yields
`Y_in(s) = s * CJ + s * Cg * Yr / (Yr + s * Cg)`. -/
theorem quarterWave_scalarSchurComplement (CJ Cg : ℝ) (Yr s : ℂ)
    (hdenom : Yr + s * (Cg : ℂ) ≠ 0) :
    scalarSchurComplement (quarterWaveAdmittanceMatrix CJ Cg Yr s) =
      s * (CJ : ℂ) + s * (Cg : ℂ) * Yr / (Yr + s * (Cg : ℂ)) := by
  simp only [scalarSchurComplement_def, Matrix.genSchurComplement₂₂_def,
    quarterWaveAdmittanceMatrix, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, inv_matrix_unit,
    Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
  field_simp [hdenom]; ring

/-! ### Section 4: Spatially-Dependent Transmission-Line Boundary Condition -/

/-- Spatially-dependent driving-point admittance at position `xJ` along a transmission line of
length `ell`, impedance `Z0`, and phase velocity `v`, shorted at `0` and open at `ell`. -/
noncomputable def tlineSpatialAdmittance (CJ Z0 v ell xJ : ℝ) (s : ℂ) : ℂ :=
  s * (CJ : ℂ) +
    (Z0 : ℂ)⁻¹ * (Complex.cosh (s * (xJ : ℂ) / (v : ℂ)) / Complex.sinh (s * (xJ : ℂ) / (v : ℂ))) +
    (Z0 : ℂ)⁻¹ * (Complex.sinh (s * ((ell - xJ : ℝ) : ℂ) / (v : ℂ)) /
      Complex.cosh (s * ((ell - xJ : ℝ) : ℂ) / (v : ℂ)))

theorem tlineSpatialAdmittance_def (CJ Z0 v ell xJ : ℝ) (s : ℂ) :
    tlineSpatialAdmittance CJ Z0 v ell xJ s =
      s * (CJ : ℂ) + (Z0 : ℂ)⁻¹ *
        (Complex.cosh (s * (xJ : ℂ) / (v : ℂ)) / Complex.sinh (s * (xJ : ℂ) / (v : ℂ))) +
      (Z0 : ℂ)⁻¹ * (Complex.sinh (s * ((ell - xJ : ℝ) : ℂ) / (v : ℂ)) /
        Complex.cosh (s * ((ell - xJ : ℝ) : ℂ) / (v : ℂ))) := rfl

/-- Left transmission-line mode `Φ_L(x) = A * sinh(s * x / v)` grounded at `x = 0`. -/
noncomputable def tlineLeftMode (v : ℝ) (s A : ℂ) (x : ℝ) : ℂ :=
  A * Complex.sinh (s * (x : ℂ) / (v : ℂ))

/-- Right transmission-line mode `Φ_R(x) = B * cosh(s * (ell - x) / v)` open at `x = ell`. -/
noncomputable def tlineRightMode (v ell : ℝ) (s B : ℂ) (x : ℝ) : ℂ :=
  B * Complex.cosh (s * ((ell - x : ℝ) : ℂ) / (v : ℂ))

private lemma hasDerivAt_sinh_affine (c a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Complex.sinh (a * (y : ℂ) + b))
      (c * a * Complex.cosh (a * (x : ℂ) + b)) x := by
  have harg : HasDerivAt (fun z : ℂ ↦ a * z + b) a (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).add_const b
  have hcomp := ((Complex.hasDerivAt_sinh (a * (x : ℂ) + b)).comp (x : ℂ) harg).const_mul c
  rw [mul_assoc, mul_comm a]; exact hcomp.comp_ofReal

private lemma hasDerivAt_cosh_affine (c a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Complex.cosh (a * (y : ℂ) + b))
      (c * a * Complex.sinh (a * (x : ℂ) + b)) x := by
  have harg : HasDerivAt (fun z : ℂ ↦ a * z + b) a (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).add_const b
  have hcomp := ((Complex.hasDerivAt_cosh (a * (x : ℂ) + b)).comp (x : ℂ) harg).const_mul c
  rw [mul_assoc, mul_comm a]; exact hcomp.comp_ofReal

/-- First spatial derivative of `tlineLeftMode`. -/
theorem hasDerivAt_tlineLeftMode (v : ℝ) (s A : ℂ) (x : ℝ) :
    HasDerivAt (tlineLeftMode v s A)
      (A * (s / (v : ℂ)) * Complex.cosh (s * (x : ℂ) / (v : ℂ))) x := by
  have hfun : tlineLeftMode v s A = fun y : ℝ ↦ A * Complex.sinh ((s / (v : ℂ)) * (y : ℂ) + 0) :=
    funext fun y ↦ by dsimp [tlineLeftMode]; congr 2; ring
  rw [hfun]; simpa [div_mul_eq_mul_div] using hasDerivAt_sinh_affine A (s / (v : ℂ)) 0 x

/-- The left transmission-line mode satisfies `Φ_L''(x) = (s / v)^2 * Φ_L(x)`. -/
theorem tlineLeftMode_ode (v : ℝ) (s A : ℂ) (x : ℝ) :
    deriv (deriv (tlineLeftMode v s A)) x = (s / (v : ℂ)) ^ 2 * tlineLeftMode v s A x := by
  have hd1 : deriv (tlineLeftMode v s A) =
      fun y : ℝ ↦ (A * (s / (v : ℂ))) * Complex.cosh ((s / (v : ℂ)) * (y : ℂ) + 0) :=
    funext fun y ↦ by rw [(hasDerivAt_tlineLeftMode v s A y).deriv]; congr 2; ring
  have harg : (s / (v : ℂ)) * (x : ℂ) + 0 = s * (x : ℂ) / (v : ℂ) := by ring
  rw [hd1, (hasDerivAt_cosh_affine (A * (s / (v : ℂ))) (s / (v : ℂ)) 0 x).deriv, harg]
  dsimp [tlineLeftMode]; ring

/-- The left transmission-line mode satisfies the grounded boundary condition `Φ_L(0) = 0`. -/
theorem tlineLeftMode_zero (v : ℝ) (s A : ℂ) : tlineLeftMode v s A 0 = 0 := by
  simp [tlineLeftMode]

/-- First spatial derivative of `tlineRightMode`. -/
theorem hasDerivAt_tlineRightMode (v ell : ℝ) (s B : ℂ) (x : ℝ) :
    HasDerivAt (tlineRightMode v ell s B)
      (-(B * (s / (v : ℂ)) * Complex.sinh (s * ((ell - x : ℝ) : ℂ) / (v : ℂ)))) x := by
  have harg : ∀ y : ℝ, (-(s / (v : ℂ))) * (y : ℂ) + s * (ell : ℂ) / (v : ℂ) =
      s * ((ell - y : ℝ) : ℂ) / (v : ℂ) := fun y ↦ by rw [Complex.ofReal_sub]; ring
  have hfun : tlineRightMode v ell s B =
      fun y : ℝ ↦ B * Complex.cosh ((-(s / (v : ℂ))) * (y : ℂ) + s * (ell : ℂ) / (v : ℂ)) :=
    funext fun y ↦ by dsimp [tlineRightMode]; rw [harg]
  rw [hfun]
  convert hasDerivAt_cosh_affine B (-(s / (v : ℂ))) (s * (ell : ℂ) / (v : ℂ)) x using 1
  rw [harg]; ring

/-- The right transmission-line mode satisfies `Φ_R''(x) = (s / v)^2 * Φ_R(x)`. -/
theorem tlineRightMode_ode (v ell : ℝ) (s B : ℂ) (x : ℝ) :
    deriv (deriv (tlineRightMode v ell s B)) x =
      (s / (v : ℂ)) ^ 2 * tlineRightMode v ell s B x := by
  have harg : ∀ y : ℝ, (-(s / (v : ℂ))) * (y : ℂ) + s * (ell : ℂ) / (v : ℂ) =
      s * ((ell - y : ℝ) : ℂ) / (v : ℂ) := fun y ↦ by rw [Complex.ofReal_sub]; ring
  have hd1 : deriv (tlineRightMode v ell s B) =
      fun y : ℝ ↦ (-(B * (s / (v : ℂ)))) *
        Complex.sinh ((-(s / (v : ℂ))) * (y : ℂ) + s * (ell : ℂ) / (v : ℂ)) :=
    funext fun y ↦ by rw [(hasDerivAt_tlineRightMode v ell s B y).deriv, harg]; ring
  rw [hd1, (hasDerivAt_sinh_affine (-(B * (s / (v : ℂ)))) (-(s / (v : ℂ)))
    (s * (ell : ℂ) / (v : ℂ)) x).deriv, harg]
  dsimp [tlineRightMode]; ring

/-- The right transmission-line mode satisfies the open-circuit condition `Φ_R'(ell) = 0`. -/
theorem deriv_tlineRightMode_ell (v ell : ℝ) (s B : ℂ) :
    deriv (tlineRightMode v ell s B) ell = 0 := by
  rw [(hasDerivAt_tlineRightMode v ell s B ell).deriv]; simp

/-- Spatially-dependent boundary condition equivalence for a transmission line with distributed
inductance `l > 0`, capacitance `c > 0`, phase velocity `v = 1 / √(l * c)`, and impedance
`Z0 = √(l / c)`: away from segment poles, for `LJ ≠ 0`, a nontrivial mode satisfying flux
continuity and junction KCL at `xJ` exists iff
`s * tlineSpatialAdmittance CJ Z0 v ell xJ s + LJ⁻¹ = 0`. -/
theorem tlineSpatial_boundaryCondition_iff (l c ell xJ CJ LJ : ℝ) (s : ℂ)
    (hl : 0 < l) (hc : 0 < c) (hLJ : LJ ≠ 0)
    (hsinh : Complex.sinh (s * (xJ : ℂ) / ((1 / Real.sqrt (l * c) : ℝ) : ℂ)) ≠ 0)
    (hcosh :
      Complex.cosh (s * ((ell - xJ : ℝ) : ℂ) / ((1 / Real.sqrt (l * c) : ℝ) : ℂ)) ≠ 0) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    (∃ A B : ℂ, (A, B) ≠ (0, 0) ∧
      tlineLeftMode v s A xJ = tlineRightMode v ell s B xJ ∧
      -(deriv (tlineRightMode v ell s B) xJ - deriv (tlineLeftMode v s A) xJ) / (l : ℂ) +
        (s ^ 2 * (CJ : ℂ) + (LJ : ℂ)⁻¹) * tlineLeftMode v s A xJ = 0) ↔
      s * tlineSpatialAdmittance CJ Z0 v ell xJ s + (LJ : ℂ)⁻¹ = 0 := by
  intro v Z0
  have hlv : (l : ℂ) * (v : ℂ) = (Z0 : ℂ) := by
    have hreal : l * v = Z0 := by
      change l * (1 / Real.sqrt (l * c)) = Real.sqrt (l / c)
      rw [Real.sqrt_mul hl.le, Real.sqrt_div hl.le, mul_one_div,
        div_eq_div_iff (mul_ne_zero (Real.sqrt_ne_zero'.mpr hl) (Real.sqrt_ne_zero'.mpr hc))
          (Real.sqrt_ne_zero'.mpr hc), ← mul_assoc, Real.mul_self_sqrt hl.le]
    exact_mod_cast hreal
  have hlne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hvne : (v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hl hc))).ne'
  set uL : ℂ := s * (xJ : ℂ) / (v : ℂ)
  set uR : ℂ := s * ((ell - xJ : ℝ) : ℂ) / (v : ℂ)
  have hfactor : ∀ A B : ℂ, A * Complex.sinh uL = B * Complex.cosh uR →
      -(deriv (tlineRightMode v ell s B) xJ - deriv (tlineLeftMode v s A) xJ) / (l : ℂ) +
        (s ^ 2 * (CJ : ℂ) + (LJ : ℂ)⁻¹) * tlineLeftMode v s A xJ =
        (A * Complex.sinh uL) *
          (s * tlineSpatialAdmittance CJ Z0 v ell xJ s + (LJ : ℂ)⁻¹) := by
    intro A B hcont
    have hB : B = A * Complex.sinh uL / Complex.cosh uR := (eq_div_iff hcosh).mpr hcont.symm
    rw [(hasDerivAt_tlineRightMode v ell s B xJ).deriv,
      (hasDerivAt_tlineLeftMode v s A xJ).deriv, tlineSpatialAdmittance_def, hB, ← hlv]
    change -(-(A * Complex.sinh uL / Complex.cosh uR * (s / (v : ℂ)) * Complex.sinh uR) -
        A * (s / (v : ℂ)) * Complex.cosh uL) / (l : ℂ) +
        (s ^ 2 * (CJ : ℂ) + (LJ : ℂ)⁻¹) * (A * Complex.sinh uL) =
      A * Complex.sinh uL * (s * (s * (CJ : ℂ) +
        ((l : ℂ) * (v : ℂ))⁻¹ * (Complex.cosh uL / Complex.sinh uL) +
        ((l : ℂ) * (v : ℂ))⁻¹ * (Complex.sinh uR / Complex.cosh uR)) + (LJ : ℂ)⁻¹)
    field_simp [hlne, hvne, hsinh, hcosh]; ring
  constructor
  · rintro ⟨A, B, hAB, hcont, hkcl⟩
    have hA : A ≠ 0 := fun hA0 ↦ hAB (Prod.ext hA0 <| by
      dsimp [tlineLeftMode, tlineRightMode] at hcont
      rw [hA0, zero_mul] at hcont
      exact (mul_eq_zero.mp hcont.symm).resolve_right hcosh)
    rw [hfactor A B hcont, mul_eq_zero] at hkcl
    exact hkcl.resolve_left (mul_ne_zero hA hsinh)
  · intro hbc
    refine ⟨Complex.cosh uR, Complex.sinh uL, fun h ↦ hcosh (congr_arg Prod.fst h),
      by dsimp [tlineLeftMode, tlineRightMode]; ring, ?_⟩
    rw [hfactor (Complex.cosh uR) (Complex.sinh uL) (by ring), hbc, mul_zero]

/-! ### Section 5: Non-Vacuity Witness on a Passive Two-Port LC Network -/

/-- Explicit two-port passive LC admittance matrix with `CJ = Cg = Lr = Cr = 1`, representing a
junction capacitor coupled via `Cg = 1` to a parallel LC resonator `Yr(s) = s + s⁻¹`. -/
noncomputable def twoPortLCAdmittance (s : ℂ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  quarterWaveAdmittanceMatrix 1 1 (s + s⁻¹) s

/-- The explicit two-port LC admittance matrix `twoPortLCAdmittance` is positive-real. -/
theorem twoPortLCAdmittance_isPositiveRealMatrix : IsPositiveRealMatrix twoPortLCAdmittance := by
  refine ⟨fun i j ↦ ?_, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · have hid : DifferentiableOn ℂ (fun s : ℂ ↦ s) Complex.openRightHalfPlane :=
      differentiableOn_id
    rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩
    · exact hid.mul_const ((1 : ℂ) + (1 : ℂ))
    · exact (hid.mul_const (1 : ℂ)).neg
    · exact (hid.mul_const (1 : ℂ)).neg
    · exact (hid.add (hid.inv fun s hs ↦ ne_zero_of_mem_openRightHalfPlane hs)).add
        (hid.mul_const (1 : ℂ))
  · ext i j
    rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
      simp [twoPortLCAdmittance, quarterWaveAdmittanceMatrix]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_add_conjTranspose _) fun x ↦ ?_
    set a : ℂ := x (Sum.inl ()); set b : ℂ := x (Sum.inr ())
    have hre : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z ↦ by
      simpa [Complex.star_def, mul_comm] using Complex.add_conj z
    have hquad : star x ⬝ᵥ ((twoPortLCAdmittance s + (twoPortLCAdmittance s)ᴴ) *ᵥ x) =
        ((2 * s.re : ℝ) : ℂ) * (star a * a + star b * b + star (a - b) * (a - b)) +
        ((2 * (s⁻¹).re : ℝ) : ℂ) * (star b * b) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Pi.star_apply,
        Matrix.add_apply, conjTranspose_apply, twoPortLCAdmittance, quarterWaveAdmittanceMatrix,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Complex.ofReal_one, mul_one, star_add,
        star_sub, star_neg, star_mul, star_one]
      rw [← hre s, ← hre (s⁻¹)]; ring
    have hsre : 0 ≤ ((2 * s.re : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (by linarith [Complex.mem_openRightHalfPlane_iff.mp hs])
    have hinvre : 0 ≤ ((2 * (s⁻¹).re : ℝ) : ℂ) := Complex.zero_le_real.mpr <| by
      have : 0 ≤ (s⁻¹).re := by
        rw [Complex.inv_re]
        exact div_nonneg (Complex.mem_openRightHalfPlane_iff.mp hs).le (Complex.normSq_nonneg _)
      linarith
    rw [hquad]
    exact add_nonneg
      (mul_nonneg hsre (add_nonneg (add_nonneg (star_mul_self_nonneg a) (star_mul_self_nonneg b))
        (star_mul_self_nonneg (a - b))))
      (mul_nonneg hinvre (star_mul_self_nonneg b))

/-- The scalar Schur complement of `twoPortLCAdmittance` is positive-real. -/
theorem twoPortLCAdmittance_schurComplement_isPositiveReal :
    IsPositiveReal (fun s ↦ scalarSchurComplement (twoPortLCAdmittance s)) := by
  refine positiveReal_scalarSchurComplement twoPortLCAdmittance
    twoPortLCAdmittance_isPositiveRealMatrix fun s hs ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_unique]
  intro h0
  have hval : (twoPortLCAdmittance s).toBlocks₂₂ () () = s + s⁻¹ + s := by
    simp [twoPortLCAdmittance, quarterWaveAdmittanceMatrix]
  rw [hval] at h0
  have hre : 0 < (s + s⁻¹ + s).re := by
    have hinv : 0 ≤ (s⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (Complex.mem_openRightHalfPlane_iff.mp hs).le (Complex.normSq_nonneg _)
    simp only [Complex.add_re]; linarith [Complex.mem_openRightHalfPlane_iff.mp hs]
  rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

/-- Concrete non-vacuity witness at `s = I` (`ω = 1`, `LJ = 1`): the terminated two-port LC
admittance matrix has zero determinant and a nontrivial voltage mode, matching
`I * Y_in(I) + 1 = 0`. -/
theorem twoPortLCAdmittance_mode_at_I :
    (terminatedAdmittance (twoPortLCAdmittance Complex.I) 1 Complex.I).det = 0 ∧
      (∃ V : Unit ⊕ Unit → ℂ, V ≠ 0 ∧
        terminatedAdmittance (twoPortLCAdmittance Complex.I) 1 Complex.I *ᵥ V = 0) := by
  have hdenom : (Complex.I + Complex.I⁻¹) + Complex.I * (1 : ℝ) ≠ 0 := by simp [Complex.inv_I]
  have hY₂₂ : IsUnit (twoPortLCAdmittance Complex.I).toBlocks₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_unique]
    simp [twoPortLCAdmittance, quarterWaveAdmittanceMatrix, Complex.inv_I]
  have hbc : Complex.I * scalarSchurComplement (twoPortLCAdmittance Complex.I) +
      ((1 : ℝ) : ℂ)⁻¹ = 0 := by
    rw [twoPortLCAdmittance, quarterWave_scalarSchurComplement 1 1
      (Complex.I + Complex.I⁻¹) Complex.I hdenom]
    simp [Complex.inv_I]
  exact ⟨(boundaryCondition_equiv_det_zero _ 1 Complex.I Complex.I_ne_zero one_ne_zero hY₂₂).mpr
      hbc,
    (boundaryCondition_equiv_exists_nontrivial_voltage _ 1 Complex.I Complex.I_ne_zero
      one_ne_zero hY₂₂).mpr hbc⟩

end Papers.arxiv_2601_04407
