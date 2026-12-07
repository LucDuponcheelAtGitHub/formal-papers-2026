module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2607_02534.Equations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Admitted Point-Symmetry Lie Algebras on `ℝ⁴`

This module formalizes the `LieAlgebra ℝ` structure of smooth (`ContDiff ℝ ⊤`) vector fields on
`(z, t, u, w) ∈ ℝ⁴`, lifts the symmetry generators of Manjit Singh and Radhika
(`arXiv:2607.02534`) into `SmoothVecField4`, establishes their exact commutator tables (including
the non-vanishing bracket `[∂_z, z ∂_w] = ∂_w`), and constructs explicit bases and dimensions for
all six admitted Lie subalgebras `g^(1)_1` through `g^(2)_3`.

## Main declarations

* `Papers.arxiv_2607_02534.SmoothVecField4`: smooth vector fields on `Fin 4 → ℝ` forming a
  `LieAlgebra ℝ` under `VectorField.lieBracket ℝ`.
* `Papers.arxiv_2607_02534.vfT`, `vfZ`, `vfW`, `vfZW`, `vfX1`, `vfX2`, `vfX3`: smooth lifts of
  the symmetry generators, with exact commutator formulas (`lie_vfZ_vfZW`, `lie_vfX1_vfT`, ...).
* `Papers.arxiv_2607_02534.algG1_1`, `algG2_1`, `algG1_2`, `algG2_2`, `algG13`, `algG23`:
  the six admitted Lie subalgebras, `algG2_3_eq_lieSpan_four`, explicit bases `basisG1_1`..
  `basisG23`, and finite-rank identities `finrank_algG1_1`..`finrank_algG2_3` (`3, 4, 3, 4, 4, 5`).

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Sections 2–3):
  - Eq. (70)–(72), Eq. (45)–(68): `algG1_1`..`algG23`, `basisG1_1`..`basisG23`.
  - Section 3 commutator tables: `lie_vfT_vfZ`..`lie_vfX3_vfZW`.

## Formalization Notes

* In Eq. (68) and Section 3 (`O^(2)_3`), the non-vanishing bracket
  `[∂_z, z ∂_w] = ∂_w` is omitted from the commutator table of `g^(2)_3` (`lie_vfZ_vfZW` and
  `algG2_3_eq_lieSpan_four`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Module

/-! ### 1. Smooth Vector Field Lie Algebra on `ℝ⁴` -/
section SmoothVecFields

/-- Smooth (`ContDiff ℝ ⊤`) vector fields on `(z, t, u, w) : Fin 4 → ℝ`. -/
structure SmoothVecField4 : Type where
  /-- Underlying smooth map `(Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
  toFun : (Fin 4 → ℝ) → (Fin 4 → ℝ)
  /-- Infinite differentiability of the vector field. -/
  contDiff : ContDiff ℝ ⊤ toFun

/-- Injectivity of coercion from `SmoothVecField4` to its underlying function. -/
theorem SmoothVecField4.toFun_injective : Function.Injective SmoothVecField4.toFun
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : CoeFun SmoothVecField4 (fun _ ↦ (Fin 4 → ℝ) → (Fin 4 → ℝ)) := ⟨SmoothVecField4.toFun⟩

@[simp] theorem SmoothVecField4.toFun_mk (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hV : ContDiff ℝ ⊤ V) :
    (SmoothVecField4.mk V hV : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = V := rfl

@[ext] theorem SmoothVecField4.ext {V W : SmoothVecField4} (h : ∀ x, V x = W x) : V = W :=
  SmoothVecField4.toFun_injective (funext h)

instance : Zero SmoothVecField4 := ⟨⟨0, by exact contDiff_const⟩⟩
instance : Add SmoothVecField4 :=
  ⟨fun V W ↦ ⟨V.toFun + W.toFun, by exact V.contDiff.add W.contDiff⟩⟩
instance : Neg SmoothVecField4 := ⟨fun V ↦ ⟨-V.toFun, by exact V.contDiff.neg⟩⟩
instance : Sub SmoothVecField4 :=
  ⟨fun V W ↦ ⟨V.toFun - W.toFun, by exact V.contDiff.sub W.contDiff⟩⟩
instance : SMul ℕ SmoothVecField4 := ⟨fun n V ↦ ⟨n • V.toFun,
  by exact (funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℝ n _).symm : n • V.toFun = (n : ℝ) • V.toFun) ▸
    V.contDiff.const_smul (n : ℝ)⟩⟩
instance : SMul ℤ SmoothVecField4 := ⟨fun z V ↦ ⟨z • V.toFun,
  by exact (funext fun _ ↦ (Int.cast_smul_eq_zsmul ℝ z _).symm : z • V.toFun = (z : ℝ) • V.toFun) ▸
    V.contDiff.const_smul (z : ℝ)⟩⟩
instance : SMul ℝ SmoothVecField4 := ⟨fun c V ↦ ⟨c • V.toFun, by exact V.contDiff.const_smul c⟩⟩

@[simp] theorem SmoothVecField4.toFun_zero : (0 : SmoothVecField4).toFun = 0 := rfl
@[simp] theorem SmoothVecField4.toFun_add (V W : SmoothVecField4) :
    (V + W).toFun = V.toFun + W.toFun := rfl
@[simp] theorem SmoothVecField4.toFun_neg (V : SmoothVecField4) : (-V).toFun = -V.toFun := rfl
@[simp] theorem SmoothVecField4.toFun_sub (V W : SmoothVecField4) :
    (V - W).toFun = V.toFun - W.toFun := rfl
@[simp] theorem SmoothVecField4.toFun_smul (c : ℝ) (V : SmoothVecField4) :
    (c • V).toFun = c • V.toFun := rfl

instance : AddCommGroup SmoothVecField4 := Function.Injective.addCommGroup SmoothVecField4.toFun
  SmoothVecField4.toFun_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ SmoothVecField4 := Function.Injective.module ℝ
  { toFun := SmoothVecField4.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  SmoothVecField4.toFun_injective (fun _ _ ↦ rfl)

instance : Bracket SmoothVecField4 SmoothVecField4 := ⟨fun V W ↦ ⟨VectorField.lieBracket ℝ
  V.toFun W.toFun, by exact V.contDiff.lieBracket_vectorField W.contDiff (by simp)⟩⟩

instance : LieRing SmoothVecField4 where
  add_lie U V W := by
    exact SmoothVecField4.ext fun _ ↦ VectorField.lieBracket_add_left
      (U.contDiff.differentiable (by simp)).differentiableAt
      (V.contDiff.differentiable (by simp)).differentiableAt
  lie_add U V W := by
    exact SmoothVecField4.ext fun _ ↦ VectorField.lieBracket_add_right
      (V.contDiff.differentiable (by simp)).differentiableAt
      (W.contDiff.differentiable (by simp)).differentiableAt
  lie_self V := SmoothVecField4.ext fun x ↦ congrFun VectorField.lieBracket_self x
  leibniz_lie U V W := by
    exact SmoothVecField4.ext fun _ ↦ VectorField.leibniz_identity_lieBracket
      (by simp : minSmoothness ℝ 2 ≤ ⊤) U.contDiff.contDiffAt V.contDiff.contDiffAt
      W.contDiff.contDiffAt

instance : LieAlgebra ℝ SmoothVecField4 where
  lie_smul _ _ W := by
    exact SmoothVecField4.ext fun _ ↦
      VectorField.lieBracket_const_smul_right (W.contDiff.differentiable (by simp)).differentiableAt

private def affineVecCLM (a0 a1 a2 a3 b : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => a0 • .proj 0 | 1 => a1 • .proj 1 | 2 => a2 • .proj 2 | 3 => a3 • .proj 3 + b • .proj 0

@[simp] private lemma affineVecCLM_apply (a0 a1 a2 a3 b : ℝ) (x : Fin 4 → ℝ) :
    affineVecCLM a0 a1 a2 a3 b x = ![a0 * x 0, a1 * x 1, a2 * x 2, a3 * x 3 + b * x 0] := by
  ext i; fin_cases i <;> simp [affineVecCLM]

private lemma contDiff_affineVec {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (a0 a1 a2 a3 b : ℝ)
    (c : Fin 4 → ℝ) (hV : ∀ x, V x = affineVecCLM a0 a1 a2 a3 b x + c) : ContDiff ℝ ⊤ V :=
  (funext hV : V = _) ▸ (affineVecCLM a0 a1 a2 a3 b).contDiff.add contDiff_const

private lemma lieBracket_affineVec {V₁ V₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {L₁ L₂ : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} {c₁ c₂ : Fin 4 → ℝ}
    (h₁ : ∀ x, V₁ x = L₁ x + c₁) (h₂ : ∀ x, V₂ x = L₂ x + c₂) (x : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ V₁ V₂ x = L₂ (V₁ x) - L₁ (V₂ x) := by
  have hf₁ : fderiv ℝ V₁ x = L₁ :=
    ((L₁.hasFDerivAt.add_const c₁).congr_of_eventuallyEq (.of_forall h₁)).fderiv
  have hf₂ : fderiv ℝ V₂ x = L₂ :=
    ((L₂.hasFDerivAt.add_const c₂).congr_of_eventuallyEq (.of_forall h₂)).fderiv
  simp [VectorField.lieBracket, hf₁, hf₂]

end SmoothVecFields

/-! ### 2. Smooth Point-Symmetry Vector Fields and Exact Commutator Table -/
section GeneratorLifts

private lemma vecT_affine (x : Fin 4 → ℝ) : vecT x = affineVecCLM 0 0 0 0 0 x + ![0, 1, 0, 0] := by
  rw [vecT_apply]; ext i; fin_cases i <;> simp
private lemma vecZ_affine (x : Fin 4 → ℝ) : vecZ x = affineVecCLM 0 0 0 0 0 x + ![1, 0, 0, 0] := by
  rw [vecZ_apply]; ext i; fin_cases i <;> simp
private lemma vecW_affine (x : Fin 4 → ℝ) : vecW x = affineVecCLM 0 0 0 0 0 x + ![0, 0, 0, 1] := by
  rw [vecW_apply]; ext i; fin_cases i <;> simp
private lemma vecZW_affine (x : Fin 4 → ℝ) : vecZW x = affineVecCLM 0 0 0 0 1 x + 0 := by
  rw [vecZW_apply]; ext i; fin_cases i <;> simp
private lemma vecX1_affine (p q : ℝ) (x : Fin 4 → ℝ) :
    vecX1 p q x = affineVecCLM ((2 * q - p) / 3) ((p + q) / 3) 0 p 0 x + ![0, 0, 1, 0] := by
  rw [vecX1_apply]; ext i; fin_cases i <;> simp
private lemma vecX2_affine (p : ℝ) (x : Fin 4 → ℝ) :
    vecX2 p x = affineVecCLM p p 1 (p + 1) 0 x + 0 := by
  rw [vecX2_apply]; ext i; fin_cases i <;> simp
private lemma vecX3_affine (p q n : ℝ) (x : Fin 4 → ℝ) :
    vecX3 p q n x = affineVecCLM p p q (p + q) 0 x + ![0, 0, n, 0] := by
  rw [vecX3_apply]; ext i; fin_cases i <;> simp

/-- Time-translation generator `∂_t` in `SmoothVecField4`. -/
@[expose] def vfT : SmoothVecField4 :=
  ⟨vecT, by exact contDiff_affineVec 0 0 0 0 0 _ vecT_affine⟩
/-- Space-translation generator `∂_z` in `SmoothVecField4`. -/
@[expose] def vfZ : SmoothVecField4 :=
  ⟨vecZ, by exact contDiff_affineVec 0 0 0 0 0 _ vecZ_affine⟩
/-- Displacement-translation generator `∂_w` in `SmoothVecField4`. -/
@[expose] def vfW : SmoothVecField4 :=
  ⟨vecW, by exact contDiff_affineVec 0 0 0 0 0 _ vecW_affine⟩
/-- Linear-displacement generator `z ∂_w` in `SmoothVecField4`. -/
@[expose] def vfZW : SmoothVecField4 :=
  ⟨vecZW, by exact contDiff_affineVec 0 0 0 0 1 0 vecZW_affine⟩
/-- Exponential-class scaling generator `X^(1)` in `SmoothVecField4`. -/
@[expose] def vfX1 (p q : ℝ) : SmoothVecField4 :=
  ⟨vecX1 p q, by exact contDiff_affineVec _ _ 0 p 0 _ (vecX1_affine p q)⟩
/-- Power-law scaling generator `X^(2)` in `SmoothVecField4`. -/
@[expose] def vfX2 (p : ℝ) : SmoothVecField4 :=
  ⟨vecX2 p, by exact contDiff_affineVec p p 1 (p + 1) 0 0 (vecX2_affine p)⟩
/-- Unified shifted-power scaling generator `X^(3)` in `SmoothVecField4`. -/
@[expose] def vfX3 (p q n : ℝ) : SmoothVecField4 :=
  ⟨vecX3 p q n, by exact contDiff_affineVec p p q (p + q) 0 _ (vecX3_affine p q n)⟩

@[simp] theorem vfT_toFun : vfT.toFun = vecT := rfl
@[simp] theorem vfZ_toFun : vfZ.toFun = vecZ := rfl
@[simp] theorem vfW_toFun : vfW.toFun = vecW := rfl
@[simp] theorem vfZW_toFun : vfZW.toFun = vecZW := rfl
@[simp] theorem vfX1_toFun (p q : ℝ) : (vfX1 p q).toFun = vecX1 p q := rfl
@[simp] theorem vfX2_toFun (p : ℝ) : (vfX2 p).toFun = vecX2 p := rfl
@[simp] theorem vfX3_toFun (p q n : ℝ) : (vfX3 p q n).toFun = vecX3 p q n := rfl

private lemma lie_affine_eq {V₁ V₂ V₃ : SmoothVecField4}
    {L₁ L₂ : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} {c₁ c₂ : Fin 4 → ℝ}
    (h₁ : ∀ x, V₁.toFun x = L₁ x + c₁) (h₂ : ∀ x, V₂.toFun x = L₂ x + c₂)
    (h : ∀ x, L₂ (V₁.toFun x) - L₁ (V₂.toFun x) = V₃.toFun x) : ⁅V₁, V₂⁆ = V₃ :=
  SmoothVecField4.ext fun x ↦ by
    change VectorField.lieBracket ℝ V₁.toFun V₂.toFun x = V₃.toFun x
    rw [lieBracket_affineVec h₁ h₂, h x]

@[simp] theorem lie_vfT_vfZ : ⁅vfT, vfZ⁆ = 0 :=
  lie_affine_eq vecT_affine vecZ_affine fun _ ↦ by ext i; fin_cases i <;> simp
@[simp] theorem lie_vfT_vfW : ⁅vfT, vfW⁆ = 0 :=
  lie_affine_eq vecT_affine vecW_affine fun _ ↦ by ext i; fin_cases i <;> simp
@[simp] theorem lie_vfT_vfZW : ⁅vfT, vfZW⁆ = 0 :=
  lie_affine_eq vecT_affine vecZW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfT, vecT_apply]
@[simp] theorem lie_vfZ_vfW : ⁅vfZ, vfW⁆ = 0 :=
  lie_affine_eq vecZ_affine vecW_affine fun _ ↦ by ext i; fin_cases i <;> simp
@[simp] theorem lie_vfW_vfZW : ⁅vfW, vfZW⁆ = 0 :=
  lie_affine_eq vecW_affine vecZW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfW, vecW_apply]
/-- Non-vanishing commutator `[∂_z, z ∂_w] = ∂_w` (omitted in Section 3 of `main.tex`). -/
@[simp] theorem lie_vfZ_vfZW : ⁅vfZ, vfZW⁆ = vfW := lie_affine_eq vecZ_affine vecZW_affine
  fun _ ↦ by ext i; fin_cases i <;> simp [vfZ, vfW, vecZ_apply, vecW_apply]

/-- Commutator `[X^(1), ∂_t] = -((p + q) / 3) ∂_t`. -/
theorem lie_vfX1_vfT (p q : ℝ) : ⁅vfX1 p q, vfT⁆ = -((p + q) / 3) • vfT := lie_affine_eq
  (vecX1_affine p q) vecT_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfT, vecT_apply]
/-- Commutator `[X^(1), ∂_z] = -((2q - p) / 3) ∂_z`. -/
theorem lie_vfX1_vfZ (p q : ℝ) : ⁅vfX1 p q, vfZ⁆ = -((2 * q - p) / 3) • vfZ := lie_affine_eq
  (vecX1_affine p q) vecZ_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfZ, vecZ_apply]
/-- Commutator `[X^(1), ∂_w] = -p ∂_w`. -/
theorem lie_vfX1_vfW (p q : ℝ) : ⁅vfX1 p q, vfW⁆ = -p • vfW := lie_affine_eq
  (vecX1_affine p q) vecW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfW, vecW_apply]
/-- Commutator `[X^(1), z ∂_w] = ((2q - 4p) / 3) z ∂_w`. -/
theorem lie_vfX1_vfZW (p q : ℝ) : ⁅vfX1 p q, vfZW⁆ = ((2 * q - 4 * p) / 3) • vfZW :=
  lie_affine_eq (vecX1_affine p q) vecZW_affine fun _ ↦ by
    ext i; fin_cases i <;> simp [vfX1, vfZW, vecX1_apply, vecZW_apply]; ring
/-- Commutator `[X^(2), ∂_t] = -p ∂_t`. -/
theorem lie_vfX2_vfT (p : ℝ) : ⁅vfX2 p, vfT⁆ = -p • vfT := lie_affine_eq
  (vecX2_affine p) vecT_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfT, vecT_apply]
/-- Commutator `[X^(2), ∂_z] = -p ∂_z`. -/
theorem lie_vfX2_vfZ (p : ℝ) : ⁅vfX2 p, vfZ⁆ = -p • vfZ := lie_affine_eq
  (vecX2_affine p) vecZ_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfZ, vecZ_apply]
/-- Commutator `[X^(2), ∂_w] = -(p + 1) ∂_w`. -/
theorem lie_vfX2_vfW (p : ℝ) : ⁅vfX2 p, vfW⁆ = -(p + 1) • vfW := lie_affine_eq
  (vecX2_affine p) vecW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfW, vecW_apply]
/-- Commutator `[X^(2), z ∂_w] = -z ∂_w`. -/
theorem lie_vfX2_vfZW (p : ℝ) : ⁅vfX2 p, vfZW⁆ = -vfZW := lie_affine_eq (vecX2_affine p)
  vecZW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfX2, vfZW]; ring
/-- Commutator `[X^(3), ∂_t] = -p ∂_t`. -/
theorem lie_vfX3_vfT (p q n : ℝ) : ⁅vfX3 p q n, vfT⁆ = -p • vfT := lie_affine_eq
  (vecX3_affine p q n) vecT_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfT]
/-- Commutator `[X^(3), ∂_z] = -p ∂_z`. -/
theorem lie_vfX3_vfZ (p q n : ℝ) : ⁅vfX3 p q n, vfZ⁆ = -p • vfZ := lie_affine_eq
  (vecX3_affine p q n) vecZ_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfZ]
/-- Commutator `[X^(3), ∂_w] = -(p + q) ∂_w`. -/
theorem lie_vfX3_vfW (p q n : ℝ) : ⁅vfX3 p q n, vfW⁆ = -(p + q) • vfW := lie_affine_eq
  (vecX3_affine p q n) vecW_affine fun _ ↦ by ext i; fin_cases i <;> simp [vfW]
/-- Commutator `[X^(3), z ∂_w] = -q z ∂_w`. -/
theorem lie_vfX3_vfZW (p q n : ℝ) : ⁅vfX3 p q n, vfZW⁆ = -q • vfZW := lie_affine_eq
  (vecX3_affine p q n) vecZW_affine fun _ ↦ by
    ext i; fin_cases i <;> simp [vfX3, vfZW]; ring

end GeneratorLifts

/-! ### 3. Admitted Lie Subalgebras, Spanning Bases, and Dimensions -/
section AdmittedAlgebras

/-- If the pairwise brackets of `v : Fin k → SmoothVecField4` lie in `Submodule.span ℝ (range v)`,
then the Lie subalgebra `lieSpan` generated by `range v` has underlying submodule `span (range v)`.
-/
theorem lieSpan_toSubmodule_eq_span {k : ℕ} (v : Fin k → SmoothVecField4)
    (hclosed : ∀ i j : Fin k, ⁅v i, v j⁆ ∈ Submodule.span ℝ (Set.range v)) :
    (LieSubalgebra.lieSpan ℝ SmoothVecField4 (Set.range v)).toSubmodule =
      Submodule.span ℝ (Set.range v) := by
  let H : LieSubalgebra ℝ SmoothVecField4 :=
    { Submodule.span ℝ (Set.range v) with
      lie_mem' := fun {x y} hx hy ↦ by
        induction hx, hy using Submodule.span_induction₂ with
        | mem_mem _ _ hx hy => obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy; exact hclosed i j
        | zero_left _ _ => rw [zero_lie]; exact Submodule.zero_mem _
        | zero_right _ _ => rw [lie_zero]; exact Submodule.zero_mem _
        | add_left _ _ _ _ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
        | add_right _ _ _ _ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
        | smul_left r _ _ _ _ h1 => rw [smul_lie]; exact Submodule.smul_mem _ r h1
        | smul_right r _ _ _ _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ r h1 }
  have hle : LieSubalgebra.lieSpan ℝ SmoothVecField4 (Set.range v) ≤ H :=
    LieSubalgebra.lieSpan_le.mpr Submodule.subset_span
  exact le_antisymm hle (Submodule.span_le.mpr LieSubalgebra.subset_lieSpan)

/-- Basis of `LieSubalgebra.lieSpan ℝ SmoothVecField4 s` constructed from a closed linearly
independent family `v`. -/
def basisOfLieSpan {k : ℕ} (v : Fin k → SmoothVecField4) (hli : LinearIndependent ℝ v)
    (hclosed : ∀ i j : Fin k, ⁅v i, v j⁆ ∈ Submodule.span ℝ (Set.range v))
    {s : Set SmoothVecField4} (hs : s = Set.range v) :
    Basis (Fin k) ℝ ↥(LieSubalgebra.lieSpan ℝ SmoothVecField4 s) :=
  (Basis.span hli).map <| LinearEquiv.ofEq (Submodule.span ℝ (Set.range v))
    (LieSubalgebra.lieSpan ℝ SmoothVecField4 s).toSubmodule
    (by rw [hs]; exact (lieSpan_toSubmodule_eq_span v hclosed).symm)

/-- Evaluation of `basisOfLieSpan` coerced back into `SmoothVecField4`. -/
lemma basisOfLieSpan_apply {k : ℕ} (v : Fin k → SmoothVecField4) (hli : LinearIndependent ℝ v)
    (hclosed : ∀ i j : Fin k, ⁅v i, v j⁆ ∈ Submodule.span ℝ (Set.range v))
    {s : Set SmoothVecField4} (hs : s = Set.range v) (i : Fin k) :
    ((basisOfLieSpan v hli hclosed hs i :
      ↥(LieSubalgebra.lieSpan ℝ SmoothVecField4 s)) : SmoothVecField4) = v i :=
  Basis.coe_span_apply hli i

/-- Linear independence of `(X^(1), ∂_t, ∂_z, ∂_w)` in `SmoothVecField4`. -/
theorem linearIndependent_vfX1_family (p q : ℝ) :
    LinearIndependent ℝ ![vfX1 p q, vfT, vfZ, vfW] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun (congrArg (fun V : SmoothVecField4 ↦ V 0) hc)
  fin_cases i <;> first
    | simpa [Fin.sum_univ_four, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 2
    | simpa [Fin.sum_univ_four, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 1
    | simpa [Fin.sum_univ_four, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 0
    | simpa [Fin.sum_univ_four, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 3

/-- Linear independence of `(X^(1), ∂_t, ∂_w)` in `SmoothVecField4`. -/
theorem linearIndependent_vfX1_nu_nonzero (p q : ℝ) :
    LinearIndependent ℝ ![vfX1 p q, vfT, vfW] := by
  have hcomp : ![vfX1 p q, vfT, vfW] = ![vfX1 p q, vfT, vfZ, vfW] ∘ ![0, 1, 3] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hcomp]
  exact (linearIndependent_vfX1_family p q).comp _ fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Linear independence of `(X^(2), ∂_t, ∂_z, ∂_w)` in `SmoothVecField4`. -/
theorem linearIndependent_vfX2_family (p : ℝ) :
    LinearIndependent ℝ ![vfX2 p, vfT, vfZ, vfW] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun (congrArg (fun V : SmoothVecField4 ↦ V ![0, 0, 1, 0]) hc)
  fin_cases i <;> first
    | simpa [Fin.sum_univ_four, vecX2_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 2
    | simpa [Fin.sum_univ_four, vecX2_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 1
    | simpa [Fin.sum_univ_four, vecX2_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 0
    | simpa [Fin.sum_univ_four, vecX2_apply, vecT_apply, vecZ_apply, vecW_apply] using h0 3

/-- Linear independence of `(X^(2), ∂_t, ∂_w)` in `SmoothVecField4`. -/
theorem linearIndependent_vfX2_nu_nonzero (p : ℝ) :
    LinearIndependent ℝ ![vfX2 p, vfT, vfW] := by
  have hcomp : ![vfX2 p, vfT, vfW] = ![vfX2 p, vfT, vfZ, vfW] ∘ ![0, 1, 3] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hcomp]
  exact (linearIndependent_vfX2_family p).comp _ fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Linear independence of `(X^(3), ∂_t, ∂_z, ∂_w, z ∂_w)` when `(p, q, n) ≠ (0, 0, 0)`. -/
theorem linearIndependent_vfX3_family (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    LinearIndependent ℝ ![vfX3 p q n, vfT, vfZ, vfW, vfZW] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun (congrArg (fun V : SmoothVecField4 ↦ V 0) hc)
  have h1 := congrFun (congrArg (fun V : SmoothVecField4 ↦ V ![1, 0, 0, 0]) hc)
  have h2 := congrFun (congrArg (fun V : SmoothVecField4 ↦ V ![0, 0, 1, 0]) hc)
  have hc1 : c 1 = 0 := by simpa [Fin.sum_univ_five, vecX3_apply] using h0 1
  have hc2 : c 2 = 0 := by simpa [Fin.sum_univ_five, vecX3_apply] using h0 0
  have hc3 : c 3 = 0 := by simpa [Fin.sum_univ_five, vecX3_apply] using h0 3
  have hc4 : c 4 = 0 := by simpa [Fin.sum_univ_five, vecX3_apply, hc3] using h1 3
  have hcn : c 0 * n = 0 := by simpa [Fin.sum_univ_five, vecX3_apply] using h0 2
  have hcp : c 0 * p = 0 := by simpa [Fin.sum_univ_five, vecX3_apply, hc2] using h1 0
  have hcq : c 0 * q = 0 := by
    have hq' : c 0 * (q + n) = 0 := by
      simpa [Fin.sum_univ_five, vecX3_apply, hc1, hc2, hc3, hc4] using h2 2
    rw [mul_add, hcn, add_zero] at hq'; exact hq'
  have hc0 : c 0 = 0 := by
    rcases hpqn with h | h | h
    · exact (mul_eq_zero.mp hcp).resolve_right h
    · exact (mul_eq_zero.mp hcq).resolve_right h
    · exact (mul_eq_zero.mp hcn).resolve_right h
  fin_cases i <;> assumption

/-- Linear independence of `(X^(3), ∂_t, ∂_w, z ∂_w)` when `(p, q, n) ≠ (0, 0, 0)`. -/
theorem linearIndependent_vfX3_nu_nonzero (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    LinearIndependent ℝ ![vfX3 p q n, vfT, vfW, vfZW] := by
  have hcomp : ![vfX3 p q n, vfT, vfW, vfZW] =
      ![vfX3 p q n, vfT, vfZ, vfW, vfZW] ∘ ![0, 1, 3, 4] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hcomp]
  exact (linearIndependent_vfX3_family p q n hpqn).comp _ fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Admitted symmetry algebra `g^(1)_1` (`ν ≠ 0`, exponential class). -/
@[expose] def algG1_1 (p q : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfW, vfX1 p q}
/-- Admitted symmetry algebra `g^(2)_1` (`ν = 0`, exponential class). -/
@[expose] def algG2_1 (p q : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfW, vfX1 p q}
/-- Admitted symmetry algebra `g^(1)_2` (`ν ≠ 0`, power-law class). -/
@[expose] def algG1_2 (p : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfW, vfX2 p}
/-- Admitted symmetry algebra `g^(2)_2` (`ν = 0`, power-law class). -/
@[expose] def algG2_2 (p : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfW, vfX2 p}
/-- Admitted symmetry algebra `g^(1)_3` (`ν ≠ 0`, shifted-power class). -/
@[expose] def algG13 (p q n : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfW, vfZW, vfX3 p q n}
/-- Admitted symmetry algebra `g^(2)_3` (`ν = 0`, shifted-power class). -/
@[expose] def algG23 (p q n : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfW, vfZW, vfX3 p q n}

/-- `vfW` lies in the Lie span of `{vfT, vfZ, vfZW, vfX3 p q n}` via `[vfZ, vfZW] = vfW`. -/
theorem algG2_3_eq_lieSpan_four (p q n : ℝ) :
    algG23 p q n = LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfZW, vfX3 p q n} := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr fun v hv ↦ ?_)
    (LieSubalgebra.lieSpan_mono (by grind))
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact LieSubalgebra.subset_lieSpan (by simp)
  · exact LieSubalgebra.subset_lieSpan (by simp)
  · rw [← lie_vfZ_vfZW]
    exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan (by simp))
      (LieSubalgebra.subset_lieSpan (by simp))
  · exact LieSubalgebra.subset_lieSpan (by simp)
  · exact LieSubalgebra.subset_lieSpan (by simp)

private lemma span_mem_pos {k : ℕ} {v : Fin k → SmoothVecField4} (m : Fin k) {c : ℝ}
    {x y : SmoothVecField4} (h : ⁅x, y⁆ = c • v m) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) :=
  h ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)
private lemma span_mem_neg {k : ℕ} {v : Fin k → SmoothVecField4} (m : Fin k) {c : ℝ}
    {x y : SmoothVecField4} (h : ⁅y, x⁆ = c • v m) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) := by
  rw [← lie_skew, h, ← neg_smul]; exact Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨m, rfl⟩)
private lemma span_mem_z {k : ℕ} {v : Fin k → SmoothVecField4}
    {x y : SmoothVecField4} (h : ⁅x, y⁆ = 0) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) :=
  h ▸ Submodule.zero_mem _
private lemma span_mem_zn {k : ℕ} {v : Fin k → SmoothVecField4}
    {x y : SmoothVecField4} (h : ⁅y, x⁆ = 0) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) := by
  rw [← lie_skew, h, neg_zero]; exact Submodule.zero_mem _

/-- Bracket closure of the generators of `g^(1)_1`. -/
theorem closed_G1_1 (p q : ℝ) : ∀ i j : Fin 3,
    ⁅![vfX1 p q, vfT, vfW] i, ![vfX1 p q, vfT, vfW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX1 p q, vfT, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfW | exact span_mem_zn lie_vfT_vfW
    | exact span_mem_pos 1 (lie_vfX1_vfT p q) | exact span_mem_pos 2 (lie_vfX1_vfW p q)
    | exact span_mem_neg 1 (lie_vfX1_vfT p q) | exact span_mem_neg 2 (lie_vfX1_vfW p q)

/-- Bracket closure of the generators of `g^(2)_1`. -/
theorem closed_G2_1 (p q : ℝ) : ∀ i j : Fin 4,
    ⁅![vfX1 p q, vfT, vfZ, vfW] i, ![vfX1 p q, vfT, vfZ, vfW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX1 p q, vfT, vfZ, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfZ | exact span_mem_z lie_vfT_vfW
    | exact span_mem_z lie_vfZ_vfW | exact span_mem_pos 1 (lie_vfX1_vfT p q)
    | exact span_mem_pos 2 (lie_vfX1_vfZ p q) | exact span_mem_pos 3 (lie_vfX1_vfW p q)
    | exact span_mem_neg 1 (lie_vfX1_vfT p q) | exact span_mem_neg 2 (lie_vfX1_vfZ p q)
    | exact span_mem_neg 3 (lie_vfX1_vfW p q) | exact span_mem_zn lie_vfT_vfZ
    | exact span_mem_zn lie_vfT_vfW | exact span_mem_zn lie_vfZ_vfW

/-- Bracket closure of the generators of `g^(1)_2`. -/
theorem closed_G1_2 (p : ℝ) : ∀ i j : Fin 3,
    ⁅![vfX2 p, vfT, vfW] i, ![vfX2 p, vfT, vfW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX2 p, vfT, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfW | exact span_mem_zn lie_vfT_vfW
    | exact span_mem_pos 1 (lie_vfX2_vfT p) | exact span_mem_pos 2 (lie_vfX2_vfW p)
    | exact span_mem_neg 1 (lie_vfX2_vfT p) | exact span_mem_neg 2 (lie_vfX2_vfW p)

/-- Bracket closure of the generators of `g^(2)_2`. -/
theorem closed_G2_2 (p : ℝ) : ∀ i j : Fin 4,
    ⁅![vfX2 p, vfT, vfZ, vfW] i, ![vfX2 p, vfT, vfZ, vfW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX2 p, vfT, vfZ, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfZ | exact span_mem_z lie_vfT_vfW
    | exact span_mem_z lie_vfZ_vfW | exact span_mem_pos 1 (lie_vfX2_vfT p)
    | exact span_mem_pos 2 (lie_vfX2_vfZ p) | exact span_mem_pos 3 (lie_vfX2_vfW p)
    | exact span_mem_neg 1 (lie_vfX2_vfT p) | exact span_mem_neg 2 (lie_vfX2_vfZ p)
    | exact span_mem_neg 3 (lie_vfX2_vfW p) | exact span_mem_zn lie_vfT_vfZ
    | exact span_mem_zn lie_vfT_vfW | exact span_mem_zn lie_vfZ_vfW

/-- Bracket closure of the generators of `g^(1)_3`. -/
theorem closed_G1_3 (p q n : ℝ) : ∀ i j : Fin 4,
    ⁅![vfX3 p q n, vfT, vfW, vfZW] i, ![vfX3 p q n, vfT, vfW, vfZW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX3 p q n, vfT, vfW, vfZW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfW | exact span_mem_z lie_vfT_vfZW
    | exact span_mem_z lie_vfW_vfZW | exact span_mem_pos 1 (lie_vfX3_vfT p q n)
    | exact span_mem_pos 2 (lie_vfX3_vfW p q n) | exact span_mem_pos 3 (lie_vfX3_vfZW p q n)
    | exact span_mem_neg 1 (lie_vfX3_vfT p q n) | exact span_mem_neg 2 (lie_vfX3_vfW p q n)
    | exact span_mem_neg 3 (lie_vfX3_vfZW p q n) | exact span_mem_zn lie_vfT_vfW
    | exact span_mem_zn lie_vfT_vfZW | exact span_mem_zn lie_vfW_vfZW

/-- Bracket closure of the generators of `g^(2)_3`. -/
theorem closed_G2_3 (p q n : ℝ) : ∀ i j : Fin 5,
    ⁅![vfX3 p q n, vfT, vfZ, vfW, vfZW] i, ![vfX3 p q n, vfT, vfZ, vfW, vfZW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX3 p q n, vfT, vfZ, vfW, vfZW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp; all_goals first
    | exact span_mem_z (lie_self _) | exact span_mem_z lie_vfT_vfZ | exact span_mem_z lie_vfT_vfW
    | exact span_mem_z lie_vfT_vfZW | exact span_mem_z lie_vfZ_vfW | exact span_mem_z lie_vfW_vfZW
    | (rw [lie_vfZ_vfZW]; exact Submodule.subset_span ⟨3, rfl⟩)
    | exact span_mem_pos 1 (lie_vfX3_vfT p q n) | exact span_mem_pos 2 (lie_vfX3_vfZ p q n)
    | exact span_mem_pos 3 (lie_vfX3_vfW p q n) | exact span_mem_pos 4 (lie_vfX3_vfZW p q n)
    | exact span_mem_neg 1 (lie_vfX3_vfT p q n) | exact span_mem_neg 2 (lie_vfX3_vfZ p q n)
    | exact span_mem_neg 3 (lie_vfX3_vfW p q n) | exact span_mem_neg 4 (lie_vfX3_vfZW p q n)
    | exact span_mem_zn lie_vfT_vfZ | exact span_mem_zn lie_vfT_vfW | exact span_mem_zn lie_vfT_vfZW
    | exact span_mem_zn lie_vfZ_vfW | exact span_mem_zn lie_vfW_vfZW
    | (rw [← lie_skew, lie_vfZ_vfZW]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩))

/-- Basis `(X^(1), T, W)` of `algG1_1 p q`. -/
def basisG1_1 (p q : ℝ) : Basis (Fin 3) ℝ ↥(algG1_1 p q) := basisOfLieSpan ![vfX1 p q, vfT, vfW]
  (linearIndependent_vfX1_nu_nonzero p q) (closed_G1_1 p q) (by ext; simp; tauto)
/-- Basis `(X^(1), T, Z, W)` of `algG2_1 p q`. -/
def basisG2_1 (p q : ℝ) : Basis (Fin 4) ℝ ↥(algG2_1 p q) := basisOfLieSpan
  ![vfX1 p q, vfT, vfZ, vfW] (linearIndependent_vfX1_family p q)
  (closed_G2_1 p q) (by ext; simp; tauto)
/-- Basis `(X^(2), T, W)` of `algG1_2 p`. -/
def basisG1_2 (p : ℝ) : Basis (Fin 3) ℝ ↥(algG1_2 p) := basisOfLieSpan ![vfX2 p, vfT, vfW]
  (linearIndependent_vfX2_nu_nonzero p) (closed_G1_2 p) (by ext; simp; tauto)
/-- Basis `(X^(2), T, Z, W)` of `algG2_2 p`. -/
def basisG2_2 (p : ℝ) : Basis (Fin 4) ℝ ↥(algG2_2 p) := basisOfLieSpan ![vfX2 p, vfT, vfZ, vfW]
  (linearIndependent_vfX2_family p) (closed_G2_2 p) (by ext; simp; tauto)
/-- Basis `(X^(3), T, W, Z_W)` of `algG13 p q n` when `(p, q, n) ≠ (0, 0, 0)`. -/
def basisG13 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Basis (Fin 4) ℝ ↥(algG13 p q n) :=
  basisOfLieSpan ![vfX3 p q n, vfT, vfW, vfZW] (linearIndependent_vfX3_nu_nonzero p q n hpqn)
    (closed_G1_3 p q n) (by ext; simp; tauto)
/-- Basis `(X^(3), T, Z, W, Z_W)` of `algG23 p q n` when `(p, q, n) ≠ (0, 0, 0)`. -/
def basisG23 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Basis (Fin 5) ℝ ↥(algG23 p q n) :=
  basisOfLieSpan ![vfX3 p q n, vfT, vfZ, vfW, vfZW] (linearIndependent_vfX3_family p q n hpqn)
    (closed_G2_3 p q n) (by ext; simp; tauto)

@[simp] theorem basisG1_1_apply (p q : ℝ) (i : Fin 3) :
    ((basisG1_1 p q i : ↥(algG1_1 p q)) : SmoothVecField4) = ![vfX1 p q, vfT, vfW] i :=
  basisOfLieSpan_apply _ _ _ _ i
@[simp] theorem basisG2_1_apply (p q : ℝ) (i : Fin 4) :
    ((basisG2_1 p q i : ↥(algG2_1 p q)) : SmoothVecField4) = ![vfX1 p q, vfT, vfZ, vfW] i :=
  basisOfLieSpan_apply _ _ _ _ i
@[simp] theorem basisG1_2_apply (p : ℝ) (i : Fin 3) :
    ((basisG1_2 p i : ↥(algG1_2 p)) : SmoothVecField4) = ![vfX2 p, vfT, vfW] i :=
  basisOfLieSpan_apply _ _ _ _ i
@[simp] theorem basisG2_2_apply (p : ℝ) (i : Fin 4) :
    ((basisG2_2 p i : ↥(algG2_2 p)) : SmoothVecField4) = ![vfX2 p, vfT, vfZ, vfW] i :=
  basisOfLieSpan_apply _ _ _ _ i
@[simp] theorem basisG1_3_apply (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i : Fin 4) :
    ((basisG13 p q n hpqn i : ↥(algG13 p q n)) : SmoothVecField4) =
      ![vfX3 p q n, vfT, vfW, vfZW] i :=
  basisOfLieSpan_apply _ _ _ _ i
@[simp] theorem basisG2_3_apply (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i : Fin 5) :
    ((basisG23 p q n hpqn i : ↥(algG23 p q n)) : SmoothVecField4) =
      ![vfX3 p q n, vfT, vfZ, vfW, vfZW] i :=
  basisOfLieSpan_apply _ _ _ _ i

/-- Dimension of `algG1_1 p q` is `3`. -/
theorem finrank_algG1_1 (p q : ℝ) : finrank ℝ ↥(algG1_1 p q) = 3 :=
  by simpa using Module.finrank_eq_card_basis (basisG1_1 p q)
/-- Dimension of `algG2_1 p q` is `4`. -/
theorem finrank_algG2_1 (p q : ℝ) : finrank ℝ ↥(algG2_1 p q) = 4 :=
  by simpa using Module.finrank_eq_card_basis (basisG2_1 p q)
/-- Dimension of `algG1_2 p` is `3`. -/
theorem finrank_algG1_2 (p : ℝ) : finrank ℝ ↥(algG1_2 p) = 3 :=
  by simpa using Module.finrank_eq_card_basis (basisG1_2 p)
/-- Dimension of `algG2_2 p` is `4`. -/
theorem finrank_algG2_2 (p : ℝ) : finrank ℝ ↥(algG2_2 p) = 4 :=
  by simpa using Module.finrank_eq_card_basis (basisG2_2 p)
/-- Dimension of `algG13 p q n` is `4` when `(p, q, n) ≠ (0, 0, 0)`. -/
theorem finrank_algG1_3 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    finrank ℝ ↥(algG13 p q n) = 4 :=
  by simpa using Module.finrank_eq_card_basis (basisG13 p q n hpqn)
/-- Dimension of `algG23 p q n` is `5` when `(p, q, n) ≠ (0, 0, 0)`. -/
theorem finrank_algG2_3 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    finrank ℝ ↥(algG23 p q n) = 5 :=
  by simpa using Module.finrank_eq_card_basis (basisG23 p q n hpqn)

end AdmittedAlgebras

end Papers.arxiv_2607_02534
