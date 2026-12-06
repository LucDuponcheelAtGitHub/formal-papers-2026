module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2605_23120.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Symmetric Bilinear Forms and Discriminant Classification over Finite Fields

This module formalizes the structural lemmas on symmetric bilinear forms over finite fields from
Section 2.2 of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner
Products"* (`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.IsCongruent`: congruence relation `Q * M₁ * Qᵀ = M₂` (`Q ∈ GL_n`)
  on square matrices, with `@[refl]`, `@[symm]`, and `@[trans]` support.
* `Papers.arxiv_2605_23120.exists_sq_add_sq`,
  `Papers.arxiv_2605_23120.exists_weighted_sq_add_sq_eq`: every element of a finite field is a
  sum of two squares, and every binary nondegenerate diagonal form over a finite field is universal.
* `Papers.arxiv_2605_23120.mHull_eq_radical_restrict`,
  `Papers.arxiv_2605_23120.isMLCD_iff_nondegenerate_restrict`: equivalence between `mHull M C`
  and the radical of `(Matrix.toBilin' M).restrict C`, and between `IsMLCD M C` and
  nondegeneracy of `(Matrix.toBilin' M).restrict C`.
* `Papers.arxiv_2605_23120.exists_hyperbolic_partner`,
  `Papers.arxiv_2605_23120.exists_hyperbolic_plane`: hyperbolic completion for nonzero
  isotropic vectors.
* `Papers.arxiv_2605_23120.exists_congruent_diagonal`,
  `Papers.arxiv_2605_23120.exists_orthogonal_basis_of_nondegenerate`: existence of an orthogonal
  basis (`M.toBilin'.iIsOrtho b`) and diagonal congruence for symmetric invertible matrices.
* `Papers.arxiv_2605_23120.typeDiagMatrix`,
  `Papers.arxiv_2605_23120.exists_congruent_typeMatrix`,
  `Papers.arxiv_2605_23120.isCongruent_iff_quadraticChar_det_eq`,
  `Papers.arxiv_2605_23120.isCongruent_iff_bilinForm_equivalent`,
  `Papers.arxiv_2605_23120.bilinForm_equivalent_iff_quadraticChar_det_eq`,
  `Papers.arxiv_2605_23120.isCongruent_one_diagonal_two_zmod_three`: canonical type matrices
  `diag(1, ..., 1, δ)`, equivalence with `LinearMap.BilinForm.Equivalent`, complete discriminant
  classification via `quadraticChar F (det M)`, and a non-identity congruence witness over
  `ZMod 3`.
* `Papers.arxiv_2605_23120.finrank_mDual`, `Papers.arxiv_2605_23120.mDual_mDual`,
  `Papers.arxiv_2605_23120.mLCDCount`, `Papers.arxiv_2605_23120.lcdCount`: dimension and
  biduality of `mDual` and canonical `M`-LCD / standard LCD subspace counts.

## Source correspondence

* Section 2.2 (`\label{sec:preliminaries}`, Quadratic and Bilinear Forms):
  * `\label{rem:terminology}`: `mem_mHull_iff_mem_orthogonal_top_restrict`,
    `mHull_eq_map_orthogonal_top_restrict`, `mHull_eq_radical_restrict`,
    `isMLCD_iff_nondegenerate_restrict`.
  * `\label{lem:hyperbolic_completion}`: `exists_hyperbolic_partner`, `exists_hyperbolic_plane`.
  * `\label{lem:orth_basis}`: `exists_congruent_diagonal`,
    `exists_orthogonal_basis_of_nondegenerate`.
  * Discriminant classification: `typeDiagMatrix`, `exists_congruent_typeMatrix`,
    `isCongruent_iff_quadraticChar_det_eq`, `isCongruent_iff_bilinForm_equivalent`,
    `bilinForm_equivalent_iff_quadraticChar_det_eq`.
* Section 2.3 & Appendices A–B:
  `mDual_anti`, `finrank_mDual`, `mDual_mDual`, `isCompl_mDual_iff_isMLCD`, `isMLCD_mDual_iff`,
  `mLCDCount`, `lcdCount`, `mLCDCount_eq_of_isCongruent`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section FiniteFieldSquares

variable {F : Type*} [Field F]

/-- Two matrices `M₁, M₂` are congruent if `Q * M₁ * Qᵀ = M₂` for an invertible matrix `Q`. -/
def IsCongruent {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * M₁ * Qᵀ = M₂

/-- Definitional unfolding of `IsCongruent`. -/
theorem isCongruent_def {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    IsCongruent M₁ M₂ ↔ ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * M₁ * Qᵀ = M₂ :=
  Iff.rfl

/-- Matrix congruence is reflexive. -/
@[refl]
theorem isCongruent_refl {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : IsCongruent M M :=
  ⟨1, isUnit_one, by simp⟩

/-- Matrix congruence is symmetric. -/
@[symm]
theorem isCongruent_symm {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) F} (h : IsCongruent M₁ M₂) :
    IsCongruent M₂ M₁ := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨Q⁻¹, (Matrix.isUnit_iff_isUnit_det Q⁻¹).mpr
    (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hQdet.inv), ?_⟩
  have hmul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  have hmulT : Qᵀ * (Q⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  calc
    Q⁻¹ * (Q * M₁ * Qᵀ) * (Q⁻¹)ᵀ
      = (Q⁻¹ * Q) * M₁ * (Qᵀ * (Q⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 * M₁ * 1 := by rw [hmul, hmulT]
    _ = M₁ := by simp

/-- Matrix congruence is transitive. -/
@[trans]
theorem isCongruent_trans {n : ℕ} {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) F}
    (h₁₂ : IsCongruent M₁ M₂) (h₂₃ : IsCongruent M₂ M₃) : IsCongruent M₁ M₃ := by
  obtain ⟨Q₁, hQ₁, rfl⟩ := h₁₂
  obtain ⟨Q₂, hQ₂, rfl⟩ := h₂₃
  refine ⟨Q₂ * Q₁, hQ₂.mul hQ₁, ?_⟩
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Reindexing both rows and columns by the same equivalence commutes with matrix multiplication. -/
theorem reindex_mul_reindex_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (X Y : Matrix ι ι F) :
    Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm (fun k => X (e.symm i) (e.symm k) * Y (e.symm k) (e.symm j))
    (fun k => X (e.symm i) k * Y k (e.symm j)) fun _ => rfl

/-- Over a finite field, `x ↦ a * x ^ 2` (`a ≠ 0`) has image of cardinality `≥ (q + 1) / 2`,
so `2 * |(image)| ≥ q + 1`. -/
private theorem two_mul_card_image_mul_sq [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) :
    Fintype.card F + 1 ≤ 2 * (Finset.univ.image (fun x : F => a * x ^ 2)).card := by
  let S : Finset F := Finset.univ.image (fun x : F => a * x ^ 2)
  change Fintype.card F + 1 ≤ 2 * S.card
  let fib : F → ℕ := fun y => (Finset.univ.filter (fun x : F => a * x ^ 2 = y)).card
  have hfib : ∀ y ∈ S, fib y ≤ if y = 0 then 1 else 2 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [ite_eq_left rfl]
      have hsub : Finset.univ.filter (fun x : F => a * x ^ 2 = 0) ⊆ ({0} : Finset F) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_singleton]
        rcases mul_eq_zero.mp hx with rfl | hx2
        · exact absurd rfl ha
        · exact sq_eq_zero_iff.mp hx2
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [ite_eq_right hy0]
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hy
      have hsub : Finset.univ.filter (fun x : F => a * x ^ 2 = a * x₀ ^ 2) ⊆
          ({x₀, -x₀} : Finset F) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hsq : x ^ 2 = x₀ ^ 2 := mul_left_cancel₀ ha hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum : Fintype.card F = ∑ y ∈ S, fib y := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun x : F => a * x ^ 2)
      fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have h0mem : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hle : ∑ y ∈ S, fib y ≤ ∑ y ∈ S, (if y = 0 then 1 else 2) := Finset.sum_le_sum hfib
  have hsum_ite : (∑ y ∈ S, (if y = (0 : F) then 1 else 2)) + 1 = 2 * S.card := by
    rw [← Finset.sum_erase_add S _ h0mem]
    simp only [↓reduceIte]
    have hrest : ∑ y ∈ S.erase 0, (if y = (0 : F) then 1 else 2) = 2 * (S.card - 1) := by
      rw [Finset.sum_congr rfl (fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy)),
        Finset.sum_const, Finset.card_erase_of_mem h0mem, smul_eq_mul, mul_comm]
    rw [hrest]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  omega

/-- Over a finite field, every binary nondegenerate diagonal form
`a * x ^ 2 + b * y ^ 2` (`a ≠ 0`, `b ≠ 0`) represents every scalar `c : F`. -/
theorem exists_weighted_sq_add_sq_eq [Finite F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ x y : F, a * x ^ 2 + b * y ^ 2 = c := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let S : Finset F := Finset.univ.image (fun x : F => a * x ^ 2)
  let T : Finset F := Finset.univ.image (fun y : F => c - b * y ^ 2)
  have hS : Fintype.card F + 1 ≤ 2 * S.card := two_mul_card_image_mul_sq ha
  have hT_eq : T = (Finset.univ.image (fun y : F => b * y ^ 2)).image (fun z => c - z) := by
    ext z
    simp [T]
  have hT_card : T.card = (Finset.univ.image (fun y : F => b * y ^ 2)).card := by
    rw [hT_eq, Finset.card_image_of_injective _ sub_right_injective]
  have hT : Fintype.card F + 1 ≤ 2 * T.card := by
    rw [hT_card]
    exact two_mul_card_image_mul_sq hb
  have hinter : (S ∩ T).Nonempty := by
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ T).card ≤ Fintype.card F := Finset.card_le_univ (S ∪ T)
    omega
  obtain ⟨z, hz⟩ := hinter
  rw [Finset.mem_inter] at hz
  obtain ⟨hzS, hzT⟩ := hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hzS
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hzT
  refine ⟨x, y, ?_⟩
  rw [sub_eq_iff_eq_add] at hy
  exact hy.symm

/-- Every element of a finite field is a sum of two squares. -/
theorem exists_sq_add_sq [Finite F] (c : F) :
    ∃ x y : F, x ^ 2 + y ^ 2 = c := by
  obtain ⟨x, y, hxy⟩ := exists_weighted_sq_add_sq_eq (one_ne_zero : (1 : F) ≠ 0) one_ne_zero c
  exact ⟨x, y, by simpa using hxy⟩

/-- Every finite field of odd characteristic contains a non-square unit `γ : Fˣ`. -/
theorem exists_nonsquare_unit [Finite F] (hF : ringChar F ≠ 2) :
    ∃ γ : Fˣ, ¬ IsSquare (γ : F) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare hF
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hγ ⟨0, by ring⟩
  exact ⟨Units.mk0 γ hγ0, by simpa using hγ⟩

end FiniteFieldSquares

section BilinearStructure

variable {F : Type*} [Field F]

/-- Elements of `mHull M C` correspond to codewords of `C` lying in the right orthogonal
complement `((Matrix.toBilin' M).restrict C).orthogonal ⊤`. -/
theorem mem_mHull_iff_mem_orthogonal_top_restrict {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) (x : Fin n → F) :
    x ∈ mHull M C ↔
      ∃ hx : x ∈ C,
        (⟨x, hx⟩ : C) ∈ LinearMap.BilinForm.orthogonal ((Matrix.toBilin' M).restrict C) ⊤ := by
  rw [mem_mHull_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro ⟨y, hy⟩ -
    simpa [LinearMap.BilinForm.restrict_apply, Matrix.toBilin'_apply'] using h y hy
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at h
    simpa [LinearMap.BilinForm.restrict_apply, Matrix.toBilin'_apply'] using
      h ⟨y, hy⟩ Submodule.mem_top

/-- `mHull M C` is the embedded image of `((Matrix.toBilin' M).restrict C).orthogonal ⊤`. -/
theorem mHull_eq_map_orthogonal_top_restrict {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    Submodule.map C.subtype
        (LinearMap.BilinForm.orthogonal ((Matrix.toBilin' M).restrict C) ⊤) =
      mHull M C := by
  ext x
  rw [Submodule.mem_map, mem_mHull_iff_mem_orthogonal_top_restrict]
  constructor
  · rintro ⟨⟨y, hy⟩, horth, rfl⟩
    exact ⟨hy, horth⟩
  · rintro ⟨hx, horth⟩
    exact ⟨⟨x, hx⟩, horth, rfl⟩

/-- Remark `\ref{rem:terminology}`: for symmetric `M`, `mHull M C` equals the radical
`LinearMap.ker ((Matrix.toBilin' M).restrict C)` embedded into `Fin n → F`. -/
theorem mHull_eq_radical_restrict {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (C : LinearCode F (Fin n)) :
    Submodule.map C.subtype (LinearMap.ker ((Matrix.toBilin' M).restrict C)) = mHull M C := by
  have hSymm : (Matrix.toBilin' M).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hM
  have hRefl : ((Matrix.toBilin' M).restrict C).IsRefl := (hSymm.restrict C).isRefl
  rw [← LinearMap.BilinForm.orthogonal_top_eq_ker hRefl]
  exact mHull_eq_map_orthogonal_top_restrict M C

/-- Remark `\ref{rem:terminology}`: for symmetric `M`, `C` is `M`-LCD if and only if the
restricted bilinear form `(Matrix.toBilin' M).restrict C` is nondegenerate. -/
theorem isMLCD_iff_nondegenerate_restrict {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (C : LinearCode F (Fin n)) :
    IsMLCD M C ↔ ((Matrix.toBilin' M).restrict C).Nondegenerate := by
  have hSymm : (Matrix.toBilin' M).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hM
  have hRefl : ((Matrix.toBilin' M).restrict C).IsRefl := (hSymm.restrict C).isRefl
  have hker :
      Submodule.map C.subtype (LinearMap.ker ((Matrix.toBilin' M).restrict C)) = ⊥ ↔
        LinearMap.ker ((Matrix.toBilin' M).restrict C) = ⊥ :=
    ⟨fun h => (Submodule.eq_bot_iff _).mpr fun y hy =>
        Subtype.ext ((Submodule.mem_bot F).mp (h ▸ Submodule.mem_map_of_mem hy)),
      fun h => by rw [h, Submodule.map_bot]⟩
  rw [isMLCD_iff_mHull_eq_bot, ← mHull_eq_radical_restrict hM C, hker,
    ← LinearMap.separatingLeft_iff_ker_eq_bot,
    ← LinearMap.IsRefl.nondegenerate_iff_separatingLeft hRefl]

/-- Hyperbolic completion: over a field with `2 ≠ 0`, for any symmetric invertible matrix `M`
and nonzero isotropic vector `u`, there exists `v` such that `{u, v}` spans a hyperbolic plane
(`v ⬝ᵥ (M *ᵥ v) = 0` and `u ⬝ᵥ (M *ᵥ v) = 1`). -/
theorem exists_hyperbolic_partner {n : ℕ} (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    {u : Fin n → F} (hu0 : u ≠ 0) (hiso : u ⬝ᵥ (M *ᵥ u) = 0) :
    ∃ v : Fin n → F, v ⬝ᵥ (M *ᵥ v) = 0 ∧ u ⬝ᵥ (M *ᵥ v) = 1 := by
  classical
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hMu0 : M *ᵥ u ≠ 0 := fun h => hu0 (hinj (h.trans (Matrix.mulVec_zero M).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hMu0
  let w : Fin n → F := ((M *ᵥ u) i)⁻¹ • Pi.single i 1
  have hsym : ∀ x y : Fin n → F, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    calc
      x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ x) ⬝ᵥ y := by rw [hM]
      _ = y ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _
  have huw : u ⬝ᵥ (M *ᵥ w) = 1 := by
    rw [hsym u w, dotProduct_comm _ (M *ᵥ u)]
    simp only [w, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  let α : F := (w ⬝ᵥ (M *ᵥ w)) / 2
  refine ⟨w - α • u, ?_, ?_⟩
  · have hwu : w ⬝ᵥ (M *ᵥ u) = 1 := by rw [hsym w u]; exact huw
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hiso, huw, hwu, α]
    field_simp
    ring
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hiso, huw]
    ring

/-- Hyperbolic completion: over a field with `2 ≠ 0`, for
any symmetric invertible matrix `M` and nonzero isotropic vector `u`, there exists `v` such that
`{u, v}` is linearly independent and spans a hyperbolic plane (`u ⬝ᵥ (M *ᵥ u) = 0`,
`v ⬝ᵥ (M *ᵥ v) = 0`, and `u ⬝ᵥ (M *ᵥ v) = 1`). -/
theorem exists_hyperbolic_plane {n : ℕ} (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    {u : Fin n → F} (hu0 : u ≠ 0) (hiso : u ⬝ᵥ (M *ᵥ u) = 0) :
    ∃ v : Fin n → F, LinearIndependent F ![u, v] ∧
      u ⬝ᵥ (M *ᵥ u) = 0 ∧ v ⬝ᵥ (M *ᵥ v) = 0 ∧ u ⬝ᵥ (M *ᵥ v) = 1 := by
  obtain ⟨v, hv_iso, huv⟩ := exists_hyperbolic_partner h2 hM hunit hu0 hiso
  refine ⟨v, ?_, hiso, hv_iso, huv⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hdot : u ⬝ᵥ (M *ᵥ (s • u + t • v)) = 0 := by
    rw [hst, Matrix.mulVec_zero, dotProduct_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hiso, huv, mul_zero, zero_add,
    mul_one] at hdot
  subst hdot
  rw [zero_smul, add_zero, smul_eq_zero] at hst
  exact ⟨hst.resolve_right hu0, rfl⟩

/-- Existence of an orthogonal basis: over a field with `2 ≠ 0`, every symmetric invertible
matrix `M` is congruent to a diagonal matrix `diagonal d` with all diagonal entries nonzero. -/
theorem exists_congruent_diagonal {n : ℕ} (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    ∃ (Q : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
      IsUnit Q ∧ (∀ i, d i ≠ 0) ∧ Q * M * Qᵀ = Matrix.diagonal d := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  have hMsymm : M.IsSymm := hM
  obtain ⟨P, d, hP, hPMP⟩ := hMsymm.exists_isUnit_transpose_mul_mul_eq_diagonal
  have hQ_unit : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det Pᵀ).mpr
    (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hP)
  have hQMQ : Pᵀ * M * (Pᵀ)ᵀ = Matrix.diagonal d := by
    simpa [Matrix.transpose_transpose] using hPMP
  have hQT_unit : IsUnit (Pᵀ)ᵀ := by simpa [Matrix.transpose_transpose] using hQ_unit
  have hd : ∀ i, d i ≠ 0 := by
    have hdiag_unit : IsUnit (Matrix.diagonal d) := by
      rw [← hQMQ]
      exact (hQ_unit.mul hunit).mul hQT_unit
    have hdet : (Matrix.diagonal d).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (Matrix.diagonal d)).mp hdiag_unit).ne_zero
    rw [Matrix.det_diagonal] at hdet
    intro i
    exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  exact ⟨Pᵀ, d, hQ_unit, hd, hQMQ⟩

/-- Existence of an orthogonal basis for `M.toBilin'` (Lemma `\ref{lem:orth_basis}`): over a
field with `2 ≠ 0`, every symmetric invertible matrix `M` admits a basis `b` of `Fin n → F`
that is `M.toBilin'`-orthogonal with nonzero diagonal entries `M.toBilin' (b i) (b i) ≠ 0`. -/
theorem exists_orthogonal_basis_of_nondegenerate {n : ℕ} (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    ∃ b : Module.Basis (Fin n) F (Fin n → F),
      M.toBilin'.iIsOrtho b ∧ ∀ i, M.toBilin' (b i) (b i) ≠ 0 := by
  classical
  obtain ⟨Q, d, hQ, hd, hQMQ⟩ := exists_congruent_diagonal h2 hM hunit
  let R : Matrix (Fin n) (Fin n) F := Qᵀ
  have hRdet : IsUnit R.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := Matrix.toLin'OfInv hinvR hRinv
  let b : Module.Basis (Fin n) F (Fin n → F) := (Pi.basisFun F (Fin n)).map e
  have heval : ∀ i j : Fin n, M.toBilin' (b i) (b j) = Matrix.diagonal d i j := by
    intro i j
    have hbi : b i = R.toLin' (Pi.single i 1) := by
      rw [show b i = e (Pi.single i 1) by simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]]
      rfl
    have hbj : b j = R.toLin' (Pi.single j 1) := by
      rw [show b j = e (Pi.single j 1) by simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]]
      rfl
    rw [hbi, hbj]
    change (M.toBilin'.comp R.toLin' R.toLin') (Pi.single i 1) (Pi.single j 1) =
      Matrix.diagonal d i j
    rw [Matrix.toBilin'_comp, show Rᵀ = Q from Matrix.transpose_transpose Q, hQMQ,
      Matrix.toBilin'_single]
  refine ⟨b, LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_, fun i => ?_⟩
  · rw [heval, Matrix.diagonal_apply_ne _ hij]
  · rw [heval, Matrix.diagonal_apply_eq]
    exact hd i

/-- Standard type-`ε` diagonal matrix `diag(1, ..., 1, δ)` of size `n × n`. -/
def typeDiagMatrix (n : ℕ) (δ : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal fun i : Fin n => if i.val + 1 = n then δ else 1

/-- Definitional unfolding of `typeDiagMatrix`. -/
theorem typeDiagMatrix_def (n : ℕ) (δ : F) :
    typeDiagMatrix n δ = Matrix.diagonal fun i : Fin n => if i.val + 1 = n then δ else 1 := by
  rfl

@[simp]
theorem typeDiagMatrix_apply (n : ℕ) (δ : F) (i j : Fin n) :
    typeDiagMatrix n δ i j = if i = j then (if i.val + 1 = n then δ else 1) else 0 := by
  simp [typeDiagMatrix, Matrix.diagonal_apply]

@[simp]
theorem transpose_typeDiagMatrix (n : ℕ) (δ : F) :
    (typeDiagMatrix n δ)ᵀ = typeDiagMatrix n δ := by
  exact Matrix.diagonal_transpose _

@[simp]
theorem det_typeDiagMatrix (n : ℕ) (δ : F) :
    (typeDiagMatrix n δ).det = if n = 0 then 1 else δ := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp [typeDiagMatrix]
  · rw [ite_eq_right hn, typeDiagMatrix, Matrix.det_diagonal]
    have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
    let last : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hlast : last ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hlast]
    have h1 : last.val + 1 = n := Nat.sub_add_cancel hpos
    rw [ite_eq_left h1]
    have hrest : ∏ x ∈ (Finset.univ : Finset (Fin n)).erase last,
        (if x.val + 1 = n then δ else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x.val + 1 ≠ n := by
        intro heq
        apply Finset.ne_of_mem_erase hx
        ext
        exact (Nat.eq_sub_of_add_eq heq).trans rfl
      exact ite_eq_right hne
    rw [hrest, mul_one]

/-- Helper: congruence on `Fin 1` by scaling by `c⁻¹`. -/
private theorem isCongruent_fin_one {c : F} (hc : c ≠ 0)
    (M : Matrix (Fin 1) (Fin 1) F) (δ : F) (hM : M 0 0 = c * c * δ) :
    IsCongruent M (typeDiagMatrix 1 δ) := by
  let D : Matrix (Fin 1) (Fin 1) F := Matrix.diagonal fun _ => c⁻¹
  have hDdet : D.det = c⁻¹ := by simp [D]
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (by rw [hDdet]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  refine ⟨D, hD, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [D, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply,
    Matrix.transpose_apply, hM]
  change c⁻¹ * (c * c * δ * c⁻¹) = typeDiagMatrix 1 δ 0 0
  have h00 : typeDiagMatrix (1 : ℕ) δ 0 0 = δ := by simp [typeDiagMatrix]
  rw [h00]
  field_simp

/-- Auxiliary `2 × 2 ⊕ I_n` congruence matrix splitting off a unit diagonal entry `1`. -/
private irreducible_def stepCongrMatrix {n : ℕ} (x y a b : F) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) F :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then x else if j.val = 1 then y else 0)
    else if i.val = 1 then (if j.val = 0 then -b else if j.val = 1 then a else 0)
    else if i.val = j.val then 1 else 0

@[simp]
private theorem stepCongrMatrix_zero_zero {n : ℕ} (x y a b : F) :
    stepCongrMatrix (n := n) x y a b 0 0 = x := by
  rw [stepCongrMatrix]; simp

private theorem stepCongrMatrix_zero_succ_zero {n : ℕ} (x y a b : F) :
    stepCongrMatrix (n := n) x y a b 0 (Fin.succ 0) = y := by
  rw [stepCongrMatrix]; simp

@[simp]
private theorem stepCongrMatrix_zero_succ_succ {n : ℕ} (x y a b : F) (k : Fin n) :
    stepCongrMatrix (n := n) x y a b 0 k.succ.succ = 0 := by
  rw [stepCongrMatrix]; simp

private theorem stepCongrMatrix_succ_zero_zero {n : ℕ} (x y a b : F) :
    stepCongrMatrix (n := n) x y a b (Fin.succ 0) 0 = -b := by
  rw [stepCongrMatrix]; simp

private theorem stepCongrMatrix_succ_zero_succ_zero {n : ℕ} (x y a b : F) :
    stepCongrMatrix (n := n) x y a b (Fin.succ 0) (Fin.succ 0) = a := by
  rw [stepCongrMatrix]; simp

private theorem stepCongrMatrix_succ_zero_succ_succ {n : ℕ} (x y a b : F) (k : Fin n) :
    stepCongrMatrix (n := n) x y a b (Fin.succ 0) k.succ.succ = 0 := by
  rw [stepCongrMatrix]; simp

@[simp]
private theorem stepCongrMatrix_succ_succ_zero {n : ℕ} (x y a b : F) (i : Fin n) :
    stepCongrMatrix (n := n) x y a b i.succ.succ 0 = 0 := by
  rw [stepCongrMatrix]; simp

private theorem stepCongrMatrix_succ_succ_succ_zero {n : ℕ} (x y a b : F) (i : Fin n) :
    stepCongrMatrix (n := n) x y a b i.succ.succ (Fin.succ 0) = 0 := by
  rw [stepCongrMatrix]; simp

@[simp]
private theorem stepCongrMatrix_succ_succ_succ_succ {n : ℕ} (x y a b : F) (i j : Fin n) :
    stepCongrMatrix (n := n) x y a b i.succ.succ j.succ.succ = if i = j then 1 else 0 := by
  have h0 : (i.succ.succ : Fin (n + 2)).val ≠ 0 := by simp
  have h1 : (i.succ.succ : Fin (n + 2)).val ≠ 1 := by simp
  rw [stepCongrMatrix, Matrix.of_apply, ite_eq_right h0, ite_eq_right h1]
  simp only [← Fin.ext_iff, Fin.succ_inj]

/-- Every nondegenerate symmetric matrix over an odd-characteristic finite field is congruent
to `typeDiagMatrix n 1` or `typeDiagMatrix n γ` (where `γ` is a non-square). -/
theorem exists_congruent_typeMatrix [Finite F] (h2 : (2 : F) ≠ 0)
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    IsCongruent M (typeDiagMatrix n 1) ∨ IsCongruent M (typeDiagMatrix n γ) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  induction n with
  | zero =>
    left
    refine ⟨1, isUnit_one, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    rcases m with _ | m'
    · -- Base case `n = 1`
      obtain ⟨Q₀, d, hQ₀, hd, hdiag⟩ := exists_congruent_diagonal h2 hM hunit
      have hd0 : d 0 ≠ 0 := hd 0
      by_cases hsq : IsSquare (d 0)
      · obtain ⟨c, hc⟩ := hsq
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hc
          exact hd0 hc
        left
        have hstep := isCongruent_fin_one hc0 (Q₀ * M * Q₀ᵀ) 1 (by simp [hdiag, hc])
        exact isCongruent_trans ⟨Q₀, hQ₀, rfl⟩ hstep
      · have hγ0 : γ ≠ 0 := by rintro rfl; exact hγ ⟨0, by ring⟩
        have hsq_quot : IsSquare (d 0 / γ) := by
          have hmul : quadraticChar F (d 0 / γ) = 1 := by
            have hd0_mul : d 0 = (d 0 / γ) * γ := (div_mul_cancel₀ (d 0) hγ0).symm
            have hchi_mul :
                quadraticChar F (d 0) = quadraticChar F (d 0 / γ) * quadraticChar F γ := by
              nth_rw 1 [hd0_mul]
              rw [map_mul (quadraticChar F)]
            rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
              quadraticChar_neg_one_iff_not_isSquare.mpr hγ] at hchi_mul
            rcases quadraticChar_dichotomy (div_ne_zero hd0 hγ0) with h1 | h1
            · exact h1
            · rw [h1] at hchi_mul
              omega
          exact (quadraticChar_one_iff_isSquare (div_ne_zero hd0 hγ0)).mp hmul
        obtain ⟨c, hc⟩ := hsq_quot
        have hc0 : c ≠ 0 := by
          rintro rfl
          simp only [mul_zero] at hc
          exact hd0 ((div_eq_zero_iff.mp hc).resolve_right hγ0)
        right
        have hd0_eq : (Q₀ * M * Q₀ᵀ) 0 0 = c * c * γ := by
          rw [hdiag]
          simp only [Matrix.diagonal_apply, ↓reduceIte]
          rw [← hc]
          field_simp
        exact isCongruent_trans ⟨Q₀, hQ₀, rfl⟩ (isCongruent_fin_one hc0 (Q₀ * M * Q₀ᵀ) γ hd0_eq)
    · -- Inductive step `n = m' + 2`: split off a `1` using coordinates `0, 1`
      obtain ⟨Q₀, d, hQ₀, hd, hdiag⟩ := exists_congruent_diagonal h2 hM hunit
      obtain ⟨x, y, hxy⟩ := exists_weighted_sq_add_sq_eq (hd 0) (hd (Fin.succ 0)) 1
      let P : Matrix (Fin (m' + 2)) (Fin (m' + 2)) F :=
        stepCongrMatrix x y (d 0 * x) (d (Fin.succ 0) * y)
      have hP_unit : IsUnit P := by
        rw [← Matrix.mulVec_injective_iff_isUnit]
        intro u v huv
        have hrow_eq : ∀ i : Fin (m' + 2), (P *ᵥ u) i = (P *ᵥ v) i := congrFun huv
        have h0 : x * u 0 + y * u (Fin.succ 0) = x * v 0 + y * v (Fin.succ 0) := by
          have hu := hrow_eq 0
          simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
            stepCongrMatrix_zero_zero, stepCongrMatrix_zero_succ_zero,
            stepCongrMatrix_zero_succ_succ, zero_mul, Finset.sum_const_zero, add_zero] at hu
          exact hu
        have h1 : -(d (Fin.succ 0) * y) * u 0 + (d 0 * x) * u (Fin.succ 0) =
            -(d (Fin.succ 0) * y) * v 0 + (d 0 * x) * v (Fin.succ 0) := by
          have hu := hrow_eq (Fin.succ 0)
          simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
            stepCongrMatrix_succ_zero_zero, stepCongrMatrix_succ_zero_succ_zero,
            stepCongrMatrix_succ_zero_succ_succ, zero_mul, Finset.sum_const_zero, add_zero] at hu
          exact hu
        have hdet : d 0 * x * x + d (Fin.succ 0) * y * y = 1 := by linear_combination hxy
        ext i
        induction i using Fin.cases with
        | zero =>
          calc
            u 0 = (d 0 * x) * (x * u 0 + y * u (Fin.succ 0)) -
                y * (-(d (Fin.succ 0) * y) * u 0 + (d 0 * x) * u (Fin.succ 0)) := by
              linear_combination -(u 0) * hdet
            _ = (d 0 * x) * (x * v 0 + y * v (Fin.succ 0)) -
                y * (-(d (Fin.succ 0) * y) * v 0 + (d 0 * x) * v (Fin.succ 0)) := by
              rw [h0, h1]
            _ = v 0 := by linear_combination (v 0) * hdet
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            calc
              u (Fin.succ 0) = x * (-(d (Fin.succ 0) * y) * u 0 + (d 0 * x) * u (Fin.succ 0)) +
                  (d (Fin.succ 0) * y) * (x * u 0 + y * u (Fin.succ 0)) := by
                linear_combination -(u (Fin.succ 0)) * hdet
              _ = x * (-(d (Fin.succ 0) * y) * v 0 + (d 0 * x) * v (Fin.succ 0)) +
                  (d (Fin.succ 0) * y) * (x * v 0 + y * v (Fin.succ 0)) := by
                rw [h0, h1]
              _ = v (Fin.succ 0) := by linear_combination (v (Fin.succ 0)) * hdet
          | succ k =>
            have hu := hrow_eq k.succ.succ
            simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
              stepCongrMatrix_succ_succ_zero, stepCongrMatrix_succ_succ_succ_zero,
              stepCongrMatrix_succ_succ_succ_succ, zero_mul, zero_add,
              ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hu
            exact hu
      let PM : Matrix (Fin (m' + 2)) (Fin (m' + 2)) F := P * Matrix.diagonal d * Pᵀ
      let M' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F := PM.submatrix Fin.succ Fin.succ
      have hPM_entry : ∀ i j, PM i j = ∑ a : Fin (m' + 2), P i a * d a * P j a := by
        intro i j
        simp only [PM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hPM_symm : PMᵀ = PM := by
        ext i j
        rw [Matrix.transpose_apply, hPM_entry, hPM_entry]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      have hM'symm : M'ᵀ = M' := by
        ext i j
        have hij := congrFun (congrFun hPM_symm j.succ) i.succ
        rw [Matrix.transpose_apply] at hij
        exact hij.symm
      have h00 : PM 0 0 = 1 := by
        rw [hPM_entry, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [P, stepCongrMatrix_zero_zero, stepCongrMatrix_zero_succ_zero,
          stepCongrMatrix_zero_succ_succ, zero_mul, Finset.sum_const_zero, add_zero]
        linear_combination hxy
      have h0succ : ∀ j : Fin (m' + 1), PM 0 j.succ = 0 := by
        intro j
        rw [hPM_entry, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [P, stepCongrMatrix_zero_zero, stepCongrMatrix_zero_succ_zero,
          stepCongrMatrix_zero_succ_succ, zero_mul, Finset.sum_const_zero, add_zero]
        induction j using Fin.cases with
        | zero =>
          simp only [stepCongrMatrix_succ_zero_zero, stepCongrMatrix_succ_zero_succ_zero]
          ring
        | succ k =>
          simp only [stepCongrMatrix_succ_succ_zero, stepCongrMatrix_succ_succ_succ_zero]
          ring
      have hsucc0 : ∀ i : Fin (m' + 1), PM i.succ 0 = 0 := by
        intro i
        have hi : PM i.succ 0 = PM 0 i.succ := by
          have h := congrFun (congrFun hPM_symm 0) i.succ
          simpa [Matrix.transpose_apply] using h
        exact hi.trans (h0succ i)
      let e1m : Fin 1 ⊕ Fin (m' + 1) ≃ Fin (m' + 2) :=
        finSumFinEquiv.trans (finCongr (by omega : 1 + (m' + 1) = m' + 2))
      have he1m_inl : ∀ a : Fin 1, e1m (Sum.inl a) = 0 := by
        intro a; fin_cases a; rfl
      have he1m_inr : ∀ i : Fin (m' + 1), e1m (Sum.inr i) = i.succ := by
        intro i; ext; simp [e1m, Fin.addNat]
      have hPM_block : PM = Matrix.reindex e1m e1m
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 M') := by
        have hsym : ∀ u v : Fin 1 ⊕ Fin (m' + 1),
            PM (e1m u) (e1m v) =
              (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 M') u v := by
          rintro (a | i) (b | j)
          · fin_cases a; fin_cases b; simp [he1m_inl, h00]
          · fin_cases a; simp [he1m_inl, he1m_inr, h0succ j]
          · fin_cases b; simp [he1m_inl, he1m_inr, hsucc0 i]
          · simp [he1m_inr, M']
        ext i j
        have hij := hsym (e1m.symm i) (e1m.symm j)
        simpa [Matrix.reindex_apply] using hij
      have hM'unit : IsUnit M' := by
        have hQ₀T : IsUnit Q₀ᵀ := (Matrix.isUnit_iff_isUnit_det Q₀ᵀ).mpr
          (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hQ₀)
        have hPT : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det Pᵀ).mpr
          (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hP_unit)
        have hPM_unit : IsUnit PM := by
          have hassoc : PM = (P * (Q₀ * M * Q₀ᵀ)) * Pᵀ := by
            simp only [PM, hdiag]
          rw [hassoc]
          exact (hP_unit.mul ((hQ₀.mul hunit).mul hQ₀T)).mul hPT
        rw [hPM_block, Matrix.isUnit_iff_isUnit_det] at hPM_unit
        have hdet_eq : (Matrix.reindex e1m e1m
            (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 M')).det = M'.det := by
          rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
          simp
        rw [hdet_eq, ← Matrix.isUnit_iff_isUnit_det] at hPM_unit
        exact hPM_unit
      have hcongr_step : ∀ δ : F, IsCongruent M' (typeDiagMatrix (m' + 1) δ) →
          IsCongruent M (typeDiagMatrix (m' + 2) δ) := by
        rintro δ ⟨R, hR, hRM'⟩
        let R_lift : Matrix (Fin (m' + 2)) (Fin (m' + 2)) F :=
          Matrix.reindex e1m e1m (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 R)
        have hR_lift_unit : IsUnit R_lift := by
          have hdetR : R_lift.det = R.det := by
            rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
            simp
          rw [Matrix.isUnit_iff_isUnit_det, hdetR, ← Matrix.isUnit_iff_isUnit_det]
          exact hR
        refine ⟨R_lift * P * Q₀, (hR_lift_unit.mul hP_unit).mul hQ₀, ?_⟩
        have hblk : R_lift * PM * R_liftᵀ =
            Matrix.reindex e1m e1m
              (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 (R * M' * Rᵀ)) := by
          have hT : R_liftᵀ = Matrix.reindex e1m e1m
              (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 Rᵀ) := by
            ext i j
            simp only [R_lift, Matrix.transpose_apply, Matrix.reindex_apply,
              Matrix.submatrix_apply]
            rcases e1m.symm i with a | i' <;> rcases e1m.symm j with b | j' <;>
              simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                Matrix.transpose_apply]
            fin_cases a; fin_cases b; rfl
          dsimp only [R_lift]
          rw [hPM_block, hT, reindex_mul_reindex_self, reindex_mul_reindex_self,
            Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp
        calc
          (R_lift * P * Q₀) * M * (R_lift * P * Q₀)ᵀ
            = R_lift * (P * (Q₀ * M * Q₀ᵀ) * Pᵀ) * R_liftᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = R_lift * PM * R_liftᵀ := by rw [hdiag]
          _ = Matrix.reindex e1m e1m
                (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0
                  (typeDiagMatrix (m' + 1) δ)) := by
              rw [hblk, hRM']
          _ = typeDiagMatrix (m' + 2) δ := by
              have hsym : ∀ u v : Fin 1 ⊕ Fin (m' + 1),
                  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0
                    (typeDiagMatrix (m' + 1) δ)) u v =
                    typeDiagMatrix (m' + 2) δ (e1m u) (e1m v) := by
                rintro (a | i) (b | j)
                · fin_cases a; fin_cases b
                  simp [he1m_inl, typeDiagMatrix]
                · fin_cases a
                  have hne : (0 : Fin (m' + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
                  simp [he1m_inl, he1m_inr, typeDiagMatrix, hne]
                · fin_cases b
                  have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
                  simp [he1m_inl, he1m_inr, typeDiagMatrix, hne]
                · simp [he1m_inr, typeDiagMatrix, Matrix.diagonal_apply]
              ext i j
              have hij := hsym (e1m.symm i) (e1m.symm j)
              simpa [Matrix.reindex_apply] using hij
      rcases ih hM'symm hM'unit with h1 | h2'
      · exact Or.inl (hcongr_step 1 h1)
      · exact Or.inr (hcongr_step γ h2')

/-- Discriminant classification of nondegenerate symmetric forms over finite fields of odd
characteristic: `M₁` and `M₂` are congruent if and only if `χ(det M₁) = χ(det M₂)`. -/
theorem isCongruent_iff_quadraticChar_det_eq [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) F} (hM₁ : M₁ᵀ = M₁) (hu₁ : IsUnit M₁)
    (hM₂ : M₂ᵀ = M₂) (hu₂ : IsUnit M₂) :
    IsCongruent M₁ M₂ ↔ quadraticChar F M₁.det = quadraticChar F M₂.det := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hdet_congr : ∀ {A B : Matrix (Fin n) (Fin n) F},
      IsCongruent A B → quadraticChar F A.det = quadraticChar F B.det := by
    rintro A B ⟨Q, hQ, rfl⟩
    have hQdet : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).mp hQ).ne_zero
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      map_mul (quadraticChar F), map_mul (quadraticChar F),
      mul_comm (quadraticChar F Q.det) (quadraticChar F A.det), mul_assoc,
      ← sq, quadraticChar_sq_one hQdet, mul_one]
  constructor
  · exact hdet_congr
  · intro hchi
    obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
    have hγ_chi : quadraticChar F (γ : F) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hγ
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, isUnit_one, ?_⟩
      ext i
      exact Fin.elim0 i
    · rcases exists_congruent_typeMatrix h2 hγ hM₁ hu₁ with h1a | h1b <;>
        rcases exists_congruent_typeMatrix h2 hγ hM₂ hu₂ with h2a | h2b
      · exact isCongruent_trans h1a (isCongruent_symm h2a)
      · exfalso
        have c1 := hdet_congr h1a
        have c2 := hdet_congr h2b
        rw [det_typeDiagMatrix, ite_eq_right hn, map_one] at c1
        rw [det_typeDiagMatrix, ite_eq_right hn, hγ_chi] at c2
        omega
      · exfalso
        have c1 := hdet_congr h1b
        have c2 := hdet_congr h2a
        rw [det_typeDiagMatrix, ite_eq_right hn, hγ_chi] at c1
        rw [det_typeDiagMatrix, ite_eq_right hn, map_one] at c2
        omega
      · exact isCongruent_trans h1b (isCongruent_symm h2b)

/-- Matrix congruence `IsCongruent M₁ M₂` coincides with Mathlib's bilinear-form equivalence
`M₁.toBilin'.Equivalent M₂.toBilin'`. -/
theorem isCongruent_iff_bilinForm_equivalent {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    IsCongruent M₁ M₂ ↔ M₁.toBilin'.Equivalent M₂.toBilin' := by
  classical
  constructor
  · rintro ⟨Q, hQ, hQM⟩
    let R : Matrix (Fin n) (Fin n) F := Qᵀ
    have hRdet : IsUnit R.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
      Matrix.toLin'OfInv (Matrix.nonsing_inv_mul R hRdet) (Matrix.mul_nonsing_inv R hRdet)
    have hcomp : M₁.toBilin'.comp R.toLin' R.toLin' = M₂.toBilin' := by
      rw [Matrix.toBilin'_comp, show Rᵀ = Q from Matrix.transpose_transpose Q, hQM]
    refine LinearMap.BilinForm.Equivalent.symm ⟨{
      toLinearEquiv := e
      map_app' := fun x y => ?_ }⟩
    exact DFunLike.congr_fun (DFunLike.congr_fun hcomp x) y
  · rintro ⟨e⟩
    let f : (Fin n → F) →ₗ[F] (Fin n → F) := e.toLinearEquiv.symm
    let g : (Fin n → F) →ₗ[F] (Fin n → F) := e.toLinearEquiv
    let P : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' f
    let P' : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' g
    have hfg : f.comp g = LinearMap.id :=
      LinearMap.ext fun x => e.toLinearEquiv.symm_apply_apply x
    have hgf : g.comp f = LinearMap.id :=
      LinearMap.ext fun x => e.toLinearEquiv.apply_symm_apply x
    have hPP' : P * P' = 1 := by
      rw [← LinearMap.toMatrix'_comp, hfg, LinearMap.toMatrix'_id]
    have hP'P : P' * P = 1 := by
      rw [← LinearMap.toMatrix'_comp, hgf, LinearMap.toMatrix'_id]
    have hPT_unit : IsUnit Pᵀ := ⟨⟨Pᵀ, P'ᵀ,
      by rw [← Matrix.transpose_mul, hP'P, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hPP', Matrix.transpose_one]⟩, rfl⟩
    refine ⟨Pᵀ, hPT_unit, ?_⟩
    have hcomp : M₁.toBilin'.comp f f = M₂.toBilin' :=
      LinearMap.ext fun x => LinearMap.ext fun y => e.symm.map_app y x
    have hmat := congrArg LinearMap.BilinForm.toMatrix' hcomp
    rw [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
      LinearMap.BilinForm.toMatrix'_toBilin'] at hmat
    simpa [P, Matrix.transpose_transpose] using hmat

/-- Discriminant classification of nondegenerate symmetric bilinear forms over finite fields of
odd characteristic: `M₁.toBilin'.Equivalent M₂.toBilin'` if and only if
`χ(det M₁) = χ(det M₂)`. -/
theorem bilinForm_equivalent_iff_quadraticChar_det_eq [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) F}
    (hM₁ : M₁ᵀ = M₁) (hu₁ : IsUnit M₁) (hM₂ : M₂ᵀ = M₂) (hu₂ : IsUnit M₂) :
    M₁.toBilin'.Equivalent M₂.toBilin' ↔
      quadraticChar F M₁.det = quadraticChar F M₂.det :=
  (isCongruent_iff_bilinForm_equivalent M₁ M₂).symm.trans
    (isCongruent_iff_quadraticChar_det_eq hF hM₁ hu₁ hM₂ hu₂)

/-- Non-identity congruence witness over `ZMod 3`: `Q = !![1, 1; 1, 2]` satisfies `Q ≠ 1`,
`IsUnit Q`, and `Q * 1 * Qᵀ = diagonal ![2, 2]`, witnessing `IsCongruent 1 (diagonal ![2, 2])`. -/
theorem isCongruent_one_diagonal_two_zmod_three :
    (!![(1 : ZMod 3), 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠ 1 ∧
      IsUnit (!![(1 : ZMod 3), 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      !![(1 : ZMod 3), 1; 1, 2] * (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) *
          !![(1 : ZMod 3), 1; 1, 2]ᵀ =
        Matrix.diagonal ![2, 2] ∧
      IsCongruent (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) (Matrix.diagonal ![2, 2]) := by
  let Q : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
  have hne : Q ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Q] at h01
  have hdet : Q.det = 1 := by
    rw [Matrix.det_fin_two]
    decide
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (by rw [hdet]; exact isUnit_one)
  have hmul : Q * 1 * Qᵀ = Matrix.diagonal ![2, 2] := by
    rw [mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte] <;>
      decide
  exact ⟨hne, hunit, hmul, Q, hunit, hmul⟩

end BilinearStructure

section MDualAndCounting

variable {F : Type*} [Field F] {n : ℕ}

/-- Antitonicity of `mDual`: `C₁ ≤ C₂ → mDual M C₂ ≤ mDual M C₁`. -/
theorem mDual_anti {M : Matrix (Fin n) (Fin n) F} {C₁ C₂ : LinearCode F (Fin n)}
    (h : C₁ ≤ C₂) : mDual M C₂ ≤ mDual M C₁ := by
  intro y hy
  rw [mem_mDual_iff] at hy ⊢
  exact fun x hx => hy x (h hx)

/-- Dimension of the `M`-dual of a code `C` when `M` is nonsingular:
`finrank (mDual M C) = n - finrank C`. -/
theorem finrank_mDual {M : Matrix (Fin n) (Fin n) F} (hunit : IsUnit M)
    (C : LinearCode F (Fin n)) :
    Module.finrank F (mDual M C) = n - Module.finrank F C := by
  have hinjM : Function.Injective M.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  let L : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinjM, LinearMap.injective_iff_surjective.mp hinjM⟩
  have hL : ∀ x : Fin n → F, L x = M *ᵥ x := fun _ => rfl
  have hmap : Submodule.map L.toLinearMap (mDual M C) = C.euclideanDual := by
    ext y
    rw [Submodule.mem_map, Submodule.mem_euclideanDual]
    constructor
    · rintro ⟨x, hx, rfl⟩ w hw
      rw [LinearEquiv.coe_toLinearMap, hL]
      exact mem_mDual_iff.mp hx w hw
    · intro hy
      refine ⟨L.symm y, mem_mDual_iff.mpr fun w hw => ?_, L.apply_symm_apply y⟩
      have hLy : M *ᵥ L.symm y = y := (hL (L.symm y)).symm.trans (L.apply_symm_apply y)
      rw [hLy]
      exact hy w hw
  have heq : Module.finrank F (mDual M C) = Module.finrank F C.euclideanDual := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective L.toLinearMap L.injective (mDual M C)).finrank_eq
  rw [heq]
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  omega

/-- Biduality `mDual M (mDual M C) = C` when `M` is symmetric and nonsingular. -/
@[simp]
theorem mDual_mDual {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    (C : LinearCode F (Fin n)) :
    mDual M (mDual M C) = C := by
  have hle : C ≤ mDual M (mDual M C) := by
    intro x hx
    rw [mem_mDual_iff]
    intro y hy
    have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
    rw [hsym]
    exact mem_mDual_iff.mp hy x hx
  have hleC : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
  have hdim : Module.finrank F C = Module.finrank F (mDual M (mDual M C)) := by
    rw [finrank_mDual hunit, finrank_mDual hunit]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- For nonsingular `M`, `C` and `mDual M C` are complementary subspaces if and only if `C` is
`M`-LCD. -/
theorem isCompl_mDual_iff_isMLCD {M : Matrix (Fin n) (Fin n) F} (hunit : IsUnit M)
    (C : LinearCode F (Fin n)) :
    IsCompl C (mDual M C) ↔ IsMLCD M C := by
  rw [isMLCD_def]
  constructor
  · exact fun h => h.disjoint
  · intro hdisj
    refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C (mDual M C)
    have hleC : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_mDual hunit] at hsup
    rw [Module.finrank_fin_fun]
    omega

/-- For symmetric nonsingular `M`, `mDual M C` is `M`-LCD if and only if `C` is `M`-LCD. -/
theorem isMLCD_mDual_iff {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    (C : LinearCode F (Fin n)) :
    IsMLCD M (mDual M C) ↔ IsMLCD M C := by
  rw [isMLCD_def, isMLCD_def, mDual_mDual hM hunit, disjoint_comm]

/-- Number of `k`-dimensional `M`-LCD codes in `Fin n → F`. -/
def mLCDCount (M : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℕ :=
  Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsMLCD M C}

/-- Definitional unfolding of `mLCDCount`. -/
theorem mLCDCount_def (M : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    mLCDCount M k =
      Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsMLCD M C} := by
  rfl

end MDualAndCounting

/-- Number `L(n, k, q)` of standard `k`-dimensional LCD codes in `Fin n → F`. -/
def lcdCount (F : Type*) [Field F] (n k : ℕ) : ℕ :=
  Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD}

/-- Definitional unfolding of `lcdCount`. -/
theorem lcdCount_def (F : Type*) [Field F] (n k : ℕ) :
    lcdCount F n k =
      Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD} := by
  rfl

section MDualAndCountingCongr

variable {F : Type*} [Field F] {n : ℕ}

@[simp]
theorem mLCDCount_one (k : ℕ) :
    mLCDCount (1 : Matrix (Fin n) (Fin n) F) k = lcdCount F n k := by
  simp only [mLCDCount, lcdCount, isMLCD_one_iff]

/-- Congruent structure matrices have the same count of `k`-dimensional `M`-LCD codes. -/
theorem mLCDCount_eq_of_isCongruent {M₁ M₂ : Matrix (Fin n) (Fin n) F}
    (h : IsCongruent M₁ M₂) (k : ℕ) :
    mLCDCount M₁ k = mLCDCount M₂ k := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hmul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  let eLin : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    { toLinearMap := Q.vecMulLinear
      invFun := Q⁻¹.vecMulLinear
      left_inv := fun x => by simp [Matrix.vecMul_vecMul, hmul]
      right_inv := fun x => by simp [Matrix.vecMul_vecMul, hinv_mul] }
  have hquad : ∀ x y : Fin n → F,
      eLin.symm x ⬝ᵥ ((Q * M₁ * Qᵀ) *ᵥ eLin.symm y) = x ⬝ᵥ (M₁ *ᵥ y) := by
    intro x y
    have hyT : Qᵀ *ᵥ (y ᵥ* Q⁻¹) = (Q⁻¹ * Q)ᵀ *ᵥ y := by
      rw [← Matrix.mulVec_transpose Q⁻¹ y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    rw [hinv_mul, Matrix.transpose_one, Matrix.one_mulVec] at hyT
    calc
      (x ᵥ* Q⁻¹) ⬝ᵥ ((Q * M₁ * Qᵀ) *ᵥ (y ᵥ* Q⁻¹))
        = (x ᵥ* (Q⁻¹ * Q)) ⬝ᵥ (M₁ *ᵥ (Qᵀ *ᵥ (y ᵥ* Q⁻¹))) := by
          rw [Matrix.mul_assoc Q M₁ Qᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = x ⬝ᵥ (M₁ *ᵥ y) := by rw [hinv_mul, Matrix.vecMul_one, hyT]
  have hmap₁ : ∀ C : LinearCode F (Fin n),
      (C.map eLin.symm.toLinearMap).map eLin.toLinearMap = C := by
    intro C; ext z; simp
  have hmap₂ : ∀ D : LinearCode F (Fin n),
      (D.map eLin.toLinearMap).map eLin.symm.toLinearMap = D := by
    intro D; ext z; simp
  have hLCD_iff : ∀ C : LinearCode F (Fin n),
      IsMLCD (Q * M₁ * Qᵀ) (C.map eLin.symm.toLinearMap) ↔ IsMLCD M₁ C := by
    intro C
    rw [isMLCD_iff_mHull_eq_bot, Submodule.eq_bot_iff,
      isMLCD_iff_mHull_eq_bot, Submodule.eq_bot_iff]
    constructor
    · intro h x hx
      rw [mem_mHull_iff] at hx
      have hmem : eLin.symm x ∈ mHull (Q * M₁ * Qᵀ) (C.map eLin.symm.toLinearMap) := by
        rw [mem_mHull_iff]
        refine ⟨Submodule.mem_map_of_mem hx.1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        change eLin.symm y ⬝ᵥ ((Q * M₁ * Qᵀ) *ᵥ eLin.symm x) = 0
        rw [hquad]
        exact hx.2 y hy
      exact eLin.symm.injective (by simpa using h (eLin.symm x) hmem)
    · intro h z hz
      rw [mem_mHull_iff] at hz
      obtain ⟨⟨x, hxC, rfl⟩, hzD⟩ := hz
      have hxH : x ∈ mHull M₁ C := by
        rw [mem_mHull_iff]
        refine ⟨hxC, fun y hy => ?_⟩
        rw [← hquad]
        exact hzD (eLin.symm y) (Submodule.mem_map_of_mem hy)
      simp [h x hxH]
  rw [mLCDCount_def, mLCDCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨C, hk, hC⟩ =>
        ⟨C.map eLin.symm.toLinearMap,
          (Submodule.equivMapOfInjective _ eLin.symm.injective C).finrank_eq.symm.trans hk,
          (hLCD_iff C).mpr hC⟩
      invFun := fun ⟨D, hk, hD⟩ =>
        ⟨D.map eLin.toLinearMap,
          (Submodule.equivMapOfInjective _ eLin.injective D).finrank_eq.symm.trans hk,
          (hLCD_iff (D.map eLin.toLinearMap)).mp (by rwa [hmap₂])⟩
      left_inv := fun ⟨C, _, _⟩ => Subtype.ext (hmap₁ C)
      right_inv := fun ⟨D, _, _⟩ => Subtype.ext (hmap₂ D) }

end MDualAndCountingCongr

end Papers.arxiv_2605_23120
