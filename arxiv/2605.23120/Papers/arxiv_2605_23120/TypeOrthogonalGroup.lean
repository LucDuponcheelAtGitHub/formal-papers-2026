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

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2605_23120.QuadraticForms

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Type-Epsilon Bilinear Forms, Reference Codes, and Witt Transitivity

This module formalizes the setup, canonical type-`ε` diagonal Gram matrices, reference codes for
both inner discriminant classes, orthogonal groups `O_m^δ(F)`, and Witt-extension transitivity
from Appendix B of Keita Ishizuka, *"The Closure of LCD-to-GI
Reductions via Generalized Inner Products"* (`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.typeSignScalar`, `Papers.arxiv_2605_23120.typeMatrix`,
  `Papers.arxiv_2605_23120.typeLCDCount`, `Papers.arxiv_2605_23120.typeLCDCount_pos_one`,
  `Papers.arxiv_2605_23120.typeLCDCount_zero`, `Papers.arxiv_2605_23120.typeLCDCount_self`,
  `Papers.arxiv_2605_23120.mLCDCount_eq_typeLCDCount`,
  `Papers.arxiv_2605_23120.typeLCDCount_congr_nonsquare`: canonical type-`ε` diagonal Gram
  matrices `diag(1, ..., 1, τ_ε)` and invariance of `M`-LCD code counts across congruence classes
  and choices of non-square scalar `γ`.
* `Papers.arxiv_2605_23120.refGenPos`, `Papers.arxiv_2605_23120.refCodePos`,
  `Papers.arxiv_2605_23120.refGenNeg`, `Papers.arxiv_2605_23120.refCodeNeg`,
  `Papers.arxiv_2605_23120.isMLCD_and_gram_refCodePos`,
  `Papers.arxiv_2605_23120.isMLCD_and_gram_refCodeNeg`: explicit `k`-dimensional reference
  codes realizing both inner discriminant classes `1` and `γ` for `1 ≤ k < n`.
* `Papers.arxiv_2605_23120.IsTypeOrthogonal`, `Papers.arxiv_2605_23120.TypeOrthGroup`,
  `Papers.arxiv_2605_23120.innerDiscSign`,
  `Papers.arxiv_2605_23120.innerDiscSign_eq_of_isGeneratorMatrix`,
  `Papers.arxiv_2605_23120.map_typeOrthGroup_preserves`,
  `Papers.arxiv_2605_23120.exists_typeOrthGroup_map_eq`: orthogonal groups of
  `typeDiagMatrix m δ`, basis-independent inner discriminant sign, and Witt-extension
  transitivity on each inner discriminant stratum.

## Source correspondence

* Appendix B: `typeSignScalar`, `typeMatrix`, `typeLCDCount`,
  `typeLCDCount_pos_one`, `typeLCDCount_zero`, `typeLCDCount_self`, `mLCDCount_eq_typeLCDCount`,
  `typeLCDCount_congr_nonsquare`.
* `\label{lem:reference_codes}`: `refGenPos`, `refCodePos`, `refGenNeg`, `refCodeNeg`,
  `isMLCD_and_gram_refCodePos`, `isMLCD_and_gram_refCodeNeg`.
* `\label{lem:witt_transitivity}`: `IsTypeOrthogonal`, `TypeOrthGroup`, `innerDiscSign`,
  `innerDiscSign_eq_of_isGeneratorMatrix`, `exists_typeOrthGroup_map_eq`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

/-! ### Type-`ε` structure matrices and `M`-LCD counts -/

section TypeMatrices

/-- Canonical last-coordinate scalar `τ_ε` equal to `1` when `ε = 1` and `γ` otherwise. -/
def typeSignScalar {F : Type*} [One F] (γ : F) (ε : ℤ) : F := if ε = 1 then 1 else γ

/-- Definitional unfolding of `typeSignScalar`. -/
theorem typeSignScalar_def {F : Type*} [One F] (γ : F) (ε : ℤ) :
    typeSignScalar γ ε = if ε = 1 then 1 else γ := by rfl

@[simp]
theorem typeSignScalar_one {F : Type*} [One F] (γ : F) : typeSignScalar γ 1 = 1 := by rfl

@[simp]
theorem typeSignScalar_neg_one {F : Type*} [One F] (γ : F) :
    typeSignScalar γ (-1) = γ := by rfl

/-- Canonical `n × n` type-`ε` diagonal Gram matrix `M^ε = diag(1, ..., 1, τ_ε)`. -/
def typeMatrix {F : Type*} [Field F] (n : ℕ) (γ : F) (ε : ℤ) : Matrix (Fin n) (Fin n) F :=
  typeDiagMatrix n (typeSignScalar γ ε)

/-- Definitional unfolding of `typeMatrix`. -/
theorem typeMatrix_def {F : Type*} [Field F] (n : ℕ) (γ : F) (ε : ℤ) :
    typeMatrix n γ ε = typeDiagMatrix n (typeSignScalar γ ε) := by rfl

@[simp]
theorem typeMatrix_pos_one {F : Type*} [Field F] (n : ℕ) (γ : F) :
    typeMatrix n γ 1 = 1 := by
  ext i j; simp [typeMatrix, typeDiagMatrix_apply, Matrix.one_apply]

@[simp]
theorem transpose_typeMatrix {F : Type*} [Field F] (n : ℕ) (γ : F) (ε : ℤ) :
    (typeMatrix n γ ε)ᵀ = typeMatrix n γ ε :=
  transpose_typeDiagMatrix n (typeSignScalar γ ε)

@[simp]
theorem det_typeMatrix {F : Type*} [Field F] (n : ℕ) (γ : F) (ε : ℤ) :
    (typeMatrix n γ ε).det = if n = 0 then 1 else typeSignScalar γ ε :=
  det_typeDiagMatrix n (typeSignScalar γ ε)

/-- Any `typeDiagMatrix n δ` with nonzero `δ` is invertible. -/
theorem isUnit_typeDiagMatrix {F : Type*} [Field F] (n : ℕ) {δ : F} (hδ : δ ≠ 0) :
    IsUnit (typeDiagMatrix n δ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_typeDiagMatrix]
  by_cases hn : n = 0 <;> simp [hn, hδ]

/-- A non-square element in a `MonoidWithZero` is nonzero. -/
theorem ne_zero_of_not_isSquare {F : Type*} [MonoidWithZero F] {γ : F}
    (hγ : ¬ IsSquare γ) : γ ≠ 0 :=
  fun h => hγ ⟨0, by simp [h]⟩

/-- For nonzero `γ` and `ε ∈ {1, -1}`, `typeSignScalar γ ε` is nonzero. -/
theorem typeSignScalar_ne_zero {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : typeSignScalar γ ε ≠ 0 := by
  rcases hε with rfl | rfl <;> [exact one_ne_zero; simpa [typeSignScalar] using hγ]

/-- For a non-square `γ` and `ε ∈ {1, -1}`, `quadraticChar F (typeSignScalar γ ε) = ε`. -/
theorem quadraticChar_typeSignScalar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    quadraticChar F (typeSignScalar γ ε) = ε := by
  rcases hε with rfl | rfl <;>
    [simp; simpa [typeSignScalar] using quadraticChar_neg_one_iff_not_isSquare.mpr hγ]

/-- Number `L^ε(n, k, q)` of `k`-dimensional `M^ε`-LCD codes in `Fin n → F`. -/
def typeLCDCount (F : Type*) [Field F] (n k : ℕ) (γ : F) (ε : ℤ) : ℕ :=
  mLCDCount (typeMatrix n γ ε) k

/-- Definitional unfolding of `typeLCDCount`. -/
theorem typeLCDCount_def (F : Type*) [Field F] (n k : ℕ) (γ : F) (ε : ℤ) :
    typeLCDCount F n k γ ε = mLCDCount (typeMatrix n γ ε) k := by rfl

/-- At type `ε = 1`, `typeLCDCount` recovers the standard Euclidean LCD code count `lcdCount`. -/
@[simp]
theorem typeLCDCount_pos_one (F : Type*) [Field F] (n k : ℕ) (γ : F) :
    typeLCDCount F n k γ 1 = lcdCount F n k := by
  rw [typeLCDCount_def, typeMatrix_pos_one, mLCDCount_one]

/-- The zero code `⊥` is the unique `0`-dimensional `M^ε`-LCD code in `Fin n → F`. -/
@[simp]
theorem typeLCDCount_zero (F : Type*) [Field F] (n : ℕ) (γ : F) (ε : ℤ) :
    typeLCDCount F n 0 γ ε = 1 := by
  rw [typeLCDCount_def, mLCDCount_def]
  have hMLCD_bot : IsMLCD (typeMatrix n γ ε) (⊥ : LinearCode F (Fin n)) := by
    rw [isMLCD_def]
    exact disjoint_bot_left
  have _ : Unique {C : LinearCode F (Fin n) //
      Module.finrank F C = 0 ∧ IsMLCD (typeMatrix n γ ε) C} :=
    { default := ⟨⊥, finrank_bot F (Fin n → F), hMLCD_bot⟩
      uniq := fun ⟨C, hdim, _⟩ => Subtype.ext (Submodule.finrank_eq_zero.mp hdim) }
  exact Nat.card_unique

/-- When `typeSignScalar γ ε ≠ 0`, the ambient space `⊤` is the unique `n`-dimensional `M^ε`-LCD
code in `Fin n → F`. -/
theorem typeLCDCount_self {F : Type*} [Field F] (n : ℕ) {γ : F} {ε : ℤ}
    (hτ : typeSignScalar γ ε ≠ 0) :
    typeLCDCount F n n γ ε = 1 := by
  rw [typeLCDCount_def, mLCDCount_def]
  have hunit : IsUnit (typeMatrix n γ ε) := by
    rw [typeMatrix_def]
    exact isUnit_typeDiagMatrix n hτ
  have hMLCD_top : IsMLCD (typeMatrix n γ ε) (⊤ : LinearCode F (Fin n)) := by
    rw [isMLCD_iff_mHull_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [mem_mHull_iff] at hx
    have hmul : typeMatrix n γ ε *ᵥ x = 0 := by
      ext i
      have hi := hx.2 (Pi.single i 1) Submodule.mem_top
      simpa using hi
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (hmul.trans (Matrix.mulVec_zero _).symm)
  have htop : Module.finrank F (⊤ : LinearCode F (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  have _ : Unique {C : LinearCode F (Fin n) //
      Module.finrank F C = n ∧ IsMLCD (typeMatrix n γ ε) C} :=
    { default := ⟨⊤, htop, hMLCD_top⟩
      uniq := fun ⟨C, hdim, _⟩ =>
        Subtype.ext (Submodule.eq_top_of_finrank_eq (hdim.trans (Module.finrank_fin_fun F).symm)) }
  exact Nat.card_unique

/-- Over a finite field of odd characteristic, for any symmetric invertible `n × n` matrix `M`
and non-square `γ : F`, `mLCDCount M k` equals `typeLCDCount F n k γ (quadraticChar F M.det)`. -/
theorem mLCDCount_eq_typeLCDCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hunit : IsUnit M) {γ : F} (hγ : ¬ IsSquare γ) :
    mLCDCount M k = typeLCDCount F n k γ (quadraticChar F M.det) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [typeLCDCount_def]; congr 1; ext i; exact Fin.elim0 i
  · have hε := quadraticChar_dichotomy ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
    exact mLCDCount_eq_of_isCongruent ((isCongruent_iff_quadraticChar_det_eq hF hM hunit
      (transpose_typeMatrix n γ _) (isUnit_typeDiagMatrix n
        (typeSignScalar_ne_zero (ne_zero_of_not_isSquare hγ) hε))).mpr
      (by rw [det_typeMatrix, ite_eq_right hn, quadraticChar_typeSignScalar hγ hε])) k

/-- Over a finite field of odd characteristic, `typeLCDCount F n k γ ε` is independent of the
choice of non-square `γ` for `ε ∈ {1, -1}`. -/
theorem typeLCDCount_congr_nonsquare {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (n k : ℕ) {γ₁ γ₂ : F}
    (hγ₁ : ¬ IsSquare γ₁) (hγ₂ : ¬ IsSquare γ₂) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    typeLCDCount F n k γ₁ ε = typeLCDCount F n k γ₂ ε := by
  let := Classical.decEq F; cases nonempty_fintype F
  rcases eq_or_ne n 0 with rfl | hn
  · rw [typeLCDCount_def, typeLCDCount_def]; congr 1; ext i; exact Fin.elim0 i
  · rw [typeLCDCount_def, mLCDCount_eq_typeLCDCount hF k (transpose_typeMatrix n γ₁ ε)
      (isUnit_typeDiagMatrix n (typeSignScalar_ne_zero (ne_zero_of_not_isSquare hγ₁) hε)) hγ₂,
      det_typeMatrix, ite_eq_right hn, quadraticChar_typeSignScalar hγ₁ hε]

end TypeMatrices

/-! ### Reference codes for both inner discriminant classes -/

section ReferenceCodes

/-- Positive-discriminant `k × n` reference generator matrix `(I_k | 0)`. -/
def refGenPos (F : Type*) [Field F] (n k : ℕ) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- Definitional unfolding of `refGenPos`. -/
theorem refGenPos_def (F : Type*) [Field F] (n k : ℕ) :
    refGenPos F n k = Matrix.of fun i j => if i.val = j.val then 1 else 0 := by rfl

/-- Positive-discriminant reference code `⟨e_0, ..., e_{k-1}⟩` generated by `refGenPos F n k`. -/
def refCodePos (F : Type*) [Field F] (n k : ℕ) : LinearCode F (Fin n) :=
  (refGenPos F n k).generatedBy

/-- Definitional unfolding of `refCodePos`. -/
theorem refCodePos_def (F : Type*) [Field F] (n k : ℕ) :
    refCodePos F n k = (refGenPos F n k).generatedBy := by rfl

/-- Negative-discriminant `k × n` reference generator matrix whose first `k - 1` rows are
`e_0, ..., e_{k-2}` and whose last row is `a e_{k-1} + b e_k` when `k + 1 < n` or `ε = 1`, and
`e_{n-1}` when `k + 1 = n` and `ε ≠ 1`. -/
def refGenNeg {F : Type*} [Field F] (n k : ℕ) (a b : F) (ε : ℤ) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => if i.val + 1 < k then (if j.val = i.val then 1 else 0)
    else if k + 1 < n ∨ ε = 1 then (if j.val = k - 1 then a else if j.val = k then b else 0)
    else if j.val = n - 1 then 1 else 0

/-- Definitional unfolding of `refGenNeg`. -/
theorem refGenNeg_def {F : Type*} [Field F] (n k : ℕ) (a b : F) (ε : ℤ) :
    refGenNeg n k a b ε = Matrix.of fun i j => if i.val + 1 < k then
      (if j.val = i.val then 1 else 0) else if k + 1 < n ∨ ε = 1 then
      (if j.val = k - 1 then a else if j.val = k then b else 0) else
      if j.val = n - 1 then 1 else 0 := by rfl

/-- Negative-discriminant reference code generated by `refGenNeg n k a b ε`. -/
def refCodeNeg {F : Type*} [Field F] (n k : ℕ) (a b : F) (ε : ℤ) : LinearCode F (Fin n) :=
  (refGenNeg n k a b ε).generatedBy

/-- Definitional unfolding of `refCodeNeg`. -/
theorem refCodeNeg_def {F : Type*} [Field F] (n k : ℕ) (a b : F) (ε : ℤ) :
    refCodeNeg n k a b ε = (refGenNeg n k a b ε).generatedBy := by rfl

/-- Right-multiplication by an invertible square matrix is injective. -/
theorem vecMulLinear_injective_of_isUnit {F : Type*} [Field F] {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : IsUnit Q) : Function.Injective Q.vecMulLinear :=
  fun _ _ huv => (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Qᵀ).mpr
    (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hQ)))
    (by simpa only [Matrix.coe_vecMulLinear, Matrix.mulVec_transpose] using huv)

/-- Every row of a generator matrix of `C` lies in `C`. -/
theorem row_mem_of_isGeneratorMatrix {F : Type*} [Field F] {ρ : Type*} [Fintype ρ]
    {n : ℕ} {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (i : ρ) : G i ∈ C := by
  classical
  exact (LinearCode.isGeneratorMatrix_def C G).mp hG ▸
    Matrix.mem_generatedBy_iff.mpr ⟨Pi.single i 1, by ext l; simp⟩

/-- Left-multiplying a generator matrix of `C` by an invertible matrix yields a generator matrix
of `C`. -/
theorem isGeneratorMatrix_mul_left {F : Type*} [Field F] {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] {n : ℕ} {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) {R : Matrix ρ ρ F} (hR : IsUnit R) :
    C.IsGeneratorMatrix (R * G) := by
  rw [LinearCode.isGeneratorMatrix_def] at hG ⊢; ext y
  rw [Matrix.mem_generatedBy_iff, ← hG, Matrix.mem_generatedBy_iff]
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  exact ⟨fun ⟨a, ha⟩ => ⟨a ᵥ* R, by simpa [Matrix.vecMul_vecMul] using ha⟩, fun ⟨b, hb⟩ =>
    ⟨b ᵥ* R⁻¹, by
      change (b ᵥ* R⁻¹) ᵥ* (R * G) = y
      rw [← hb, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul b, Matrix.nonsing_inv_mul R hRdet,
        Matrix.vecMul_one]⟩⟩

/-- Invertibility of `G * M * Gᵀ` implies row linear independence, dimension `k`, and `M`-LCDness
of `G.generatedBy`. -/
theorem linearIndependent_and_isMLCD_of_isUnit_gram {F : Type*} [Field F] {n k : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {M : Matrix (Fin n) (Fin n) F} (hunit : IsUnit (G * M * Gᵀ)) :
    LinearIndependent F G.row ∧ Module.finrank F G.generatedBy = k ∧ IsMLCD M G.generatedBy := by
  have hli : LinearIndependent F G.row := Matrix.vecMul_injective_iff.mp fun u v huv =>
    vecMulLinear_injective_of_isUnit hunit <| by
      change u ᵥ* G = v ᵥ* G at huv; change u ᵥ* (G * M * Gᵀ) = v ᵥ* (G * M * Gᵀ)
      rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul u, ← Matrix.vecMul_vecMul v, huv]
  have hG := Matrix.isGeneratorMatrix_generatedBy G
  exact ⟨hli, by simpa using
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm,
    (isMLCD_iff_isUnit_gram hG hli M).mpr hunit⟩

/-- Entrywise expansion of `G * Matrix.diagonal d * Gᵀ`. -/
theorem gram_diagonal_entry {F : Type*} [Field F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (d : Fin n → F) (i i' : Fin k) :
    (G * Matrix.diagonal d * Gᵀ) i i' = ∑ j : Fin n, G i j * d j * G i' j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- For `k < n`, `refGenPos F n k` has Gram matrix `1` under `typeMatrix n γ ε`, linearly
independent rows, and generates a `k`-dimensional `M^ε`-LCD code `refCodePos F n k`. -/
theorem isMLCD_and_gram_refCodePos {F : Type*} [Field F] {n k : ℕ} (hkn : k < n)
    (γ : F) (ε : ℤ) :
    refGenPos F n k * typeMatrix n γ ε * (refGenPos F n k)ᵀ = 1 ∧
      LinearIndependent F (refGenPos F n k).row ∧
      Module.finrank F (refCodePos F n k) = k ∧
      IsMLCD (typeMatrix n γ ε) (refCodePos F n k) := by
  have hgram : refGenPos F n k * typeMatrix n γ ε * (refGenPos F n k)ᵀ = 1 := by
    rw [typeMatrix_def, typeDiagMatrix_def]; ext i i'; rw [gram_diagonal_entry]
    let j₀ : Fin n := ⟨i.val, Nat.lt_trans i.isLt hkn⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        simp [refGenPos, show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)])
      (fun h => absurd (Finset.mem_univ _) h),
      ite_eq_right (by change i.val + 1 ≠ n; omega)]
    by_cases hii : i = i'
    · subst hii; simp [refGenPos, j₀]
    · simp [refGenPos, j₀, show i'.val ≠ j₀.val from fun h => hii (Fin.ext h.symm),
        Matrix.one_apply_ne hii]
  exact ⟨hgram, linearIndependent_and_isMLCD_of_isUnit_gram (by rw [hgram]; exact isUnit_one)⟩

private theorem refGenNeg_apply_of_lt {F : Type*} [Field F] {n k : ℕ} {a b : F} {ε : ℤ}
    {r : Fin k} (hr : r.val + 1 < k) (j : Fin n) :
    refGenNeg n k a b ε r j = if j.val = r.val then 1 else 0 := by
  simp only [refGenNeg, Matrix.of_apply, hr, ↓reduceIte]

private theorem refGenNeg_offdiag_of_lt {F : Type*} [Field F] {n k : ℕ} (hkn : k < n) {a b γ : F}
    {ε : ℤ} {r s : Fin k} (hr : r.val + 1 < k) (hs : ¬ s.val + 1 < k) :
    ∑ j : Fin n, refGenNeg n k a b ε r j *
        (if j.val + 1 = n then typeSignScalar γ ε else 1) * refGenNeg n k a b ε s j = 0 := by
  let j₀ : Fin n := ⟨r.val, Nat.lt_trans r.isLt hkn⟩
  rw [Finset.sum_eq_single j₀ (fun j _ hj => by
      rw [refGenNeg_apply_of_lt hr j, ite_eq_right (fun h => hj (Fin.ext h)), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp [refGenNeg, hr, hs, j₀, show r.val ≠ k - 1 by omega, show r.val ≠ k by omega,
    show r.val ≠ n - 1 by omega]

/-- For `1 ≤ k < n`, `γ ≠ 0`, `a ^ 2 + b ^ 2 = γ`, and `ε ∈ {1, -1}`, `refGenNeg n k a b ε` has
Gram matrix `typeDiagMatrix k γ` under `typeMatrix n γ ε`, linearly independent rows, and
generates a `k`-dimensional `M^ε`-LCD code `refCodeNeg n k a b ε`. -/
theorem isMLCD_and_gram_refCodeNeg {F : Type*} [Field F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {γ a b : F} (hγ : γ ≠ 0) (hab : a ^ 2 + b ^ 2 = γ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    refGenNeg n k a b ε * typeMatrix n γ ε * (refGenNeg n k a b ε)ᵀ =
        typeDiagMatrix k γ ∧
      LinearIndependent F (refGenNeg n k a b ε).row ∧
      Module.finrank F (refCodeNeg n k a b ε) = k ∧
      IsMLCD (typeMatrix n γ ε) (refCodeNeg n k a b ε) := by
  have hgram : refGenNeg n k a b ε * typeMatrix n γ ε * (refGenNeg n k a b ε)ᵀ =
      typeDiagMatrix k γ := by
    rw [typeMatrix_def, typeDiagMatrix_def n]; ext i i'; rw [gram_diagonal_entry]
    by_cases hi : i.val + 1 < k <;> by_cases hi' : i'.val + 1 < k
    · let j₀ : Fin n := ⟨i.val, Nat.lt_trans i.isLt hkn⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [refGenNeg_apply_of_lt hi j,
          ite_eq_right (fun h => hj (Fin.ext h)), zero_mul, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), refGenNeg_apply_of_lt hi j₀, ite_eq_left rfl,
        one_mul, ite_eq_right (by change i.val + 1 ≠ n; omega), one_mul, typeDiagMatrix_apply]
      by_cases hii : i = i'
      · subst hii; simp [refGenNeg_apply_of_lt hi j₀, j₀, Nat.ne_of_lt hi]
      · rw [ite_eq_right hii, refGenNeg_apply_of_lt hi' j₀, ite_eq_right (fun h => hii (Fin.ext h))]
    · rw [refGenNeg_offdiag_of_lt hkn hi hi', typeDiagMatrix_apply,
        ite_eq_right (by rintro rfl; exact hi' hi)]
    · have h0 := refGenNeg_offdiag_of_lt (a := a) (b := b) (γ := γ) (ε := ε) hkn hi' hi
      rw [Finset.sum_congr rfl fun j _ => show _ = refGenNeg n k a b ε i' j *
          (if j.val + 1 = n then typeSignScalar γ ε else 1) * refGenNeg n k a b ε i j by ring,
        h0, typeDiagMatrix_apply, ite_eq_right (by rintro rfl; exact hi hi')]
    · obtain rfl : i = i' := Fin.ext (by omega)
      rw [typeDiagMatrix_apply, ite_eq_left rfl, ite_eq_left (by omega)]
      by_cases hbranch : k + 1 < n ∨ ε = 1
      · let j₁ : Fin n := ⟨k - 1, by omega⟩; let j₂ : Fin n := ⟨k, hkn⟩
        have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]; omega
        have hterm : ∀ j : Fin n, refGenNeg n k a b ε i j *
            (if j.val + 1 = n then typeSignScalar γ ε else 1) * refGenNeg n k a b ε i j =
            (if j = j₁ then a ^ 2 else 0) + (if j = j₂ then b ^ 2 else 0) := fun j => by
          by_cases h1 : j = j₁
          · subst h1; simp [refGenNeg, hi, hbranch, j₁, hj12, sq, show k - 1 + 1 ≠ n by omega]
          · by_cases h2 : j = j₂
            · subst h2; have hd2 : (if j₂.val + 1 = n then typeSignScalar γ ε else 1) = 1 := by
                rcases hbranch with hlt | rfl <;>
                  [exact ite_eq_right (Nat.ne_of_lt hlt); simp [typeSignScalar]]
              simp [refGenNeg, hi, hbranch, j₂, show k ≠ k - 1 by omega, hj12.symm, sq, hd2]
            · simp [refGenNeg, hi, hbranch, show j.val ≠ k - 1 from fun h => h1 (Fin.ext h),
                show j.val ≠ k from fun h => h2 (Fin.ext h), h1, h2]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']; simp [hab]
      · have hnotlt : ¬ k + 1 < n := fun h => hbranch (Or.inl h)
        obtain rfl : ε = -1 := by rcases hε with rfl | rfl <;> omega
        let jn : Fin n := ⟨n - 1, by omega⟩
        rw [Finset.sum_eq_single jn (fun j _ hj => by
            simp [refGenNeg, hi, hnotlt, show j.val ≠ n - 1 from fun h => hj (Fin.ext h)])
            (fun h => absurd (Finset.mem_univ _) h)]
        simp [refGenNeg, hi, hnotlt, jn, show n - 1 + 1 = n by omega]
  exact ⟨hgram, linearIndependent_and_isMLCD_of_isUnit_gram
    (by rw [hgram]; exact isUnit_typeDiagMatrix k hγ)⟩

end ReferenceCodes

/-! ### Orthogonal groups, inner discriminant sign, and Witt transitivity -/

section TypeOrthGroupAndTransitivity

/-- Predicate that `Q ∈ GL_m(F)` preserves `typeDiagMatrix m δ`:
`IsUnit Q ∧ Q * typeDiagMatrix m δ * Qᵀ = typeDiagMatrix m δ`. -/
def IsTypeOrthogonal {F : Type*} [Field F] {m : ℕ} (δ : F)
    (Q : Matrix (Fin m) (Fin m) F) : Prop :=
  IsUnit Q ∧ Q * typeDiagMatrix m δ * Qᵀ = typeDiagMatrix m δ

/-- Definitional unfolding of `IsTypeOrthogonal`. -/
theorem isTypeOrthogonal_def {F : Type*} [Field F] {m : ℕ} (δ : F)
    (Q : Matrix (Fin m) (Fin m) F) :
    IsTypeOrthogonal δ Q ↔ IsUnit Q ∧ Q * typeDiagMatrix m δ * Qᵀ = typeDiagMatrix m δ := Iff.rfl

/-- Invertibility projection for `IsTypeOrthogonal`. -/
theorem IsTypeOrthogonal.isUnit {F : Type*} [Field F] {m : ℕ} {δ : F}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : IsTypeOrthogonal δ Q) : IsUnit Q :=
  hQ.1

/-- Bilinear-form preservation projection for `IsTypeOrthogonal`. -/
theorem IsTypeOrthogonal.eq {F : Type*} [Field F] {m : ℕ} {δ : F}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : IsTypeOrthogonal δ Q) :
    Q * typeDiagMatrix m δ * Qᵀ = typeDiagMatrix m δ :=
  hQ.2

/-- Orthogonal group `O_m^δ(F)` of matrices preserving `typeDiagMatrix m δ`. -/
abbrev TypeOrthGroup (F : Type*) [Field F] (m : ℕ) (δ : F) : Type _ :=
  {Q : Matrix (Fin m) (Fin m) F // IsTypeOrthogonal δ Q}

/-- The identity matrix preserves `typeDiagMatrix m δ`. -/
theorem isTypeOrthogonal_one {F : Type*} [Field F] (m : ℕ) (δ : F) :
    IsTypeOrthogonal δ (1 : Matrix (Fin m) (Fin m) F) := ⟨isUnit_one, by simp⟩

/-- `IsTypeOrthogonal δ` is closed under matrix multiplication. -/
theorem IsTypeOrthogonal.mul {F : Type*} [Field F] {m : ℕ} {δ : F}
    {Q₁ Q₂ : Matrix (Fin m) (Fin m) F} (h₁ : IsTypeOrthogonal δ Q₁)
    (h₂ : IsTypeOrthogonal δ Q₂) : IsTypeOrthogonal δ (Q₁ * Q₂) :=
  ⟨h₁.1.mul h₂.1, by rw [Matrix.transpose_mul]; calc
    _ = Q₁ * (Q₂ * typeDiagMatrix m δ * Q₂ᵀ) * Q₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂.2, h₁.2]⟩

/-- `IsTypeOrthogonal δ` is closed under matrix inversion. -/
theorem IsTypeOrthogonal.inv {F : Type*} [Field F] {m : ℕ} {δ : F}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : IsTypeOrthogonal δ Q) : IsTypeOrthogonal δ Q⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.1
  have hmul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hmulT : Qᵀ * (Q⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  refine ⟨(Matrix.isUnit_iff_isUnit_det Q⁻¹).mpr
    (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hdet.inv), ?_⟩
  calc _ = (Q⁻¹ * Q) * typeDiagMatrix m δ * (Qᵀ * (Q⁻¹)ᵀ) := by
        nth_rw 1 [← hQ.2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmul, hmulT]; simp

/-- Group product on `TypeOrthGroup F m δ`. -/
def typeOrthMul {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q₁ Q₂ : TypeOrthGroup F m δ) : TypeOrthGroup F m δ := ⟨Q₁.1 * Q₂.1, Q₁.2.mul Q₂.2⟩

/-- Definitional unfolding of `typeOrthMul`. -/
theorem typeOrthMul_def {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q₁ Q₂ : TypeOrthGroup F m δ) :
    typeOrthMul Q₁ Q₂ = ⟨Q₁.1 * Q₂.1, Q₁.2.mul Q₂.2⟩ := by rfl

@[simp]
theorem coe_typeOrthMul {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q₁ Q₂ : TypeOrthGroup F m δ) : (typeOrthMul Q₁ Q₂).1 = Q₁.1 * Q₂.1 := by rfl

/-- Group inverse on `TypeOrthGroup F m δ`. -/
def typeOrthInv {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q : TypeOrthGroup F m δ) : TypeOrthGroup F m δ := ⟨Q.1⁻¹, Q.2.inv⟩

/-- Definitional unfolding of `typeOrthInv`. -/
theorem typeOrthInv_def {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q : TypeOrthGroup F m δ) : typeOrthInv Q = ⟨Q.1⁻¹, Q.2.inv⟩ := by rfl

@[simp]
theorem coe_typeOrthInv {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q : TypeOrthGroup F m δ) : (typeOrthInv Q).1 = Q.1⁻¹ := by rfl

/-- Left-multiplying `Q` by `typeOrthInv Q` gives `1`. -/
theorem typeOrth_mul_inv {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q : TypeOrthGroup F m δ) : Q.1 * (typeOrthInv Q).1 = 1 :=
  Matrix.mul_nonsing_inv Q.1 ((Matrix.isUnit_iff_isUnit_det Q.1).mp Q.2.1)

/-- Right-multiplying `typeOrthInv Q` by `Q` gives `1`. -/
theorem typeOrth_inv_mul {F : Type*} [Field F] {m : ℕ} {δ : F}
    (Q : TypeOrthGroup F m δ) : (typeOrthInv Q).1 * Q.1 = 1 :=
  Matrix.nonsing_inv_mul Q.1 ((Matrix.isUnit_iff_isUnit_det Q.1).mp Q.2.1)

/-- Right cancellation `(a * b) * b⁻¹ = a` in `TypeOrthGroup`. -/
theorem typeOrthMul_cancel_right {F : Type*} [Field F] {m : ℕ} {δ : F}
    (a b : TypeOrthGroup F m δ) : typeOrthMul (typeOrthMul a b) (typeOrthInv b) = a :=
  Subtype.ext (by
    change a.1 * b.1 * (typeOrthInv b).1 = a.1
    rw [Matrix.mul_assoc, typeOrth_mul_inv, Matrix.mul_one])

/-- Right cancellation `(a * b⁻¹) * b = a` in `TypeOrthGroup`. -/
theorem typeOrthInv_cancel_right {F : Type*} [Field F] {m : ℕ} {δ : F}
    (a b : TypeOrthGroup F m δ) : typeOrthMul (typeOrthMul a (typeOrthInv b)) b = a :=
  Subtype.ext (by
    change a.1 * (typeOrthInv b).1 * b.1 = a.1
    rw [Matrix.mul_assoc, typeOrth_inv_mul, Matrix.mul_one])

/-- An element of `TypeOrthGroup F m δ` preserves the bilinear form `typeDiagMatrix m δ` under
right row-vector multiplication. -/
theorem IsTypeOrthogonal.bilin_vecMul {F : Type*} [Field F] {m : ℕ} {δ : F}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : IsTypeOrthogonal δ Q) (x y : Fin m → F) :
    (x ᵥ* Q) ⬝ᵥ (typeDiagMatrix m δ *ᵥ (y ᵥ* Q)) = x ⬝ᵥ (typeDiagMatrix m δ *ᵥ y) := by
  calc _ = (x ᵥ* (Q * typeDiagMatrix m δ)) ⬝ᵥ (Qᵀ *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((Q * typeDiagMatrix m δ * Qᵀ) *ᵥ y) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = _ := by rw [hQ.2]

/-- Canonical inner discriminant sign `χ(det(G * M * Gᵀ)) ∈ {-1, 0, 1}` of a linear code `C`
with respect to a structure matrix `M`. -/
def innerDiscSign {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) : ℤ :=
  quadraticChar F (C.exists_isGeneratorMatrix.choose * M * C.exists_isGeneratorMatrix.chooseᵀ).det

/-- Definitional unfolding of `innerDiscSign`. -/
theorem innerDiscSign_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    innerDiscSign M C =
      quadraticChar F (C.exists_isGeneratorMatrix.choose * M *
        C.exists_isGeneratorMatrix.chooseᵀ).det := by rfl

private theorem quadraticChar_det_gram_eq_same_index {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M : Matrix (Fin n) (Fin n) F) {C : LinearCode F (Fin n)} {G₁ G₂ : Matrix ρ (Fin n) F}
    (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C.IsGeneratorMatrix G₂) :
    quadraticChar F (G₁ * M * G₁ᵀ).det = quadraticChar F (G₂ * M * G₂ᵀ).det := by
  choose a ha using fun i : ρ => Matrix.mem_generatedBy_iff.mp <|
    (LinearCode.isGeneratorMatrix_def C G₂).mp hG₂ ▸ row_mem_of_isGeneratorMatrix hG₁ i
  let A : Matrix ρ ρ F := Matrix.of a
  have hAG₂ : A * G₂ = G₁ := by
    ext i j; simpa [A, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (ha i) j
  have hAdet : A.det ≠ 0 := by
    rw [← Matrix.det_transpose]; refine ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp ?_).ne_zero
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
    have h0 : (u - v) ᵥ* G₁ = 0 := by rw [← hAG₂, ← Matrix.vecMul_vecMul, Matrix.sub_vecMul,
      ← Matrix.mulVec_transpose A u, ← Matrix.mulVec_transpose A v, huv, sub_self,
      Matrix.zero_vecMul]
    exact sub_eq_zero.mp <| Matrix.vecMul_injective_iff.mpr hli₁
      (h0.trans (Matrix.zero_vecMul _).symm)
  rw [show G₁ * M * G₁ᵀ = A * (G₂ * M * G₂ᵀ) * Aᵀ by rw [← hAG₂]; simp only [Matrix.transpose_mul,
    Matrix.mul_assoc], Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    map_mul (quadraticChar F), map_mul (quadraticChar F), mul_comm (quadraticChar F A.det),
    mul_assoc, ← sq, quadraticChar_sq_one hAdet, mul_one]

/-- Basis-independence of `innerDiscSign`: for any full-row-rank generator matrix `G` of `C`,
`innerDiscSign M C = quadraticChar F (G * M * Gᵀ).det`. -/
theorem innerDiscSign_eq_of_isGeneratorMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M : Matrix (Fin n) (Fin n) F) {C : LinearCode F (Fin n)}
    {G : Matrix ρ (Fin n) F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    innerDiscSign M C = quadraticChar F (G * M * Gᵀ).det := by
  have hc := C.exists_isGeneratorMatrix.choose_spec
  let e : Fin (Module.finrank F C) ≃ ρ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli])
  let G' : Matrix (Fin (Module.finrank F C)) (Fin n) F := G.submatrix e id
  have hGe := fun y => SetLike.ext_iff.mp ((LinearCode.isGeneratorMatrix_def C G).mp hG) y
  have hG' : C.IsGeneratorMatrix G' := by
    rw [LinearCode.isGeneratorMatrix_def]; ext y; rw [Matrix.mem_generatedBy_iff]; constructor
    · rintro ⟨u, hu⟩
      have hEq : u ᵥ* G' = (u ∘ ⇑e.symm) ᵥ* G := by
        ext j; exact Fintype.sum_equiv e (fun k => u k * G (e k) j)
          (fun l => u (e.symm l) * G l j) fun k => by simp
      rw [← hu, hEq, ← hGe]; exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
    · intro hy; obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp ((hGe y).mpr hy)
      exact ⟨v ∘ ⇑e, by ext j; exact Equiv.sum_comp e fun k => v k * G k j⟩
  have hgram' : G' * M * G'ᵀ = Matrix.reindex e.symm e.symm (G * M * Gᵀ) := by
    ext; simp [G', Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply]
  rw [innerDiscSign_def, quadraticChar_det_gram_eq_same_index M hc.1 hc.2 hG', hgram',
    Matrix.det_reindex_self]

/-- For an `M`-LCD code `C`, `innerDiscSign M C ∈ {1, -1}`. -/
theorem innerDiscSign_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {C : LinearCode F (Fin n)} (hLCD : IsMLCD M C) :
    innerDiscSign M C = 1 ∨ innerDiscSign M C = -1 :=
  quadraticChar_dichotomy <| (isMLCD_iff_det_gram_ne_zero
    C.exists_isGeneratorMatrix.choose_spec.1 C.exists_isGeneratorMatrix.choose_spec.2 M).mp hLCD

/-- Right-multiplying a code `C` by an orthogonal matrix `Q ∈ TypeOrthGroup F n δ` preserves its
dimension, `M`-LCDness, and inner discriminant sign under `typeDiagMatrix n δ`. -/
theorem map_typeOrthGroup_preserves {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {δ : F} (Q : TypeOrthGroup F n δ) (C : LinearCode F (Fin n)) :
    Module.finrank F (C.map Q.1.vecMulLinear) = Module.finrank F C ∧
      (IsMLCD (typeDiagMatrix n δ) (C.map Q.1.vecMulLinear) ↔ IsMLCD (typeDiagMatrix n δ) C) ∧
      innerDiscSign (typeDiagMatrix n δ) (C.map Q.1.vecMulLinear) =
        innerDiscSign (typeDiagMatrix n δ) C := by
  have hinjQ := vecMulLinear_injective_of_isUnit Q.2.1
  let G := C.exists_isGeneratorMatrix.choose
  have ⟨hG, hli⟩ := C.exists_isGeneratorMatrix.choose_spec
  have hGe := fun y => SetLike.ext_iff.mp ((LinearCode.isGeneratorMatrix_def C G).mp hG) y
  have hGQ : LinearCode.IsGeneratorMatrix (C.map Q.1.vecMulLinear) (G * Q.1) := by
    rw [LinearCode.isGeneratorMatrix_def]; ext y; rw [Matrix.mem_generatedBy_iff, Submodule.mem_map]
    refine ⟨fun ⟨a, ha⟩ => ⟨a ᵥ* G, (hGe _).mp (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩),
        ha ▸ Matrix.vecMul_vecMul a G Q.1⟩, fun ⟨x, hx, hxy⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp ((hGe x).mpr hx)
    exact ⟨a, hxy ▸ (Matrix.vecMul_vecMul a G Q.1).symm⟩
  have hliQ : LinearIndependent F (G * Q.1).row := Matrix.vecMul_injective_iff.mp fun _ _ hab =>
    Matrix.vecMul_injective_iff.mpr hli <| hinjQ <| by
      simpa only [Matrix.coe_vecMulLinear, Matrix.vecMul_vecMul] using hab
  have hgramQ : (G * Q.1) * typeDiagMatrix n δ * (G * Q.1)ᵀ = G * typeDiagMatrix n δ * Gᵀ := by
    calc _ = G * (Q.1 * typeDiagMatrix n δ * Q.1ᵀ) * Gᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [Q.2.2]
  exact ⟨(Submodule.equivMapOfInjective Q.1.vecMulLinear hinjQ C).finrank_eq.symm,
    by rw [isMLCD_iff_isUnit_gram hGQ hliQ, isMLCD_iff_isUnit_gram hG hli, hgramQ],
    by rw [innerDiscSign_eq_of_isGeneratorMatrix _ hGQ hliQ,
      innerDiscSign_eq_of_isGeneratorMatrix _ hG hli, hgramQ]⟩

private theorem exists_typeOrthGroup_map_eq_of_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {n k : ℕ} {δ : F} (hδ : δ ≠ 0)
    {C₁ C₂ : LinearCode F (Fin n)} (hdim₁ : Module.finrank F C₁ = k)
    (hdim₂ : Module.finrank F C₂ = k) (hLCD₁ : IsMLCD (typeDiagMatrix n δ) C₁)
    (hLCD₂ : IsMLCD (typeDiagMatrix n δ) C₂)
    (hdisc : innerDiscSign (typeDiagMatrix n δ) C₁ = innerDiscSign (typeDiagMatrix n δ) C₂) :
    ∃ Q : TypeOrthGroup F n δ, C₁.map Q.1.vecMulLinear = C₂ := by
  let M := typeDiagMatrix n δ
  let b₁ := Module.finBasisOfFinrankEq F C₁ hdim₁; let b₂ := Module.finBasisOfFinrankEq F C₂ hdim₂
  let G₁ : Matrix (Fin k) (Fin n) F := Matrix.of fun i => (b₁ i : Fin n → F)
  let G₂ : Matrix (Fin k) (Fin n) F := Matrix.of fun i => (b₂ i : Fin n → F)
  have hG₁ := LinearCode.isGeneratorMatrix_of_basis b₁
  have hli₁ := LinearCode.linearIndependent_row_of_basis b₁
  have hG₂ := LinearCode.isGeneratorMatrix_of_basis b₂
  have hli₂ := LinearCode.linearIndependent_row_of_basis b₂
  let K₁ := G₁ * M * G₁ᵀ; let K₂ := G₂ * M * G₂ᵀ
  have hsym : ∀ G : Matrix (Fin k) (Fin n) F, (G * M * Gᵀ)ᵀ = G * M * Gᵀ := fun G => by
    simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
  have hchi : quadraticChar F K₂.det = quadraticChar F K₁.det := by
    rw [← innerDiscSign_eq_of_isGeneratorMatrix M hG₂ hli₂,
      ← innerDiscSign_eq_of_isGeneratorMatrix M hG₁ hli₁, hdisc]
  obtain ⟨R, hR_unit, hRK⟩ := (isCongruent_def K₂ K₁).mp <|
    (isCongruent_iff_quadraticChar_det_eq hF (hsym G₂)
      ((isMLCD_iff_isUnit_gram hG₂ hli₂ M).mp hLCD₂) (hsym G₁)
      ((isMLCD_iff_isUnit_gram hG₁ hli₁ M).mp hLCD₁)).mpr hchi
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  let eR : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
    { toLinearMap := R.vecMulLinear, invFun := R⁻¹.vecMulLinear,
      left_inv := fun u => by simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv R hRdet],
      right_inv := fun u => by simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul R hRdet] }
  let φ : C₁ ≃ₗ[F] C₂ := b₁.equivFun.trans (eR.trans b₂.equivFun.symm)
  have hval₁ : ∀ x : C₁, (x : Fin n → F) = b₁.equivFun x ᵥ* G₁ := fun x => by
    ext j; have hs := congrArg (fun z : C₁ => (z : Fin n → F) j) (b₁.sum_equivFun x).symm
    simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      at hs; simpa [G₁, Matrix.vecMul, dotProduct] using hs
  have hφ_val : ∀ x : C₁, (φ x : Fin n → F) = (b₁.equivFun x ᵥ* R) ᵥ* G₂ := fun x => by
    ext j; simp [φ, eR, G₂, Matrix.vecMul, dotProduct]
  have hgram_dot : ∀ (G : Matrix (Fin k) (Fin n) F) (u v : Fin k → F),
      (u ᵥ* G) ⬝ᵥ (M *ᵥ (v ᵥ* G)) = u ⬝ᵥ ((G * M * Gᵀ) *ᵥ v) := fun G u v => by
    rw [← Matrix.mulVec_transpose G v, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have hiso : ∀ x y : C₁, (φ x : Fin n → F) ⬝ᵥ (M *ᵥ (φ y : Fin n → F)) =
      (x : Fin n → F) ⬝ᵥ (M *ᵥ (y : Fin n → F)) := fun x y => by
    rw [hφ_val x, hφ_val y, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hgram_dot (R * G₂),
      hval₁ x, hval₁ y, hgram_dot G₁, show (R * G₂) * M * (R * G₂)ᵀ = K₁ by
        simpa [K₂, Matrix.transpose_mul, Matrix.mul_assoc] using hRK]
  obtain ⟨Q, hQ_unit, hQMQ, hQext⟩ := witt_extension_matrix (Ring.two_ne_zero hF)
    (transpose_typeDiagMatrix n δ) (isUnit_typeDiagMatrix n hδ) φ hiso
  refine ⟨⟨Q, hQ_unit, hQMQ⟩, ?_⟩; ext y; rw [Submodule.mem_map]
  exact ⟨fun ⟨x, hx, hy⟩ => by
      rw [← hy]; change x ᵥ* Q ∈ C₂; rw [hQext ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).2,
    fun hy => ⟨(φ.symm ⟨y, hy⟩ : Fin n → F), (φ.symm ⟨y, hy⟩).2, by
      change (φ.symm ⟨y, hy⟩ : Fin n → F) ᵥ* Q = y; rw [hQext]; simp⟩⟩

/-- Witt-extension transitivity: over a finite field of odd characteristic, for `ε ∈ {1, -1}` and
non-square `γ`, `TypeOrthGroup F n (typeSignScalar γ ε)` acts transitively on `k`-dimensional
`M^ε`-LCD codes having a given `innerDiscSign`. -/
theorem exists_typeOrthGroup_map_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {C₁ C₂ : LinearCode F (Fin n)} (hdim₁ : Module.finrank F C₁ = k)
    (hdim₂ : Module.finrank F C₂ = k)
    (hLCD₁ : IsMLCD (typeMatrix n γ ε) C₁) (hLCD₂ : IsMLCD (typeMatrix n γ ε) C₂)
    (hdisc : innerDiscSign (typeMatrix n γ ε) C₁ = innerDiscSign (typeMatrix n γ ε) C₂) :
    ∃ Q : TypeOrthGroup F n (typeSignScalar γ ε), C₁.map Q.1.vecMulLinear = C₂ :=
  exists_typeOrthGroup_map_eq_of_ne_zero hF (typeSignScalar_ne_zero (ne_zero_of_not_isSquare hγ) hε)
    hdim₁ hdim₂ hLCD₁ hLCD₂ hdisc

/-- Fiber counting lemma for finite types when every fiber has constant cardinality `c`. -/
theorem natCard_eq_mul_of_fiber_const {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hf : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card α = Nat.card β * c := by
  let := Classical.decEq α; let := Classical.decEq β; cases nonempty_fintype α
  cases nonempty_fintype β; rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  simp [fun b => (Nat.card_eq_fintype_card (α := {a : α // f a = b})).symm.trans (hf b)]

end TypeOrthGroupAndTransitivity

end Papers.arxiv_2605_23120
