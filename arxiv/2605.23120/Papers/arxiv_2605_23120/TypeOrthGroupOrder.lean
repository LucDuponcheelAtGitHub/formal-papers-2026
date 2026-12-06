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

public import Papers.arxiv_2605_23120.TypeOrthogonalGroup

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weyl's Orthogonal Group Order Formulas

This module proves Weyl's closed-form order formulas for the finite orthogonal groups
`TypeOrthGroup F m δ` preserving `typeDiagMatrix m δ` over finite fields of odd characteristic,
used in Appendix B of Keita Ishizuka, *"The Closure of LCD-to-GI
Reductions via Generalized Inner Products"* (`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.prod_Icc_one_succ`: product splitting identity over
  `Finset.Icc 1 (k + 1)`.
* `Papers.arxiv_2605_23120.natCard_typeOrthGroup`: Weyl's closed-form order formula for
  `TypeOrthGroup F m δ` (`1 ≤ m`, `δ ≠ 0`).
* `Papers.arxiv_2605_23120.natCard_typeOrthGroup_two_mul`,
  `Papers.arxiv_2605_23120.natCard_typeOrthGroup_two_mul_add_one`: even-dimension and
  odd-dimension specializations of `natCard_typeOrthGroup`.

## Source correspondence

* Appendix B (`\label{app:type_epsilon}`, Weyl's orthogonal group order formulas):
  `natCard_typeOrthGroup`, `natCard_typeOrthGroup_two_mul`,
  `natCard_typeOrthGroup_two_mul_add_one`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section WeylOrder

/-- Splitting the upper endpoint from a finite product over `Finset.Icc 1 (k + 1)`. -/
theorem prod_Icc_one_succ {R : Type*} [CommMonoid R] (f : ℕ → R) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (k + 1), f i) = (∏ i ∈ Finset.Icc 1 k, f i) * f (k + 1) := by
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp),
    mul_comm]

private theorem odd_sq_div_four (k : ℕ) : (2 * k + 1 - 1) ^ 2 / 4 = k ^ 2 := by
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k) ^ 2 = 4 * k ^ 2 by ring,
    Nat.mul_div_right _ (by decide)]

private theorem even_mul_pred_div_four (k : ℕ) : 2 * k * (2 * k - 2) / 4 = k * (k - 1) := by
  rcases k with _ | m; · decide
  rw [show 2 * (m + 1) - 2 = 2 * m by omega,
    show 2 * (m + 1) * (2 * m) = 4 * ((m + 1) * m) by ring, Nat.mul_div_right _ (by decide)]
  simp

private def headTailEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : 1 + m = m + 1))

private theorem headTailEquiv_inl (m : ℕ) (a : Fin 1) : headTailEquiv m (Sum.inl a) = 0 := by
  fin_cases a; rfl

private theorem headTailEquiv_inr (m : ℕ) (i : Fin m) : headTailEquiv m (Sum.inr i) = i.succ := by
  ext; simp [headTailEquiv, Fin.addNat]

private theorem dotProduct_reindex_fromBlocks {F : Type*} [CommRing F] {k m n : ℕ}
    (e : Fin k ⊕ Fin m ≃ Fin n) (A : Matrix (Fin k) (Fin k) F) (D : Matrix (Fin m) (Fin m) F)
    (w : Fin n → F) : w ⬝ᵥ (Matrix.reindex e e (Matrix.fromBlocks A 0 0 D) *ᵥ w) =
      (w ∘ ⇑e ∘ Sum.inl) ⬝ᵥ (A *ᵥ (w ∘ ⇑e ∘ Sum.inl)) +
        (w ∘ ⇑e ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ ⇑e ∘ Sum.inr)) := by
  rw [show w ⬝ᵥ (Matrix.reindex e e (Matrix.fromBlocks A 0 0 D) *ᵥ w) =
      (w ∘ ⇑e) ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ (w ∘ ⇑e)) by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun r => by
      simp only [Equiv.apply_symm_apply]; congr 1
      exact Fintype.sum_equiv e.symm _ _ fun l => by simp]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

private theorem reindex_fromBlocks_transpose {F : Type*} {k m n : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) F) (D : Matrix (Fin m) (Fin m) F) [Zero F] :
    (Matrix.reindex e e (Matrix.fromBlocks A 0 0 D))ᵀ =
      Matrix.reindex e e (Matrix.fromBlocks Aᵀ 0 0 Dᵀ) := by
  rw [Matrix.transpose_reindex]; congr 1; simp [Matrix.fromBlocks_transpose]

private theorem typeDiagMatrix_succ_eq_block {F : Type*} [Field F] (m : ℕ) (hm : 1 ≤ m)
    (δ : F) :
    typeDiagMatrix (m + 1) δ = Matrix.reindex (headTailEquiv m) (headTailEquiv m)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 (typeDiagMatrix m δ)) := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h0 : (headTailEquiv m).symm 0 = Sum.inl 0 :=
    (Equiv.symm_apply_eq _).mpr (headTailEquiv_inl m 0).symm
  have hs : ∀ i : Fin m, (headTailEquiv m).symm i.succ = Sum.inr i :=
    fun i => (Equiv.symm_apply_eq _).mpr (headTailEquiv_inr m i).symm
  obtain ⟨a | r, rfl⟩ := (headTailEquiv m).surjective i <;>
    obtain ⟨b | s, rfl⟩ := (headTailEquiv m).surjective j
  · fin_cases a; fin_cases b; simp [headTailEquiv_inl, h0, show m ≠ 0 by omega]
  · fin_cases a; simp [headTailEquiv_inl, headTailEquiv_inr, h0, hs, (Fin.succ_ne_zero s).symm]
  · fin_cases b; simp [headTailEquiv_inl, headTailEquiv_inr, h0, hs, Fin.succ_ne_zero r]
  · simp [headTailEquiv_inr, hs]

private theorem natCard_typeOrthGroup_one {F : Type*} [Field F]
    (hF : ringChar F ≠ 2) {δ : F} (hδ : δ ≠ 0) : Nat.card (TypeOrthGroup F 1 δ) = 2 := by
  let := Classical.decEq F
  have hne : (-1 : Matrix (Fin 1) (Fin 1) F) ≠ 1 := fun h => Ring.two_ne_zero hF
    (by have h00 := congrFun (congrFun h 0) 0; simp at h00; linear_combination -h00)
  have hmem : ∀ Q : Matrix (Fin 1) (Fin 1) F, IsTypeOrthogonal δ Q ↔ Q = 1 ∨ Q = -1 := fun Q =>
    ⟨fun hQ => by
      have h00 := congrFun (congrFun hQ.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, typeDiagMatrix_apply,
        ↓reduceIte, show (0 : Fin 1).val + 1 = 1 from rfl] at h00
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hδ (by linear_combination h00 :
          Q 0 0 ^ 2 * δ = 1 ^ 2 * δ)) with h | h <;>
        [left; right] <;> (ext i j; fin_cases i; fin_cases j; exact h),
     by
      rintro (rfl | rfl)
      · exact isTypeOrthogonal_one 1 δ
      · exact (isTypeOrthogonal_def δ (-1)).mpr ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (by simp),
          by ext i j; fin_cases i; fin_cases j; simp⟩⟩
  have heq : TypeOrthGroup F 1 δ ≃ Bool :=
    { toFun := fun Q => decide (Q.1 = 1),
      invFun := fun b => if b then ⟨1, (hmem 1).mpr (Or.inl rfl)⟩
        else ⟨-1, (hmem (-1)).mpr (Or.inr rfl)⟩,
      left_inv := fun ⟨Q, hQ⟩ => by
        rcases (hmem Q).mp hQ with rfl | rfl <;> simp [decide_eq_false hne],
      right_inv := fun b => by cases b <;> simp [hne] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem natCard_unitSphere_typeDiagMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) {δ : F} (hδ : δ ≠ 0) :
    ((Fintype.card F : ℤ) - 1) *
      (Nat.card {v : Fin n → F // v ⬝ᵥ (typeDiagMatrix n δ *ᵥ v) = 1} : ℤ) =
      (if Even (n + 1) then (Fintype.card F : ℤ) ^ n +
          quadraticChar F ((-1) ^ ((n + 1) / 2) * (-δ)) * ((Fintype.card F : ℤ) - 1) *
            (Fintype.card F : ℤ) ^ ((n + 1) / 2 - 1) else (Fintype.card F : ℤ) ^ n) -
      (if Even n then (Fintype.card F : ℤ) ^ (n - 1) +
          quadraticChar F ((-1) ^ (n / 2) * δ) * ((Fintype.card F : ℤ) - 1) *
            (Fintype.card F : ℤ) ^ (n / 2 - 1) else (Fintype.card F : ℤ) ^ (n - 1)) := by
  let D := typeDiagMatrix n δ; let e := headTailEquiv n
  let M_aug := Matrix.reindex e e (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => (-1 : F)) 0
    0 D)
  have hD_det : D.det = δ := by rw [det_typeDiagMatrix, ite_eq_right (by omega)]
  have hM_det : M_aug.det = -δ := by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, Fin.prod_univ_one, hD_det, neg_one_mul]
  have hquad_aug : ∀ w : Fin (n + 1) → F, w ⬝ᵥ (M_aug *ᵥ w) =
      -(w 0) ^ 2 + (w ∘ ⇑e ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ ⇑e ∘ Sum.inr)) := fun w => by
    rw [dotProduct_reindex_fromBlocks]; simp [dotProduct, Matrix.mulVec, sq, e, headTailEquiv_inl]
  have he0 : e.symm 0 = Sum.inl 0 := (Equiv.symm_apply_eq _).mpr (headTailEquiv_inl n 0).symm
  have hbij : {w : Fin (n + 1) → F // w ⬝ᵥ (M_aug *ᵥ w) = 0} ≃
      {v : Fin n → F // v ⬝ᵥ (D *ᵥ v) = 0} ⊕ (Fˣ × {v : Fin n → F // v ⬝ᵥ (D *ᵥ v) = 1}) :=
    { toFun := fun ⟨w, hw⟩ => if h0 : w 0 = 0 then
          Sum.inl ⟨w ∘ ⇑e ∘ Sum.inr, by rw [hquad_aug, h0] at hw; simpa using hw⟩
        else let u := Units.mk0 (w 0) h0; Sum.inr (u, ⟨(u⁻¹ : Fˣ) • (w ∘ ⇑e ∘ Sum.inr), by
          have hval : (w ∘ ⇑e ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ ⇑e ∘ Sum.inr)) = (u : F) ^ 2 := by
            change _ = w 0 ^ 2; rw [hquad_aug] at hw; linear_combination hw
          have hu0 : (u : F) ≠ 0 := Units.ne_zero u
          change ((u : F)⁻¹ • _) ⬝ᵥ (D *ᵥ ((u : F)⁻¹ • _)) = 1
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hval]
          field_simp⟩),
      invFun := fun s => match s with
        | Sum.inl ⟨v, hv⟩ => ⟨Sum.elim ![0] v ∘ ⇑e.symm, by
            have h0 : (Sum.elim ![0] v ∘ ⇑e.symm) 0 = 0 := by simp [he0]
            have hr : (Sum.elim ![0] v ∘ ⇑e.symm) ∘ ⇑e ∘ Sum.inr = v := by ext; simp
            rw [hquad_aug, h0, hr, hv]; ring⟩
        | Sum.inr (u, ⟨v, hv⟩) => ⟨Sum.elim ![(u : F)] ((u : F) • v) ∘ ⇑e.symm, by
            have h0 : (Sum.elim ![(u : F)] ((u : F) • v) ∘ ⇑e.symm) 0 = u := by simp [he0]
            have hr : (Sum.elim ![(u : F)] ((u : F) • v) ∘ ⇑e.symm) ∘ ⇑e ∘ Sum.inr =
              (u : F) • v := by ext; simp
            rw [hquad_aug, h0, hr, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, hv]; ring⟩,
      left_inv := fun ⟨w, _⟩ => Subtype.ext <| funext fun k => by
        obtain ⟨a | i, rfl⟩ := e.surjective k
        · obtain rfl : a = 0 := Fin.eq_zero a; rw [headTailEquiv_inl]
          by_cases h0 : w 0 = 0 <;> simp [h0, he0]
        · by_cases h0 : w 0 = 0
          · simp [h0]
          · simp only [h0, ↓reduceDIte, Function.comp_apply, Equiv.symm_apply_apply,
              Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
            exact mul_inv_cancel_left₀ h0 _,
      right_inv := fun s => by
        rcases s with ⟨v, _⟩ | ⟨u, ⟨v, _⟩⟩
        · simp only [Function.comp_apply, he0, Sum.elim_inl, Matrix.cons_val_zero, ↓reduceDIte,
            Sum.inl.injEq]
          ext l; simp
        · have h0 : (Sum.elim ![(u : F)] ((u : F) • v) ∘ ⇑e.symm) 0 ≠ 0 := by
            simp [he0, Units.ne_zero u]
          simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
          exact ⟨Units.ext (by simp [he0]), Subtype.ext (by ext l; simp [he0, Units.smul_def])⟩ }
  have hcard_sum : Nat.card {w : Fin (n + 1) → F // w ⬝ᵥ (M_aug *ᵥ w) = 0} =
      Nat.card {v : Fin n → F // v ⬝ᵥ (D *ᵥ v) = 0} +
        (Fintype.card F - 1) * Nat.card {v : Fin n → F // v ⬝ᵥ (D *ᵥ v) = 1} := by
    rw [Nat.card_congr hbij, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ),
      Fintype.card_units]
  have hZ_aug := natCard_quadForm_eq_zero hF (by omega : 1 ≤ n + 1)
    (by dsimp only [M_aug]; rw [reindex_fromBlocks_transpose]; simp [D])
    ((Matrix.isUnit_iff_isUnit_det _).mpr (hM_det ▸ isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hδ)))
  have hZ_D := natCard_quadForm_eq_zero hF hn (transpose_typeDiagMatrix n δ)
    (isUnit_typeDiagMatrix n hδ)
  rw [hM_det, Nat.add_sub_cancel] at hZ_aug; rw [hD_det] at hZ_D
  zify [Fintype.card_pos (α := F)] at hcard_sum
  change ((Fintype.card F : ℤ) - 1) * _ = _; rw [← hZ_aug, ← hZ_D, hcard_sum]; ring

private theorem natCard_unitSphere_parity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (r : ℕ) (b : Bool) {δ : F} (hδ : δ ≠ 0) :
    (Nat.card {v : Fin (if b then 2 * r + 2 else 2 * r + 3) → F //
        v ⬝ᵥ (typeDiagMatrix (if b then 2 * r + 2 else 2 * r + 3) δ *ᵥ v) = 1} : ℤ) =
      (Fintype.card F : ℤ) ^ (if b then r else r + 1) * ((Fintype.card F : ℤ) ^ (r + 1) +
        (if b then (-1 : ℤ) else 1) * quadraticChar F ((-1) ^ (r + 1) * δ)) := by
  let q : ℤ := Fintype.card F
  have hq1 : q - 1 ≠ 0 := by
    have : 1 < (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
    change q - 1 ≠ 0; omega
  refine mul_left_cancel₀ hq1 ?_; cases b
  · have hs := natCard_unitSphere_typeDiagMatrix hF (by omega : 1 ≤ 2 * r + 3) hδ
    have hne : ¬ Even (2 * r + 3) := by intro ⟨_, _⟩; omega
    simp only [hne, show Even (2 * r + 3 + 1) from ⟨r + 2, by omega⟩, ↓reduceIte,
      show (2 * r + 3 + 1) / 2 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega,
      show 2 * r + 3 - 1 = 2 * (r + 1) by omega,
      show (-1 : F) ^ (r + 2) * (-δ) = (-1 : F) ^ (r + 1) * δ by rw [pow_succ']; ring] at hs
    have hp1 : q ^ (2 * r + 3) = q * (q ^ (r + 1) * q ^ (r + 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hp2 : q ^ (2 * (r + 1)) = q ^ (r + 1) * q ^ (r + 1) := by rw [← pow_add]; congr 1; omega
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    change (q - 1) * (Nat.card {v : Fin (2 * r + 3) → F //
      v ⬝ᵥ (typeDiagMatrix (2 * r + 3) δ *ᵥ v) = 1} : ℤ) = _; rw [hs, hp1, hp2]; ring
  · have hs := natCard_unitSphere_typeDiagMatrix hF (by omega : 1 ≤ 2 * r + 2) hδ
    have hne : ¬ Even (2 * r + 2 + 1) := by intro ⟨_, _⟩; omega
    simp only [hne, show Even (2 * r + 2) from ⟨r + 1, by omega⟩, ↓reduceIte,
      show (2 * r + 2) / 2 = r + 1 by omega, show 2 * r + 2 - 1 = 2 * r + 1 by omega,
      show r + 1 - 1 = r by omega] at hs
    have hp1 : q ^ (2 * r + 2) = q * (q ^ r * q ^ (r + 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hp2 : q ^ (2 * r + 1) = q ^ r * q ^ (r + 1) := by rw [← pow_add]; congr 1; omega
    simp only [↓reduceIte]
    change (q - 1) * (Nat.card {v : Fin (2 * r + 2) → F //
      v ⬝ᵥ (typeDiagMatrix (2 * r + 2) δ *ᵥ v) = 1} : ℤ) = _; rw [hs, hp1, hp2]; ring

private theorem natCard_typeOrthGroup_succ {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {m : ℕ} (hm : 1 ≤ m) {δ : F} (hδ : δ ≠ 0) :
    Nat.card (TypeOrthGroup F (m + 1) δ) =
      Nat.card {v : Fin (m + 1) → F // v ⬝ᵥ (typeDiagMatrix (m + 1) δ *ᵥ v) = 1} *
        Nat.card (TypeOrthGroup F m δ) := by
  let D := typeDiagMatrix (m + 1) δ; let X := {v : Fin (m + 1) → F // v ⬝ᵥ (D *ᵥ v) = 1}
  let e₀ : Fin (m + 1) → F := Pi.single 0 1
  have he₀_norm : e₀ ⬝ᵥ (D *ᵥ e₀) = 1 := by
    simp [e₀, Matrix.mulVec_single, D, typeDiagMatrix_apply, show m ≠ 0 by omega]
  let x₀ : X := ⟨e₀, he₀_norm⟩
  let f : TypeOrthGroup F (m + 1) δ → X :=
    fun Q => ⟨e₀ ᵥ* Q.1, (Q.2.bilin_vecMul e₀ e₀).trans he₀_norm⟩
  let e1m := headTailEquiv m; have hD_block := typeDiagMatrix_succ_eq_block m hm δ
  have h0 : e1m.symm 0 = Sum.inl 0 := (Equiv.symm_apply_eq _).mpr (headTailEquiv_inl m 0).symm
  have hs : ∀ i : Fin m, e1m.symm i.succ = Sum.inr i :=
    fun i => (Equiv.symm_apply_eq _).mpr (headTailEquiv_inr m i).symm
  have hQ_blk : ∀ Q : TypeOrthGroup F (m + 1) δ, f Q = x₀ → Q.1 = Matrix.reindex e1m e1m
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0
        (Q.1.submatrix Fin.succ Fin.succ)) :=
    fun Q hQ => by
      have hrow0 : ∀ j : Fin (m + 1), Q.1 0 j = e₀ j := fun j => by
        simpa [f, x₀, e₀, Matrix.single_vecMul] using congrFun (congrArg Subtype.val hQ) j
      have hcol0 : ∀ i : Fin m, Q.1 i.succ 0 = 0 := fun i => by
        have hentry := congrFun (congrFun Q.2.eq i.succ) 0
        rw [typeDiagMatrix_def (m + 1) δ, gram_diagonal_entry,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
          Finset.sum_eq_zero fun j hj => by rw [hrow0 j]; simp [e₀, Finset.ne_of_mem_erase hj],
          add_zero, hrow0 0, show e₀ 0 = 1 by simp [e₀],
          ite_eq_right (by simp; omega : (0 : Fin (m + 1)).val + 1 ≠ m + 1), mul_one, mul_one,
          ← typeDiagMatrix_def, typeDiagMatrix_apply, ite_eq_right (Fin.succ_ne_zero i)] at hentry
        exact hentry
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      obtain ⟨a | r, rfl⟩ := e1m.surjective i <;> obtain ⟨b | s, rfl⟩ := e1m.surjective j
      · fin_cases a; fin_cases b; simp [e1m, headTailEquiv_inl, h0, hrow0 0, e₀]
      · fin_cases a; simp [e1m, headTailEquiv_inl, headTailEquiv_inr, h0, hs, hrow0 s.succ, e₀,
          Fin.succ_ne_zero s]
      · fin_cases b; simp [e1m, headTailEquiv_inl, headTailEquiv_inr, h0, hs, hcol0 r]
      · simp [e1m, headTailEquiv_inr, hs]
  have hstab_equiv : {Q : TypeOrthGroup F (m + 1) δ // f Q = x₀} ≃ TypeOrthGroup F m δ :=
    { toFun := fun ⟨Q, hQ₀⟩ =>
        let R := Q.1.submatrix Fin.succ Fin.succ
        ⟨R, (isTypeOrthogonal_def δ R).mpr ⟨by
          have h := Q.2.isUnit; rwa [hQ_blk Q hQ₀, Matrix.isUnit_iff_isUnit_det,
            Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
            ← Matrix.isUnit_iff_isUnit_det] at h,
          by
          have h := Q.2.eq; rw [hQ_blk Q hQ₀, reindex_fromBlocks_transpose e1m _ R, hD_block,
            reindex_mul_reindex_self, reindex_mul_reindex_self, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_multiply] at h
          ext i j; simpa [R] using congrFun (congrFun ((Matrix.reindex e1m e1m).injective h)
            (Sum.inr i)) (Sum.inr j)⟩⟩,
      invFun := fun R =>
        let Q := Matrix.reindex e1m e1m
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 R.1)
        ⟨⟨Q, (isTypeOrthogonal_def δ Q).mpr ⟨(Matrix.isUnit_iff_isUnit_det Q).mpr (by
            simpa [Q, Matrix.det_fromBlocks_zero₂₁] using
              (Matrix.isUnit_iff_isUnit_det R.1).mp R.2.isUnit),
          by
          dsimp only [Q]; rw [reindex_fromBlocks_transpose e1m _ R.1, hD_block,
            reindex_mul_reindex_self, reindex_mul_reindex_self, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_multiply]; congr 1; simp [R.2.eq]⟩⟩,
          Subtype.ext (by
            ext j; change (e₀ ᵥ* Q) j = e₀ j
            rw [show e₀ ᵥ* Q = Q 0 by ext l; simp [e₀, Matrix.single_vecMul]]
            obtain ⟨a | i, rfl⟩ := e1m.surjective j
            · fin_cases a; simp [Q, e1m, headTailEquiv_inl, h0, e₀]
            · simp [Q, e1m, headTailEquiv_inr, h0, hs, e₀, Fin.succ_ne_zero i])⟩,
      left_inv := fun ⟨Q, hQ₀⟩ => Subtype.ext (Subtype.ext (hQ_blk Q hQ₀).symm),
      right_inv := fun ⟨_, _⟩ => Subtype.ext <| by ext; simp [e1m, hs] }
  have htrans : ∀ v : X, ∃ Q_v : TypeOrthGroup F (m + 1) δ, f Q_v = v := fun ⟨v, hv⟩ => by
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    let toF : (F ∙ e₀) → F := fun x => (x : Fin (m + 1) → F) 0
    let invF : (F ∙ v) → F := fun y => Classical.choose (Submodule.mem_span_singleton.mp y.2)
    have hinvF : ∀ y : (F ∙ v), invF y • v = y := fun y =>
      Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
    let φ : (F ∙ e₀) ≃ₗ[F] (F ∙ v) :=
      { toFun := fun x => ⟨toF x • v, Submodule.mem_span_singleton.mpr ⟨toF x, rfl⟩⟩,
        invFun := fun y => ⟨invF y • e₀, Submodule.mem_span_singleton.mpr ⟨invF y, rfl⟩⟩,
        map_add' := fun x y => Subtype.ext (by simp [toF, add_smul]),
        map_smul' := fun r x => Subtype.ext (by simp [toF, mul_smul]),
        left_inv := fun ⟨_, hx⟩ => Subtype.ext <| by
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simp [show toF ⟨a • e₀, _⟩ = a by simp [toF, e₀],
            smul_left_injective F hv0 (hinvF ⟨a • v, _⟩)],
        right_inv := fun y => Subtype.ext <| by
          change toF ⟨invF y • e₀, _⟩ • v = y
          rw [show toF ⟨invF y • e₀, _⟩ = invF y by simp [toF, e₀], hinvF y] }
    have hiso : ∀ x y : (F ∙ e₀), (φ x : Fin (m + 1) → F) ⬝ᵥ (D *ᵥ (φ y : Fin (m + 1) → F)) =
        (x : Fin (m + 1) → F) ⬝ᵥ (D *ᵥ (y : Fin (m + 1) → F)) := by
      rintro ⟨_, hx⟩ ⟨_, hy⟩; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hφ_c : ∀ c : F, (φ ⟨c • e₀, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ :
          Fin (m + 1) → F) = c • v := fun c => by simp [φ, toF, e₀]
      rw [hφ_c a, hφ_c b]; simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, he₀_norm, hv]
    obtain ⟨Q, hQ_unit, hQ_orth, hQ_ext⟩ := witt_extension_matrix (Ring.two_ne_zero hF)
      (transpose_typeDiagMatrix (m + 1) δ) (isUnit_typeDiagMatrix (m + 1) hδ) φ hiso
    exact ⟨⟨Q, (isTypeOrthogonal_def δ Q).mpr ⟨hQ_unit, hQ_orth⟩⟩, Subtype.ext <|
      (hQ_ext ⟨e₀, Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩⟩).trans
        (by simp [φ, toF, e₀])⟩
  have hfib : ∀ v : X, Nat.card {Q : TypeOrthGroup F (m + 1) δ // f Q = v} =
      Nat.card (TypeOrthGroup F m δ) := fun v => by
    obtain ⟨Q_v, hQ_v⟩ := htrans v; have hQv_eq : e₀ ᵥ* Q_v.1 = v.1 := congrArg Subtype.val hQ_v
    have hcoset : {Q : TypeOrthGroup F (m + 1) δ // f Q = x₀} ≃
        {Q' : TypeOrthGroup F (m + 1) δ // f Q' = v} :=
      { toFun := fun ⟨Q, hQ⟩ => ⟨typeOrthMul Q Q_v, Subtype.ext (by
          dsimp only [f]; rw [coe_typeOrthMul, ← Matrix.vecMul_vecMul,
            show e₀ ᵥ* Q.1 = e₀ from congrArg Subtype.val hQ, hQv_eq])⟩,
        invFun := fun ⟨Q', hQ'⟩ => ⟨typeOrthMul Q' (typeOrthInv Q_v), Subtype.ext (by
          dsimp only [f]; rw [coe_typeOrthMul, coe_typeOrthInv, ← Matrix.vecMul_vecMul,
            show e₀ ᵥ* Q'.1 = v.1 from congrArg Subtype.val hQ', ← hQv_eq, Matrix.vecMul_vecMul,
            ← coe_typeOrthInv, typeOrth_mul_inv, Matrix.vecMul_one])⟩,
        left_inv := fun ⟨Q, _⟩ => Subtype.ext (typeOrthMul_cancel_right Q Q_v),
        right_inv := fun ⟨Q', _⟩ => Subtype.ext (typeOrthInv_cancel_right Q' Q_v) }
    rw [← Nat.card_congr hcoset, Nat.card_congr hstab_equiv]
  exact natCard_eq_mul_of_fiber_const f (Nat.card (TypeOrthGroup F m δ)) hfib

/-- Weyl's closed-form order formula for the orthogonal group `TypeOrthGroup F m δ` (`1 ≤ m`,
`δ ≠ 0`) over a finite field of odd characteristic. -/
theorem natCard_typeOrthGroup {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {m : ℕ} (hm : 1 ≤ m) {δ : F} (hδ : δ ≠ 0) :
    (Nat.card (TypeOrthGroup F m δ) : ℤ) =
      if Even m then
        2 * (Fintype.card F : ℤ) ^ (m * (m - 2) / 4) *
          ((Fintype.card F : ℤ) ^ (m / 2) - quadraticChar F ((-1) ^ (m / 2) * δ)) *
          ∏ i ∈ Finset.Icc 1 (m / 2 - 1), ((Fintype.card F : ℤ) ^ (2 * i) - 1)
      else
        2 * (Fintype.card F : ℤ) ^ ((m - 1) ^ 2 / 4) *
          ∏ i ∈ Finset.Icc 1 ((m - 1) / 2), ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  let q : ℤ := Fintype.card F; induction m with
  | zero => omega
  | succ m' ih =>
    rcases eq_or_ne m' 0 with rfl | hm'0
    · rw [natCard_typeOrthGroup_one hF hδ]; simp [show ¬ Even 1 by decide]
    · have ih' := ih (Nat.pos_of_ne_zero hm'0)
      have hstep := natCard_typeOrthGroup_succ hF (Nat.pos_of_ne_zero hm'0) hδ
      by_cases he : Even (m' + 1)
      · have hnot : ¬ Even m' := fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := he; omega
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hnot
        rw [ite_eq_right hnot, odd_sq_div_four, show (2 * r + 1 - 1) / 2 = r by omega] at ih'
        have hpow : q ^ r * q ^ (r ^ 2) = q ^ ((r + 1) * r) := by rw [← pow_add]; congr 1; ring
        have hsp : (Nat.card {v : Fin (2 * r + 2) → F //
              v ⬝ᵥ (typeDiagMatrix (2 * r + 2) δ *ᵥ v) = 1} : ℤ) =
            q ^ r * (q ^ (r + 1) - quadraticChar F ((-1) ^ (r + 1) * δ)) := by
          have h0 := natCard_unitSphere_parity hF r true hδ
          simp only [↓reduceIte, neg_one_mul] at h0; exact h0.trans (by ring)
        rw [ite_eq_left he, show (2 * r + 1 + 1) * (2 * r + 1 + 1 - 2) / 4 = (r + 1) * r by
            rw [show 2 * r + 1 + 1 - 2 = 2 * r by omega, show (2 * r + 1 + 1) * (2 * r) =
              4 * ((r + 1) * r) by ring, Nat.mul_div_right _ (by decide)],
          show (2 * r + 1 + 1) / 2 = r + 1 by omega, show r + 1 - 1 = r by omega, hstep,
          Nat.cast_mul, show 2 * r + 1 + 1 = 2 * r + 2 by omega, hsp, ih']
        change q ^ r * (q ^ (r + 1) - quadraticChar F ((-1) ^ (r + 1) * δ)) *
            (2 * q ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q ^ (2 * i) - 1)) = _
        linear_combination 2 * (q ^ (r + 1) - quadraticChar F ((-1) ^ (r + 1) * δ)) *
          (∏ i ∈ Finset.Icc 1 r, (q ^ (2 * i) - 1)) * hpow
      · have he_m' : Even m' := by
          by_contra hnot; obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hnot
          exact he ⟨r + 1, by omega⟩
        obtain ⟨a, ha⟩ := even_iff_two_dvd.mp he_m'
        obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩; subst ha
        let s : ℤ := quadraticChar F ((-1) ^ (k + 1) * δ)
        have hs2 : s ^ 2 = 1 :=
          quadraticChar_sq_one (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hδ)
        rw [ite_eq_left he_m', even_mul_pred_div_four, show 2 * (k + 1) / 2 = k + 1 by omega,
          show k + 1 - 1 = k by omega] at ih'
        have hpow : q ^ (k + 1) * q ^ ((k + 1) * k) = q ^ ((k + 1) ^ 2) := by
          rw [← pow_add]; congr 1; ring
        have hdiff_sq : (q ^ (k + 1) + s) * (q ^ (k + 1) - s) = q ^ (2 * (k + 1)) - 1 := by
          have hp : q ^ (k + 1) * q ^ (k + 1) = q ^ (2 * (k + 1)) := by
            rw [← pow_add]; congr 1; omega
          linear_combination hp - hs2
        have hsp : (Nat.card {v : Fin (2 * k + 3) → F //
              v ⬝ᵥ (typeDiagMatrix (2 * k + 3) δ *ᵥ v) = 1} : ℤ) =
            q ^ (k + 1) * (q ^ (k + 1) + s) := by
          simpa [Bool.false_eq_true, s, q] using natCard_unitSphere_parity hF k false hδ
        rw [ite_eq_right he, odd_sq_div_four, show (2 * (k + 1) + 1 - 1) / 2 = k + 1 by omega,
          hstep, Nat.cast_mul, show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hsp, ih',
          prod_Icc_one_succ (fun i => q ^ (2 * i) - 1) k]
        change q ^ (k + 1) * (q ^ (k + 1) + s) * (2 * q ^ ((k + 1) * k) * (q ^ (k + 1) - s) *
            ∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)) = _
        linear_combination 2 * (∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)) *
          ((q ^ (k + 1) + s) * (q ^ (k + 1) - s)) * hpow +
          2 * q ^ ((k + 1) ^ 2) * (∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)) * hdiff_sq

/-- Even-dimension specialization of Weyl's orthogonal group order formula for
`TypeOrthGroup F (2 * r) δ` (`1 ≤ r`, `δ ≠ 0`). -/
theorem natCard_typeOrthGroup_two_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {r : ℕ} (hr : 1 ≤ r) {δ : F} (hδ : δ ≠ 0) :
    (Nat.card (TypeOrthGroup F (2 * r) δ) : ℤ) = 2 * (Fintype.card F : ℤ) ^ (r * (r - 1)) *
      ((Fintype.card F : ℤ) ^ r - quadraticChar F ((-1) ^ r * δ)) *
      ∏ i ∈ Finset.Icc 1 (r - 1), ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  have h := natCard_typeOrthGroup hF (by omega : 1 ≤ 2 * r) hδ
  rwa [ite_eq_left ⟨r, by omega⟩, even_mul_pred_div_four, show 2 * r / 2 = r by omega] at h

/-- Odd-dimension specialization of Weyl's orthogonal group order formula for
`TypeOrthGroup F (2 * r + 1) δ` (`δ ≠ 0`), independent of `δ`. -/
theorem natCard_typeOrthGroup_two_mul_add_one {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (r : ℕ) {δ : F} (hδ : δ ≠ 0) :
    (Nat.card (TypeOrthGroup F (2 * r + 1) δ) : ℤ) = 2 * (Fintype.card F : ℤ) ^ (r ^ 2) *
      ∏ i ∈ Finset.Icc 1 r, ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  let := Classical.decEq F
  have h := natCard_typeOrthGroup hF (by omega : 1 ≤ 2 * r + 1) hδ
  have hne : ¬ Even (2 * r + 1) := by intro ⟨_, _⟩; omega
  rwa [ite_eq_right hne, odd_sq_div_four, show (2 * r + 1 - 1) / 2 = r by omega] at h

end WeylOrder

end Papers.arxiv_2605_23120
