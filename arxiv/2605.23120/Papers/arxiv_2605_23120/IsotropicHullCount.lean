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

public import Papers.arxiv_2605_23120.QuadraticForms

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Isotropic Vector Enumeration and Hull-Line Code Counting

This module formalizes the enumeration of isotropic vectors with nonzero coordinate sum, the
projective valid-hull-line count, and the hull-line code counting reduction over finite fields of
odd characteristic from Section 6 of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via
Generalized Inner Products"* (`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.isotropicNonzeroSumCount`,
  `Papers.arxiv_2605_23120.isotropicNonzeroSumCount_eq`: closed-form formula for the number
  `K(n, q)` of self-orthogonal vectors `x ∈ Fin n → F` with nonzero coordinate sum `x ⬝ᵥ 1 ≠ 0`
  over finite fields of odd characteristic.
* `Papers.arxiv_2605_23120.IsValidHullLine`,
  `Papers.arxiv_2605_23120.isValidHullLine_witness_zmod3`,
  `Papers.arxiv_2605_23120.validHullLineCount`,
  `Papers.arxiv_2605_23120.validHullLineCount_mul_sub_one_eq`,
  `Papers.arxiv_2605_23120.isotropicNonzeroSumCount_div_sub_one_eq`: projective enumeration of
  one-dimensional isotropic lines not orthogonal to the all-ones vector.
* `Papers.arxiv_2605_23120.hullLineCodeCount`,
  `Papers.arxiv_2605_23120.hullLineCodeCount_eq_mLCDCount`: bijection between `k`-dimensional
  codes of prescribed one-dimensional Euclidean hull `F ∙ x` and `(k - 1)`-dimensional `M`-LCD
  subspaces of a `(n - 2)`-dimensional space of discriminant `-1`.
* `Papers.arxiv_2605_23120.isotropicNonzeroSumCount_zmod3_three`: concrete benchmark check
  `isotropicNonzeroSumCount (ZMod 3) 3 = 6`.

## Source correspondence

* Section 6:
  * `\label{lem:quadratic_count}`: `isotropicNonzeroSumCount`, `isotropicNonzeroSumCount_def`,
    `isotropicNonzeroSumCount_eq`, `isotropicNonzeroSumCount_zmod3_three`.
  * Projective line partition: `IsValidHullLine`, `isValidHullLine_def`,
    `isValidHullLine_witness_zmod3`, `validHullLineCount`, `validHullLineCount_def`,
    `validHullLineCount_mul_sub_one_eq`, `isotropicNonzeroSumCount_div_sub_one_eq`.
  * `\label{lem:hull_line_count}`: `hullLineCodeCount`, `hullLineCodeCount_def`,
    `hullLineCodeCount_eq_mLCDCount`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section Helpers

private theorem natCard_eq_add_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card α = Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p).symm

private theorem natCard_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hf : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card α = Nat.card β * c := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ b : β, Fintype.card {a : α // f a = b} = c := fun b => by
    rw [← Nat.card_eq_fintype_card, hf b]
  simp [hfib, Nat.card_eq_fintype_card]

private def gramOfBasis {F : Type*} [Field F] {n r : ℕ} {A : Submodule F (Fin n → F)}
    (bA : Module.Basis (Fin r) F A) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => (bA i : Fin n → F) ⬝ᵥ (bA j : Fin n → F)

private theorem transpose_gramOfBasis {F : Type*} [Field F] {n r : ℕ}
    {A : Submodule F (Fin n → F)} (bA : Module.Basis (Fin r) F A) :
    (gramOfBasis bA)ᵀ = gramOfBasis bA := by
  ext i j
  simp [gramOfBasis, dotProduct_comm]

private theorem sum_dotProduct_eq {F : Type*} [Field F] {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → Fin n → F) (v : Fin n → F) :
    (∑ i ∈ s, f i) ⬝ᵥ v = ∑ i ∈ s, f i ⬝ᵥ v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dotProduct_sum_eq {F : Type*} [Field F] {ι : Type*} {n : ℕ}
    (v : Fin n → F) (s : Finset ι) (f : ι → Fin n → F) :
    v ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, v ⬝ᵥ f i := by
  rw [dotProduct_comm, sum_dotProduct_eq]
  exact Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _

private theorem single_dotProduct_single {F : Type*} [Field F] {n : ℕ} (a b : Fin n) :
    (Pi.single a (1 : F) : Fin n → F) ⬝ᵥ Pi.single b 1 = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, dotProduct]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [Pi.single_eq_of_ne hja]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hja : j = a
    · subst hja; simp [Pi.single_eq_of_ne hab]
    · simp [Pi.single_eq_of_ne hja]

private theorem dotProduct_eq_gramOfBasis {F : Type*} [Field F] {n r : ℕ}
    {A : Submodule F (Fin n → F)} (bA : Module.Basis (Fin r) F A) (x y : A) :
    (x : Fin n → F) ⬝ᵥ (y : Fin n → F) =
      bA.equivFun x ⬝ᵥ (gramOfBasis bA *ᵥ bA.equivFun y) := by
  have hx : (x : Fin n → F) = ∑ i : Fin r, bA.equivFun x i • (bA i : Fin n → F) := by
    conv_lhs => rw [← bA.sum_equivFun x]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => Submodule.coe_smul _ _
  have hy : (y : Fin n → F) = ∑ j : Fin r, bA.equivFun y j • (bA j : Fin n → F) := by
    conv_lhs => rw [← bA.sum_equivFun y]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => Submodule.coe_smul _ _
  calc
    (x : Fin n → F) ⬝ᵥ (y : Fin n → F)
      = (∑ i, bA.equivFun x i • (bA i : Fin n → F)) ⬝ᵥ
          (∑ j, bA.equivFun y j • (bA j : Fin n → F)) := by
          conv_lhs => rw [hx, hy]
    _ = ∑ i, ∑ j, bA.equivFun x i * (gramOfBasis bA i j * bA.equivFun y j) := by
          rw [sum_dotProduct_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_sum_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [gramOfBasis, Matrix.of_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
    _ = bA.equivFun x ⬝ᵥ (gramOfBasis bA *ᵥ bA.equivFun y) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private theorem exists_sq_eq_det_gram_mul {F : Type*} [Field F] {n r s : ℕ}
    (hrs : r + s = n) {A B : Submodule F (Fin n → F)} (hcompl : IsCompl A B)
    (horth : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0)
    (bA : Module.Basis (Fin r) F A) (bB : Module.Basis (Fin s) F B) :
    ∃ d : F, d ≠ 0 ∧ d ^ 2 = (gramOfBasis bA).det * (gramOfBasis bB).det := by
  let e : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hrs)
  let P : Matrix (Fin r ⊕ Fin s) (Fin n) F := Matrix.of fun u j =>
    match u with
    | Sum.inl i => (bA i : Fin n → F) j
    | Sum.inr k => (bB k : Fin n → F) j
  let Q : Matrix (Fin n) (Fin n) F := P.submatrix e.symm id
  have hQ_unit : IsUnit Q := by
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro u₁ u₂ hu
    change u₁ ᵥ* Q = u₂ ᵥ* Q at hu
    have hsub : (u₁ - u₂) ᵥ* Q = 0 := by rw [Matrix.sub_vecMul, hu, sub_self]
    let w : Fin r ⊕ Fin s → F := fun x => (u₁ - u₂) (e x)
    have hwP : w ᵥ* P = 0 := by
      ext j
      have hj := congrFun hsub j
      simp only [Q, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq] at hj
      rw [← Equiv.sum_comp e] at hj
      simpa [w, P, Matrix.vecMul, dotProduct] using hj
    have hsumAB : (∑ i : Fin r, w (Sum.inl i) • (bA i : Fin n → F)) +
        (∑ k : Fin s, w (Sum.inr k) • (bB k : Fin n → F)) = 0 := by
      ext j
      have hj := congrFun hwP j
      simpa [P, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_comm] using hj
    let aSub : A := ∑ i : Fin r, w (Sum.inl i) • bA i
    let bSub : B := ∑ k : Fin s, w (Sum.inr k) • bB k
    have hab0 : (aSub : Fin n → F) = -(bSub : Fin n → F) :=
      eq_neg_of_add_eq_zero_left (by simpa [aSub, bSub] using hsumAB)
    have haB : (aSub : Fin n → F) ∈ B := hab0 ▸ B.neg_mem bSub.2
    have ha0 : aSub = 0 :=
      Subtype.ext ((Submodule.mem_bot F).mp (hcompl.disjoint.le_bot ⟨aSub.2, haB⟩))
    have hb0 : bSub = 0 :=
      Subtype.ext (neg_eq_zero.mp (hab0.symm.trans (congrArg Subtype.val ha0)))
    have hw_inl : ∀ i : Fin r, w (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp bA.linearIndependent _ ha0
    have hw_inr : ∀ k : Fin s, w (Sum.inr k) = 0 :=
      Fintype.linearIndependent_iff.mp bB.linearIndependent _ hb0
    ext m
    have hm : w (e.symm m) = 0 := by
      rcases h : e.symm m with i | k
      · exact hw_inl i
      · exact hw_inr k
    have hdiff : u₁ m - u₂ m = 0 := by simpa [w] using hm
    exact sub_eq_zero.mp hdiff
  have hPPT : P * Pᵀ = Matrix.fromBlocks (gramOfBasis bA) 0 0 (gramOfBasis bB) := by
    ext (i | k) (i' | k')
    · simp [P, gramOfBasis, Matrix.mul_apply, dotProduct]
    · have h0 := horth (bA i) (bA i).2 (bB k') (bB k').2
      simpa [P, Matrix.mul_apply, dotProduct] using h0
    · have h0 := horth (bA i') (bA i').2 (bB k) (bB k).2
      rw [dotProduct_comm] at h0
      simpa [P, Matrix.mul_apply, dotProduct] using h0
    · simp [P, gramOfBasis, Matrix.mul_apply, dotProduct]
  have hQQT : Q * Qᵀ = Matrix.reindex e e (P * Pᵀ) := by
    ext m₁ m₂
    simp [Q, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hQdet : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit).ne_zero
  refine ⟨Q.det, hQdet, ?_⟩
  have hdet := congrArg Matrix.det hQQT
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hPPT, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁] at hdet
  exact hdet

end Helpers

section IsotropicVectorCount

/-- Number `K(n, q)` of self-orthogonal vectors `x ∈ Fin n → F` with nonzero coordinate sum
`x ⬝ᵥ 1 ≠ 0`. -/
def isotropicNonzeroSumCount (F : Type*) [Field F] (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) ≠ 0}

/-- Definitional unfolding of `isotropicNonzeroSumCount`. -/
theorem isotropicNonzeroSumCount_def (F : Type*) [Field F] (n : ℕ) :
    isotropicNonzeroSumCount F n =
      Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) ≠ 0} := by
  rfl

private theorem natCard_zeroSumIso_not_dvd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) (hndvd : ¬ ringChar F ∣ n) :
    (Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} : ℤ) =
      if Even n then
        (Fintype.card F : ℤ) ^ (n - 2)
      else
        (Fintype.card F : ℤ) ^ (n - 2) +
          quadraticChar F ((-1) ^ ((n - 1) / 2) * (n : F)) *
            ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ ((n - 3) / 2) := by
  have hcast_ne : (n : F) ≠ 0 := by
    have : CharP F (ringChar F) := ringChar.charP F
    exact mt (CharP.cast_eq_zero_iff F (ringChar F) n).mp hndvd
  have h1_ne : (1 : Fin n → F) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)
  let L₁ : LinearCode F (Fin n) := F ∙ (1 : Fin n → F)
  let H : LinearCode F (Fin n) := L₁.euclideanDual
  have h1_dot : (1 : Fin n → F) ⬝ᵥ 1 = (n : F) := by simp [dotProduct]
  have hL₁_lcd : L₁.IsLCD := by
    rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.eq_bot_iff]
    intro x ⟨hx1, hxH⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have hc0 : (c • (1 : Fin n → F)) ⬝ᵥ 1 = 0 := by
      have h := Submodule.mem_euclideanDual.mp hxH 1 (Submodule.mem_span_singleton_self 1)
      rwa [dotProduct_comm] at h
    rw [smul_dotProduct, h1_dot, smul_eq_mul] at hc0
    rcases mul_eq_zero.mp hc0 with rfl | hbad
    · simp
    · exact absurd hbad hcast_ne
  have hL₁_dim : Module.finrank F L₁ = 1 := finrank_span_singleton h1_ne
  have hH_dim : Module.finrank F H = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual L₁
    rw [hL₁_dim, Fintype.card_fin] at hsum
    change Module.finrank F L₁.euclideanDual = n - 1
    omega
  let b₁ : Module.Basis (Fin 1) F L₁ :=
    (Module.Basis.singleton (Fin 1) F).map
      (LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) (1 : Fin n → F) h1_ne)
  have hb₁0 : (b₁ 0 : Fin n → F) = 1 := by
    simp [b₁, LinearEquiv.toSpanNonzeroSingleton]
  let bH : Module.Basis (Fin (n - 1)) F H := Module.finBasisOfFinrankEq F H hH_dim
  let MH := gramOfBasis bH
  have hMH_symm : MHᵀ = MH := transpose_gramOfBasis bH
  have hgram1 : (gramOfBasis b₁).det = (n : F) := by
    rw [Matrix.det_unique]
    simp [gramOfBasis, hb₁0, h1_dot]
  have horth : ∀ a ∈ L₁, ∀ b ∈ H, a ⬝ᵥ b = 0 := fun a ha b hb =>
    Submodule.mem_euclideanDual.mp hb a ha
  obtain ⟨d, hd0, hdsq⟩ :=
    exists_sq_eq_det_gram_mul (by omega : 1 + (n - 1) = n) hL₁_lcd.isCompl horth b₁ bH
  rw [hgram1] at hdsq
  have hMH_det_ne : MH.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdsq
    exact pow_ne_zero 2 hd0 hdsq
  have hMH_unit : IsUnit MH :=
    (Matrix.isUnit_iff_isUnit_det MH).mpr (isUnit_iff_ne_zero.mpr hMH_det_ne)
  have hchi_MH : quadraticChar F MH.det = quadraticChar F (n : F) := by
    have h1 : quadraticChar F (d ^ 2) = quadraticChar F ((n : F) * MH.det) :=
      congrArg (quadraticChar F) hdsq
    rw [map_pow, quadraticChar_sq_one hd0, map_mul] at h1
    calc
      quadraticChar F MH.det
        = quadraticChar F (n : F) ^ 2 * quadraticChar F MH.det := by
            rw [quadraticChar_sq_one hcast_ne, one_mul]
      _ = quadraticChar F (n : F) * (quadraticChar F (n : F) * quadraticChar F MH.det) := by ring
      _ = quadraticChar F (n : F) := by rw [← h1, mul_one]
  have hchi_prod : quadraticChar F ((-1) ^ ((n - 1) / 2) * MH.det) =
      quadraticChar F ((-1) ^ ((n - 1) / 2) * (n : F)) := by
    rw [map_mul, hchi_MH, ← map_mul]
  have hmem_H : ∀ x : Fin n → F, x ∈ H ↔ x ⬝ᵥ (1 : Fin n → F) = 0 := by
    intro x
    rw [Submodule.mem_euclideanDual]
    constructor
    · intro hx
      have h := hx 1 (Submodule.mem_span_singleton_self 1)
      rwa [dotProduct_comm] at h
    · intro hx y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_dotProduct, dotProduct_comm, hx, smul_eq_mul, mul_zero]
  have heq_card : Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} =
      Nat.card {c : Fin (n - 1) → F // c ⬝ᵥ (MH *ᵥ c) = 0} :=
    Nat.card_congr
      { toFun := fun ⟨x, hxx, hx1⟩ =>
          ⟨bH.equivFun ⟨x, (hmem_H x).mpr hx1⟩, by
            rw [← dotProduct_eq_gramOfBasis bH]
            exact hxx⟩
        invFun := fun ⟨c, hc⟩ =>
          let y := bH.equivFun.symm c
          ⟨(y : Fin n → F), by
            rw [dotProduct_eq_gramOfBasis bH, LinearEquiv.apply_symm_apply]
            exact hc, (hmem_H (y : Fin n → F)).mp y.2⟩
        left_inv := fun ⟨x, _, hx1⟩ => by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (bH.equivFun.symm_apply_apply ⟨x, (hmem_H x).mpr hx1⟩)
        right_inv := fun ⟨c, _⟩ => by
          apply Subtype.ext
          dsimp only
          exact bH.equivFun.apply_symm_apply c }
  rw [heq_card, natCard_quadForm_eq_zero hF (by omega : 1 ≤ n - 1) hMH_symm hMH_unit, hchi_prod]
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub2]
  by_cases heven : Even n
  · have hnot_even : ¬ Even (n - 1) := by
      obtain ⟨a, rfl⟩ := heven; rintro ⟨b, hb⟩; omega
    simp [heven, hnot_even]
  · have hn_odd : Odd n := Nat.not_even_iff_odd.mp heven
    have heven_sub : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
    have hn3 : 3 ≤ n := by obtain ⟨a, rfl⟩ := hn_odd; omega
    have hdiv : (n - 1) / 2 - 1 = (n - 3) / 2 := by obtain ⟨a, rfl⟩ := hn_odd; omega
    simp [heven, heven_sub, hdiv]

private theorem natCard_zeroSumIso_dvd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) (hdvd : ringChar F ∣ n) :
    (Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} : ℤ) =
      if Even n then
        (Fintype.card F : ℤ) ^ (n - 2) +
          quadraticChar F ((-1) ^ (n / 2)) *
            ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n / 2 - 1)
      else
        (Fintype.card F : ℤ) ^ (n - 2) := by
  have : CharP F (ringChar F) := ringChar.charP F
  have hcast0 : (n : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) n).mpr hdvd
  have hn3 : 3 ≤ n := by
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hprime | hzero
    · have hp2 : 2 ≤ ringChar F := hprime.two_le
      have hp3 : 3 ≤ ringChar F := by omega
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [hzero, zero_dvd_iff] at hdvd
      omega
  let last : Fin n := ⟨n - 1, by omega⟩
  let penult : Fin n := ⟨n - 2, by omega⟩
  let g : Fin (n - 2) → (Fin n → F) := fun i =>
    Pi.single ⟨i.1, by omega⟩ 1 - Pi.single last 1
  have hg_sum : ∀ i : Fin (n - 2), g i ⬝ᵥ (1 : Fin n → F) = 0 := fun i => by
    simp [g, sub_dotProduct]
  have h1_sum : (1 : Fin n → F) ⬝ᵥ 1 = 0 := by simp [dotProduct, hcast0]
  have hg_eval_lt : ∀ (c : Fin (n - 2) → F) (t : F) (i : Fin (n - 2)),
      ((∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F)) ⟨i.1, by omega⟩ = c i + t := by
    intro c t i
    have hi_ne : (⟨i.1, by omega⟩ : Fin n) ≠ last := by simp [last, Fin.ext_iff]; omega
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      g, Pi.sub_apply, Pi.single_eq_of_ne hi_ne, sub_zero]
    have hsum : (∑ x : Fin (n - 2), c x * (Pi.single ⟨x.1, by omega⟩ (1 : F) : Fin n → F)
        ⟨i.1, by omega⟩) = c i := by
      have hterm : ∀ x : Fin (n - 2),
          c x * (Pi.single ⟨x.1, by omega⟩ (1 : F) : Fin n → F) ⟨i.1, by omega⟩ =
            if x = i then c i else 0 := fun x => by
        by_cases hxi : x = i
        · subst hxi; simp
        · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨x.1, by omega⟩ := by
            intro h; apply hxi; ext; simpa [Fin.ext_iff] using h.symm
          simp [hxi, Pi.single_eq_of_ne hne]
      simp [hterm]
    rw [hsum]
  have hg_eval_penult : ∀ (c : Fin (n - 2) → F) (t : F),
      ((∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F)) penult = t := by
    intro c t
    have hp_ne : penult ≠ last := by simp [penult, last, Fin.ext_iff]; omega
    have hterm : ∀ k : Fin (n - 2), g k penult = 0 := fun k => by
      have hk_ne : penult ≠ ⟨k.1, by omega⟩ := by simp [penult, Fin.ext_iff]; omega
      simp [g, Pi.single_eq_of_ne hk_ne, Pi.single_eq_of_ne hp_ne]
    simp [hterm]
  let MG : Matrix (Fin (n - 2)) (Fin (n - 2)) F := affineAllOnes (n := n - 2) (1 : F) 1
  have hMG_symm : MGᵀ = MG := transpose_affineAllOnes 1 1
  have hg_gram : ∀ i j : Fin (n - 2), g i ⬝ᵥ g j = MG i j := by
    intro i j
    have hi_ne : (⟨i.1, by omega⟩ : Fin n) ≠ last := by simp [last, Fin.ext_iff]; omega
    have hj_ne : (⟨j.1, by omega⟩ : Fin n) ≠ last := by simp [last, Fin.ext_iff]; omega
    simp only [g, MG, affineAllOnes_apply, sub_dotProduct, dotProduct_sub,
      single_dotProduct_single, hi_ne, hj_ne.symm, ↓reduceIte, sub_zero, zero_sub,
      sub_neg_eq_add]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := by
        intro h; apply hij; ext; simpa [Fin.ext_iff] using h
      simp [hij, hne]
  have hnorm_eq : ∀ (c : Fin (n - 2) → F) (t : F),
      let y := (∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F)
      y ⬝ᵥ y = c ⬝ᵥ (MG *ᵥ c) := by
    intro c t
    let u := ∑ k : Fin (n - 2), c k • g k
    have hu1 : u ⬝ᵥ (1 : Fin n → F) = 0 := by
      simp [u, sum_dotProduct_eq, smul_dotProduct, hg_sum]
    have h1u : (1 : Fin n → F) ⬝ᵥ u = 0 := by rw [dotProduct_comm, hu1]
    calc
      (u + t • (1 : Fin n → F)) ⬝ᵥ (u + t • (1 : Fin n → F))
        = u ⬝ᵥ u := by
            simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              hu1, h1u, h1_sum]
      _ = ∑ k, ∑ l, c k * (MG k l * c l) := by
            dsimp only [u]
            rw [sum_dotProduct_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [dotProduct_sum_eq]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hg_gram]
            ring
      _ = c ⬝ᵥ (MG *ᵥ c) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hy_orth : ∀ (c : Fin (n - 2) → F) (t : F),
      ((∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F)) ⬝ᵥ (1 : Fin n → F) = 0 := by
    intro c t
    simp [add_dotProduct, sum_dotProduct_eq, smul_dotProduct, hg_sum, h1_sum]
  have hrecon : ∀ (x : Fin n → F), x ⬝ᵥ (1 : Fin n → F) = 0 →
      (∑ k : Fin (n - 2), (x ⟨k.1, by omega⟩ - x penult) • g k) +
        x penult • (1 : Fin n → F) = x := by
    intro x hx1
    let t := x penult
    let c : Fin (n - 2) → F := fun i => x ⟨i.1, by omega⟩ - t
    let y := (∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F)
    change y = x
    have hy_sum : ∑ j : Fin n, y j = 0 := by
      have h : y ⬝ᵥ (1 : Fin n → F) = 0 := hy_orth c t
      simpa only [dotProduct, Pi.one_apply, mul_one] using h
    have hx_sum : ∑ j : Fin n, x j = 0 := by
      simpa only [dotProduct, Pi.one_apply, mul_one] using hx1
    have hagree : ∀ j : Fin n, j ≠ last → y j = x j := by
      intro j hj
      have hjlt : j.1 < n - 1 := lt_of_le_of_ne (by omega) fun heq => hj (Fin.ext heq)
      rcases lt_or_eq_of_le (by omega : j.1 ≤ n - 2) with hlt2 | heq2
      · have h1 := hg_eval_lt c t ⟨j.1, hlt2⟩
        have hj_eq : (⟨j.1, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hj_eq] at h1
        dsimp only [y]
        rw [h1]
        simp [c, t]
      · have hj_eq : j = penult := Fin.ext heq2
        rw [hj_eq]
        exact hg_eval_penult c t
    ext j
    by_cases hj : j = last
    · rw [hj]
      have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ last)
      have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ last)
      have herase : ∑ m ∈ Finset.univ.erase last, y m =
          ∑ m ∈ Finset.univ.erase last, x m :=
        Finset.sum_congr rfl fun m hm => hagree m (Finset.ne_of_mem_erase hm)
      rw [hy_sum] at h1
      rw [hx_sum, ← herase] at h2
      exact add_right_cancel (h1.trans h2.symm)
    · exact hagree j hj
  have heq_zero :
      ({c : Fin (n - 2) → F // c ⬝ᵥ (MG *ᵥ c) = 0} × F) ≃
        {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} :=
    { toFun := fun ⟨⟨c, hc⟩, t⟩ =>
        ⟨(∑ k : Fin (n - 2), c k • g k) + t • (1 : Fin n → F),
          (hnorm_eq c t).trans hc, hy_orth c t⟩
      invFun := fun ⟨x, hxx, hx1⟩ =>
        ⟨⟨fun i => x ⟨i.1, by omega⟩ - x penult, by
          rw [← hnorm_eq _ (x penult), hrecon x hx1, hxx]⟩, x penult⟩
      left_inv := fun ⟨⟨c, _⟩, t⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          ext i
          simp [hg_eval_lt c t i, hg_eval_penult c t]
        · exact hg_eval_penult c t
      right_inv := fun ⟨x, _, hx1⟩ => Subtype.ext (hrecon x hx1) }
  have hMG_det : MG.det = -1 := by
    rw [det_affineAllOnes (by omega : 1 ≤ n - 2), one_pow, one_mul, mul_one]
    have hn_split : (n : F) = ((n - 2 : ℕ) : F) + 2 := by
      have h : n = (n - 2) + 2 := by omega
      conv_lhs => rw [h]
      push_cast; ring
    linear_combination hcast0 - hn_split
  have hMG_unit : IsUnit MG := by
    rw [Matrix.isUnit_iff_isUnit_det, hMG_det]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
  rw [← Nat.card_congr heq_zero, Nat.card_prod, Nat.card_eq_fintype_card (α := F), Nat.cast_mul,
    mul_comm _ (Fintype.card F : ℤ),
    natCard_quadForm_eq_zero hF (by omega : 1 ≤ n - 2) hMG_symm hMG_unit, hMG_det]
  let q : ℤ := Fintype.card F
  by_cases heven : Even n
  · have heven_sub : Even (n - 2) := by obtain ⟨a, rfl⟩ := heven; exact ⟨a - 1, by omega⟩
    have hn4 : 4 ≤ n := by obtain ⟨a, rfl⟩ := heven; omega
    simp only [heven, heven_sub, ↓reduceIte]
    have hpow1 : q * q ^ (n - 2 - 1) = q ^ (n - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hpow2 : q * q ^ ((n - 2) / 2 - 1) = q ^ (n / 2 - 1) := by
      rw [← pow_succ']; congr 1; obtain ⟨a, rfl⟩ := heven; omega
    have hsign : (-1 : F) ^ ((n - 2) / 2) * (-1) = (-1 : F) ^ (n / 2) := by
      rw [← pow_succ]; congr 1; obtain ⟨a, rfl⟩ := heven; omega
    rw [hsign]
    change q * (q ^ (n - 2 - 1) +
        quadraticChar F ((-1) ^ (n / 2)) * (q - 1) * q ^ ((n - 2) / 2 - 1)) =
      q ^ (n - 2) + quadraticChar F ((-1) ^ (n / 2)) * (q - 1) * q ^ (n / 2 - 1)
    linear_combination hpow1 + quadraticChar F ((-1) ^ (n / 2)) * (q - 1) * hpow2
  · have hnot_even : ¬ Even (n - 2) := by
      obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp heven
      rintro ⟨b, hb⟩; omega
    simp only [heven, hnot_even, ↓reduceIte]
    change q * q ^ (n - 2 - 1) = q ^ (n - 2)
    rw [← pow_succ']; congr 1; omega

/-- Closed-form formula for `isotropicNonzeroSumCount F n` (`K(n, q)`) over any finite field `F`
of odd characteristic for `2 ≤ n`. -/
theorem isotropicNonzeroSumCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) :
    (isotropicNonzeroSumCount F n : ℤ) =
      if ringChar F ∣ n then
        (Fintype.card F : ℤ) ^ (n - 2) * ((Fintype.card F : ℤ) - 1)
      else if Even n then
        (Fintype.card F : ℤ) ^ (n - 2) * ((Fintype.card F : ℤ) - 1) +
          quadraticChar F ((-1) ^ (n / 2)) * ((Fintype.card F : ℤ) - 1) *
            (Fintype.card F : ℤ) ^ (n / 2 - 1)
      else
        (Fintype.card F : ℤ) ^ (n - 2) * ((Fintype.card F : ℤ) - 1) -
          quadraticChar F ((-1) ^ ((n - 1) / 2) * (n : F)) *
            ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ ((n - 3) / 2) := by
  let AllIso := {x : Fin n → F // x ⬝ᵥ x = 0}
  have hpart := natCard_eq_add_not (α := AllIso) (fun x => x.1 ⬝ᵥ (1 : Fin n → F) = 0)
  have hAll : Nat.card AllIso =
      Nat.card {x : Fin n → F // x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) F) *ᵥ x) = 0} := by
    simp only [AllIso, Matrix.one_mulVec]
  have hZero : Nat.card {x : AllIso // x.1 ⬝ᵥ (1 : Fin n → F) = 0} =
      Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, hxx⟩, hx1⟩ => ⟨x, hxx, hx1⟩
        invFun := fun ⟨x, hxx, hx1⟩ => ⟨⟨x, hxx⟩, hx1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  have hNonzero : Nat.card {x : AllIso // ¬ x.1 ⬝ᵥ (1 : Fin n → F) = 0} =
      isotropicNonzeroSumCount F n :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, hxx⟩, hx1⟩ => ⟨x, hxx, hx1⟩
        invFun := fun ⟨x, hxx, hx1⟩ => ⟨⟨x, hxx⟩, hx1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [hAll, hZero, hNonzero] at hpart
  have hpartZ : (isotropicNonzeroSumCount F n : ℤ) =
      (Nat.card {x : Fin n → F // x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) F) *ᵥ x) = 0} : ℤ) -
        (Nat.card {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) = 0} : ℤ) := by
    omega
  rw [hpartZ, natCard_quadForm_eq_zero hF (by omega : 1 ≤ n) Matrix.transpose_one isUnit_one]
  simp only [Matrix.det_one, mul_one]
  let q : ℤ := Fintype.card F
  have hqpow : q ^ (n - 1) = q ^ (n - 2) * q := by
    rw [← pow_succ]; congr 1; omega
  by_cases hdvd : ringChar F ∣ n
  · simp only [hdvd, ↓reduceIte]
    rw [natCard_zeroSumIso_dvd hF hn hdvd]
    by_cases heven : Even n <;> simp only [heven, ↓reduceIte] <;>
      linear_combination hqpow
  · simp only [hdvd, ↓reduceIte]
    rw [natCard_zeroSumIso_not_dvd hF hn hdvd]
    by_cases heven : Even n <;> simp only [heven, ↓reduceIte] <;>
      linear_combination hqpow

/-- Concrete benchmark check: over `𝔽₃`, there are `6` isotropic vectors in `𝔽₃^3` with nonzero
coordinate sum. -/
theorem isotropicNonzeroSumCount_zmod3_three : isotropicNonzeroSumCount (ZMod 3) 3 = 6 := by
  have h := isotropicNonzeroSumCount_eq (F := ZMod 3) (n := 3)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)
  have hdvd : ringChar (ZMod 3) ∣ 3 := by rw [ZMod.ringChar_zmod_n]
  simp only [hdvd, ↓reduceIte, ZMod.card] at h
  omega

end IsotropicVectorCount

section ValidHullLines

/-- A subspace `L ≤ Fin n → F` is a *valid hull line* if `dim L = 1` and `L` contains a
self-orthogonal vector `x` with nonzero coordinate sum `x ⬝ᵥ 1 ≠ 0`. -/
def IsValidHullLine {F : Type*} [Field F] {n : ℕ} (L : LinearCode F (Fin n)) : Prop :=
  Module.finrank F L = 1 ∧ ∃ x ∈ L, x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) ≠ 0

/-- Definitional unfolding of `IsValidHullLine`. -/
theorem isValidHullLine_def {F : Type*} [Field F] {n : ℕ} (L : LinearCode F (Fin n)) :
    IsValidHullLine L ↔
      Module.finrank F L = 1 ∧ ∃ x ∈ L, x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) ≠ 0 :=
  Iff.rfl

/-- Concrete non-vacuity witness: the line spanned by `(1, 1, 2)` in `𝔽₃^3` is a valid hull
line. -/
theorem isValidHullLine_witness_zmod3 :
    IsValidHullLine (Submodule.span (ZMod 3) {(![1, 1, 2] : Fin 3 → ZMod 3)}) := by
  let x : Fin 3 → ZMod 3 := ![1, 1, 2]
  have hx0 : x ≠ 0 := by decide
  refine ⟨finrank_span_singleton hx0, x, Submodule.mem_span_singleton_self x, ?_, ?_⟩ <;> decide

/-- Number of valid one-dimensional hull lines in `Fin n → F`. -/
def validHullLineCount (F : Type*) [Field F] (n : ℕ) : ℕ :=
  Nat.card {L : LinearCode F (Fin n) // IsValidHullLine L}

/-- Definitional unfolding of `validHullLineCount`. -/
theorem validHullLineCount_def (F : Type*) [Field F] (n : ℕ) :
    validHullLineCount F n = Nat.card {L : LinearCode F (Fin n) // IsValidHullLine L} := by
  rfl

/-- Each valid hull line contains `|F| - 1` isotropic generators with nonzero coordinate sum, so
`validHullLineCount F n * (Fintype.card F - 1) = isotropicNonzeroSumCount F n`. -/
theorem validHullLineCount_mul_sub_one_eq {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    validHullLineCount F n * (Fintype.card F - 1) = isotropicNonzeroSumCount F n := by
  classical
  rw [validHullLineCount_def, isotropicNonzeroSumCount_def]
  let IsoNZ := {x : Fin n → F // x ⬝ᵥ x = 0 ∧ x ⬝ᵥ (1 : Fin n → F) ≠ 0}
  let Lines := {L : LinearCode F (Fin n) // IsValidHullLine L}
  let proj : IsoNZ → Lines := fun ⟨x, hxx, hx1⟩ =>
    have hx0 : x ≠ 0 := fun h => hx1 (by simp [h])
    ⟨F ∙ x, finrank_span_singleton hx0, x, Submodule.mem_span_singleton_self x, hxx, hx1⟩
  symm
  refine natCard_eq_mul_of_fiber proj (Fintype.card F - 1)
    (fun ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩ => ?_)
  have hx₀0 : x₀ ≠ 0 := fun h => hx₀1 (by simp [h])
  have hL_eq : F ∙ x₀ = L :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀L))
      ((finrank_span_singleton hx₀0).trans hLdim.symm)
  have hmem_of_proj : ∀ {u : IsoNZ},
      proj u = ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩ → ∃ c : F, c • x₀ = u.1 := by
    intro ⟨x, hxx, hx1⟩ hproj
    have hspan : F ∙ x = L := congrArg Subtype.val hproj
    have hx_mem : x ∈ F ∙ x₀ := by
      rw [hL_eq, ← hspan]
      exact Submodule.mem_span_singleton_self x
    exact Submodule.mem_span_singleton.mp hx_mem
  let toUnit (u : {u : IsoNZ // proj u = ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩}) : Fˣ :=
    let hex := hmem_of_proj u.2
    have hx0 : u.1.1 ≠ 0 := fun h => u.1.2.2 (by simp [h])
    Units.mk0 (Classical.choose hex) fun h0 =>
      hx0 (by rw [← Classical.choose_spec hex, h0, zero_smul])
  have htoUnit_smul (u : {u : IsoNZ // proj u = ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩}) :
      (toUnit u : F) • x₀ = u.1.1 :=
    Classical.choose_spec (hmem_of_proj u.2)
  let fromUnit (u : Fˣ) : {u : IsoNZ // proj u = ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩} :=
    ⟨⟨(u : F) • x₀, by simp [smul_dotProduct, dotProduct_smul, hxx₀],
      by rw [smul_dotProduct, smul_eq_mul]; exact mul_ne_zero u.ne_zero hx₀1⟩, by
      apply Subtype.ext
      dsimp only [proj]
      rw [Submodule.span_singleton_smul_eq u.isUnit, hL_eq]⟩
  have heq : Fˣ ≃ {u : IsoNZ // proj u = ⟨L, hLdim, x₀, hx₀L, hxx₀, hx₀1⟩} :=
    { toFun := fromUnit
      invFun := toUnit
      left_inv := fun u => by
        ext
        exact smul_left_injective F hx₀0 (htoUnit_smul (fromUnit u))
      right_inv := fun u => Subtype.ext (Subtype.ext (htoUnit_smul u)) }
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Projective line quotient formula: `isotropicNonzeroSumCount F n / (Fintype.card F - 1)` equals
`validHullLineCount F n`. -/
theorem isotropicNonzeroSumCount_div_sub_one_eq {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    isotropicNonzeroSumCount F n / (Fintype.card F - 1) = validHullLineCount F n := by
  have hpos : 0 < Fintype.card F - 1 := by
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  rw [← validHullLineCount_mul_sub_one_eq (F := F) n, Nat.mul_div_cancel _ hpos]

end ValidHullLines

section HullLineCounting

/-- Number of `k`-dimensional codes `C ≤ Fin n → F` whose Euclidean hull `C ⊓ C.euclideanDual`
equals a prescribed subspace `L`. -/
def hullLineCodeCount {F : Type*} [Field F] {n : ℕ} (L : LinearCode F (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C ⊓ C.euclideanDual = L}

/-- Definitional unfolding of `hullLineCodeCount`. -/
theorem hullLineCodeCount_def {F : Type*} [Field F] {n : ℕ}
    (L : LinearCode F (Fin n)) (k : ℕ) :
    hullLineCodeCount L k =
      Nat.card {C : LinearCode F (Fin n) //
        Module.finrank F C = k ∧ C ⊓ C.euclideanDual = L} := by
  rfl

/-- Over a finite field `F` of odd characteristic, for any nonzero self-orthogonal vector
`x ∈ Fin n → F` and `1 ≤ k`, the number of `k`-dimensional codes `C` with Euclidean hull `F ∙ x`
equals `mLCDCount (typeDiagMatrix (n - 2) (-1 : F)) (k - 1)`. -/
theorem hullLineCodeCount_eq_mLCDCount {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) {x : Fin n → F} (hx0 : x ≠ 0)
    (hxx : x ⬝ᵥ x = 0) :
    hullLineCodeCount (F ∙ x) k = mLCDCount (typeDiagMatrix (n - 2) (-1 : F)) (k - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨v, hvv, hxv⟩ := exists_hyperbolic_partner h2 Matrix.transpose_one isUnit_one hx0
    (by simpa using hxx)
  rw [Matrix.one_mulVec] at hvv hxv
  have hvx : v ⬝ᵥ x = 1 := by rw [dotProduct_comm, hxv]
  have hli_xv : LinearIndependent F ![x, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : c 0 • x + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    fin_cases i
    · have hv0 := congrArg (· ⬝ᵥ v) hval
      simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, hxv, hvv, smul_eq_mul,
        mul_one, mul_zero, add_zero] at hv0
      exact hv0
    · have hx0' := congrArg (x ⬝ᵥ ·) hval
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hxx, hxv, smul_eq_mul,
        mul_zero, mul_one, zero_add] at hx0'
      exact hx0'
  have hn2 : 2 ≤ n := by
    have hle := hli_xv.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
    exact hle
  let P : LinearCode F (Fin n) := Submodule.span F (Set.range ![x, v])
  have hxP : x ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hvP : v ∈ P := Submodule.subset_span ⟨1, rfl⟩
  have hP_dim : Module.finrank F P = 2 := by
    rw [finrank_span_eq_card hli_xv, Fintype.card_fin]
  have hP_lcd : P.IsLCD := by
    rw [Submodule.isLCD_iff_forall]
    intro z hzP hzDual
    rw [mem_span_range_iff_exists_fun] at hzP
    obtain ⟨c, rfl⟩ := hzP
    have hsum : (∑ i : Fin 2, c i • ![x, v] i) = c 0 • x + c 1 • v := Fin.sum_univ_two _
    rw [hsum] at hzDual ⊢
    have hc1 : c 1 = 0 := by
      have h1 := hzDual x hxP
      simp only [dotProduct_add, dotProduct_smul, hxx, hxv, smul_eq_mul, mul_zero, mul_one,
        zero_add] at h1
      exact h1
    have hc0 : c 0 = 0 := by
      have h0 := hzDual v hvP
      simp only [dotProduct_add, dotProduct_smul, hvx, hvv, smul_eq_mul, mul_one, mul_zero,
        add_zero] at h0
      exact h0
    simp [hc0, hc1]
  let W : LinearCode F (Fin n) := P.euclideanDual
  have hcomplPW : IsCompl P W := hP_lcd.isCompl
  have hW_dim : Module.finrank F W = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual P
    rw [hP_dim, Fintype.card_fin] at hsum
    change Module.finrank F P.euclideanDual = n - 2
    omega
  let Lx : LinearCode F (Fin n) := F ∙ x
  have hLx_dim : Module.finrank F Lx = 1 := finrank_span_singleton hx0
  have hLx_le_P : Lx ≤ P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxP)
  have hdisj_Lx_W : Disjoint Lx W := hcomplPW.disjoint.mono_left hLx_le_P
  have hLx_self_orth : Lx ≤ Lx.euclideanDual := by
    intro a ha
    rw [Submodule.mem_euclideanDual]
    intro b hb
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [smul_dotProduct, dotProduct_smul, hxx]
  have hW_le_LxDual : W ≤ Lx.euclideanDual := by
    intro w hw
    rw [Submodule.mem_euclideanDual]
    intro y hy
    exact Submodule.mem_euclideanDual.mp hw y (hLx_le_P hy)
  have hLxDual_eq : Lx ⊔ W = Lx.euclideanDual := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hLx_self_orth hW_le_LxDual)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Lx W
    have hdual := Submodule.finrank_add_finrank_euclideanDual Lx
    rw [hdisj_Lx_W.eq_bot, finrank_bot, add_zero, hLx_dim, hW_dim] at hsum
    rw [hLx_dim, Fintype.card_fin] at hdual
    omega
  let bW : Module.Basis (Fin (n - 2)) F W := Module.finBasisOfFinrankEq F W hW_dim
  let MW : Matrix (Fin (n - 2)) (Fin (n - 2)) F := gramOfBasis bW
  have hMW_symm : MWᵀ = MW := transpose_gramOfBasis bW
  let eW : W ≃ₗ[F] (Fin (n - 2) → F) := bW.equivFun
  have hhull_sup_iff : ∀ U : Submodule F W,
      let U' := U.map W.subtype
      ((Lx ⊔ U') ⊓ (Lx ⊔ U').euclideanDual = Lx) ↔ IsMLCD MW (U.map eW.toLinearMap) := by
    intro U
    dsimp only
    let U' := U.map W.subtype
    have hU'W : U' ≤ W := Submodule.map_subtype_le W U
    have hLx_le_dual : Lx ≤ (Lx ⊔ U').euclideanDual := by
      intro a ha
      rw [Submodule.mem_euclideanDual]
      intro y hy
      have hyD : y ∈ Lx.euclideanDual := hLxDual_eq ▸ sup_le_sup_left hU'W Lx hy
      rw [dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp hyD a ha
    rw [isMLCD_iff_mHull_eq_bot, Submodule.eq_bot_iff]
    constructor
    · intro hhull z hzHull
      rw [mem_mHull_iff] at hzHull
      obtain ⟨⟨w, hwU, rfl⟩, hzOrth⟩ := hzHull
      have hwC : (w : Fin n → F) ∈ Lx ⊔ U' :=
        Submodule.mem_sup_right (Submodule.mem_map_of_mem hwU)
      have hwDual : (w : Fin n → F) ∈ (Lx ⊔ U').euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro y hy
        rw [Submodule.mem_sup] at hy
        obtain ⟨l, hl, u₂, ⟨w₂, hw₂U, rfl⟩, rfl⟩ := hy
        have hl0 : l ⬝ᵥ (w : Fin n → F) = 0 :=
          Submodule.mem_euclideanDual.mp (hW_le_LxDual w.2) l hl
        have hu0 : (w₂ : Fin n → F) ⬝ᵥ (w : Fin n → F) = 0 := by
          rw [dotProduct_eq_gramOfBasis bW]
          exact hzOrth (eW w₂) (Submodule.mem_map_of_mem hw₂U)
        dsimp only [Submodule.coe_subtype]
        rw [add_dotProduct, hl0, hu0, add_zero]
      have hwLx : (w : Fin n → F) ∈ Lx := hhull ▸ ⟨hwC, hwDual⟩
      have hw0 : (w : Fin n → F) = 0 :=
        (Submodule.mem_bot F).mp (hdisj_Lx_W.le_bot ⟨hwLx, w.2⟩)
      have hw0' : w = 0 := Subtype.ext hw0
      simp [hw0']
    · intro hMLCD
      apply le_antisymm
      · intro z ⟨hzC, hzDual⟩
        obtain ⟨l, hl, u, ⟨w, hwU, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hzC
        have hlDual : l ∈ (Lx ⊔ U').euclideanDual := hLx_le_dual hl
        have hwDual : (w : Fin n → F) ∈ (Lx ⊔ U').euclideanDual := by
          have hsub := (Lx ⊔ U').euclideanDual.sub_mem hzDual hlDual
          simpa using hsub
        have hew_hull : eW w ∈ mHull MW (U.map eW.toLinearMap) := by
          rw [mem_mHull_iff]
          refine ⟨Submodule.mem_map_of_mem hwU, ?_⟩
          rintro _ ⟨w₂, hw₂U, rfl⟩
          change eW w₂ ⬝ᵥ (MW *ᵥ eW w) = 0
          rw [← dotProduct_eq_gramOfBasis bW]
          exact Submodule.mem_euclideanDual.mp hwDual (w₂ : Fin n → F)
            (Submodule.mem_sup_right (Submodule.mem_map_of_mem hw₂U))
        have hew0 : eW w = 0 := hMLCD (eW w) hew_hull
        have hw0 : w = 0 := eW.injective (hew0.trans (map_zero eW).symm)
        simpa [hw0] using hl
      · exact le_inf le_sup_left hLx_le_dual
  have hbij : {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C ⊓ C.euclideanDual = Lx} ≃
      {D : LinearCode F (Fin (n - 2)) // Module.finrank F D = k - 1 ∧ IsMLCD MW D} :=
    { toFun := fun ⟨C, hCdim, hhull⟩ =>
        have hLxC : Lx ≤ C := hhull ▸ inf_le_left
        have hCLxDual : C ≤ Lx ⊔ W := by
          rw [hLxDual_eq]
          intro c hc
          rw [Submodule.mem_euclideanDual]
          intro y hy
          have hyD : y ∈ C.euclideanDual := (hhull ▸ inf_le_right) hy
          rw [dotProduct_comm]
          exact Submodule.mem_euclideanDual.mp hyD c hc
        let U : Submodule F W := (C ⊓ W).comap W.subtype
        have hUmap : U.map W.subtype = C ⊓ W := by
          rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
        have hCsup : Lx ⊔ U.map W.subtype = C := by
          rw [hUmap]
          calc
            Lx ⊔ (C ⊓ W) = Lx ⊔ (W ⊓ C) := by rw [inf_comm]
            _ = (Lx ⊔ W) ⊓ C := (sup_inf_assoc_of_le W hLxC).symm
            _ = C := inf_eq_right.mpr hCLxDual
        ⟨U.map eW.toLinearMap, by
          have hdisjU : Disjoint Lx (U.map W.subtype) :=
            hdisj_Lx_W.mono_right (Submodule.map_subtype_le W U)
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq Lx (U.map W.subtype)
          rw [hCsup, hdisjU.eq_bot, finrank_bot, add_zero, hLx_dim,
            ← (Submodule.equivMapOfInjective _ W.injective_subtype U).finrank_eq, hCdim] at hsum
          rw [eW.finrank_map_eq]
          omega, (hhull_sup_iff U).mp (hCsup.symm ▸ hhull)⟩
      invFun := fun ⟨D, hDdim, hDLCD⟩ =>
        let U : Submodule F W := D.map eW.symm.toLinearMap
        have hU_eW : U.map eW.toLinearMap = D := by ext z; simp [U]
        let U' := U.map W.subtype
        ⟨Lx ⊔ U', by
          have hdisjU : Disjoint Lx U' := hdisj_Lx_W.mono_right (Submodule.map_subtype_le W U)
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq Lx U'
          rw [hdisjU.eq_bot, finrank_bot, add_zero, hLx_dim,
            ← (Submodule.equivMapOfInjective _ W.injective_subtype U).finrank_eq] at hsum
          have hUdim : Module.finrank F U = k - 1 := (eW.symm.finrank_map_eq D).trans hDdim
          omega, (hhull_sup_iff U).mpr (hU_eW.symm ▸ hDLCD)⟩
      left_inv := fun ⟨C, _, hhull⟩ => by
        apply Subtype.ext
        dsimp only
        have hLxC : Lx ≤ C := hhull ▸ inf_le_left
        have hCLxDual : C ≤ Lx ⊔ W := by
          rw [hLxDual_eq]; intro c hc; rw [Submodule.mem_euclideanDual]; intro y hy
          rw [dotProduct_comm]
          exact Submodule.mem_euclideanDual.mp ((hhull ▸ inf_le_right) hy) c hc
        have hback : (((C ⊓ W).comap W.subtype).map eW.toLinearMap).map eW.symm.toLinearMap =
            (C ⊓ W).comap W.subtype := by ext w; simp
        rw [hback, Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
        calc
          Lx ⊔ (C ⊓ W) = Lx ⊔ (W ⊓ C) := by rw [inf_comm]
          _ = (Lx ⊔ W) ⊓ C := (sup_inf_assoc_of_le W hLxC).symm
          _ = C := inf_eq_right.mpr hCLxDual
      right_inv := fun ⟨D, _, _⟩ => by
        apply Subtype.ext
        dsimp only
        let U : Submodule F W := D.map eW.symm.toLinearMap
        have hU'W : U.map W.subtype ≤ W := Submodule.map_subtype_le W U
        have hinter : (Lx ⊔ U.map W.subtype) ⊓ W = U.map W.subtype := by
          calc
            (Lx ⊔ U.map W.subtype) ⊓ W = (U.map W.subtype ⊔ Lx) ⊓ W := by rw [sup_comm]
            _ = U.map W.subtype ⊔ (Lx ⊓ W) := sup_inf_assoc_of_le Lx hU'W
            _ = U.map W.subtype := by rw [hdisj_Lx_W.eq_bot, sup_bot_eq]
        rw [hinter, Submodule.comap_map_eq_of_injective W.injective_subtype U]
        ext z; simp [U] }
  have hcard1 : hullLineCodeCount (F ∙ x) k = mLCDCount MW (k - 1) := by
    rw [hullLineCodeCount_def, mLCDCount_def]
    exact Nat.card_congr hbij
  rw [hcard1]
  apply mLCDCount_eq_of_isCongruent
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hsub0 : MW = typeDiagMatrix 0 (-1 : F) := by ext i; exact Fin.elim0 i
    exact hsub0 ▸ isCongruent_refl MW
  · let bP : Module.Basis (Fin 2) F P :=
      Module.Basis.mk (v := fun i => ⟨![x, v] i, by fin_cases i <;> assumption⟩)
        (by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          exact Fintype.linearIndependent_iff.mp hli_xv c (by
            simpa [Fin.sum_univ_two] using congrArg Subtype.val hc))
        (by
          rintro ⟨z, hzP⟩ -
          rw [mem_span_range_iff_exists_fun] at hzP
          obtain ⟨c, rfl⟩ := hzP
          rw [mem_span_range_iff_exists_fun]
          refine ⟨c, Subtype.ext ?_⟩
          simp [Fin.sum_univ_two])
    have hgramP : gramOfBasis bP = hyperbolicPlaneMatrix F := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [gramOfBasis, bP, hyperbolicPlaneMatrix_apply, hxx]
      · simp [gramOfBasis, bP, hyperbolicPlaneMatrix_apply, hxv]
      · simp [gramOfBasis, bP, hyperbolicPlaneMatrix_apply, hvx]
      · simp [gramOfBasis, bP, hyperbolicPlaneMatrix_apply, hvv]
    have horthPW : ∀ a ∈ P, ∀ b ∈ W, a ⬝ᵥ b = 0 := fun a ha b hb =>
      Submodule.mem_euclideanDual.mp hb a ha
    obtain ⟨d, hd0, hdsq⟩ :=
      exists_sq_eq_det_gram_mul (by omega : 2 + (n - 2) = n) hcomplPW horthPW bP bW
    rw [hgramP, det_hyperbolicPlaneMatrix] at hdsq
    have hMW_det_ne : MW.det ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hdsq
      exact pow_ne_zero 2 hd0 hdsq
    have hMW_unit : IsUnit MW :=
      (Matrix.isUnit_iff_isUnit_det MW).mpr (isUnit_iff_ne_zero.mpr hMW_det_ne)
    have hm_ne : n - 2 ≠ 0 := by omega
    have hTD_det : (typeDiagMatrix (n - 2) (-1 : F)).det = -1 := by
      simp [det_typeDiagMatrix, hm_ne]
    have hTD_unit : IsUnit (typeDiagMatrix (n - 2) (-1 : F)) := by
      rw [Matrix.isUnit_iff_isUnit_det, hTD_det]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
    refine (isCongruent_iff_quadraticChar_det_eq hF hMW_symm hMW_unit
      (transpose_typeDiagMatrix (n - 2) (-1)) hTD_unit).mpr ?_
    rw [hTD_det]
    have hchi : quadraticChar F (d ^ 2) = quadraticChar F ((-1 : F) * MW.det) :=
      congrArg (quadraticChar F) hdsq
    rw [map_pow, quadraticChar_sq_one hd0, map_mul] at hchi
    have hneg1_ne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    calc
      quadraticChar F MW.det
        = quadraticChar F (-1 : F) ^ 2 * quadraticChar F MW.det := by
            rw [quadraticChar_sq_one hneg1_ne, one_mul]
      _ = quadraticChar F (-1 : F) * (quadraticChar F (-1 : F) * quadraticChar F MW.det) := by
            ring
      _ = quadraticChar F (-1 : F) := by rw [← hchi, mul_one]

end HullLineCounting

end Papers.arxiv_2605_23120
