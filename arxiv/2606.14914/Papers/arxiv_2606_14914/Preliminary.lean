module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay Dever, Eva G. Goedhart, Gregory S.
   Heilbrunn, Tony W. H. Wong, "Atoms in the Semigroup of Non-Negative Integer Matrices",
   arXiv:2606.14914, https://arxiv.org/abs/2606.14914. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14914.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminary Atomic Criteria, Balanced Factorizations, and Bookends

This module formalizes Sections 1 and 3 results from *Atoms in the Semigroup of Non-Negative
Integer Matrices* by Lindsay Dever, Eva G. Goedhart, Gregory S. Heilbrunn, and Tony W. H. Wong
(`arXiv:2606.14914`, under standard Lean axioms).

## Main declarations

- `theoremBaethAtoms_part1`, `theoremBaethAtoms_part2`, `theoremBaethAtoms_part3`: the
  first three families of atoms in `M2NatNz` from Baeth et al.
- `prop_balanced`: every factorization `X = A * B` of a doubly-balanced matrix has
  `RowBalanced A.1` and `ColBalanced B.1`.
- `lemma_no_zeroes`: every nontrivial factorization `X = A * B` of a doubly-balanced matrix
  with relatively prime adjacent entries has strictly positive entries in both `A` and `B`.
- `doublyBalanced_relPrime_of_irreducible_pos`, `prop_baeth_atoms`: characterization of atoms
  in `M2NatNz` with and without zero entries.
- `not_isUnit_prod_of_forall_irreducible`, `cor_bookends`: in any atomic factorization of a
  factorable doubly-balanced matrix with relatively prime adjacent entries, the length is at
  least `2` and the first and last atoms have strictly positive entries, are doubly-balanced,
  and have relatively prime adjacent entries.

## Source correspondence

- Section 1 (Theorem 1.1 parts (1)–(3), `Atoms_in_Matrix_Semigroups.tex:92-98`):
  `theoremBaethAtoms_part1`, `theoremBaethAtoms_part2`, `theoremBaethAtoms_part3`.
- Section 3 (Proposition 3.1, Proposition 3.2, Lemma 3.3, Corollary 3.4,
  `Atoms_in_Matrix_Semigroups.tex:186-239`): `prop_baeth_atoms`,
  `doublyBalanced_relPrime_of_irreducible_pos`, `prop_balanced`, `lemma_no_zeroes`, `cor_bookends`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Helper Lemmas for Units, Transposes, and Positivity -/

/-- `transposeM2 A` is a unit in `M2NatNz` if and only if `A` is a unit. -/
theorem isUnit_transposeM2_iff (A : M2NatNz) : IsUnit (transposeM2 A) ↔ IsUnit A := by
  rw [isUnit_m2NatNz_iff, isUnit_m2NatNz_iff]
  constructor
  · rintro (h1 | hJ)
    · left
      calc A = transposeM2 (transposeM2 A) := (transposeM2_transposeM2 A).symm
        _ = transposeM2 1 := by rw [h1]
        _ = 1 := transposeM2_one
    · right
      calc A = transposeM2 (transposeM2 A) := (transposeM2_transposeM2 A).symm
        _ = transposeM2 exchangeMatrix := by rw [hJ]
        _ = exchangeMatrix := transposeM2_exchangeMatrix
  · rintro (rfl | rfl)
    · left; exact transposeM2_one
    · right; exact transposeM2_exchangeMatrix

/-- A matrix in `M2NatNz` with an entry at least `2` is not a unit. -/
theorem not_isUnit_of_two_le {A : M2NatNz} {i j : Fin 2} (h : 2 ≤ A.1 i j) : ¬IsUnit A := by
  rw [isUnit_m2NatNz_iff]
  rintro (rfl | rfl)
  · fin_cases i <;> fin_cases j <;> simp at h
  · fin_cases i <;> fin_cases j <;> simp at h

private theorem not_isUnit_of_row0_pos_10_pos {A : M2NatNz}
    (h00 : 0 < A.1 0 0) (h01 : 0 < A.1 0 1) : ¬IsUnit A := by
  rw [isUnit_m2NatNz_iff]
  rintro (h1 | hJ)
  · have : A.1 0 1 = 0 := by simpa using congrArg (fun M : M2NatNz => M.1 0 1) h1
    omega
  · have : A.1 0 0 = 0 := by simpa using congrArg (fun M : M2NatNz => M.1 0 0) hJ
    omega

private theorem not_isUnit_of_row1_pos {A : M2NatNz}
    (h10 : 0 < A.1 1 0) (h11 : 0 < A.1 1 1) : ¬IsUnit A := by
  rw [isUnit_m2NatNz_iff]
  rintro (h1 | hJ)
  · have : A.1 1 0 = 0 := by simpa using congrArg (fun M : M2NatNz => M.1 1 0) h1
    omega
  · have : A.1 1 1 = 0 := by simpa using congrArg (fun M : M2NatNz => M.1 1 1) hJ
    omega

/-- A matrix in `M2NatNz` with all entries strictly positive is not a unit. -/
theorem not_isUnit_of_all_pos {A : M2NatNz} (h : ∀ i j, 0 < A.1 i j) : ¬IsUnit A :=
  not_isUnit_of_row0_pos_10_pos (h 0 0) (h 0 1)

private theorem exchange_mul_00 (X : M2NatNz) : (exchangeMatrix * X).1 0 0 = X.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_01 (X : M2NatNz) : (exchangeMatrix * X).1 0 1 = X.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_10 (X : M2NatNz) : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_11 (X : M2NatNz) : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_00 (X : M2NatNz) : (X * exchangeMatrix).1 0 0 = X.1 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_01 (X : M2NatNz) : (X * exchangeMatrix).1 0 1 = X.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_10 (X : M2NatNz) : (X * exchangeMatrix).1 1 0 = X.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_11 (X : M2NatNz) : (X * exchangeMatrix).1 1 1 = X.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Baeth et al. Atoms: Parts 1 and 2 -/

private theorem irreducible_mk2_1_1_1_0 : Irreducible (mk2 1 1 1 0 (by decide)) := by
  rw [irreducible_iff]
  refine ⟨not_isUnit_of_row0_pos_10_pos (by decide) (by decide), ?_⟩
  intro A B hmul
  have h00 : A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 = 1 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 0) hmul.symm
  have h01 : A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 = 1 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 1) hmul.symm
  have h10 : A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 = 1 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 0) hmul.symm
  have h11 : A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 = 0 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 1) hmul.symm
  have hcf : A.1 1 0 = 0 ∨ B.1 0 1 = 0 := Nat.mul_eq_zero.mp (by omega)
  have hdh : A.1 1 1 = 0 ∨ B.1 1 1 = 0 := Nat.mul_eq_zero.mp (by omega)
  rcases hcf with hc0 | hf0 <;> rcases hdh with hd0 | hh0
  · simp [hc0, hd0] at h10
  · have hdg : A.1 1 1 * B.1 1 0 = 1 := by simpa [hc0] using h10
    have haf : A.1 0 0 * B.1 0 1 = 1 := by simpa [hh0] using h01
    obtain ⟨hd1, hg1⟩ := _root_.mul_eq_one.mp hdg
    obtain ⟨ha1, hf1⟩ := _root_.mul_eq_one.mp haf
    have heb : B.1 0 0 + A.1 0 1 = 1 := by simpa [ha1, hg1] using h00
    rcases (by omega : (B.1 0 0 = 1 ∧ A.1 0 1 = 0) ∨ (B.1 0 0 = 0 ∧ A.1 0 1 = 1)) with
      ⟨he1, hb0⟩ | ⟨he0, hb1⟩
    · left
      have hA1 : A = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]
      rw [hA1]; exact isUnit_one
    · right
      have hBJ : B = exchangeMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [he0, hf1, hg1, hh0]
      rw [hBJ]; exact isUnit_exchangeMatrix
  · have hce : A.1 1 0 * B.1 0 0 = 1 := by simpa [hd0] using h10
    have hbh : A.1 0 1 * B.1 1 1 = 1 := by simpa [hf0] using h01
    obtain ⟨hc1, he1⟩ := _root_.mul_eq_one.mp hce
    obtain ⟨hb1, hh1⟩ := _root_.mul_eq_one.mp hbh
    have hag : A.1 0 0 + B.1 1 0 = 1 := by simpa [he1, hb1] using h00
    rcases (by omega : (A.1 0 0 = 1 ∧ B.1 1 0 = 0) ∨ (A.1 0 0 = 0 ∧ B.1 1 0 = 1)) with
      ⟨ha1, hg0⟩ | ⟨ha0, hg1⟩
    · right
      have hB1 : B = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [he1, hf0, hg0, hh1]
      rw [hB1]; exact isUnit_one
    · left
      have hAJ : A = exchangeMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb1, hc1, hd0]
      rw [hAJ]; exact isUnit_exchangeMatrix
  · simp [hf0, hh0] at h01

/-- The four `0`-`1` matrices with a single zero entry are irreducible in `M2NatNz`. -/
theorem theoremBaethAtoms_part1 :
    Irreducible (mk2 1 1 1 0 (by decide)) ∧
      Irreducible (mk2 1 1 0 1 (by decide)) ∧
      Irreducible (mk2 1 0 1 1 (by decide)) ∧
      Irreducible (mk2 0 1 1 1 (by decide)) := by
  have h1 := irreducible_mk2_1_1_1_0
  have h2_eq : mk2 1 1 0 1 (by decide) = mk2 1 1 1 0 (by decide) * exchangeMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3_eq : mk2 1 0 1 1 (by decide) = exchangeMatrix * mk2 1 1 1 0 (by decide) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h4_eq : mk2 0 1 1 1 (by decide) =
      exchangeMatrix * mk2 1 1 1 0 (by decide) * exchangeMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inl h2_eq)))).mp h1
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inl h3_eq))).mp h1
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inr h4_eq)))).mp h1

private theorem irreducible_mk2_p_0_0_1 {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (mk2 p 0 0 1 (by simp [hp.ne_zero])) := by
  rw [irreducible_iff]
  refine ⟨not_isUnit_of_two_le (i := 0) (j := 0) (by simpa using hp.two_le), ?_⟩
  intro A B hmul
  have h00 : A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 = p := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 0) hmul.symm
  have h01 : A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 = 0 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 1) hmul.symm
  have h10 : A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 = 0 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 0) hmul.symm
  have h11 : A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 = 1 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 1) hmul.symm
  rcases (by omega :
      (A.1 1 0 * B.1 0 1 = 1 ∧ A.1 1 1 * B.1 1 1 = 0) ∨
        (A.1 1 0 * B.1 0 1 = 0 ∧ A.1 1 1 * B.1 1 1 = 1)) with
    ⟨hcf, _⟩ | ⟨_, hdh⟩
  · obtain ⟨hc1, hf1⟩ := _root_.mul_eq_one.mp hcf
    have ha0 : A.1 0 0 = 0 := by
      have : A.1 0 0 + A.1 0 1 * B.1 1 1 = 0 := by simpa [hf1] using h01
      omega
    have he0 : B.1 0 0 = 0 := by
      have : B.1 0 0 + A.1 1 1 * B.1 1 0 = 0 := by simpa [hc1] using h10
      omega
    have hdetA : (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 ≠ 0 := A.2
    have hb_ne : A.1 0 1 ≠ 0 := by
      intro hb0
      simp [ha0, hb0] at hdetA
    have hdetB : (B.1 0 0 : ℤ) * B.1 1 1 - (B.1 0 1 : ℤ) * B.1 1 0 ≠ 0 := B.2
    have hg_ne : B.1 1 0 ≠ 0 := by
      intro hg0
      simp [he0, hg0] at hdetB
    have hh0 : B.1 1 1 = 0 := by
      have hbh : A.1 0 1 * B.1 1 1 = 0 := by simpa [ha0] using h01
      exact (Nat.mul_eq_zero.mp hbh).resolve_left hb_ne
    have hd0 : A.1 1 1 = 0 := by
      have hdg : A.1 1 1 * B.1 1 0 = 0 := by simpa [he0] using h10
      exact (Nat.mul_eq_zero.mp hdg).resolve_right hg_ne
    have hbg : A.1 0 1 * B.1 1 0 = p := by simpa [ha0, he0] using h00
    rcases hp.eq_one_or_self_of_dvd (A.1 0 1) ⟨B.1 1 0, hbg.symm⟩ with hb1 | hbp
    · left
      have hAJ : A = exchangeMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb1, hc1, hd0]
      rw [hAJ]; exact isUnit_exchangeMatrix
    · right
      have hg1 : B.1 1 0 = 1 := by
        have hp' : p * B.1 1 0 = p * 1 := by simpa [hbp] using hbg
        exact Nat.eq_of_mul_eq_mul_left hp.pos hp'
      have hBJ : B = exchangeMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [he0, hf1, hg1, hh0]
      rw [hBJ]; exact isUnit_exchangeMatrix
  · obtain ⟨hd1, hh1⟩ := _root_.mul_eq_one.mp hdh
    have hb0 : A.1 0 1 = 0 := by
      have : A.1 0 0 * B.1 0 1 + A.1 0 1 = 0 := by simpa [hh1] using h01
      omega
    have hg0 : B.1 1 0 = 0 := by
      have : A.1 1 0 * B.1 0 0 + B.1 1 0 = 0 := by simpa [hd1] using h10
      omega
    have hdetA : (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 ≠ 0 := A.2
    have ha_ne : A.1 0 0 ≠ 0 := by
      intro ha0
      simp [ha0, hb0] at hdetA
    have hdetB : (B.1 0 0 : ℤ) * B.1 1 1 - (B.1 0 1 : ℤ) * B.1 1 0 ≠ 0 := B.2
    have he_ne : B.1 0 0 ≠ 0 := by
      intro he0
      simp [he0, hg0] at hdetB
    have hf0 : B.1 0 1 = 0 := by
      have haf : A.1 0 0 * B.1 0 1 = 0 := by simpa [hb0] using h01
      exact (Nat.mul_eq_zero.mp haf).resolve_left ha_ne
    have hc0 : A.1 1 0 = 0 := by
      have hce : A.1 1 0 * B.1 0 0 = 0 := by simpa [hg0] using h10
      exact (Nat.mul_eq_zero.mp hce).resolve_right he_ne
    have hae : A.1 0 0 * B.1 0 0 = p := by simpa [hb0, hg0] using h00
    rcases hp.eq_one_or_self_of_dvd (A.1 0 0) ⟨B.1 0 0, hae.symm⟩ with ha1 | hap
    · left
      have hA1 : A = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]
      rw [hA1]; exact isUnit_one
    · right
      have he1 : B.1 0 0 = 1 := by
        have hp' : p * B.1 0 0 = p * 1 := by simpa [hap] using hae
        exact Nat.eq_of_mul_eq_mul_left hp.pos hp'
      have hB1 : B = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [he1, hf0, hg0, hh1]
      rw [hB1]; exact isUnit_one

/-- For every prime `p`, the four matrices with entries `p, 1, 0, 0` (up to unit associates)
are irreducible in `M2NatNz`. -/
theorem theoremBaethAtoms_part2 {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (mk2 p 0 0 1 (by simp [hp.ne_zero])) ∧
      Irreducible (mk2 0 p 1 0 (by simp [hp.ne_zero])) ∧
      Irreducible (mk2 0 1 p 0 (by simp [hp.ne_zero])) ∧
      Irreducible (mk2 1 0 0 p (by simp [hp.ne_zero])) := by
  have h1 := irreducible_mk2_p_0_0_1 hp
  have h2_eq : mk2 0 p 1 0 (by simp [hp.ne_zero]) =
      mk2 p 0 0 1 (by simp [hp.ne_zero]) * exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h3_eq : mk2 0 1 p 0 (by simp [hp.ne_zero]) =
      exchangeMatrix * mk2 p 0 0 1 (by simp [hp.ne_zero]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h4_eq : mk2 1 0 0 p (by simp [hp.ne_zero]) =
      exchangeMatrix * mk2 p 0 0 1 (by simp [hp.ne_zero]) * exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inl h2_eq)))).mp h1
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inl h3_eq))).mp h1
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inr h4_eq)))).mp h1

/-! ### Balanced Factors and Zero-Free Factorizations -/

private theorem colBalanced_iff_rowBalanced_transpose (A : M2NatNz) :
    ColBalanced A.1 ↔ RowBalanced (transposeM2 A).1 := by
  rw [colBalanced_iff_lt, rowBalanced_iff_lt]
  simp [coe_transposeM2]

private theorem rowBalanced_left_of_mul {A B : M2NatNz} (h : RowBalanced (A * B).1) :
    RowBalanced A.1 := by
  rw [rowBalanced_iff_lt] at h ⊢
  by_contra hnot
  have hle : (A.1 1 0 ≤ A.1 0 0 ∧ A.1 1 1 ≤ A.1 0 1) ∨
      (A.1 0 0 ≤ A.1 1 0 ∧ A.1 0 1 ≤ A.1 1 1) := by omega
  have h00 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (A * B).1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hle with ⟨hA0, hA1⟩ | ⟨hA0, hA1⟩ <;>
    rcases h with ⟨hAB0, hAB1⟩ | ⟨hAB0, hAB1⟩ <;> nlinarith

/-- In any factorization `X = A * B` of a doubly-balanced matrix `X`, the left factor `A` is
row-balanced and the right factor `B` is column-balanced. -/
theorem prop_balanced {X A B : M2NatNz} (hX : DoublyBalanced X.1) (h : X = A * B) :
    RowBalanced A.1 ∧ ColBalanced B.1 := by
  subst h
  refine ⟨rowBalanced_left_of_mul hX.1, ?_⟩
  rw [colBalanced_iff_rowBalanced_transpose]
  apply rowBalanced_left_of_mul (B := transposeM2 A)
  rw [← transposeM2_mul]
  exact ((doublyBalanced_transpose (A * B).1).mpr hX).1

private theorem pos_00_of_doublyBalanced_relPrime {X A B : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    (h : X = A * B) (hAu : ¬IsUnit A) : 0 < A.1 0 0 := by
  by_contra ha0
  have ha0' : A.1 0 0 = 0 := by omega
  have hdetA : (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 ≠ 0 := A.2
  have hb_ne : A.1 0 1 ≠ 0 := by
    intro hb0
    simp [ha0', hb0] at hdetA
  have h00 : X.1 0 0 = A.1 0 1 * B.1 1 0 := by
    have := congrArg (fun M : M2NatNz => M.1 0 0) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha0'] using this
  have h01 : X.1 0 1 = A.1 0 1 * B.1 1 1 := by
    have := congrArg (fun M : M2NatNz => M.1 0 1) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha0'] using this
  have hb1 : A.1 0 1 = 1 := by
    have hdvd : A.1 0 1 ∣ Nat.gcd (X.1 0 0) (X.1 0 1) :=
      Nat.dvd_gcd ⟨B.1 1 0, h00⟩ ⟨B.1 1 1, h01⟩
    have hgcd : Nat.gcd (X.1 0 0) (X.1 0 1) = 1 := hrp.1
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hrb : RowBalanced A.1 := (prop_balanced hdb h).1
  have hd0 : A.1 1 1 = 0 := by
    by_contra hd_ne
    apply hrb.2
    exact ⟨by omega, by omega⟩
  have h10 : X.1 1 0 = A.1 1 0 * B.1 0 0 := by
    have := congrArg (fun M : M2NatNz => M.1 1 0) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd0] using this
  have h11 : X.1 1 1 = A.1 1 0 * B.1 0 1 := by
    have := congrArg (fun M : M2NatNz => M.1 1 1) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd0] using this
  have hc1 : A.1 1 0 = 1 := by
    have hdvd : A.1 1 0 ∣ Nat.gcd (X.1 1 0) (X.1 1 1) :=
      Nat.dvd_gcd ⟨B.1 0 0, h10⟩ ⟨B.1 0 1, h11⟩
    have hgcd : Nat.gcd (X.1 1 0) (X.1 1 1) = 1 := hrp.2.1
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hAJ : A = exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0', hb1, hc1, hd0]
  exact hAu (hAJ ▸ isUnit_exchangeMatrix)

private theorem all_pos_left_of_doublyBalanced_relPrime {X A B : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    (h : X = A * B) (hAu : ¬IsUnit A) : ∀ i j, 0 < A.1 i j := by
  have hAu_J : ¬IsUnit (A * exchangeMatrix) := by
    rw [isUnit_mul_iff]
    exact fun h' => hAu h'.1
  have hJ_Au : ¬IsUnit (exchangeMatrix * A) := by
    rw [isUnit_mul_iff]
    exact fun h' => hAu h'.2
  have hJ_Au_J : ¬IsUnit (exchangeMatrix * A * exchangeMatrix) := by
    rw [isUnit_mul_iff, isUnit_mul_iff]
    exact fun h' => hAu h'.1.2
  have hJX_assoc : IsAssociate X (exchangeMatrix * X) := Or.inr (Or.inl rfl)
  have hJX_db : DoublyBalanced (exchangeMatrix * X).1 :=
    (hJX_assoc.doublyBalanced_iff).mp hdb
  have hJX_rp : RelPrimeAdjacent (exchangeMatrix * X).1 :=
    (hJX_assoc.relPrimeAdjacent_iff).mp hrp
  intro i j
  fin_cases i <;> fin_cases j
  · exact pos_00_of_doublyBalanced_relPrime hdb hrp h hAu
  · have h_eq : X = (A * exchangeMatrix) * (exchangeMatrix * B) := by
      calc X = A * B := h
        _ = A * (1 * B) := by simp
        _ = A * ((exchangeMatrix * exchangeMatrix) * B) := by rw [exchangeMatrix_sq]
        _ = (A * exchangeMatrix) * (exchangeMatrix * B) := by simp only [mul_assoc]
    have hpos := pos_00_of_doublyBalanced_relPrime hdb hrp h_eq hAu_J
    rwa [mul_exchange_00] at hpos
  · have h_eq : exchangeMatrix * X = (exchangeMatrix * A) * B := by
      rw [h, mul_assoc]
    have hpos := pos_00_of_doublyBalanced_relPrime hJX_db hJX_rp h_eq hJ_Au
    rwa [exchange_mul_00] at hpos
  · have h_eq :
        exchangeMatrix * X = (exchangeMatrix * A * exchangeMatrix) * (exchangeMatrix * B) := by
      calc exchangeMatrix * X = (exchangeMatrix * A) * B := by rw [h, mul_assoc]
        _ = (exchangeMatrix * A) * (1 * B) := by simp
        _ = (exchangeMatrix * A) * ((exchangeMatrix * exchangeMatrix) * B) := by
            rw [exchangeMatrix_sq]
        _ = (exchangeMatrix * A * exchangeMatrix) * (exchangeMatrix * B) := by
            simp only [mul_assoc]
    have hpos := pos_00_of_doublyBalanced_relPrime hJX_db hJX_rp h_eq hJ_Au_J
    rwa [mul_exchange_00, exchange_mul_01] at hpos

/-- In any nontrivial factorization `X = A * B` of a doubly-balanced matrix `X` with
relatively prime adjacent entries, both factors `A` and `B` have strictly positive entries. -/
theorem lemma_no_zeroes {X A B : M2NatNz} (hdb : DoublyBalanced X.1)
    (hrp : RelPrimeAdjacent X.1) (h : X = A * B) (hAu : ¬IsUnit A) (hBu : ¬IsUnit B) :
    (∀ i j, 0 < A.1 i j) ∧ (∀ i j, 0 < B.1 i j) := by
  refine ⟨all_pos_left_of_doublyBalanced_relPrime hdb hrp h hAu, ?_⟩
  have ht_db : DoublyBalanced (transposeM2 X).1 :=
    (doublyBalanced_transpose X.1).mpr hdb
  have ht_rp : RelPrimeAdjacent (transposeM2 X).1 :=
    (relPrimeAdjacent_transpose X.1).mpr hrp
  have ht_eq : transposeM2 X = transposeM2 B * transposeM2 A := by
    rw [h, transposeM2_mul]
  have ht_Bu : ¬IsUnit (transposeM2 B) := by
    rwa [isUnit_transposeM2_iff]
  have ht_pos := all_pos_left_of_doublyBalanced_relPrime ht_db ht_rp ht_eq ht_Bu
  intro i j
  simpa [coe_transposeM2, Matrix.transpose_apply] using ht_pos j i

/-! ### Lower Bound on Entries of Factorable Balanced Matrices and Part 3 Atoms -/

private theorem four_le_00_of_doublyBalanced_relPrime_mul {X A B : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    (h : X = A * B) (hAu : ¬IsUnit A) (hBu : ¬IsUnit B) : 4 ≤ X.1 0 0 := by
  obtain ⟨hArb, hBcb⟩ := prop_balanced hdb h
  obtain ⟨hApos, hBpos⟩ := lemma_no_zeroes hdb hrp h hAu hBu
  rw [rowBalanced_iff_lt] at hArb
  rw [colBalanced_iff_lt] at hBcb
  have hA_row0 : (2 ≤ A.1 0 1 ∧ 1 ≤ A.1 0 0) ∨ (2 ≤ A.1 0 0 ∧ 1 ≤ A.1 0 1) := by
    rcases hArb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by have := hApos 1 1; omega, hApos 0 0⟩
    · right; exact ⟨by have := hApos 1 0; omega, hApos 0 1⟩
  have hB_col0 : (2 ≤ B.1 1 0 ∧ 1 ≤ B.1 0 0) ∨ (2 ≤ B.1 0 0 ∧ 1 ≤ B.1 1 0) := by
    rcases hBcb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by have := hBpos 1 1; omega, hBpos 0 0⟩
    · right; exact ⟨by have := hBpos 0 1; omega, hBpos 1 0⟩
  have h00 : X.1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
    have := congrArg (fun M : M2NatNz => M.1 0 0) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using this
  rcases hA_row0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hB_col0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith

/-- Any matrix `mk2 w x y z` with `w ∈ {1, 2, 3}`, `Nat.Coprime (w * z) (x * y)`, and
`w ≤ z < x, y`, together with its three listed associates/transpose-associates, is irreducible
in `M2NatNz`. -/
theorem theoremBaethAtoms_part3 {w x y z : ℕ}
    (hw : w = 1 ∨ w = 2 ∨ w = 3) (hcop : Nat.Coprime (w * z) (x * y))
    (hwz : w ≤ z) (hzx : z < x) (hzy : z < y) :
    Irreducible (mk2 w x y z (by
      intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)) ∧
      Irreducible (mk2 x w z y (by
        intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)) ∧
      Irreducible (mk2 x z w y (by
        intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)) ∧
      Irreducible (mk2 z x y w (by
        intro h0; zify at hwz hzx hzy
        have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)) := by
  have hdet1 : (w : ℤ) * z - (x : ℤ) * y ≠ 0 := by
    intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith
  let M : M2NatNz := mk2 w x y z hdet1
  have hM_db : DoublyBalanced M.1 := by
    rw [doublyBalanced_iff_lt]
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [M] <;> omega
  have hM_rp : RelPrimeAdjacent M.1 := by
    rw [relPrimeAdjacent_iff_coprime_mul]
    simpa [M, mul_comm] using hcop.symm
  have hM_nu : ¬IsUnit M := by
    apply not_isUnit_of_two_le (i := 0) (j := 1)
    simp [M]
    omega
  have hM_irr : Irreducible M := by
    rw [irreducible_iff]
    refine ⟨hM_nu, fun A B hmul => ?_⟩
    by_contra hnu
    rw [not_or] at hnu
    have h4 : 4 ≤ M.1 0 0 :=
      four_le_00_of_doublyBalanced_relPrime_mul hM_db hM_rp hmul hnu.1 hnu.2
    have hM00 : M.1 0 0 = w := rfl
    omega
  have h2_eq : mk2 x w z y
      (by intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith) =
      M * exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j
    · change x = (M * exchangeMatrix).1 0 0; rw [mul_exchange_00]; rfl
    · change w = (M * exchangeMatrix).1 0 1; rw [mul_exchange_01]; rfl
    · change z = (M * exchangeMatrix).1 1 0; rw [mul_exchange_10]; rfl
    · change y = (M * exchangeMatrix).1 1 1; rw [mul_exchange_11]; rfl
  have ht_irr : Irreducible (transposeM2 M) := (irreducible_transposeM2_iff M).mpr hM_irr
  have h3_eq : mk2 x z w y
      (by intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith) =
      exchangeMatrix * transposeM2 M := by
    ext i j
    fin_cases i <;> fin_cases j
    · change x = (exchangeMatrix * transposeM2 M).1 0 0; rw [exchange_mul_00]; rfl
    · change z = (exchangeMatrix * transposeM2 M).1 0 1; rw [exchange_mul_01]; rfl
    · change w = (exchangeMatrix * transposeM2 M).1 1 0; rw [exchange_mul_10]; rfl
    · change y = (exchangeMatrix * transposeM2 M).1 1 1; rw [exchange_mul_11]; rfl
  have h4_eq : mk2 z x y w
      (by intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith) =
      exchangeMatrix * transposeM2 M * exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j
    · change z = (exchangeMatrix * transposeM2 M * exchangeMatrix).1 0 0
      rw [mul_exchange_00, exchange_mul_01]; rfl
    · change x = (exchangeMatrix * transposeM2 M * exchangeMatrix).1 0 1
      rw [mul_exchange_01, exchange_mul_00]; rfl
    · change y = (exchangeMatrix * transposeM2 M * exchangeMatrix).1 1 0
      rw [mul_exchange_10, exchange_mul_11]; rfl
    · change w = (exchangeMatrix * transposeM2 M * exchangeMatrix).1 1 1
      rw [mul_exchange_11, exchange_mul_10]; rfl
  refine ⟨hM_irr, ?_, ?_, ?_⟩
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inl h2_eq)))).mp hM_irr
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inl h3_eq))).mp ht_irr
  · exact (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inr h4_eq)))).mp ht_irr

/-! ### Necessary Conditions for Irreducible Matrices -/

private theorem coprime_row0_of_irreducible_pos {X : M2NatNz}
    (hX : Irreducible X) (hpos : ∀ i j, 0 < X.1 i j) : Nat.Coprime (X.1 0 0) (X.1 0 1) := by
  by_contra hnc
  set d := Nat.gcd (X.1 0 0) (X.1 0 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (hpos 0 0)
  have hd_ne1 : d ≠ 1 := hnc
  have hd2 : 2 ≤ d := by omega
  have hd0 : d ∣ X.1 0 0 := Nat.gcd_dvd_left _ _
  have hd1 : d ∣ X.1 0 1 := Nat.gcd_dvd_right _ _
  set q0 := X.1 0 0 / d
  set q1 := X.1 0 1 / d
  have hmul0 : d * q0 = X.1 0 0 := Nat.mul_div_cancel' hd0
  have hmul1 : d * q1 = X.1 0 1 := Nat.mul_div_cancel' hd1
  have hdetA : (d : ℤ) * 1 - (0 : ℤ) * 0 ≠ 0 := by omega
  have hdetB : (q0 : ℤ) * X.1 1 1 - (q1 : ℤ) * X.1 1 0 ≠ 0 := by
    intro h0
    apply X.2
    have hXdet : (X.1 0 0 : ℤ) * X.1 1 1 - (X.1 0 1 : ℤ) * X.1 1 0 =
        (d : ℤ) * ((q0 : ℤ) * X.1 1 1 - (q1 : ℤ) * X.1 1 0) := by
      have h0z : (X.1 0 0 : ℤ) = d * q0 := by exact_mod_cast hmul0.symm
      have h1z : (X.1 0 1 : ℤ) = d * q1 := by exact_mod_cast hmul1.symm
      rw [h0z, h1z]
      ring
    rw [intDet_def, hXdet, h0, mul_zero]
  let A : M2NatNz := mk2 d 0 0 1 hdetA
  let B : M2NatNz := mk2 q0 q1 (X.1 1 0) (X.1 1 1) hdetB
  have hX_eq : X = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, hmul0, hmul1]
  have hAu : ¬IsUnit A := not_isUnit_of_two_le (i := 0) (j := 0) (by simpa [A] using hd2)
  have hBu : ¬IsUnit B :=
    not_isUnit_of_row1_pos (by simpa [B] using hpos 1 0) (by simpa [B] using hpos 1 1)
  rcases hX.isUnit_or_isUnit hX_eq with h | h
  · exact hAu h
  · exact hBu h

private theorem not_rowDominant0_of_irreducible_pos {X : M2NatNz}
    (hX : Irreducible X) (hpos : ∀ i j, 0 < X.1 i j) : ¬RowDominant0 X.1 := by
  intro hdom
  have hdom' := (rowDominant0_iff X.1).mp hdom
  set u := X.1 0 0 - X.1 1 0
  set v := X.1 0 1 - X.1 1 1
  have hu : u + X.1 1 0 = X.1 0 0 := Nat.sub_add_cancel hdom'.1
  have hv : v + X.1 1 1 = X.1 0 1 := Nat.sub_add_cancel hdom'.2
  have hdetB : (u : ℤ) * X.1 1 1 - (v : ℤ) * X.1 1 0 ≠ 0 := by
    intro h0
    apply X.2
    have huz : (X.1 0 0 : ℤ) = u + X.1 1 0 := by exact_mod_cast hu.symm
    have hvz : (X.1 0 1 : ℤ) = v + X.1 1 1 := by exact_mod_cast hv.symm
    have hcalc : (X.1 0 0 : ℤ) * X.1 1 1 - (X.1 0 1 : ℤ) * X.1 1 0 =
        (u : ℤ) * X.1 1 1 - (v : ℤ) * X.1 1 0 := by
      rw [huz, hvz]
      ring
    rw [intDet_def, hcalc, h0]
  let R : M2NatNz := mk2 1 1 0 1 (by decide)
  let B : M2NatNz := mk2 u v (X.1 1 0) (X.1 1 1) hdetB
  have hX_eq : X = R * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, B, hu, hv]
  have hRu : ¬IsUnit R :=
    not_isUnit_of_row0_pos_10_pos (by simp [R]) (by simp [R])
  have hBu : ¬IsUnit B :=
    not_isUnit_of_row1_pos (by simpa [B] using hpos 1 0) (by simpa [B] using hpos 1 1)
  rcases hX.isUnit_or_isUnit hX_eq with h | h
  · exact hRu h
  · exact hBu h

/-- Every irreducible matrix in `M2NatNz` with all entries strictly positive is doubly-balanced
and has relatively prime adjacent entries. -/
theorem doublyBalanced_relPrime_of_irreducible_pos {X : M2NatNz}
    (hX : Irreducible X) (hpos : ∀ i j, 0 < X.1 i j) :
    DoublyBalanced X.1 ∧ RelPrimeAdjacent X.1 := by
  have hJX_irr : Irreducible (exchangeMatrix * X) :=
    (IsAssociate.irreducible_iff (Or.inr (Or.inl rfl))).mp hX
  have hJX_pos : ∀ i j, 0 < (exchangeMatrix * X).1 i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · change 0 < (exchangeMatrix * X).1 0 0; rw [exchange_mul_00]; exact hpos 1 0
    · change 0 < (exchangeMatrix * X).1 0 1; rw [exchange_mul_01]; exact hpos 1 1
    · change 0 < (exchangeMatrix * X).1 1 0; rw [exchange_mul_10]; exact hpos 0 0
    · change 0 < (exchangeMatrix * X).1 1 1; rw [exchange_mul_11]; exact hpos 0 1
  have ht_irr : Irreducible (transposeM2 X) := (irreducible_transposeM2_iff X).mpr hX
  have ht_pos : ∀ i j, 0 < (transposeM2 X).1 i j := fun i j => hpos j i
  have hJt_irr : Irreducible (exchangeMatrix * transposeM2 X) :=
    (IsAssociate.irreducible_iff (Or.inr (Or.inl rfl))).mp ht_irr
  have hJt_pos : ∀ i j, 0 < (exchangeMatrix * transposeM2 X).1 i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · change 0 < (exchangeMatrix * transposeM2 X).1 0 0; rw [exchange_mul_00]; exact ht_pos 1 0
    · change 0 < (exchangeMatrix * transposeM2 X).1 0 1; rw [exchange_mul_01]; exact ht_pos 1 1
    · change 0 < (exchangeMatrix * transposeM2 X).1 1 0; rw [exchange_mul_10]; exact ht_pos 0 0
    · change 0 < (exchangeMatrix * transposeM2 X).1 1 1; rw [exchange_mul_11]; exact ht_pos 0 1
  have hrb : RowBalanced X.1 := by
    rw [rowBalanced_iff]
    refine ⟨not_rowDominant0_of_irreducible_pos hX hpos, ?_⟩
    intro h1
    have h1' := (rowDominant1_iff X.1).mp h1
    apply not_rowDominant0_of_irreducible_pos hJX_irr hJX_pos
    rw [rowDominant0_iff]
    exact ⟨by rw [exchange_mul_10, exchange_mul_00]; exact h1'.1,
      by rw [exchange_mul_11, exchange_mul_01]; exact h1'.2⟩
  have hcb : ColBalanced X.1 := by
    rw [colBalanced_iff_rowBalanced_transpose, rowBalanced_iff]
    refine ⟨not_rowDominant0_of_irreducible_pos ht_irr ht_pos, ?_⟩
    intro h1
    have h1' := (rowDominant1_iff (transposeM2 X).1).mp h1
    apply not_rowDominant0_of_irreducible_pos hJt_irr hJt_pos
    rw [rowDominant0_iff]
    exact ⟨by rw [exchange_mul_10, exchange_mul_00]; exact h1'.1,
      by rw [exchange_mul_11, exchange_mul_01]; exact h1'.2⟩
  refine ⟨(doublyBalanced_iff X.1).mpr ⟨hrb, hcb⟩, ?_⟩
  rw [relPrimeAdjacent_def]
  have hc0 : Nat.Coprime (X.1 0 0) (X.1 0 1) := coprime_row0_of_irreducible_pos hX hpos
  have hc1 : Nat.Coprime (X.1 1 0) (X.1 1 1) := by
    have h := coprime_row0_of_irreducible_pos hJX_irr hJX_pos
    rwa [exchange_mul_00, exchange_mul_01] at h
  have hc2 : Nat.Coprime (X.1 0 0) (X.1 1 0) := by
    have h := coprime_row0_of_irreducible_pos ht_irr ht_pos
    simpa [coe_transposeM2] using h
  have hc3 : Nat.Coprime (X.1 0 1) (X.1 1 1) := by
    have h := coprime_row0_of_irreducible_pos hJt_irr hJt_pos
    rwa [exchange_mul_00, exchange_mul_01, coe_transposeM2] at h
  exact ⟨hc0, hc1, hc2, hc3⟩

private theorem exists_associate_ordered_of_doublyBalanced {X : M2NatNz}
    (hdb : DoublyBalanced X.1) :
    ∃ Y : M2NatNz, IsAssociate X Y ∧ Y.1 0 0 ≤ Y.1 1 1 ∧
      Y.1 1 1 < Y.1 0 1 ∧ Y.1 1 1 < Y.1 1 0 := by
  have hlt := (doublyBalanced_iff_lt X.1).mp hdb
  have hZ : ∃ Z : M2NatNz, IsAssociate X Z ∧
      Z.1 0 0 < Z.1 0 1 ∧ Z.1 0 0 < Z.1 1 0 ∧
      Z.1 1 1 < Z.1 0 1 ∧ Z.1 1 1 < Z.1 1 0 := by
    rcases hlt with h1 | h2
    · exact ⟨X, IsAssociate.refl X, h1⟩
    · refine ⟨X * exchangeMatrix, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [mul_exchange_00, mul_exchange_01, mul_exchange_10, mul_exchange_11]
      exact ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2⟩
  rcases hZ with ⟨Z, hXZ, h01, h10, h11_01, h11_10⟩
  by_cases hle : Z.1 0 0 ≤ Z.1 1 1
  · exact ⟨Z, hXZ, hle, h11_01, h11_10⟩
  · refine ⟨exchangeMatrix * Z * exchangeMatrix,
      hXZ.trans (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_, ?_⟩
    · rw [mul_exchange_00, exchange_mul_01, mul_exchange_11, exchange_mul_10]
      omega
    · rw [mul_exchange_11, exchange_mul_10, mul_exchange_01, exchange_mul_00]
      exact h10
    · rw [mul_exchange_11, exchange_mul_10, mul_exchange_10, exchange_mul_11]
      exact h01

private theorem irreducible_zero11_classification {Y : M2NatNz}
    (hY : Irreducible Y) (h11 : Y.1 1 1 = 0) :
    Y = mk2 1 1 1 0 (by decide) ∨
      ∃ p : ℕ, ∃ hp : Nat.Prime p,
        Y = mk2 0 p 1 0 (by simp [hp.ne_zero]) ∨
          Y = mk2 0 1 p 0 (by simp [hp.ne_zero]) := by
  have hdetY : (Y.1 0 0 : ℤ) * Y.1 1 1 - (Y.1 0 1 : ℤ) * Y.1 1 0 ≠ 0 := Y.2
  have hb_ne : Y.1 0 1 ≠ 0 := by
    intro hb0
    simp [h11, hb0] at hdetY
  have hc_ne : Y.1 1 0 ≠ 0 := by
    intro hc0
    simp [h11, hc0] at hdetY
  by_cases ha0 : Y.1 0 0 = 0
  · let A : M2NatNz := mk2 (Y.1 0 1) 0 0 1 (by simp [hb_ne])
    let B : M2NatNz := mk2 0 1 (Y.1 1 0) 0 (by simp [hc_ne])
    have hY_eq : Y = A * B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, ha0, h11]
    rcases hY.isUnit_or_isUnit hY_eq with hAu | hBu
    · have hb1 : Y.1 0 1 = 1 := by
        rw [isUnit_m2NatNz_iff] at hAu
        rcases hAu with h1 | hJ
        · simpa [A] using congrArg (fun M : M2NatNz => M.1 0 0) h1
        · have h01 : A.1 0 1 = exchangeMatrix.1 0 1 :=
            congrArg (fun M : M2NatNz => M.1 0 1) hJ
          simp [A] at h01
      have hc_ne1 : Y.1 1 0 ≠ 1 := by
        intro hc1
        apply hY.not_isUnit
        have hYJ : Y = exchangeMatrix := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb1, hc1, h11]
        rw [hYJ]; exact isUnit_exchangeMatrix
      have hc_prime : Nat.Prime (Y.1 1 0) := by
        by_contra hnp
        have hc2 : 2 ≤ Y.1 1 0 := by omega
        obtain ⟨u, hu_dvd, hu2, huc⟩ := Nat.exists_dvd_of_not_prime2 hc2 hnp
        set v := Y.1 1 0 / u
        have huv : u * v = Y.1 1 0 := Nat.mul_div_cancel' hu_dvd
        have hv2 : 2 ≤ v := by
          by_contra hv_lt
          have hv_le1 : v ≤ 1 := Nat.le_of_not_lt hv_lt
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv_le1 with hv0 | hv1
          · simp [hv0] at huv; exact hc_ne huv.symm
          · rw [hv1, mul_one] at huv; exact huc.ne huv
        let C : M2NatNz := mk2 1 0 0 u (by omega)
        let D : M2NatNz := mk2 0 1 v 0 (by omega)
        have hY_fac : Y = C * D := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [C, D, ha0, hb1, h11, huv]
        have hCu : ¬IsUnit C :=
          not_isUnit_of_two_le (i := 1) (j := 1) (by simpa [C] using hu2)
        have hDu : ¬IsUnit D :=
          not_isUnit_of_two_le (i := 1) (j := 0) (by simpa [D] using hv2)
        rcases hY.isUnit_or_isUnit hY_fac with hC | hD
        · exact hCu hC
        · exact hDu hD
      right
      refine ⟨Y.1 1 0, hc_prime, Or.inr ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb1, h11]
    · have hc1 : Y.1 1 0 = 1 := by
        rw [isUnit_m2NatNz_iff] at hBu
        rcases hBu with h1 | hJ
        · have h10 : B.1 1 0 = (1 : M2NatNz).1 1 0 :=
            congrArg (fun M : M2NatNz => M.1 1 0) h1
          have h10' : Y.1 1 0 = 0 := by simpa [B] using h10
          exact absurd h10' hc_ne
        · simpa [B] using congrArg (fun M : M2NatNz => M.1 1 0) hJ
      have hb_ne1 : Y.1 0 1 ≠ 1 := by
        intro hb1
        apply hY.not_isUnit
        have hYJ : Y = exchangeMatrix := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb1, hc1, h11]
        rw [hYJ]; exact isUnit_exchangeMatrix
      have hb_prime : Nat.Prime (Y.1 0 1) := by
        by_contra hnp
        have hb2 : 2 ≤ Y.1 0 1 := by omega
        obtain ⟨u, hu_dvd, hu2, hub⟩ := Nat.exists_dvd_of_not_prime2 hb2 hnp
        set v := Y.1 0 1 / u
        have huv : u * v = Y.1 0 1 := Nat.mul_div_cancel' hu_dvd
        have hv2 : 2 ≤ v := by
          by_contra hv_lt
          have hv_le1 : v ≤ 1 := Nat.le_of_not_lt hv_lt
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv_le1 with hv0 | hv1
          · simp [hv0] at huv; exact hb_ne huv.symm
          · rw [hv1, mul_one] at huv; exact hub.ne huv
        let C : M2NatNz := mk2 u 0 0 1 (by omega)
        let D : M2NatNz := mk2 0 v 1 0 (by omega)
        have hY_fac : Y = C * D := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [C, D, ha0, hc1, h11, huv]
        have hCu : ¬IsUnit C :=
          not_isUnit_of_two_le (i := 0) (j := 0) (by simpa [C] using hu2)
        have hDu : ¬IsUnit D :=
          not_isUnit_of_two_le (i := 0) (j := 1) (by simpa [D] using hv2)
        rcases hY.isUnit_or_isUnit hY_fac with hC | hD
        · exact hCu hC
        · exact hDu hD
      right
      refine ⟨Y.1 0 1, hb_prime, Or.inl ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hc1, h11]
  · have ha_pos : 0 < Y.1 0 0 := Nat.pos_of_ne_zero ha0
    have hc1 : Y.1 1 0 = 1 := by
      let C : M2NatNz := mk2 1 0 0 (Y.1 1 0) (by omega)
      let D : M2NatNz := mk2 (Y.1 0 0) (Y.1 0 1) 1 0 (by omega)
      have hY_fac : Y = C * D := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C, D, h11]
      have hDu : ¬IsUnit D :=
        not_isUnit_of_row0_pos_10_pos (by simpa [D] using ha_pos)
          (by simpa [D] using Nat.pos_of_ne_zero hb_ne)
      have hCu : IsUnit C := (hY.isUnit_or_isUnit hY_fac).resolve_right hDu
      rw [isUnit_m2NatNz_iff] at hCu
      rcases hCu with h1 | hJ
      · simpa [C] using congrArg (fun M : M2NatNz => M.1 1 1) h1
      · have h00 : C.1 0 0 = exchangeMatrix.1 0 0 := congrArg (fun M : M2NatNz => M.1 0 0) hJ
        simp [C] at h00
    have hb1 : Y.1 0 1 = 1 := by
      let C : M2NatNz := mk2 (Y.1 0 0) 1 1 0 (by simp)
      let D : M2NatNz := mk2 1 0 0 (Y.1 0 1) (by omega)
      have hY_fac : Y = C * D := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C, D, h11, hc1]
      have hCu : ¬IsUnit C :=
        not_isUnit_of_row0_pos_10_pos (by simpa [C] using ha_pos) (by simp [C])
      have hDu : IsUnit D := (hY.isUnit_or_isUnit hY_fac).resolve_left hCu
      rw [isUnit_m2NatNz_iff] at hDu
      rcases hDu with h1 | hJ
      · simpa [D] using congrArg (fun M : M2NatNz => M.1 1 1) h1
      · have h00 : D.1 0 0 = exchangeMatrix.1 0 0 := congrArg (fun M : M2NatNz => M.1 0 0) hJ
        simp [D] at h00
    have ha1 : Y.1 0 0 = 1 := by
      by_contra ha_ne1
      have ha2 : 2 ≤ Y.1 0 0 := by omega
      let R : M2NatNz := mk2 1 1 0 1 (by decide)
      let B : M2NatNz := mk2 (Y.1 0 0 - 1) 1 1 0 (by simp)
      have hY_fac : Y = R * B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [R, B, hb1, hc1, h11]; omega
      have hRu : ¬IsUnit R := not_isUnit_of_row0_pos_10_pos (by decide) (by decide)
      have hBu : ¬IsUnit B :=
        not_isUnit_of_row0_pos_10_pos (by simp [B]; omega) (by simp [B])
      rcases hY.isUnit_or_isUnit hY_fac with hR | hB
      · exact hRu hR
      · exact hBu hB
    left
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb1, hc1, h11]

/-- Characterization of atoms in `M2NatNz`: an irreducible matrix with a zero entry is one of
the eight matrices from `theoremBaethAtoms_part1` or `theoremBaethAtoms_part2`, while an
irreducible matrix with strictly positive entries is doubly-balanced with relatively prime
adjacent entries and has an ordered associate `mk2 w x y z` satisfying `w ≤ z < x, y`. -/
theorem prop_baeth_atoms {X : M2NatNz} (hX : Irreducible X) :
    ((∃ i j, X.1 i j = 0) →
      (X = mk2 1 1 1 0 (by decide) ∨ X = mk2 1 1 0 1 (by decide) ∨
        X = mk2 1 0 1 1 (by decide) ∨ X = mk2 0 1 1 1 (by decide)) ∨
      (∃ p : ℕ, ∃ hp : Nat.Prime p,
        X = mk2 p 0 0 1 (by simp [hp.ne_zero]) ∨
          X = mk2 0 p 1 0 (by simp [hp.ne_zero]) ∨
          X = mk2 0 1 p 0 (by simp [hp.ne_zero]) ∨
          X = mk2 1 0 0 p (by simp [hp.ne_zero]))) ∧
    ((∀ i j, 0 < X.1 i j) →
      (∃ Y : M2NatNz, IsAssociate X Y ∧ Y.1 0 0 ≤ Y.1 1 1 ∧
        Y.1 1 1 < Y.1 0 1 ∧ Y.1 1 1 < Y.1 1 0 ∧ RelPrimeAdjacent Y.1) ∧
      DoublyBalanced X.1 ∧ RelPrimeAdjacent X.1) := by
  constructor
  · rintro ⟨i, j, hij⟩
    have classify_mul_left :
        ∀ {Y : M2NatNz}, Irreducible Y → Y.1 1 1 = 0 → X = exchangeMatrix * Y →
          (X = mk2 1 1 1 0 (by decide) ∨ X = mk2 1 1 0 1 (by decide) ∨
            X = mk2 1 0 1 1 (by decide) ∨ X = mk2 0 1 1 1 (by decide)) ∨
          (∃ p : ℕ, ∃ hp : Nat.Prime p,
            X = mk2 p 0 0 1 (by simp [hp.ne_zero]) ∨
              X = mk2 0 p 1 0 (by simp [hp.ne_zero]) ∨
              X = mk2 0 1 p 0 (by simp [hp.ne_zero]) ∨
              X = mk2 1 0 0 p (by simp [hp.ne_zero])) := by
      intro Y hY hY11 hXY
      rcases irreducible_zero11_classification hY hY11 with h1 | ⟨p, hp, hp1 | hp2⟩
      · left; right; right; left
        rw [hXY, h1]; ext a b; fin_cases a <;> fin_cases b <;> decide
      · right; refine ⟨p, hp, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hXY, hp1]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      · right; refine ⟨p, hp, Or.inl ?_⟩
        rw [hXY, hp2]
        ext a b; fin_cases a <;> fin_cases b <;> simp
    fin_cases i <;> fin_cases j
    · let Y := exchangeMatrix * X * exchangeMatrix
      have hY_irr : Irreducible Y :=
        (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inr rfl)))).mp hX
      have hY11 : Y.1 1 1 = 0 := by
        change (exchangeMatrix * X * exchangeMatrix).1 1 1 = 0
        rw [mul_exchange_11, exchange_mul_10]
        exact hij
      have hXY : X = exchangeMatrix * (exchangeMatrix * X) := by
        rw [← mul_assoc, exchangeMatrix_sq, one_mul]
      have hY_eq : exchangeMatrix * X = Y * exchangeMatrix := by
        simp [Y, mul_assoc, exchangeMatrix_sq]
      rcases irreducible_zero11_classification hY_irr hY11 with h1 | ⟨p, hp, hp1 | hp2⟩
      · left; right; right; right
        rw [hXY, hY_eq, h1]; ext a b; fin_cases a <;> fin_cases b <;> decide
      · right; refine ⟨p, hp, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [hXY, hY_eq, hp1]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      · right; refine ⟨p, hp, Or.inr (Or.inl ?_)⟩
        rw [hXY, hY_eq, hp2]
        ext a b; fin_cases a <;> fin_cases b <;> simp
    · let Y := exchangeMatrix * X
      have hY_irr : Irreducible Y :=
        (IsAssociate.irreducible_iff (Or.inr (Or.inl rfl))).mp hX
      have hY11 : Y.1 1 1 = 0 := by
        change (exchangeMatrix * X).1 1 1 = 0
        rw [exchange_mul_11]
        exact hij
      have hXY : X = exchangeMatrix * Y := by
        simp [Y, ← mul_assoc, exchangeMatrix_sq]
      exact classify_mul_left hY_irr hY11 hXY
    · let Y := X * exchangeMatrix
      have hY_irr : Irreducible Y :=
        (IsAssociate.irreducible_iff (Or.inr (Or.inr (Or.inl rfl)))).mp hX
      have hY11 : Y.1 1 1 = 0 := by
        change (X * exchangeMatrix).1 1 1 = 0
        rw [mul_exchange_11]
        exact hij
      have hXY : X = Y * exchangeMatrix := by
        simp [Y, mul_assoc, exchangeMatrix_sq]
      rcases irreducible_zero11_classification hY_irr hY11 with h1 | ⟨p, hp, hp1 | hp2⟩
      · left; right; left
        rw [hXY, h1]; ext a b; fin_cases a <;> fin_cases b <;> decide
      · right; refine ⟨p, hp, Or.inl ?_⟩
        rw [hXY, hp1]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      · right; refine ⟨p, hp, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hXY, hp2]
        ext a b; fin_cases a <;> fin_cases b <;> simp
    · rcases irreducible_zero11_classification hX hij with h1 | ⟨p, hp, hp1 | hp2⟩
      · left; left; exact h1
      · right; refine ⟨p, hp, Or.inr (Or.inl hp1)⟩
      · right; refine ⟨p, hp, Or.inr (Or.inr (Or.inl hp2))⟩
  · intro hpos
    obtain ⟨hdb, hrp⟩ := doublyBalanced_relPrime_of_irreducible_pos hX hpos
    obtain ⟨Y, hXY, h0, h1, h2⟩ := exists_associate_ordered_of_doublyBalanced hdb
    exact ⟨⟨Y, hXY, h0, h1, h2, (hXY.relPrimeAdjacent_iff).mp hrp⟩, hdb, hrp⟩

/-- A matrix in `M2NatNz` is doubly-balanced with relatively prime adjacent entries if and
only if it has an associate `mk2 w x y z` satisfying `w ≤ z < x, y` and
`RelPrimeAdjacent`. -/
theorem doublyBalanced_relPrime_iff_exists_associate (X : M2NatNz) :
    (DoublyBalanced X.1 ∧ RelPrimeAdjacent X.1) ↔
      ∃ Y : M2NatNz, IsAssociate X Y ∧ Y.1 0 0 ≤ Y.1 1 1 ∧
        Y.1 1 1 < Y.1 0 1 ∧ Y.1 1 1 < Y.1 1 0 ∧ RelPrimeAdjacent Y.1 := by
  constructor
  · rintro ⟨hdb, hrp⟩
    obtain ⟨Y, hXY, h0, h1, h2⟩ := exists_associate_ordered_of_doublyBalanced hdb
    exact ⟨Y, hXY, h0, h1, h2, (hXY.relPrimeAdjacent_iff).mp hrp⟩
  · rintro ⟨Y, hXY, h0, h1, h2, hrp⟩
    have hYdb : DoublyBalanced Y.1 := by
      rw [doublyBalanced_iff_lt]
      left
      exact ⟨lt_of_le_of_lt h0 h1, lt_of_le_of_lt h0 h2, h1, h2⟩
    exact ⟨(hXY.doublyBalanced_iff).mpr hYdb, (hXY.relPrimeAdjacent_iff).mpr hrp⟩

/-! ### Bookends Corollary for Atomic Factorizations -/

/-- A nonempty list of irreducible matrices in `M2NatNz` has a non-unit product. -/
theorem not_isUnit_prod_of_forall_irreducible {L : List M2NatNz}
    (hne : L ≠ []) (hirr : ∀ Y ∈ L, Irreducible Y) : ¬IsUnit L.prod := by
  cases L with
  | nil => contradiction
  | cons a t =>
    rw [List.prod_cons, isUnit_mul_iff]
    intro h
    exact (hirr a List.mem_cons_self).not_isUnit h.1

/-- If a factorable doubly-balanced matrix `X` with relatively prime adjacent entries factors as
a list product `X = L.prod` of atoms, then `2 ≤ L.length` and both the head and last atoms
have strictly positive entries, are doubly-balanced, and have relatively prime adjacent entries. -/
theorem cor_bookends {X : M2NatNz}
    (hfac : ∃ A B : M2NatNz, ¬IsUnit A ∧ ¬IsUnit B ∧ X = A * B)
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    {L : List M2NatNz} (hirr : ∀ Y ∈ L, Irreducible Y) (hprod : X = L.prod) :
    2 ≤ L.length ∧
      ∀ hL : L ≠ [],
        ((∀ i j, 0 < (L.head hL).1 i j) ∧
          DoublyBalanced (L.head hL).1 ∧ RelPrimeAdjacent (L.head hL).1) ∧
        ((∀ i j, 0 < (L.getLast hL).1 i j) ∧
          DoublyBalanced (L.getLast hL).1 ∧ RelPrimeAdjacent (L.getLast hL).1) := by
  have hlen : 2 ≤ L.length := by
    by_contra hlt
    have h01 : L.length = 0 ∨ L.length = 1 := by omega
    rcases h01 with h0 | h1
    · have hL : L = [] := List.length_eq_zero_iff.mp h0
      subst hL
      simp only [List.prod_nil] at hprod
      rcases hfac with ⟨A, B, hAu, _, hAB⟩
      have hu : IsUnit (A * B) := by
        rw [← hAB, hprod]
        exact isUnit_one
      rw [isUnit_mul_iff] at hu
      exact hAu hu.1
    · obtain ⟨Y, rfl⟩ := List.length_eq_one_iff.mp h1
      simp only [List.prod_singleton] at hprod
      have hY_irr : Irreducible X := by
        rw [hprod]
        exact hirr Y List.mem_cons_self
      rcases hfac with ⟨A, B, hAu, hBu, hAB⟩
      rcases hY_irr.isUnit_or_isUnit hAB with hA | hB
      · exact hAu hA
      · exact hBu hB
  refine ⟨hlen, fun hL => ?_⟩
  have h_head_irr : Irreducible (L.head hL) := hirr _ (List.head_mem hL)
  have h_tail_ne : L.tail ≠ [] := by
    intro ht
    have : L.length = (L.head hL :: L.tail).length := by rw [List.cons_head_tail hL]
    rw [ht] at this
    simp at this
    omega
  have h_tail_irr : ∀ Y ∈ L.tail, Irreducible Y :=
    fun Y hY => hirr Y (List.mem_of_mem_tail hY)
  have h_head_prod : X = L.head hL * L.tail.prod := by
    calc X = L.prod := hprod
      _ = (L.head hL :: L.tail).prod := by rw [List.cons_head_tail hL]
      _ = L.head hL * L.tail.prod := List.prod_cons
  have h_head_pos : ∀ i j, 0 < (L.head hL).1 i j :=
    (lemma_no_zeroes hdb hrp h_head_prod h_head_irr.not_isUnit
      (not_isUnit_prod_of_forall_irreducible h_tail_ne h_tail_irr)).1
  have h_head_prop := doublyBalanced_relPrime_of_irreducible_pos h_head_irr h_head_pos
  have h_last_irr : Irreducible (L.getLast hL) := hirr _ (List.getLast_mem hL)
  have h_drop_ne : L.dropLast ≠ [] := by
    intro hd
    have hlen_drop : L.dropLast.length = L.length - 1 := List.length_dropLast
    rw [hd] at hlen_drop
    simp at hlen_drop
    omega
  have h_drop_irr : ∀ Y ∈ L.dropLast, Irreducible Y :=
    fun Y hY => hirr Y (List.dropLast_subset L hY)
  have h_last_prod : X = L.dropLast.prod * L.getLast hL := by
    calc X = L.prod := hprod
      _ = (L.dropLast ++ [L.getLast hL]).prod := by rw [List.dropLast_append_getLast hL]
      _ = L.dropLast.prod * [L.getLast hL].prod := List.prod_append
      _ = L.dropLast.prod * L.getLast hL := by rw [List.prod_singleton]
  have h_last_pos : ∀ i j, 0 < (L.getLast hL).1 i j :=
    (lemma_no_zeroes hdb hrp h_last_prod
      (not_isUnit_prod_of_forall_irreducible h_drop_ne h_drop_irr) h_last_irr.not_isUnit).2
  have h_last_prop := doublyBalanced_relPrime_of_irreducible_pos h_last_irr h_last_pos
  exact ⟨⟨h_head_pos, h_head_prop⟩, ⟨h_last_pos, h_last_prop⟩⟩

end Papers.arxiv_2606_14914

