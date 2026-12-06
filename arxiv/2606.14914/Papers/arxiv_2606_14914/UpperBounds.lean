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
public import Mathlib.Data.Rat.Init

import Papers.arxiv_2606_14914.Preliminary
import Papers.arxiv_2606_14914.Bisymmetric
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Factorable Matrices and Resulting Atom Families

This module formalizes Section 6 (`Atoms_in_Matrix_Semigroups.tex:400-467`) from *Atoms in the
Semigroup of Non-Negative Integer Matrices* by Lindsay Dever, Eva G. Goedhart, Gregory S.
Heilbrunn, and Tony W. H. Wong (`arXiv:2606.14914`, under standard Lean axioms).

## Main declarations

- `thm_wxyz_upper_bound`: any non-atomic doubly-balanced matrix in `M2NatNz` with relatively
  prime adjacent entries satisfies `x, y ≤ 2 * (z - 1) * (w - 1)` and
  `w, z ≤ 2 * (x - 1) * (y - 1)` over `ℤ`.
- `cor_upper_bound_atoms`: any matrix `mk2 w x y z` with `w ≤ z < x, y`,
  `Nat.Coprime (w * z) (x * y)`, and `2 * (z - 1) * (w - 1) < x` or `2 * (z - 1) * (w - 1) < y`
  over `ℤ` is irreducible in `M2NatNz`, along with all its associates.
- `thm_upper_bound_bisym`: any non-atomic matrix in `bisymStarSet` satisfies
  `x ≤ 1 + y ^ 2 / 4` and `y ≤ 1 + x ^ 2 / 4` over `ℚ`.
- `thm_upper_bound_bisym_sharp`, `exists_sharp_upper_bound_bisym`: sharpness of both bisymmetric
  upper bounds via the families `bisymM2 (4 * k) (1 + (4 * k) ^ 2 / 4)` and
  `bisymM2 (1 + (4 * k) ^ 2 / 4) (4 * k)` for `1 ≤ k`.
- `cor_bound_bisym`: any matrix in `bisymStarSet` with `1 + min x y ^ 2 / 4 < max x y` is
  irreducible in `M2NatNz`.

## Source correspondence

- Section 6 (Theorem 6.1, Corollary 6.2, Theorem 6.3, Corollary 6.4,
  `Atoms_in_Matrix_Semigroups.tex:406-466`): `thm_wxyz_upper_bound`, `cor_upper_bound_atoms`,
  `thm_upper_bound_bisym`, `thm_upper_bound_bisym_sharp`, `cor_bound_bisym`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Upper Bounds for General Doubly-Balanced Matrices -/

private theorem wxyz_upper_bound_xy {X : M2NatNz} (hdb : DoublyBalanced X.1)
    (hrp : RelPrimeAdjacent X.1) (hnirr : ¬Irreducible X) :
    (X.1 0 1 : ℤ) ≤ 2 * ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) ∧
      (X.1 1 0 : ℤ) ≤ 2 * ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) := by
  by_cases hunit : IsUnit X
  · rw [isUnit_m2NatNz_iff] at hunit
    rcases hunit with rfl | rfl
    · decide
    · decide
  · rw [irreducible_iff] at hnirr
    push Not at hnirr
    obtain ⟨A, B, hAB, hAu, hBu⟩ := hnirr hunit
    obtain ⟨hApos, hBpos⟩ := lemma_no_zeroes hdb hrp hAB hAu hBu
    have h00 : X.1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 0 0) hAB
    have h01 : X.1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 0 1) hAB
    have h10 : X.1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 1 0) hAB
    have h11 : X.1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 1 1) hAB
    have ha1 : 1 ≤ A.1 0 0 := hApos 0 0
    have hb1 : 1 ≤ A.1 0 1 := hApos 0 1
    have hc1 : 1 ≤ A.1 1 0 := hApos 1 0
    have hd1 : 1 ≤ A.1 1 1 := hApos 1 1
    have he1 : 1 ≤ B.1 0 0 := hBpos 0 0
    have hf1 : 1 ≤ B.1 0 1 := hBpos 0 1
    have hg1 : 1 ≤ B.1 1 0 := hBpos 1 0
    have hh1 : 1 ≤ B.1 1 1 := hBpos 1 1
    have hae : A.1 0 0 ≤ A.1 0 0 * B.1 0 0 := Nat.le_mul_of_pos_right _ he1
    have hbg : 1 ≤ A.1 0 1 * B.1 1 0 := Nat.mul_pos hb1 hg1
    have hbg_le : A.1 0 1 ≤ A.1 0 1 * B.1 1 0 := Nat.le_mul_of_pos_right _ hg1
    have hae1 : 1 ≤ A.1 0 0 * B.1 0 0 := Nat.mul_pos ha1 he1
    have hea : B.1 0 0 ≤ A.1 0 0 * B.1 0 0 := Nat.le_mul_of_pos_left _ ha1
    have hgb : B.1 1 0 ≤ A.1 0 1 * B.1 1 0 := Nat.le_mul_of_pos_left _ hb1
    have hcf : A.1 1 0 ≤ A.1 1 0 * B.1 0 1 := Nat.le_mul_of_pos_right _ hf1
    have hdh1 : 1 ≤ A.1 1 1 * B.1 1 1 := Nat.mul_pos hd1 hh1
    have hdh_le : A.1 1 1 ≤ A.1 1 1 * B.1 1 1 := Nat.le_mul_of_pos_right _ hh1
    have hcf1 : 1 ≤ A.1 1 0 * B.1 0 1 := Nat.mul_pos hc1 hf1
    have hfc : B.1 0 1 ≤ A.1 1 0 * B.1 0 1 := Nat.le_mul_of_pos_left _ hc1
    have hhd : B.1 1 1 ≤ A.1 1 1 * B.1 1 1 := Nat.le_mul_of_pos_left _ hd1
    have haw : (A.1 0 0 : ℤ) ≤ (X.1 0 0 : ℤ) - 1 := by omega
    have hbw : (A.1 0 1 : ℤ) ≤ (X.1 0 0 : ℤ) - 1 := by omega
    have hew : (B.1 0 0 : ℤ) ≤ (X.1 0 0 : ℤ) - 1 := by omega
    have hgw : (B.1 1 0 : ℤ) ≤ (X.1 0 0 : ℤ) - 1 := by omega
    have hcz : (A.1 1 0 : ℤ) ≤ (X.1 1 1 : ℤ) - 1 := by omega
    have hdz : (A.1 1 1 : ℤ) ≤ (X.1 1 1 : ℤ) - 1 := by omega
    have hfz : (B.1 0 1 : ℤ) ≤ (X.1 1 1 : ℤ) - 1 := by omega
    have hhz : (B.1 1 1 : ℤ) ≤ (X.1 1 1 : ℤ) - 1 := by omega
    have ha0 : (0 : ℤ) ≤ A.1 0 0 := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ A.1 0 1 := Int.natCast_nonneg _
    have hc0 : (0 : ℤ) ≤ A.1 1 0 := Int.natCast_nonneg _
    have hd0 : (0 : ℤ) ≤ A.1 1 1 := Int.natCast_nonneg _
    have he0 : (0 : ℤ) ≤ B.1 0 0 := Int.natCast_nonneg _
    have hf0 : (0 : ℤ) ≤ B.1 0 1 := Int.natCast_nonneg _
    have hg0 : (0 : ℤ) ≤ B.1 1 0 := Int.natCast_nonneg _
    have hh0 : (0 : ℤ) ≤ B.1 1 1 := Int.natCast_nonneg _
    have haf : (A.1 0 0 : ℤ) * B.1 0 1 ≤ ((X.1 0 0 : ℤ) - 1) * ((X.1 1 1 : ℤ) - 1) :=
      mul_le_mul haw hfz hf0 (by omega)
    have hbh : (A.1 0 1 : ℤ) * B.1 1 1 ≤ ((X.1 0 0 : ℤ) - 1) * ((X.1 1 1 : ℤ) - 1) :=
      mul_le_mul hbw hhz hh0 (by omega)
    have hce : (A.1 1 0 : ℤ) * B.1 0 0 ≤ ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) :=
      mul_le_mul hcz hew he0 (by omega)
    have hdg : (A.1 1 1 : ℤ) * B.1 1 0 ≤ ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) :=
      mul_le_mul hdz hgw hg0 (by omega)
    have hxZ : (X.1 0 1 : ℤ) = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by exact_mod_cast h01
    have hyZ : (X.1 1 0 : ℤ) = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by exact_mod_cast h10
    constructor
    · linarith
    · linarith

/-- Any non-atomic doubly-balanced matrix in `M2NatNz` with relatively prime adjacent entries
satisfies `x, y ≤ 2 * (z - 1) * (w - 1)` and `w, z ≤ 2 * (x - 1) * (y - 1)` over `ℤ`. -/
theorem thm_wxyz_upper_bound {X : M2NatNz} (hdb : DoublyBalanced X.1)
    (hrp : RelPrimeAdjacent X.1) (hnirr : ¬Irreducible X) :
    (X.1 0 1 : ℤ) ≤ 2 * ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) ∧
      (X.1 1 0 : ℤ) ≤ 2 * ((X.1 1 1 : ℤ) - 1) * ((X.1 0 0 : ℤ) - 1) ∧
      (X.1 0 0 : ℤ) ≤ 2 * ((X.1 0 1 : ℤ) - 1) * ((X.1 1 0 : ℤ) - 1) ∧
      (X.1 1 1 : ℤ) ≤ 2 * ((X.1 0 1 : ℤ) - 1) * ((X.1 1 0 : ℤ) - 1) := by
  obtain ⟨hxy1, hxy2⟩ := wxyz_upper_bound_xy hdb hrp hnirr
  have hJX_assoc : IsAssociate X (exchangeMatrix * X) := Or.inr (Or.inl rfl)
  have hJX_db : DoublyBalanced (exchangeMatrix * X).1 := (hJX_assoc.doublyBalanced_iff).mp hdb
  have hJX_rp : RelPrimeAdjacent (exchangeMatrix * X).1 := (hJX_assoc.relPrimeAdjacent_iff).mp hrp
  have hJX_nirr : ¬Irreducible (exchangeMatrix * X) :=
    mt (hJX_assoc.irreducible_iff).mpr hnirr
  obtain ⟨hwz1, hwz2⟩ := wxyz_upper_bound_xy hJX_db hJX_rp hJX_nirr
  have h00 : (exchangeMatrix * X).1 0 0 = X.1 1 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (exchangeMatrix * X).1 0 1 = X.1 1 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h00, h01, h10, h11] at hwz1 hwz2
  refine ⟨hxy1, hxy2, ?_, ?_⟩
  · linarith
  · linarith

/-- Any matrix `mk2 w x y z` with `w ≤ z < x, y`, `Nat.Coprime (w * z) (x * y)`, and either
`2 * (z - 1) * (w - 1) < x` or `2 * (z - 1) * (w - 1) < y` over `ℤ` is irreducible in `M2NatNz`,
and all of its associates are irreducible as well. -/
theorem cor_upper_bound_atoms {w x y z : ℕ} (hwz : w ≤ z) (hzx : z < x) (hzy : z < y)
    (hcop : Nat.Coprime (w * z) (x * y))
    (hgt : 2 * ((z : ℤ) - 1) * ((w : ℤ) - 1) < (x : ℤ) ∨
      2 * ((z : ℤ) - 1) * ((w : ℤ) - 1) < (y : ℤ)) :
    let X : M2NatNz := mk2 w x y z (by
      intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)
    Irreducible X ∧ ∀ Y : M2NatNz, IsAssociate X Y → Irreducible Y := by
  let X : M2NatNz := mk2 w x y z (by
    intro h0; zify at hwz hzx hzy; have : (0 : ℤ) ≤ w := Int.natCast_nonneg w; nlinarith)
  have hX_db : DoublyBalanced X.1 := by
    rw [doublyBalanced_iff_lt]
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X] <;> omega
  have hX_rp : RelPrimeAdjacent X.1 := by
    rw [relPrimeAdjacent_iff_coprime_mul]
    simpa [X, mul_comm] using hcop.symm
  have hX_irr : Irreducible X := by
    by_contra hnirr
    obtain ⟨hx_le, hy_le, _⟩ := thm_wxyz_upper_bound hX_db hX_rp hnirr
    change (x : ℤ) ≤ 2 * ((z : ℤ) - 1) * ((w : ℤ) - 1) at hx_le
    change (y : ℤ) ≤ 2 * ((z : ℤ) - 1) * ((w : ℤ) - 1) at hy_le
    rcases hgt with hgt_x | hgt_y <;> omega
  exact ⟨hX_irr, fun Y hXY => (hXY.irreducible_iff).mp hX_irr⟩

/-! ### Upper Bounds for Bisymmetric Matrices -/

private theorem bisymStar_nonunit_entries_pos {A : M2NatNz} (hA : A ∈ bisymStarSet)
    (hnu : ¬IsUnit A) : 1 ≤ A.1 0 0 ∧ 1 ≤ A.1 0 1 := by
  rw [mem_bisymStarSet_iff, bisym_def] at hA
  rcases hA with ⟨⟨h00, h01⟩, hcop⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have ha0 : A.1 0 0 = 0 := by omega
    have hb1 : A.1 0 1 = 1 := by simpa [ha0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hb1, ← h00, ← h01]
  · by_contra hlt
    have hb0 : A.1 0 1 = 0 := by omega
    have ha1 : A.1 0 0 = 1 := by simpa [hb0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb0, ← h00, ← h01]

private theorem upper_bound_bisym_snd {X : M2NatNz} (hX : X ∈ bisymStarSet)
    (hnirr : ¬Irreducible X) :
    (X.1 0 1 : ℚ) ≤ 1 + (X.1 0 0 : ℚ) ^ 2 / 4 := by
  by_cases hunit : IsUnit X
  · rw [isUnit_m2NatNz_iff] at hunit
    rcases hunit with rfl | rfl
    · norm_num
    · norm_num [coe_exchangeMatrix]
  · rw [irreducible_in_bisymStarSet_iff hX] at hnirr
    push Not at hnirr
    obtain ⟨A, hA, B, hB, hAB, hAu, hBu⟩ := hnirr hunit
    obtain ⟨ha_pos, hb_pos⟩ := bisymStar_nonunit_entries_pos hA hAu
    obtain ⟨hc_pos, hd_pos⟩ := bisymStar_nonunit_entries_pos hB hBu
    have hB_bisym : Bisym B.1 := ((mem_bisymStarSet_iff B).mp hB).1
    have h00 : X.1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 0 1 := by
      have hx := congrArg (fun M : M2NatNz => M.1 0 0) hAB
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB_bisym.2] using hx
    have h01 : X.1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 0 0 := by
      have hy := congrArg (fun M : M2NatNz => M.1 0 1) hAB
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB_bisym.1] using hy
    have ha : (1 : ℤ) ≤ A.1 0 0 := by omega
    have hb : (1 : ℤ) ≤ A.1 0 1 := by omega
    have hc : (1 : ℤ) ≤ B.1 0 0 := by omega
    have hd : (1 : ℤ) ≤ B.1 0 1 := by omega
    have hx : (X.1 0 0 : ℤ) = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 0 1 := by exact_mod_cast h00
    have hy : (X.1 0 1 : ℤ) = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 0 0 := by exact_mod_cast h01
    have hid : ((A.1 0 0 : ℤ) * B.1 0 1) * (4 + (X.1 0 0 : ℤ) ^ 2 - 4 * X.1 0 1) =
        ((A.1 0 0 : ℤ) * B.1 0 1 - 1) *
            (((A.1 0 0 : ℤ) * B.1 0 0 - (A.1 0 1 : ℤ) * B.1 0 1) ^ 2 +
              4 * ((A.1 0 0 : ℤ) * B.1 0 1) * ((A.1 0 1 : ℤ) * B.1 0 0 - 1)) +
          ((A.1 0 0 : ℤ) * B.1 0 0 - (A.1 0 1 : ℤ) * B.1 0 1) ^ 2 := by
      rw [hx, hy]
      ring
    have had1 : (1 : ℤ) ≤ A.1 0 0 * B.1 0 1 := mul_le_mul ha hd (by omega) (by omega)
    have hbc1 : (1 : ℤ) ≤ A.1 0 1 * B.1 0 0 := mul_le_mul hb hc (by omega) (by omega)
    have hsq : (0 : ℤ) ≤ ((A.1 0 0 : ℤ) * B.1 0 0 - (A.1 0 1 : ℤ) * B.1 0 1) ^ 2 := sq_nonneg _
    have had_pos : (0 : ℤ) < A.1 0 0 * B.1 0 1 := by omega
    have hprod : (0 : ℤ) ≤ ((A.1 0 0 : ℤ) * B.1 0 1) * (4 + (X.1 0 0 : ℤ) ^ 2 - 4 * X.1 0 1) := by
      rw [hid]
      exact add_nonneg
        (mul_nonneg (by omega)
          (add_nonneg hsq (mul_nonneg (mul_nonneg (by decide) had_pos.le) (by omega)))) hsq
    have hnonneg : (0 : ℤ) ≤ 4 + (X.1 0 0 : ℤ) ^ 2 - 4 * X.1 0 1 :=
      nonneg_of_mul_nonneg_right hprod had_pos
    have hboundZ : (4 : ℤ) * X.1 0 1 ≤ 4 + (X.1 0 0 : ℤ) ^ 2 := by omega
    have hboundQ : (4 : ℚ) * (X.1 0 1 : ℚ) ≤ 4 + (X.1 0 0 : ℚ) ^ 2 := by
      exact_mod_cast hboundZ
    linarith

/-- Every non-atomic matrix `X ∈ bisymStarSet` satisfies `x ≤ 1 + y ^ 2 / 4` and
`y ≤ 1 + x ^ 2 / 4` over `ℚ`, where `x = X.1 0 0` and `y = X.1 0 1`. -/
theorem thm_upper_bound_bisym {X : M2NatNz} (hX : X ∈ bisymStarSet) (hnirr : ¬Irreducible X) :
    (X.1 0 0 : ℚ) ≤ 1 + (X.1 0 1 : ℚ) ^ 2 / 4 ∧
      (X.1 0 1 : ℚ) ≤ 1 + (X.1 0 0 : ℚ) ^ 2 / 4 := by
  have hX_bisym : Bisym X.1 := ((mem_bisymStarSet_iff X).mp hX).1
  have hX_cop : Nat.Coprime (X.1 0 0) (X.1 0 1) := ((mem_bisymStarSet_iff X).mp hX).2
  have hJX_00 : (exchangeMatrix * X).1 0 0 = X.1 0 1 := by
    have h := (show (exchangeMatrix * X).1 0 0 = X.1 1 0 by
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two])
    exact h.trans hX_bisym.2.symm
  have hJX_01 : (exchangeMatrix * X).1 0 1 = X.1 0 0 := by
    have h := (show (exchangeMatrix * X).1 0 1 = X.1 1 1 by
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two])
    exact h.trans hX_bisym.1.symm
  have hJX_10 : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hJX_11 : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hJX_mem : exchangeMatrix * X ∈ bisymStarSet := by
    rw [mem_bisymStarSet_iff, bisym_def, hJX_00, hJX_01, hJX_10, hJX_11]
    exact ⟨⟨rfl, rfl⟩, hX_cop.symm⟩
  have hJX_nirr : ¬Irreducible (exchangeMatrix * X) :=
    mt (IsAssociate.irreducible_iff (Or.inr (Or.inl rfl))).mpr hnirr
  have h1 := upper_bound_bisym_snd hJX_mem hJX_nirr
  rw [hJX_00, hJX_01] at h1
  exact ⟨h1, upper_bound_bisym_snd hX hnirr⟩

/-- For every `k ≥ 1`, the matrices `bisymM2 (4 * k) (1 + (4 * k) ^ 2 / 4)` and
`bisymM2 (1 + (4 * k) ^ 2 / 4) (4 * k)` belong to `bisymStarSet`, are not irreducible in
`M2NatNz`, and attain equality in the two bisymmetric upper bounds. -/
theorem thm_upper_bound_bisym_sharp {k : ℕ} (hk : 1 ≤ k) :
    let x := 4 * k
    let y := 1 + x ^ 2 / 4
    let X := bisymM2 x y (by
      change 4 * k ≠ 1 + (4 * k) ^ 2 / 4
      have hsq : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
      nlinarith)
    let Y := bisymM2 y x (by
      change 1 + (4 * k) ^ 2 / 4 ≠ 4 * k
      have hsq : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
      nlinarith)
    X ∈ bisymStarSet ∧ ¬Irreducible X ∧ (X.1 0 1 : ℚ) = 1 + (X.1 0 0 : ℚ) ^ 2 / 4 ∧
      Y ∈ bisymStarSet ∧ ¬Irreducible Y ∧ (Y.1 0 0 : ℚ) = 1 + (Y.1 0 1 : ℚ) ^ 2 / 4 := by
  have hy_eq : 1 + (4 * k) ^ 2 / 4 = 4 * k ^ 2 + 1 := by
    have hsq : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hcop : Nat.Coprime (4 * k) (1 + (4 * k) ^ 2 / 4) := by
    rw [hy_eq, Nat.coprime_iff_gcd_eq_one]
    let d := Nat.gcd (4 * k) (4 * k ^ 2 + 1)
    have hd1 : d ∣ 4 * k := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ 4 * k ^ 2 + 1 := Nat.gcd_dvd_right _ _
    have hd_sq : d ∣ 4 * k ^ 2 := by
      have hmul : 4 * k ^ 2 = (4 * k) * k := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_left hd1 k
    have hd_one : d ∣ 1 := by
      have hsub : (4 * k ^ 2 + 1) - 4 * k ^ 2 = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hd2 hd_sq
    exact Nat.dvd_one.mp hd_one
  have hne1 : 1 ≠ 2 * k := by omega
  have hne2 : 2 * k ≠ 1 := by omega
  let A : M2NatNz := bisymM2 1 (2 * k) hne1
  let B : M2NatNz := bisymM2 (2 * k) 1 hne2
  have hAu : ¬IsUnit A := not_isUnit_of_two_le (i := 0) (j := 1) (by simp [A]; omega)
  have hBu : ¬IsUnit B := not_isUnit_of_two_le (i := 0) (j := 0) (by simp [B]; omega)
  let X := bisymM2 (4 * k) (1 + (4 * k) ^ 2 / 4) (by
    have hsq : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
    nlinarith)
  let Y := bisymM2 (1 + (4 * k) ^ 2 / 4) (4 * k) (by
    have hsq : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
    nlinarith)
  have hX_fac : X = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, A, B, hy_eq, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hY_fac : Y = B * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, B, hy_eq, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hX_mem : X ∈ bisymStarSet := by
    rw [mem_bisymStarSet_iff]
    refine ⟨bisym_bisymMatrix _ _, ?_⟩
    simpa [X] using hcop
  have hY_mem : Y ∈ bisymStarSet := by
    rw [mem_bisymStarSet_iff]
    refine ⟨bisym_bisymMatrix _ _, ?_⟩
    simpa [Y] using hcop.symm
  have hX_nirr : ¬Irreducible X := by
    intro hirr
    rcases (irreducible_iff.mp hirr).2 hX_fac with h | h
    · exact hAu h
    · exact hBu h
  have hY_nirr : ¬Irreducible Y := by
    intro hirr
    rcases (irreducible_iff.mp hirr).2 hY_fac with h | h
    · exact hBu h
    · exact hBu h
  have hX_eq : (X.1 0 1 : ℚ) = 1 + (X.1 0 0 : ℚ) ^ 2 / 4 := by
    simp only [X, coe_bisymM2, bisymMatrix_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    rw [hy_eq]
    push_cast
    ring
  have hY_eq : (Y.1 0 0 : ℚ) = 1 + (Y.1 0 1 : ℚ) ^ 2 / 4 := by
    simp only [Y, coe_bisymM2, bisymMatrix_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    rw [hy_eq]
    push_cast
    ring
  exact ⟨hX_mem, hX_nirr, hX_eq, hY_mem, hY_nirr, hY_eq⟩

/-- There exist non-atomic matrices in `bisymStarSet` achieving equality in each of the two
bisymmetric upper bounds. -/
theorem exists_sharp_upper_bound_bisym :
    (∃ X ∈ bisymStarSet, ¬Irreducible X ∧ (X.1 0 1 : ℚ) = 1 + (X.1 0 0 : ℚ) ^ 2 / 4) ∧
      (∃ Y ∈ bisymStarSet, ¬Irreducible Y ∧ (Y.1 0 0 : ℚ) = 1 + (Y.1 0 1 : ℚ) ^ 2 / 4) := by
  obtain ⟨hXmem, hXnirr, hXeq, hYmem, hYnirr, hYeq⟩ := thm_upper_bound_bisym_sharp (k := 1) le_rfl
  exact ⟨⟨_, hXmem, hXnirr, hXeq⟩, ⟨_, hYmem, hYnirr, hYeq⟩⟩

/-- Any matrix in `bisymStarSet` whose larger entry strictly exceeds `1 + (min x y) ^ 2 / 4` is
irreducible in `M2NatNz`. -/
theorem cor_bound_bisym {X : M2NatNz} (hX : X ∈ bisymStarSet)
    (hbound : 1 + (min (X.1 0 0) (X.1 0 1) : ℚ) ^ 2 / 4 < max (X.1 0 0) (X.1 0 1)) :
    Irreducible X := by
  by_contra hnirr
  obtain ⟨h0, h1⟩ := thm_upper_bound_bisym hX hnirr
  rcases le_total (X.1 0 0) (X.1 0 1) with hle | hle
  · have hleQ : (X.1 0 0 : ℚ) ≤ (X.1 0 1 : ℚ) := Nat.cast_le.mpr hle
    rw [min_eq_left hleQ, max_eq_right hle] at hbound
    linarith
  · have hleQ : (X.1 0 1 : ℚ) ≤ (X.1 0 0 : ℚ) := Nat.cast_le.mpr hle
    rw [min_eq_right hleQ, max_eq_left hle] at hbound
    linarith

end Papers.arxiv_2606_14914
