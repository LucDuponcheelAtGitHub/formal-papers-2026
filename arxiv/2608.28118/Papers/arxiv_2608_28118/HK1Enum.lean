module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Enumeration of certain permutation group polynomials", arXiv:2608.28118v1,
   https://arxiv.org/abs/2608.28118v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2608_28118.Conjugacy
public import Papers.arxiv_2608_28118.Preliminaries

import Mathlib.Tactic

/-!
# Construction and Enumeration of the `HK1` Family (Sections 2 and 4)

This module formalizes the `HK1` regular subgroup of order $q = 2^m$ ($m \ge 3$) from
Hasan, Kaur, and Kumar, "Enumeration of certain permutation group polynomials" (`arXiv:2608.28118`,
Section 2), together with its complete normalizer analysis, centralizer calculation, and
enumeration results in Section 4.

## Main declarations

- `hk1Cycle1`, `hk1Cycle2`, `hk1AFin`, `hk1CoordEquiv`, `hk1BFin`: explicit generators $a$ and $b$
  on $\mathrm{Fin}(2^m)$ matching Lemma `HK1`, with `hk1BFin_hk1Cycle1`, `hk1BFin_hk1Cycle2`,
  `orderOf_hk1AFin`, `orderOf_hk1BFin`, `hk1AFin_mul_bFin`, `hk1GroupFin`, `card_hk1GroupFin`,
  and `hk1GroupFin_fixedPointFree`.
- `hk1A`, `hk1B`, `hk1Group`, `hk1PGP`: transported subgroup and explicit permutation group
  polynomial over any finite field $F$ with $F \simeq \mathrm{Fin}(2^m)$.
- `hk1NormalizerPiece`, `natCard_hk1NormalizerPiece_le`, `hk1NormalizerPiece_nonempty_and_card`,
  `card_normalizer_hk1Group`, `natCard_sameForm_hk1Group`, `card_centralizer_hk1Group`,
  `natCard_equiv_hk1Group`: normalizer-piece bounds and exact characterization, normalizer and
  centralizer cardinalities, same-form enumeration $\frac{(2^m!)^2}{2^{2m-1}\phi(2^{m-1})}$,
  and equivalence-class size $(2^m)!$.

## Source correspondence

- `LPP.tex`:
  - Section 2 (`\label{HK1}`): `hk1Cycle1`, `hk1Cycle2`, `hk1AFin`, `hk1BFin`,
    `hk1GroupFin`, `card_hk1GroupFin`, `hk1GroupFin_fixedPointFree`.
  - Section 4 (`\label{Atmost_lemma_HK1}`): `natCard_hk1NormalizerPiece_le`.
  - Section 4 (`\label{Atleast_lemma_HK1}`): `hk1NormalizerPiece_nonempty_and_card`.
  - Section 4 (`\label{Enumeration_HK1}`): `natCard_sameForm_hk1Group`.
  - Section 4 (`\label{Cor_HK1}`): `natCard_equiv_hk1Group`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

open scoped Nat

section FinConstruction

private lemma two_pow_pred_mul_two {m : ℕ} (hm : 1 ≤ m) :
    2 * 2 ^ (m - 1) = 2 ^ m := by
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]

private lemma two_pow_sub_two_mul_two {m : ℕ} (hm : 2 ≤ m) :
    2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
  have h : m - 2 + 1 = m - 1 := by omega
  rw [mul_comm, ← pow_succ, h]

private lemma two_pow_pos_of_nat (k : ℕ) : 0 < 2 ^ k := pow_pos two_pos k

private lemma two_pow_pred_ge_four {m : ℕ} (hm : 3 ≤ m) : 4 ≤ 2 ^ (m - 1) := by
  have h1 : 2 ≤ m - 1 := by omega
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right two_pos h1

/-- First `2 ^ (m - 1)`-cycle sequence of the generator `b` on `Fin (2 ^ m)`:
for `n < 2 ^ (m - 2)` it equals `2 ^ (m - 1) - 2 * (n + 1)`, and for
`2 ^ (m - 2) ≤ n < 2 ^ (m - 1)` it equals `2 ^ (m - 1) + 2 * (n - 2 ^ (m - 2))`. -/
def hk1Cycle1 (m : ℕ) (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) : Fin (2 ^ m) :=
  ⟨if j.1 < 2 ^ (m - 2) then 2 ^ (m - 1) - 2 * (j.1 + 1)
   else 2 ^ (m - 1) + 2 * (j.1 - 2 ^ (m - 2)), by
    have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
    have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
    have hj := j.isLt
    split_ifs with h <;> omega⟩

/-- Second `2 ^ (m - 1)`-cycle sequence of the generator `b` on `Fin (2 ^ m)`:
for `n < 2 ^ (m - 2)` it equals `2 * n + 1`, and for `2 ^ (m - 2) ≤ n < 2 ^ (m - 1)`
it equals `2 ^ m - (2 * (n - 2 ^ (m - 2)) + 1)`. -/
def hk1Cycle2 (m : ℕ) (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) : Fin (2 ^ m) :=
  ⟨if j.1 < 2 ^ (m - 2) then 2 * j.1 + 1
   else 2 ^ m - (2 * (j.1 - 2 ^ (m - 2)) + 1), by
    have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
    have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
    have hj := j.isLt
    split_ifs with h <;> omega⟩

/-- Unfolding lemma for `hk1Cycle1`. -/
lemma hk1Cycle1_val {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    (hk1Cycle1 m hm j).1 =
      if j.1 < 2 ^ (m - 2) then 2 ^ (m - 1) - 2 * (j.1 + 1)
      else 2 ^ (m - 1) + 2 * (j.1 - 2 ^ (m - 2)) := rfl

/-- Unfolding lemma for `hk1Cycle2`. -/
lemma hk1Cycle2_val {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    (hk1Cycle2 m hm j).1 =
      if j.1 < 2 ^ (m - 2) then 2 * j.1 + 1
      else 2 ^ m - (2 * (j.1 - 2 ^ (m - 2)) + 1) := rfl

/-- Every value of `hk1Cycle1` is even. -/
lemma hk1Cycle1_mod_two {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    (hk1Cycle1 m hm j).1 % 2 = 0 := by
  have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
  rw [hk1Cycle1_val]
  split_ifs with h <;> omega

/-- Every value of `hk1Cycle2` is odd. -/
lemma hk1Cycle2_mod_two {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    (hk1Cycle2 m hm j).1 % 2 = 1 := by
  have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
  have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
  have hj := j.isLt
  rw [hk1Cycle2_val]
  split_ifs with h <;> omega

/-- The involution `a = (0, 1)(2, 3)...(2^m - 2, 2^m - 1)` on `Fin (2 ^ m)` (defaults to `1`
for `m = 0`). -/
def hk1AFin (m : ℕ) : Equiv.Perm (Fin (2 ^ m)) :=
  if hm : 1 ≤ m then
    have hlt : ∀ t : Fin (2 ^ m), (if t.1 % 2 = 0 then t.1 + 1 else t.1 - 1) < 2 ^ m := by
      intro t
      have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two hm
      have ht := t.isLt
      split_ifs with h <;> omega
    { toFun := fun t ↦ ⟨if t.1 % 2 = 0 then t.1 + 1 else t.1 - 1, hlt t⟩
      invFun := fun t ↦ ⟨if t.1 % 2 = 0 then t.1 + 1 else t.1 - 1, hlt t⟩
      left_inv := fun t ↦ by ext; dsimp only; split_ifs <;> omega
      right_inv := fun t ↦ by ext; dsimp only; split_ifs <;> omega }
  else 1

/-- Explicit evaluation of `hk1AFin m` when `1 ≤ m`. -/
lemma hk1AFin_apply_val {m : ℕ} (hm : 1 ≤ m) (t : Fin (2 ^ m)) :
    (hk1AFin m t).1 = if t.1 % 2 = 0 then t.1 + 1 else t.1 - 1 := by
  rw [hk1AFin, dite_eq_left hm]
  rfl

/-- `hk1AFin m` is an involution: `(hk1AFin m) (hk1AFin m t) = t`. -/
@[simp]
lemma hk1AFin_hk1AFin (m : ℕ) (t : Fin (2 ^ m)) : hk1AFin m (hk1AFin m t) = t := by
  by_cases hm : 1 ≤ m
  · ext
    rw [hk1AFin_apply_val hm, hk1AFin_apply_val hm]
    split_ifs <;> omega
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [hk1AFin]

/-- `hk1AFin m ^ 2 = 1`. -/
@[simp]
lemma hk1AFin_sq (m : ℕ) : hk1AFin m ^ 2 = 1 := by
  ext t
  rw [sq, Equiv.Perm.mul_apply, hk1AFin_hk1AFin, Equiv.Perm.one_apply]

/-- Order of `hk1AFin m` is `2` whenever `1 ≤ m`. -/
theorem orderOf_hk1AFin {m : ℕ} (hm : 1 ≤ m) : orderOf (hk1AFin m) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (hk1AFin_sq m) ?_
  intro h1
  have hq : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ m)) ↦ (σ ⟨0, by omega⟩).1) h1
  rw [Equiv.Perm.one_apply, hk1AFin_apply_val hm] at h0
  simp at h0

private lemma fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by omega

private lemma hk1_one_lt_pred {m : ℕ} (hm : 3 ≤ m) : 1 < 2 ^ (m - 1) := by
  have := two_pow_pred_ge_four hm; omega

private lemma hk1_gf {m n : ℕ} (hm : 3 ≤ m) :
    (let x := if n < 2 ^ (m - 2) then 2 ^ (m - 1) - 2 * (n + 1)
       else 2 ^ (m - 1) + 2 * (n - 2 ^ (m - 2))
     if x < 2 ^ (m - 1) then 2 ^ (m - 2) - 1 - x / 2 else x / 2) = n := by
  have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
  dsimp only; split_ifs <;> omega

private lemma hk1_fg {m x : ℕ} (hm : 3 ≤ m) (heven : x % 2 = 0) :
    (let n := if x < 2 ^ (m - 1) then 2 ^ (m - 2) - 1 - x / 2 else x / 2
     if n < 2 ^ (m - 2) then 2 ^ (m - 1) - 2 * (n + 1)
     else 2 ^ (m - 1) + 2 * (n - 2 ^ (m - 2))) = x := by
  have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
  have hpos : 0 < 2 ^ (m - 2) := two_pow_pos_of_nat (m - 2)
  dsimp only; split_ifs <;> omega

/-- Coordinate equivalence `Fin 2 × Fin (2 ^ (m - 1)) ≃ Fin (2 ^ m)` sending
`(0, j) ↦ hk1Cycle1 m hm j` and `(1, j) ↦ hk1AFin m (hk1Cycle1 m hm j)`. -/
def hk1CoordEquiv {m : ℕ} (hm : 3 ≤ m) : Fin 2 × Fin (2 ^ (m - 1)) ≃ Fin (2 ^ m) where
  toFun p := if p.1 = 0 then hk1Cycle1 m hm p.2 else hk1AFin m (hk1Cycle1 m hm p.2)
  invFun t :=
    let tEven : Fin (2 ^ m) := if t.1 % 2 = 0 then t else hk1AFin m t
    (⟨t.1 % 2, Nat.mod_lt _ two_pos⟩,
     ⟨if tEven.1 < 2 ^ (m - 1) then 2 ^ (m - 2) - 1 - tEven.1 / 2 else tEven.1 / 2, by
      have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
      have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
      have hpos : 0 < 2 ^ (m - 2) := two_pow_pos_of_nat (m - 2)
      have ht : tEven.1 < 2 ^ m := tEven.isLt
      split_ifs <;> omega⟩)
  left_inv p := by
    rcases p with ⟨s, j⟩
    have hmod0 : (hk1Cycle1 m hm j).1 % 2 = 0 := hk1Cycle1_mod_two hm j
    have hmod1 : (hk1AFin m (hk1Cycle1 m hm j)).1 % 2 = 1 := by
      rw [hk1AFin_apply_val (by omega), hmod0, ite_eq_left rfl]
      omega
    dsimp only
    rcases fin2_cases s with rfl | rfl
    · simp only [ite_true]
      ext
      · change (hk1Cycle1 m hm j).1 % 2 = (0 : Fin 2).1
        rw [hmod0]; rfl
      · simp only [hmod0, ite_true]
        rw [hk1Cycle1_val]
        exact hk1_gf hm
    · simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false]
      ext
      · change (hk1AFin m (hk1Cycle1 m hm j)).1 % 2 = (1 : Fin 2).1
        rw [hmod1]; rfl
      · simp only [hmod1, show (1 = 0) = False from by decide, ite_false, hk1AFin_hk1AFin]
        rw [hk1Cycle1_val]
        exact hk1_gf hm
  right_inv t := by
    dsimp only
    have hfst0 : ((⟨t.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0) ↔ t.1 % 2 = 0 := by
      simp [Fin.ext_iff]
    by_cases ht : t.1 % 2 = 0
    · rw [ite_eq_left (hfst0.mpr ht)]
      ext
      rw [hk1Cycle1_val]
      simp only [ht, ite_true]
      exact hk1_fg hm ht
    · have heven : (hk1AFin m t).1 % 2 = 0 := by
        rw [hk1AFin_apply_val (by omega), ite_eq_right ht]
        omega
      rw [ite_eq_right (mt hfst0.mp ht)]
      have hcy : hk1Cycle1 m hm
          ⟨if (if t.1 % 2 = 0 then t else hk1AFin m t).1 < 2 ^ (m - 1)
           then 2 ^ (m - 2) - 1 - (if t.1 % 2 = 0 then t else hk1AFin m t).1 / 2
           else (if t.1 % 2 = 0 then t else hk1AFin m t).1 / 2, by
            have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
            have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
            have hpos : 0 < 2 ^ (m - 2) := two_pow_pos_of_nat (m - 2)
            have hte : (if t.1 % 2 = 0 then t else hk1AFin m t).1 < 2 ^ m :=
              (if t.1 % 2 = 0 then t else hk1AFin m t).isLt
            split_ifs <;> omega⟩ = hk1AFin m t := by
        ext
        rw [hk1Cycle1_val]
        simp only [ht, ite_false]
        exact hk1_fg hm heven
      rw [hcy, hk1AFin_hk1AFin]

/-- Evaluating `hk1CoordEquiv hm (0, j)` yields `hk1Cycle1 m hm j`. -/
lemma hk1CoordEquiv_zero {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1CoordEquiv hm (0, j) = hk1Cycle1 m hm j := rfl

/-- Evaluating `hk1CoordEquiv hm (1, j)` yields `hk1AFin m (hk1Cycle1 m hm j)`. -/
lemma hk1CoordEquiv_one {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1CoordEquiv hm (1, j) = hk1AFin m (hk1Cycle1 m hm j) := rfl

/-- Relating `hk1Cycle2` to `hk1CoordEquiv (1, k₀ - j)` where `k₀ = 2 ^ (m - 2) - 1`. -/
lemma hk1Cycle2_eq_coord {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1Cycle2 m hm j =
      hk1CoordEquiv hm (1, ⟨2 ^ (m - 2) - 1, by
        have hpos : 0 < 2 ^ (m - 2) := two_pow_pos_of_nat (m - 2)
        have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
        omega⟩ - j) := by
  have hq2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := two_pow_sub_two_mul_two (by omega)
  have hq : 2 * 2 ^ (m - 1) = 2 ^ m := two_pow_pred_mul_two (by omega)
  have hpos : 0 < 2 ^ (m - 2) := two_pow_pos_of_nat (m - 2)
  have hj := j.isLt
  rw [hk1CoordEquiv_one]
  ext
  rw [hk1AFin_apply_val (by omega), hk1Cycle1_mod_two hm, ite_eq_left rfl,
    hk1Cycle1_val, hk1Cycle2_val]
  have hsub_val :
      ((⟨2 ^ (m - 2) - 1, by omega⟩ - j : Fin (2 ^ (m - 1))) : ℕ) =
        if j.1 < 2 ^ (m - 2) then 2 ^ (m - 2) - 1 - j.1
        else 2 ^ (m - 1) + 2 ^ (m - 2) - 1 - j.1 := by
    rw [Fin.sub_def]
    dsimp only
    split_ifs with h
    · have hlt : 2 ^ (m - 1) - j.1 + (2 ^ (m - 2) - 1) =
          (2 ^ (m - 2) - 1 - j.1) + 2 ^ (m - 1) := by omega
      rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hsub_val]
  split_ifs with h1 h2 <;> omega

/-- In `hk1CoordEquiv` coordinates, `hk1AFin m` swaps `(s, j)` with `(1 - s, j)`. -/
lemma hk1AFin_coord {m : ℕ} (hm : 3 ≤ m) (s : Fin 2) (j : Fin (2 ^ (m - 1))) :
    hk1AFin m (hk1CoordEquiv hm (s, j)) = hk1CoordEquiv hm (1 - s, j) := by
  rcases fin2_cases s with rfl | rfl
  · rw [hk1CoordEquiv_zero, show (1 - 0 : Fin 2) = 1 from by decide, hk1CoordEquiv_one]
  · rw [hk1CoordEquiv_one, show (1 - 1 : Fin 2) = 0 from by decide, hk1CoordEquiv_zero,
      hk1AFin_hk1AFin]

/-- The generator `b` on `Fin (2 ^ m)`, defined via `hk1CoordEquiv` as
`(0, j) ↦ (0, j + 1)` and `(1, j) ↦ (1, j - 1)`. -/
def hk1BFin (m : ℕ) (hm : 3 ≤ m) : Equiv.Perm (Fin (2 ^ m)) :=
  let rot : Equiv.Perm (Fin (2 ^ (m - 1))) := finRotate (2 ^ (m - 1))
  let step : Equiv.Perm (Fin 2 × Fin (2 ^ (m - 1))) :=
    { toFun := fun p ↦ (p.1, if p.1 = 0 then rot p.2 else rot.symm p.2)
      invFun := fun p ↦ (p.1, if p.1 = 0 then rot.symm p.2 else rot p.2)
      left_inv := fun p ↦ by rcases p with ⟨s, j⟩; dsimp only; split_ifs <;> simp
      right_inv := fun p ↦ by rcases p with ⟨s, j⟩; dsimp only; split_ifs <;> simp }
  (hk1CoordEquiv hm).permCongr step

private lemma finRotate_two_pow_apply {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    finRotate (2 ^ (m - 1)) j = j + 1 := by
  have hge := hk1_one_lt_pred hm
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt hge]

private lemma finRotate_two_pow_symm_apply {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    (finRotate (2 ^ (m - 1))).symm j = j - 1 := by
  apply (finRotate (2 ^ (m - 1))).injective
  rw [Equiv.apply_symm_apply, finRotate_two_pow_apply hm, sub_add_cancel]

@[simp]
lemma hk1BFin_coord_zero {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1BFin m hm (hk1CoordEquiv hm (0, j)) = hk1CoordEquiv hm (0, j + 1) := by
  simp only [hk1BFin, Equiv.permCongr_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    ite_true, finRotate_two_pow_apply hm]

@[simp]
lemma hk1BFin_coord_one {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1BFin m hm (hk1CoordEquiv hm (1, j)) = hk1CoordEquiv hm (1, j - 1) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hk1BFin, Equiv.permCongr_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    ite_eq_right hne, finRotate_two_pow_symm_apply hm]

/-- `hk1BFin m hm` shifts `hk1Cycle1` forward by `1`: `b (hk1Cycle1 j) = hk1Cycle1 (j + 1)`. -/
theorem hk1BFin_hk1Cycle1 {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1BFin m hm (hk1Cycle1 m hm j) = hk1Cycle1 m hm (j + 1) := by
  rw [← hk1CoordEquiv_zero hm j, hk1BFin_coord_zero, hk1CoordEquiv_zero]

/-- `hk1BFin m hm` shifts `hk1Cycle2` forward by `1`: `b (hk1Cycle2 j) = hk1Cycle2 (j + 1)`. -/
theorem hk1BFin_hk1Cycle2 {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 ^ (m - 1))) :
    hk1BFin m hm (hk1Cycle2 m hm j) = hk1Cycle2 m hm (j + 1) := by
  rw [hk1Cycle2_eq_coord hm j, hk1Cycle2_eq_coord hm (j + 1), hk1BFin_coord_one]
  congr 2
  rw [sub_add_eq_sub_sub]

/-- Explicit action of `(hk1BFin m hm) ^ k` on `hk1CoordEquiv hm (s, j)`. -/
lemma hk1BFin_pow_coord {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (s : Fin 2) (j : Fin (2 ^ (m - 1))) :
    (hk1BFin m hm ^ k) (hk1CoordEquiv hm (s, j)) =
      hk1CoordEquiv hm (s, if s = 0 then
        j + ⟨k % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩
      else
        j - ⟨k % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩) := by
  have h1 : (⟨1 % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ : Fin (2 ^ (m - 1))) =
      1 := by
    ext; simp [Nat.mod_eq_of_lt (hk1_one_lt_pred hm)]
  induction k with
  | zero =>
    have h0 : (⟨0 % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ : Fin (2 ^ (m - 1))) =
        0 := rfl
    rw [pow_zero, Equiv.Perm.one_apply, h0]
    split_ifs <;> simp
  | succ k ih =>
    have hsucc : (⟨(k + 1) % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ :
        Fin (2 ^ (m - 1))) =
        ⟨k % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ +
          ⟨1 % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ := by
      ext; simp [Fin.val_add, Nat.add_mod]
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    rcases fin2_cases s with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, hk1BFin_coord_zero, hsucc, h1, add_assoc]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right hne, ite_eq_right hne, hk1BFin_coord_one, hsucc, h1, sub_add_eq_sub_sub]

/-- Order of `hk1BFin m hm` is `2 ^ (m - 1)`. -/
theorem orderOf_hk1BFin {m : ℕ} (hm : 3 ≤ m) :
    orderOf (hk1BFin m hm) = 2 ^ (m - 1) := by
  have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
  rw [orderOf_eq_iff hpos]
  refine ⟨?_, fun k hk hkpos hpow ↦ ?_⟩
  · ext t
    obtain ⟨⟨s, j⟩, rfl⟩ := (hk1CoordEquiv hm).surjective t
    rw [hk1BFin_pow_coord hm (2 ^ (m - 1)) s j, Equiv.Perm.one_apply]
    have h0 : (⟨2 ^ (m - 1) % 2 ^ (m - 1), Nat.mod_lt _ hpos⟩ : Fin (2 ^ (m - 1))) = 0 := by
      ext; simp
    rw [h0]
    split_ifs <;> simp
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ m)) ↦
        (hk1CoordEquiv hm).symm (σ (hk1CoordEquiv hm (0, 0)))) hpow
    rw [hk1BFin_pow_coord hm k 0 0, Equiv.Perm.one_apply, ite_eq_left rfl, zero_add,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
    have hfin := congrArg (fun p : Fin 2 × Fin (2 ^ (m - 1)) ↦ p.2.1) h0
    dsimp only at hfin
    rw [Nat.mod_eq_of_lt hk] at hfin
    exact hkpos.ne' hfin

/-- Dihedral relation `a * b = b⁻¹ * a` on `Fin (2 ^ m)`. -/
theorem hk1AFin_mul_bFin {m : ℕ} (hm : 3 ≤ m) :
    hk1AFin m * hk1BFin m hm = (hk1BFin m hm)⁻¹ * hk1AFin m := by
  rw [eq_inv_mul_iff_mul_eq]
  ext t
  obtain ⟨⟨s, j⟩, rfl⟩ := (hk1CoordEquiv hm).surjective t
  simp only [Equiv.Perm.mul_apply]
  rcases fin2_cases s with rfl | rfl
  · rw [hk1BFin_coord_zero, hk1AFin_coord hm 0 (j + 1), hk1AFin_coord hm 0 j]
    have h1 : (1 - 0 : Fin 2) = 1 := by decide
    rw [h1, hk1BFin_coord_one]
    congr 2
    rw [add_sub_cancel_right]
  · rw [hk1BFin_coord_one, hk1AFin_coord hm 1 (j - 1), hk1AFin_coord hm 1 j]
    have h0 : (1 - 1 : Fin 2) = 0 := by decide
    rw [h0, hk1BFin_coord_zero]
    congr 2
    rw [sub_add_cancel]

/-- The subgroup `G = ⟨a, b⟩ ≤ Equiv.Perm (Fin (2 ^ m))` of order `2 ^ m`. -/
def hk1GroupFin (m : ℕ) (hm : 3 ≤ m) : Subgroup (Equiv.Perm (Fin (2 ^ m))) :=
  Subgroup.closure {hk1AFin m, hk1BFin m hm}

/-- Membership of `hk1AFin m` in `hk1GroupFin m hm`. -/
lemma hk1AFin_mem_hk1GroupFin {m : ℕ} (hm : 3 ≤ m) : hk1AFin m ∈ hk1GroupFin m hm :=
  Subgroup.subset_closure (by simp)

/-- Membership of `hk1BFin m hm` in `hk1GroupFin m hm`. -/
lemma hk1BFin_mem_hk1GroupFin {m : ℕ} (hm : 3 ≤ m) : hk1BFin m hm ∈ hk1GroupFin m hm :=
  Subgroup.subset_closure (by simp)

/-- Action of `b ^ j * a ^ i` on `hk1CoordEquiv hm (0, 0)`. -/
private lemma hk1BFin_pow_mul_aFin_pow_coord_zero {m : ℕ} (hm : 3 ≤ m)
    (i : Fin 2) (j : Fin (2 ^ (m - 1))) :
    (hk1BFin m hm ^ j.1 * hk1AFin m ^ i.1) (hk1CoordEquiv hm (0, 0)) =
      hk1CoordEquiv hm (i, if i = 0 then j else -j) := by
  have hj_mod : (⟨j.1 % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ :
      Fin (2 ^ (m - 1))) = j := by
    ext; exact Nat.mod_eq_of_lt j.isLt
  rw [Equiv.Perm.mul_apply]
  rcases fin2_cases i with rfl | rfl
  · rw [Fin.val_zero, pow_zero, Equiv.Perm.one_apply, hk1BFin_pow_coord hm j.1 0 0,
      ite_eq_left rfl, ite_eq_left rfl, zero_add, hj_mod]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.val_one, pow_one, hk1AFin_coord hm 0 0,
      show (1 - 0 : Fin 2) = 1 from by decide,
      hk1BFin_pow_coord hm j.1 1 0, ite_eq_right hne, ite_eq_right hne, zero_sub, hj_mod]

/-- Normal-form characterization of `hk1GroupFin m hm`: every element equals `b ^ j * a ^ i`
for unique `j : Fin (2 ^ (m - 1))` and `i : Fin 2`. -/
theorem mem_hk1GroupFin_iff {m : ℕ} (hm : 3 ≤ m) {g : Equiv.Perm (Fin (2 ^ m))} :
    g ∈ hk1GroupFin m hm ↔
      ∃ (i : Fin 2) (j : Fin (2 ^ (m - 1))), g = hk1BFin m hm ^ j.1 * hk1AFin m ^ i.1 := by
  have hordB : orderOf (hk1BFin m hm) = 2 ^ (m - 1) := orderOf_hk1BFin hm
  have hconj : hk1AFin m * hk1BFin m hm = (hk1BFin m hm)⁻¹ * hk1AFin m := hk1AFin_mul_bFin hm
  have ha_inv : (hk1AFin m)⁻¹ = hk1AFin m :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hk1AFin_sq m)
  have hb_inv : (hk1BFin m hm)⁻¹ = hk1BFin m hm ^ (2 ^ (m - 1) - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos (m - 1)), ← hordB, pow_orderOf_eq_one]
  have hab_pow : ∀ k : ℕ, ∃ k' : ℕ,
      hk1AFin m * hk1BFin m hm ^ k = hk1BFin m hm ^ k' * hk1AFin m := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨k', hk'⟩ := ih
      refine ⟨k' + (2 ^ (m - 1) - 1), ?_⟩
      calc hk1AFin m * hk1BFin m hm ^ (k + 1)
          = (hk1AFin m * hk1BFin m hm ^ k) * hk1BFin m hm := by rw [pow_succ, mul_assoc]
        _ = (hk1BFin m hm ^ k' * hk1AFin m) * hk1BFin m hm := by rw [hk']
        _ = hk1BFin m hm ^ k' * (hk1AFin m * hk1BFin m hm) := by rw [mul_assoc]
        _ = hk1BFin m hm ^ k' * ((hk1BFin m hm)⁻¹ * hk1AFin m) := by rw [hconj]
        _ = hk1BFin m hm ^ k' * (hk1BFin m hm ^ (2 ^ (m - 1) - 1) * hk1AFin m) := by rw [hb_inv]
        _ = hk1BFin m hm ^ (k' + (2 ^ (m - 1) - 1)) * hk1AFin m := by rw [← mul_assoc, ← pow_add]
  have ha_pow_b_pow : ∀ u v : ℕ, ∃ v' : ℕ,
      hk1AFin m ^ u * hk1BFin m hm ^ v = hk1BFin m hm ^ v' * hk1AFin m ^ u := by
    intro u v
    induction u generalizing v with
    | zero => exact ⟨v, by simp⟩
    | succ u ih =>
      obtain ⟨v₁, hv₁⟩ := ih v
      obtain ⟨v₂, hv₂⟩ := hab_pow v₁
      refine ⟨v₂, ?_⟩
      calc hk1AFin m ^ (u + 1) * hk1BFin m hm ^ v
          = hk1AFin m * (hk1AFin m ^ u * hk1BFin m hm ^ v) := by rw [pow_succ', mul_assoc]
        _ = hk1AFin m * (hk1BFin m hm ^ v₁ * hk1AFin m ^ u) := by rw [hv₁]
        _ = (hk1AFin m * hk1BFin m hm ^ v₁) * hk1AFin m ^ u := by rw [← mul_assoc]
        _ = (hk1BFin m hm ^ v₂ * hk1AFin m) * hk1AFin m ^ u := by rw [hv₂]
        _ = hk1BFin m hm ^ v₂ * hk1AFin m ^ (u + 1) := by rw [mul_assoc, ← pow_succ']
  constructor
  · intro hg
    have hraw : ∃ u v : ℕ, g = hk1BFin m hm ^ v * hk1AFin m ^ u := by
      refine Subgroup.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hg
      · rintro x (rfl | rfl)
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      · rintro x y _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        obtain ⟨v', hv'⟩ := ha_pow_b_pow u₁ v₂
        refine ⟨u₁ + u₂, v₁ + v', ?_⟩
        calc (hk1BFin m hm ^ v₁ * hk1AFin m ^ u₁) * (hk1BFin m hm ^ v₂ * hk1AFin m ^ u₂)
            = hk1BFin m hm ^ v₁ * (hk1AFin m ^ u₁ * hk1BFin m hm ^ v₂) * hk1AFin m ^ u₂ := by
              simp only [mul_assoc]
          _ = hk1BFin m hm ^ v₁ * (hk1BFin m hm ^ v' * hk1AFin m ^ u₁) * hk1AFin m ^ u₂ := by
              rw [hv']
          _ = hk1BFin m hm ^ (v₁ + v') * hk1AFin m ^ (u₁ + u₂) := by
              simp only [mul_assoc, pow_add]
      · rintro x _ ⟨u, v, rfl⟩
        have hua : (hk1AFin m ^ u)⁻¹ = hk1AFin m ^ u := by rw [← inv_pow, ha_inv]
        have hvb : (hk1BFin m hm ^ v)⁻¹ = hk1BFin m hm ^ (v * (2 ^ (m - 1) - 1)) := by
          rw [← inv_pow, hb_inv, ← pow_mul, mul_comm]
        rw [mul_inv_rev, hua, hvb]
        obtain ⟨v', hv'⟩ := ha_pow_b_pow u (v * (2 ^ (m - 1) - 1))
        exact ⟨u, v', hv'⟩
    obtain ⟨u, v, rfl⟩ := hraw
    have ha_mod : hk1AFin m ^ u = hk1AFin m ^ (u % 2) := by
      conv_lhs => rw [← Nat.div_add_mod u 2, pow_add, pow_mul, hk1AFin_sq, one_pow, one_mul]
    have hb_mod : hk1BFin m hm ^ v = hk1BFin m hm ^ (v % 2 ^ (m - 1)) := by
      rw [← hordB, pow_mod_orderOf]
    rw [ha_mod, hb_mod]
    exact ⟨⟨u % 2, Nat.mod_lt _ two_pos⟩,
      ⟨v % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk1BFin_mem_hk1GroupFin hm) j.1)
      (Subgroup.pow_mem _ (hk1AFin_mem_hk1GroupFin hm) i.1)

private lemma hk1BFin_pow_mul_aFin_pow_inj {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (fun p : Fin 2 × Fin (2 ^ (m - 1)) ↦
      hk1BFin m hm ^ p.2.1 * hk1AFin m ^ p.1.1) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ m)) ↦
    (hk1CoordEquiv hm).symm (σ (hk1CoordEquiv hm (0, 0)))) h
  rw [hk1BFin_pow_mul_aFin_pow_coord_zero hm i₁ j₁,
    hk1BFin_pow_mul_aFin_pow_coord_zero hm i₂ j₂,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
  have hi : i₁ = i₂ := congrArg Prod.fst h0
  subst hi
  have hj := congrArg Prod.snd h0
  rcases fin2_cases i₁ with rfl | rfl <;> dsimp only at hj
  · rw [ite_eq_left rfl, ite_eq_left rfl] at hj
    exact Prod.ext rfl hj
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right hne, ite_eq_right hne] at hj
    exact Prod.ext rfl (neg_inj.mp hj)

/-- Order of `hk1GroupFin m hm` is `2 ^ m`. -/
theorem card_hk1GroupFin {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (hk1GroupFin m hm) = 2 ^ m := by
  let f : Fin 2 × Fin (2 ^ (m - 1)) → hk1GroupFin m hm := fun p ↦
    ⟨hk1BFin m hm ^ p.2.1 * hk1AFin m ^ p.1.1,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk1BFin_mem_hk1GroupFin hm) p.2.1)
        (Subgroup.pow_mem _ (hk1AFin_mem_hk1GroupFin hm) p.1.1)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ hk1BFin_pow_mul_aFin_pow_inj hm (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨i, j, rfl⟩ := (mem_hk1GroupFin_iff hm).mp hg
    exact ⟨(i, j), rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  exact two_pow_pred_mul_two (by omega)

/-- Every non-identity element of `hk1GroupFin m hm` acts without fixed points on
`Fin (2 ^ m)`. -/
theorem hk1GroupFin_fixedPointFree {m : ℕ} (hm : 3 ≤ m)
    {g : Equiv.Perm (Fin (2 ^ m))} (hg : g ∈ hk1GroupFin m hm) (hg1 : g ≠ 1)
    (t : Fin (2 ^ m)) : g t ≠ t := by
  obtain ⟨i, j, rfl⟩ := (mem_hk1GroupFin_iff hm).mp hg
  obtain ⟨⟨s, k⟩, rfl⟩ := (hk1CoordEquiv hm).surjective t
  have hj_mod : (⟨j.1 % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ :
      Fin (2 ^ (m - 1))) = j := by
    ext; exact Nat.mod_eq_of_lt j.isLt
  intro hfix
  rcases fin2_cases i with rfl | rfl
  · simp only [Fin.val_zero, pow_zero, mul_one] at hfix hg1
    rw [hk1BFin_pow_coord hm j.1 s k] at hfix
    have hk := congrArg (fun x ↦ ((hk1CoordEquiv hm).symm x).2) hfix
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hj_mod] at hk
    have hj0 : j = 0 := by
      split_ifs at hk
      · exact left_eq_add.mp hk.symm
      · exact sub_eq_self.mp hk
    apply hg1; rw [hj0, Fin.val_zero, pow_zero]
  · rw [Equiv.Perm.mul_apply, Fin.val_one, pow_one, hk1AFin_coord hm s k,
      hk1BFin_pow_coord hm j.1 (1 - s) k] at hfix
    have hs := congrArg (fun x ↦ ((hk1CoordEquiv hm).symm x).1) hfix
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hs
    rcases fin2_cases s with rfl | rfl <;> simp at hs

end FinConstruction

section FieldConstruction

variable {F : Type*}

/-- Conjugation isomorphism `Equiv.Perm (Fin (2 ^ m)) ≃* Equiv.Perm F` induced by a bijection
`e : F ≃ Fin (2 ^ m)`. -/
def hk1PermCongrEquiv {m : ℕ} (e : F ≃ Fin (2 ^ m)) :
    Equiv.Perm (Fin (2 ^ m)) ≃* Equiv.Perm F :=
  Equiv.permCongrHom e.symm

lemma hk1PermCongrEquiv_apply {m : ℕ} (e : F ≃ Fin (2 ^ m))
    (σ : Equiv.Perm (Fin (2 ^ m))) (x : F) :
    hk1PermCongrEquiv e σ x = e.symm (σ (e x)) := rfl

/-- The generator `a` in `Equiv.Perm F` transported from `hk1AFin m` via `e : F ≃ Fin (2 ^ m)`. -/
def hk1A {m : ℕ} (e : F ≃ Fin (2 ^ m)) : Equiv.Perm F :=
  hk1PermCongrEquiv e (hk1AFin m)

/-- The generator `b` in `Equiv.Perm F` transported from `hk1BFin m hm` via
`e : F ≃ Fin (2 ^ m)`. -/
def hk1B {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) : Equiv.Perm F :=
  hk1PermCongrEquiv e (hk1BFin m hm)

/-- The subgroup `G = ⟨a, b⟩ ≤ Equiv.Perm F` transported via `e : F ≃ Fin (2 ^ m)`. -/
def hk1Group {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) : Subgroup (Equiv.Perm F) :=
  (hk1GroupFin m hm).map (hk1PermCongrEquiv e).toMonoidHom

/-- Expresses `hk1Group e hm` as the subgroup generated by `hk1A e` and `hk1B e hm`. -/
theorem hk1Group_eq_closure {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    hk1Group e hm = Subgroup.closure {hk1A e, hk1B e hm} := by
  simp only [hk1Group, hk1GroupFin, MonoidHom.map_closure, Set.image_insert_eq,
    Set.image_singleton, MulEquiv.coe_toMonoidHom]
  rfl

/-- The first generator `hk1A e` belongs to `hk1Group e hm`. -/
theorem hk1A_mem_hk1Group {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    hk1A e ∈ hk1Group e hm :=
  ⟨hk1AFin m, hk1AFin_mem_hk1GroupFin hm, rfl⟩

/-- The second generator `hk1B e hm` belongs to `hk1Group e hm`. -/
theorem hk1B_mem_hk1Group {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    hk1B e hm ∈ hk1Group e hm :=
  ⟨hk1BFin m hm, hk1BFin_mem_hk1GroupFin hm, rfl⟩

/-- The generator `hk1A e` satisfies `hk1A e ^ 2 = 1` for every `m : ℕ`. -/
@[simp]
theorem hk1A_sq {m : ℕ} (e : F ≃ Fin (2 ^ m)) : hk1A e ^ 2 = 1 := by
  rw [hk1A, ← map_pow, hk1AFin_sq, map_one]

/-- The generator `hk1A e` has order `2` whenever `1 ≤ m`. -/
theorem orderOf_hk1A {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 1 ≤ m) :
    orderOf (hk1A e) = 2 := by
  rw [hk1A, (hk1PermCongrEquiv e).orderOf_eq, orderOf_hk1AFin hm]

/-- The generator `hk1B e hm` has order `2 ^ (m - 1)` for `3 ≤ m`. -/
theorem orderOf_hk1B {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    orderOf (hk1B e hm) = 2 ^ (m - 1) := by
  rw [hk1B, (hk1PermCongrEquiv e).orderOf_eq, orderOf_hk1BFin hm]

/-- Dihedral conjugation relation `hk1A e * hk1B e hm = (hk1B e hm)⁻¹ * hk1A e`. -/
theorem hk1A_mul_hk1B {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    hk1A e * hk1B e hm = (hk1B e hm)⁻¹ * hk1A e := by
  simp only [hk1A, hk1B, ← map_inv, ← map_mul]
  exact congrArg (hk1PermCongrEquiv e) (hk1AFin_mul_bFin hm)

/-- Conjugation identity `hk1A e * hk1B e hm ^ k = (hk1B e hm ^ k)⁻¹ * hk1A e` for `k : ℕ`. -/
theorem hk1A_mul_hk1B_pow {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) (k : ℕ) :
    hk1A e * hk1B e hm ^ k = (hk1B e hm ^ k)⁻¹ * hk1A e := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc hk1A e * hk1B e hm ^ (k + 1)
        = (hk1A e * hk1B e hm ^ k) * hk1B e hm := by rw [pow_succ, mul_assoc]
      _ = ((hk1B e hm ^ k)⁻¹ * hk1A e) * hk1B e hm := by rw [ih]
      _ = (hk1B e hm ^ k)⁻¹ * (hk1A e * hk1B e hm) := by rw [mul_assoc]
      _ = (hk1B e hm ^ k)⁻¹ * ((hk1B e hm)⁻¹ * hk1A e) := by rw [hk1A_mul_hk1B e hm]
      _ = (hk1B e hm * hk1B e hm ^ k)⁻¹ * hk1A e := by rw [← mul_assoc, ← mul_inv_rev]
      _ = (hk1B e hm ^ (k + 1))⁻¹ * hk1A e := by rw [← pow_succ']

/-- The normal-form map `(i, j) ↦ hk1B e hm ^ j.1 * hk1A e ^ i.1` is injective. -/
theorem hk1B_pow_mul_hk1A_inj {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    Function.Injective (fun p : Fin 2 × Fin (2 ^ (m - 1)) ↦
      hk1B e hm ^ p.2.1 * hk1A e ^ p.1.1) := by
  intro p₁ p₂ h
  apply hk1BFin_pow_mul_aFin_pow_inj hm
  apply (hk1PermCongrEquiv e).injective
  simpa only [hk1A, hk1B, map_mul, map_pow] using h

/-- Normal-form characterization of `hk1Group e hm`: `g ∈ hk1Group e hm` iff
`g = hk1B e hm ^ j.1 * hk1A e ^ i.1` for some `i : Fin 2` and `j : Fin (2 ^ (m - 1))`. -/
theorem mem_hk1Group_iff {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) {g : Equiv.Perm F} :
    g ∈ hk1Group e hm ↔
      ∃ (i : Fin 2) (j : Fin (2 ^ (m - 1))), g = hk1B e hm ^ j.1 * hk1A e ^ i.1 := by
  constructor
  · rintro ⟨g₀, hg₀, rfl⟩
    obtain ⟨i, j, rfl⟩ := (mem_hk1GroupFin_iff hm).mp hg₀
    exact ⟨i, j, by simp [hk1A, hk1B]⟩
  · rintro ⟨i, j, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk1B_mem_hk1Group e hm) j.1)
      (Subgroup.pow_mem _ (hk1A_mem_hk1Group e hm) i.1)

/-- The subgroup `hk1Group e hm` has cardinality `2 ^ m` for `3 ≤ m`. -/
theorem card_hk1Group {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    Nat.card (hk1Group e hm) = 2 ^ m := by
  have hmap : hk1GroupFin m hm ≃* hk1Group e hm :=
    (hk1PermCongrEquiv e).subgroupMap (hk1GroupFin m hm)
  rw [← Nat.card_congr hmap.toEquiv]
  exact card_hk1GroupFin hm

/-- Every non-identity element of `hk1Group e hm` acts without fixed points on `F`. -/
theorem hk1Group_fixedPointFree {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {g : Equiv.Perm F} (hg : g ∈ hk1Group e hm) (hg1 : g ≠ 1) (x : F) : g x ≠ x := by
  rcases hg with ⟨g₀, hg₀, rfl⟩
  have hg₀1 : g₀ ≠ 1 := fun h ↦ hg1 (by simp [h])
  intro hfix
  apply hk1GroupFin_fixedPointFree hm hg₀ hg₀1 (e x)
  apply e.symm.injective
  simpa [hk1PermCongrEquiv_apply] using hfix

/-- The generator `hk1A e` does not lie in the cyclic subgroup generated by `hk1B e hm`. -/
theorem hk1A_notMem_zpowers_hk1B {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    hk1A e ∉ Subgroup.zpowers (hk1B e hm) := by
  intro hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hfin : (hk1BFin m hm) ^ z = hk1AFin m := by
    apply (hk1PermCongrEquiv e).injective
    simpa [hk1A, hk1B] using hz
  have hpow : ∃ k : ℕ, hk1BFin m hm ^ k = hk1AFin m := by
    cases z with
    | ofNat k => exact ⟨k, by simpa using hfin⟩
    | negSucc k =>
      have hb_inv : (hk1BFin m hm)⁻¹ = hk1BFin m hm ^ (2 ^ (m - 1) - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos (m - 1)), ← orderOf_hk1BFin hm,
          pow_orderOf_eq_one]
      refine ⟨(2 ^ (m - 1) - 1) * (k + 1), ?_⟩
      rw [pow_mul, ← hb_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
      simpa [Int.negSucc_eq] using hfin
  obtain ⟨k, hk⟩ := hpow
  have hpt := congrArg (fun σ : Equiv.Perm (Fin (2 ^ m)) ↦
    ((hk1CoordEquiv hm).symm (σ (hk1CoordEquiv hm (0, 0)))).1) hk
  rw [hk1BFin_pow_coord hm k 0 0, hk1AFin_coord hm 0 0,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpt
  dsimp only at hpt
  exact absurd hpt (by decide)

private lemma hk1_card_field_eq {m : ℕ} [Fintype F] (e : F ≃ Fin (2 ^ m)) :
    Fintype.card F = 2 ^ m :=
  (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Canonical equivalence `F ≃ Fin (2 ^ m)` obtained from a field enumeration
`c : Fin (Fintype.card F) ≃ F` and cardinality proof `hq : Fintype.card F = 2 ^ m`. -/
def hk1EquivOfCard {m : ℕ} [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 2 ^ m) : F ≃ Fin (2 ^ m) :=
  c.symm.trans (finCongr hq)

/-- Permutation polynomial tuple whose range equals the carrier of `hk1Group e hm`. -/
noncomputable def hk1PPTuple {m : ℕ} [Fintype F]
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
  let hcard : Fintype.card F = 2 * 2 ^ (m - 1) := by
    rw [hk1_card_field_eq e, mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  let idx : Fin (Fintype.card F) ≃ Fin 2 × Fin (2 ^ (m - 1)) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  let β : Fin (Fintype.card F) → Equiv.Perm F :=
    fun k ↦ hk1B e hm ^ (idx k).2.1 * hk1A e ^ (idx k).1.1
  ⟨β, fun i j hij x hfix ↦ by
    have hmem : β i * (β j)⁻¹ ∈ hk1Group e hm :=
      (hk1Group e hm).mul_mem
        ((hk1Group e hm).mul_mem ((hk1Group e hm).pow_mem (hk1B_mem_hk1Group e hm) _)
          ((hk1Group e hm).pow_mem (hk1A_mem_hk1Group e hm) _))
        ((hk1Group e hm).inv_mem
          ((hk1Group e hm).mul_mem ((hk1Group e hm).pow_mem (hk1B_mem_hk1Group e hm) _)
            ((hk1Group e hm).pow_mem (hk1A_mem_hk1Group e hm) _)))
    have hne : β i * (β j)⁻¹ ≠ 1 :=
      fun h1 ↦ hij (idx.injective (hk1B_pow_mul_hk1A_inj e hm (mul_inv_eq_one.mp h1)))
    exact hk1Group_fixedPointFree e hm hmem hne x hfix⟩

/-- Explicit permutation group polynomial corresponding to `hk1Group e hm`. -/
noncomputable def hk1PGP {m : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    ReducedBivariateLPP F :=
  (bivariateLPPEquivPPTuple c).symm (hk1PPTuple e hm)

/-- The tuple `hk1PPTuple e hm` has range equal to the underlying set of `hk1Group e hm`. -/
theorem hk1PPTuple_range {m : ℕ} [Fintype F]
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    Set.range (hk1PPTuple e hm).1 = (hk1Group e hm : Set (Equiv.Perm F)) := by
  let hcard : Fintype.card F = 2 * 2 ^ (m - 1) :=
    (hk1_card_field_eq e).trans (two_pow_pred_mul_two (by omega)).symm
  let idx : Fin (Fintype.card F) ≃ Fin 2 × Fin (2 ^ (m - 1)) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  ext g
  simp only [Set.mem_range, SetLike.mem_coe, mem_hk1Group_iff e hm]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(idx k).1, (idx k).2, rfl⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨idx.symm (i, j), ?_⟩
    change hk1B e hm ^ (idx (idx.symm (i, j))).2.1 *
      hk1A e ^ (idx (idx.symm (i, j))).1.1 = hk1B e hm ^ j.1 * hk1A e ^ i.1
    rw [Equiv.apply_symm_apply]

/-- `hk1PGP c e hm` is a permutation group polynomial with associated subgroup `hk1Group e hm`. -/
theorem isPermutationGroupPoly_hk1PGP {m : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    IsPermutationGroupPoly c (hk1PGP c e hm) ∧
      associatedSubgroup c (hk1PGP c e hm) = hk1Group e hm :=
  isPermutationGroupPoly_symm_of_eq c (hk1PPTuple e hm) (hk1PPTuple_range e hm)

/-- Existence of an explicit PGP for `hk1Group` given only `c : Fin (Fintype.card F) ≃ F` and
`hq : Fintype.card F = 2 ^ m` ($m \ge 3$). -/
theorem exists_hk1PGP_of_card_eq {m : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 2 ^ m) (hm : 3 ≤ m) :
    ∃ f : ReducedBivariateLPP F,
      IsPermutationGroupPoly c f ∧
        associatedSubgroup c f = hk1Group (hk1EquivOfCard c hq) hm :=
  ⟨hk1PGP c (hk1EquivOfCard c hq) hm,
    isPermutationGroupPoly_hk1PGP c (hk1EquivOfCard c hq) hm⟩

end FieldConstruction

section HK1Enumeration

/-- The normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of permutations `h : Equiv.Perm F`
conjugating `(hk1A e, hk1B e hm)` to `(b^{j_1} a^{i_1}, b^{j_2} a^{i_2})`. -/
def hk1NormalizerPiece {F : Type*} {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (i₁ : Fin 2) (j₁ : Fin (2 ^ (m - 1))) (i₂ : Fin 2) (j₂ : Fin (2 ^ (m - 1))) :
    Set (Equiv.Perm F) :=
  normalizerPiece (hk1A e) (hk1B e hm)
    (hk1B e hm ^ j₁.1 * hk1A e ^ i₁.1) (hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1)

/-- Unfolding lemma for `hk1NormalizerPiece`. -/
lemma hk1NormalizerPiece_def {F : Type*} {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (i₁ : Fin 2) (j₁ : Fin (2 ^ (m - 1))) (i₂ : Fin 2) (j₂ : Fin (2 ^ (m - 1))) :
    hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ =
      normalizerPiece (hk1A e) (hk1B e hm)
        (hk1B e hm ^ j₁.1 * hk1A e ^ i₁.1) (hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1) := rfl

/-- Membership criterion for the normalizer fiber `hk1NormalizerPiece e hm i₁ j₁ i₂ j₂`. -/
@[simp, grind =]
theorem mem_hk1NormalizerPiece_iff {F : Type*} {m : ℕ} (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {i₁ : Fin 2} {j₁ : Fin (2 ^ (m - 1))} {i₂ : Fin 2} {j₂ : Fin (2 ^ (m - 1))}
    {h : Equiv.Perm F} :
    h ∈ hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ ↔
      h * hk1A e * h⁻¹ = hk1B e hm ^ j₁.1 * hk1A e ^ i₁.1 ∧
        h * hk1B e hm * h⁻¹ = hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1 :=
  Iff.rfl

private lemma hk1Group_transitive {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) (x₀ y : F) :
    ∃ g ∈ hk1Group e hm, g x₀ = y := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  classical
  let _ := Fintype.ofFinite (hk1Group e hm)
  let orbit : hk1Group e hm → F := fun g ↦ (g : Equiv.Perm F) x₀
  have hinj : Function.Injective orbit := by
    intro g₁ g₂ h12
    have h12' : (g₁ : Equiv.Perm F) x₀ = (g₂ : Equiv.Perm F) x₀ := h12
    by_contra hne
    have hne1 : (g₂ : Equiv.Perm F)⁻¹ * (g₁ : Equiv.Perm F) ≠ 1 := by
      intro h1
      exact hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)
    have hfix : ((g₂ : Equiv.Perm F)⁻¹ * (g₁ : Equiv.Perm F)) x₀ = x₀ := by
      rw [Equiv.Perm.mul_apply]
      change (g₂ : Equiv.Perm F).symm ((g₁ : Equiv.Perm F) x₀) = x₀
      rw [h12']
      exact (g₂ : Equiv.Perm F).symm_apply_apply x₀
    exact hk1Group_fixedPointFree e hm
      ((hk1Group e hm).mul_mem ((hk1Group e hm).inv_mem g₂.2) g₁.2) hne1 x₀ hfix
  have hbij : Function.Bijective orbit :=
    (Fintype.bijective_iff_injective_and_card orbit).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_hk1Group e hm, hk1_card_field_eq e]⟩
  obtain ⟨⟨g, hg⟩, hgx⟩ := hbij.surjective y
  exact ⟨g, hg, hgx⟩

/-- Each normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of `hk1Group e hm`
has cardinality at most `2 ^ m`. -/
theorem natCard_hk1NormalizerPiece_le {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (i₁ : Fin 2) (j₁ : Fin (2 ^ (m - 1))) (i₂ : Fin 2) (j₂ : Fin (2 ^ (m - 1))) :
    Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂) ≤ 2 ^ m := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  let x₀ : F := e.symm 0
  let ψ : hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ → F := fun h ↦ h.1 x₀
  have hinj : Function.Injective ψ := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hpt
    have hpt' : h₁ x₀ = h₂ x₀ := hpt
    rw [mem_hk1NormalizerPiece_iff] at hh₁ hh₂
    let k : Equiv.Perm F := h₂⁻¹ * h₁
    have hka : k * hk1A e = hk1A e * k := by
      calc h₂⁻¹ * h₁ * hk1A e = h₂⁻¹ * (h₁ * hk1A e * h₁⁻¹) * h₁ := by group
        _ = h₂⁻¹ * (h₂ * hk1A e * h₂⁻¹) * h₁ := by rw [hh₁.1, hh₂.1]
        _ = hk1A e * (h₂⁻¹ * h₁) := by group
    have hkb : k * hk1B e hm = hk1B e hm * k := by
      calc h₂⁻¹ * h₁ * hk1B e hm = h₂⁻¹ * (h₁ * hk1B e hm * h₁⁻¹) * h₁ := by group
        _ = h₂⁻¹ * (h₂ * hk1B e hm * h₂⁻¹) * h₁ := by rw [hh₁.2, hh₂.2]
        _ = hk1B e hm * (h₂⁻¹ * h₁) := by group
    have hk_comm : ∀ g ∈ hk1Group e hm, k * g = g * k := by
      intro g hg
      rw [hk1Group_eq_closure e hm] at hg
      induction hg using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · exact hka
        · exact hkb
      | one => simp
      | mul z₁ z₂ _ _ hz₁ hz₂ =>
        calc k * (z₁ * z₂) = (k * z₁) * z₂ := (mul_assoc _ _ _).symm
          _ = (z₁ * k) * z₂ := by rw [hz₁]
          _ = z₁ * (k * z₂) := mul_assoc _ _ _
          _ = z₁ * (z₂ * k) := by rw [hz₂]
          _ = (z₁ * z₂) * k := (mul_assoc _ _ _).symm
      | inv z _ hz =>
        calc k * z⁻¹ = z⁻¹ * (z * k) * z⁻¹ := by group
          _ = z⁻¹ * (k * z) * z⁻¹ := by rw [hz]
          _ = z⁻¹ * k := by group
    have hkx₀ : k x₀ = x₀ := by
      change h₂.symm (h₁ x₀) = x₀
      rw [hpt']
      exact h₂.symm_apply_apply x₀
    have hk1 : k = 1 := by
      ext y
      obtain ⟨g, hg, rfl⟩ := hk1Group_transitive e hm x₀ y
      calc k (g x₀) = (k * g) x₀ := rfl
        _ = (g * k) x₀ := by rw [hk_comm g hg]
        _ = g (k x₀) := rfl
        _ = g x₀ := by rw [hkx₀]
    exact Subtype.ext (eq_of_inv_mul_eq_one hk1).symm
  calc Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂)
      ≤ Nat.card F := Nat.card_le_card_of_injective ψ hinj
    _ = 2 ^ m := by rw [Nat.card_eq_fintype_card, hk1_card_field_eq e]

private noncomputable def hk1BuildPiecePerm {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (j₁ j₂ : Fin (2 ^ (m - 1))) (hcop : Nat.Coprime j₂.1 (2 ^ (m - 1)))
    (x₀ : F) : Equiv.Perm F :=
  let α : Equiv.Perm F := hk1B e hm ^ j₁.1 * hk1A e
  let β : Equiv.Perm F := hk1B e hm ^ j₂.1
  let f : Fin 2 × Fin (2 ^ (m - 1)) → F := fun p ↦ (α ^ p.1.1 * β ^ p.2.1) x₀
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  have hordB : orderOf (hk1B e hm) = 2 ^ (m - 1) := orderOf_hk1B e hm
  have hordβ : orderOf β = 2 ^ (m - 1) := by
    rw [show β = hk1B e hm ^ j₂.1 from rfl, orderOf_pow, hordB,
      hcop.symm.gcd_eq_one, Nat.div_one]
  have hα_mem : α ∈ hk1Group e hm :=
    (hk1Group e hm).mul_mem ((hk1Group e hm).pow_mem (hk1B_mem_hk1Group e hm) _)
      (hk1A_mem_hk1Group e hm)
  have hβ_mem : β ∈ hk1Group e hm := (hk1Group e hm).pow_mem (hk1B_mem_hk1Group e hm) _
  have hfinj : Function.Injective f := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ hfx
    have hmem : (α ^ s₂.1 * β ^ k₂.1)⁻¹ * (α ^ s₁.1 * β ^ k₁.1) ∈ hk1Group e hm :=
      (hk1Group e hm).mul_mem
        ((hk1Group e hm).inv_mem
          ((hk1Group e hm).mul_mem ((hk1Group e hm).pow_mem hα_mem _)
            ((hk1Group e hm).pow_mem hβ_mem _)))
        ((hk1Group e hm).mul_mem ((hk1Group e hm).pow_mem hα_mem _)
          ((hk1Group e hm).pow_mem hβ_mem _))
    have hfix : ((α ^ s₂.1 * β ^ k₂.1)⁻¹ * (α ^ s₁.1 * β ^ k₁.1)) x₀ = x₀ := by
      rw [Equiv.Perm.mul_apply]
      change (α ^ s₂.1 * β ^ k₂.1).symm (f (s₁, k₁)) = x₀
      rw [hfx]
      exact (α ^ s₂.1 * β ^ k₂.1).symm_apply_apply x₀
    have hu1 : (α ^ s₂.1 * β ^ k₂.1)⁻¹ * (α ^ s₁.1 * β ^ k₁.1) = 1 := by
      by_contra hne'
      exact hk1Group_fixedPointFree e hm hmem hne' x₀ hfix
    have heq := (inv_mul_eq_one.mp hu1).symm
    have hs : s₁ = s₂ := by
      by_contra hns
      have hα_in_zpow : α ∈ Subgroup.zpowers (hk1B e hm) := by
        rcases fin2_cases s₁ with rfl | rfl <;> rcases fin2_cases s₂ with rfl | rfl
        · exact absurd rfl hns
        · have heq' : β ^ k₁.1 = α * β ^ k₂.1 := by simpa using heq
          have hαeq : α = (hk1B e hm) ^ ((j₂.1 : ℤ) * (k₁.1 : ℤ) - (j₂.1 : ℤ) * (k₂.1 : ℤ)) := by
            have h1 : α = β ^ k₁.1 * (β ^ k₂.1)⁻¹ := by rw [heq', mul_inv_cancel_right]
            rw [h1]
            change _ = hk1B e hm ^ ((j₂.1 : ℤ) * (k₁.1 : ℤ) - (j₂.1 : ℤ) * (k₂.1 : ℤ))
            rw [zpow_sub, zpow_mul, zpow_mul]
            simp [β, zpow_natCast]
          exact ⟨_, hαeq.symm⟩
        · have heq' : α * β ^ k₁.1 = β ^ k₂.1 := by simpa using heq
          have hαeq : α = (hk1B e hm) ^ ((j₂.1 : ℤ) * (k₂.1 : ℤ) - (j₂.1 : ℤ) * (k₁.1 : ℤ)) := by
            have h1 : α = β ^ k₂.1 * (β ^ k₁.1)⁻¹ := by rw [← heq', mul_inv_cancel_right]
            rw [h1]
            change _ = hk1B e hm ^ ((j₂.1 : ℤ) * (k₂.1 : ℤ) - (j₂.1 : ℤ) * (k₁.1 : ℤ))
            rw [zpow_sub, zpow_mul, zpow_mul]
            simp [β, zpow_natCast]
          exact ⟨_, hαeq.symm⟩
        · exact absurd rfl hns
      have ha_in_zpow : hk1A e ∈ Subgroup.zpowers (hk1B e hm) := by
        have hb_in : hk1B e hm ^ j₁.1 ∈ Subgroup.zpowers (hk1B e hm) :=
          (Subgroup.zpowers (hk1B e hm)).pow_mem (Subgroup.mem_zpowers _) _
        have heq_a : hk1A e = (hk1B e hm ^ j₁.1)⁻¹ * α := by simp [α]
        rw [heq_a]
        exact (Subgroup.zpowers (hk1B e hm)).mul_mem
          ((Subgroup.zpowers (hk1B e hm)).inv_mem hb_in) hα_in_zpow
      exact hk1A_notMem_zpowers_hk1B e hm ha_in_zpow
    subst hs
    have hk_pow : β ^ k₁.1 = β ^ k₂.1 := mul_left_cancel heq
    have hk_eq : k₁ = k₂ :=
      Fin.ext (pow_injOn_Iio_orderOf (by simp [hordβ]) (by simp [hordβ]) hk_pow)
    exact Prod.ext rfl hk_eq
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hk1_card_field_eq e]
      exact (mul_comm _ _).trans (by rw [← pow_succ, Nat.sub_add_cancel (by omega)])⟩
  (e.trans (hk1CoordEquiv hm).symm).trans (Equiv.ofBijective f hfbij)

private lemma hk1BuildPiecePerm_apply {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (j₁ j₂ : Fin (2 ^ (m - 1))) (hcop : Nat.Coprime j₂.1 (2 ^ (m - 1)))
    (x₀ : F) (s : Fin 2) (k : Fin (2 ^ (m - 1))) :
    hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (e.symm (hk1CoordEquiv hm (s, k))) =
      ((hk1B e hm ^ j₁.1 * hk1A e) ^ s.1 * (hk1B e hm ^ j₂.1) ^ k.1) x₀ := by
  dsimp only [hk1BuildPiecePerm, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [e.apply_symm_apply, (hk1CoordEquiv hm).symm_apply_apply]

private lemma hk1B_pow_mul_hk1A_sq {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) (k : ℕ) :
    (hk1B e hm ^ k * hk1A e) ^ 2 = 1 := by
  rw [sq]
  calc (hk1B e hm ^ k * hk1A e) * (hk1B e hm ^ k * hk1A e)
      = hk1B e hm ^ k * (hk1A e * hk1B e hm ^ k) * hk1A e := by group
    _ = hk1B e hm ^ k * ((hk1B e hm ^ k)⁻¹ * hk1A e) * hk1A e := by
        rw [hk1A_mul_hk1B_pow e hm k]
    _ = hk1A e ^ 2 := by rw [sq]; group
    _ = 1 := hk1A_sq e

private lemma hk1BuildPiecePerm_mem {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {i₁ : Fin 2} {j₁ : Fin (2 ^ (m - 1))} {i₂ : Fin 2} {j₂ : Fin (2 ^ (m - 1))}
    (hi2 : i₂.1 = 0) (hcop : Nat.Coprime j₂.1 (2 ^ (m - 1))) (hi1 : i₁.1 = 1) (x₀ : F) :
    hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ ∈ hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  have hi2_0 : i₂ = 0 := Fin.ext hi2
  have hi1_1 : i₁ = 1 := Fin.ext hi1
  let α : Equiv.Perm F := hk1B e hm ^ j₁.1 * hk1A e
  let β : Equiv.Perm F := hk1B e hm ^ j₂.1
  have hordβ : orderOf β = 2 ^ (m - 1) := by
    rw [show β = hk1B e hm ^ j₂.1 from rfl, orderOf_pow, orderOf_hk1B e hm,
      hcop.symm.gcd_eq_one, Nat.div_one]
  have hβ_pow_eq : β ^ (2 ^ (m - 1)) = 1 := by rw [← hordβ, pow_orderOf_eq_one]
  have hβ_mod : ∀ n : ℕ, β ^ n = β ^ (n % 2 ^ (m - 1)) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n (2 ^ (m - 1)), pow_add, pow_mul, hβ_pow_eq,
      one_pow, one_mul]
  have hα_sq : α ^ 2 = 1 := hk1B_pow_mul_hk1A_sq e hm j₁.1
  have hαβ : α * β = β⁻¹ * α := by
    have hcomm : Commute (hk1B e hm ^ j₁.1) (hk1B e hm ^ j₂.1)⁻¹ :=
      (Commute.pow_pow rfl j₁.1 j₂.1).inv_right
    calc α * β = hk1B e hm ^ j₁.1 * (hk1A e * hk1B e hm ^ j₂.1) := by simp only [α, β, mul_assoc]
      _ = hk1B e hm ^ j₁.1 * ((hk1B e hm ^ j₂.1)⁻¹ * hk1A e) := by rw [hk1A_mul_hk1B_pow e hm j₂.1]
      _ = (hk1B e hm ^ j₁.1 * (hk1B e hm ^ j₂.1)⁻¹) * hk1A e := by rw [mul_assoc]
      _ = ((hk1B e hm ^ j₂.1)⁻¹ * hk1B e hm ^ j₁.1) * hk1A e := by rw [hcomm.eq]
      _ = β⁻¹ * α := by simp only [α, β, mul_assoc]
  have hαβ_inv : α * β⁻¹ = β * α := by
    calc α * β⁻¹ = β * (β⁻¹ * α) * β⁻¹ := by group
      _ = β * (α * β) * β⁻¹ := by rw [← hαβ]
      _ = β * α := by group
  rw [mem_hk1NormalizerPiece_iff, hi2_0, hi1_1]
  constructor
  · rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨⟨s, k⟩, rfl⟩ := (e.trans (hk1CoordEquiv hm).symm).symm.surjective y
    have ha_y : hk1A e (e.symm (hk1CoordEquiv hm (s, k))) =
        e.symm (hk1CoordEquiv hm (1 - s, k)) := by
      rw [hk1A, hk1PermCongrEquiv_apply, e.apply_symm_apply, hk1AFin_coord hm s k]
    change hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (hk1A e (e.symm (hk1CoordEquiv hm (s, k)))) =
      (α ^ (1 : Fin 2).1) (hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (e.symm (hk1CoordEquiv hm (s, k))))
    rw [ha_y, hk1BuildPiecePerm_apply, hk1BuildPiecePerm_apply, Fin.val_one, pow_one]
    change (α ^ (1 - s).1 * β ^ k.1) x₀ = α ((α ^ s.1 * β ^ k.1) x₀)
    rw [← Equiv.Perm.mul_apply, ← mul_assoc]
    rcases fin2_cases s with rfl | rfl
    · simp
    · rw [show (1 - 1 : Fin 2) = 0 from by decide, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        ← sq, hα_sq]
  · rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨⟨s, k⟩, rfl⟩ := (e.trans (hk1CoordEquiv hm).symm).symm.surjective y
    change hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (hk1B e hm (e.symm (hk1CoordEquiv hm (s, k)))) =
      (hk1B e hm ^ j₂.1 * hk1A e ^ (0 : Fin 2).1)
        (hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (e.symm (hk1CoordEquiv hm (s, k))))
    rw [Fin.val_zero, pow_zero, mul_one]
    change _ = β (hk1BuildPiecePerm e hm j₁ j₂ hcop x₀ (e.symm (hk1CoordEquiv hm (s, k))))
    rcases fin2_cases s with rfl | rfl
    · have hb_y : hk1B e hm (e.symm (hk1CoordEquiv hm (0, k))) =
          e.symm (hk1CoordEquiv hm (0, k + 1)) := by
        rw [hk1B, hk1PermCongrEquiv_apply, e.apply_symm_apply, hk1BFin_coord_zero]
      rw [hb_y, hk1BuildPiecePerm_apply, hk1BuildPiecePerm_apply, Fin.val_zero, pow_zero,
        one_mul, one_mul, ← Equiv.Perm.mul_apply]
      change (β ^ (k + 1).1) x₀ = (β * β ^ k.1) x₀
      have hadd : (k + 1).1 = (k.1 + 1) % 2 ^ (m - 1) := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (hk1_one_lt_pred hm)]
      rw [hadd, ← hβ_mod, pow_succ']
    · have hb_y : hk1B e hm (e.symm (hk1CoordEquiv hm (1, k))) =
          e.symm (hk1CoordEquiv hm (1, k - 1)) := by
        rw [hk1B, hk1PermCongrEquiv_apply, e.apply_symm_apply, hk1BFin_coord_one]
      rw [hb_y, hk1BuildPiecePerm_apply, hk1BuildPiecePerm_apply, Fin.val_one, pow_one,
        ← Equiv.Perm.mul_apply]
      change (α * β ^ (k - 1).1) x₀ = (β * (α * β ^ k.1)) x₀
      have hpow_pred : β * β ^ (k - 1).1 = β ^ k.1 := by
        rw [← pow_succ']
        have hadd : ((k - 1).1 + 1) % 2 ^ (m - 1) = k.1 := by
          have hval := congrArg Fin.val (sub_add_cancel k 1)
          rw [Fin.val_add] at hval
          have h1 : (1 : Fin (2 ^ (m - 1))).1 = 1 := Nat.mod_eq_of_lt (hk1_one_lt_pred hm)
          rwa [h1] at hval
        rw [hβ_mod, hadd]
      rw [eq_inv_mul_of_mul_eq hpow_pred, ← mul_assoc, hαβ_inv, mul_assoc]

/-- Necessary and sufficient nonemptiness condition for `hk1NormalizerPiece`. -/
theorem nonempty_hk1NormalizerPiece_iff {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {i₁ : Fin 2} {j₁ : Fin (2 ^ (m - 1))} {i₂ : Fin 2} {j₂ : Fin (2 ^ (m - 1))} :
    (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂).Nonempty ↔
      i₂.1 = 0 ∧ Nat.Coprime j₂.1 (2 ^ (m - 1)) ∧ i₁.1 = 1 := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  have hq2_ge : 4 ≤ 2 ^ (m - 1) := two_pow_pred_ge_four hm
  have hordB : orderOf (hk1B e hm) = 2 ^ (m - 1) := orderOf_hk1B e hm
  have hpowB : hk1B e hm ^ (2 ^ (m - 1)) = 1 := by rw [← hordB, pow_orderOf_eq_one]
  constructor
  · rintro ⟨h, hh⟩
    rw [mem_hk1NormalizerPiece_iff] at hh
    have hord_conj : orderOf (hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1) = 2 ^ (m - 1) := by
      have hconj : hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1 = MulAut.conj h (hk1B e hm) := hh.2.symm
      rw [hconj, (MulAut.conj h).orderOf_eq, hordB]
    have hi2 : i₂.1 = 0 := by
      by_contra hne2
      have hi2_1 : i₂ = 1 := Fin.ext (by omega)
      subst hi2_1
      have hsq : (hk1B e hm ^ j₂.1 * hk1A e ^ (1 : Fin 2).1) ^ 2 = 1 := by
        simpa using hk1B_pow_mul_hk1A_sq e hm j₂.1
      have hle : 2 ^ (m - 1) ≤ 2 :=
        hord_conj ▸ Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
      omega
    have hi2_0 : i₂ = 0 := Fin.ext hi2
    have hcop : Nat.Coprime j₂.1 (2 ^ (m - 1)) := by
      have hpow_ord : orderOf (hk1B e hm ^ j₂.1) = 2 ^ (m - 1) := by
        simpa [hi2_0] using hord_conj
      rw [orderOf_pow, hordB] at hpow_ord
      have hpos : 0 < Nat.gcd (2 ^ (m - 1)) j₂.1 :=
        Nat.gcd_pos_of_pos_left _ (Nat.two_pow_pos (m - 1))
      by_contra hncop
      have hgcd_ne1 : Nat.gcd (2 ^ (m - 1)) j₂.1 ≠ 1 := fun h1 ↦
        hncop (by simpa [Nat.Coprime, Nat.gcd_comm] using h1)
      have hdiv_lt : 2 ^ (m - 1) / Nat.gcd (2 ^ (m - 1)) j₂.1 < 2 ^ (m - 1) :=
        Nat.div_lt_self (Nat.two_pow_pos (m - 1)) (by omega)
      omega
    have hi1 : i₁.1 = 1 := by
      by_contra hne1
      have hi1_0 : i₁ = 0 := Fin.ext (by omega)
      let mulJ : Fin (2 ^ (m - 1)) → Fin (2 ^ (m - 1)) := fun k ↦
        ⟨(j₂.1 * k.1) % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩
      have hmulJ_step : ∀ a b : Fin (2 ^ (m - 1)), b.1 ≤ a.1 → mulJ a = mulJ b → a = b := by
        intro a b hle hab
        have hval : (j₂.1 * a.1) % 2 ^ (m - 1) = (j₂.1 * b.1) % 2 ^ (m - 1) :=
          congrArg Fin.val hab
        have hdvd1 : 2 ^ (m - 1) ∣ j₂.1 * a.1 - j₂.1 * b.1 := by
          have ha_eq := (Nat.div_add_mod (j₂.1 * a.1) (2 ^ (m - 1))).symm
          have hb_eq := (Nat.div_add_mod (j₂.1 * b.1) (2 ^ (m - 1))).symm
          have hqle : j₂.1 * b.1 / 2 ^ (m - 1) ≤ j₂.1 * a.1 / 2 ^ (m - 1) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)
          refine ⟨j₂.1 * a.1 / 2 ^ (m - 1) - j₂.1 * b.1 / 2 ^ (m - 1), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [← Nat.mul_sub] at hdvd1
        have hdvd2 : 2 ^ (m - 1) ∣ a.1 - b.1 := hcop.symm.dvd_of_dvd_mul_left hdvd1
        have hzero : a.1 - b.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        exact Fin.ext (by omega)
      have hmulJ_inj : Function.Injective mulJ := fun k₁ k₂ hk12 ↦ by
        rcases le_total k₂.1 k₁.1 with hle | hle
        · exact hmulJ_step k₁ k₂ hle hk12
        · exact (hmulJ_step k₂ k₁ hle hk12.symm).symm
      obtain ⟨k, hk⟩ := (Finite.surjective_of_injective hmulJ_inj) j₁
      have hmod_k : (j₂.1 * k.1) % 2 ^ (m - 1) = j₁.1 := congrArg Fin.val hk
      have hpow_eq : (hk1B e hm ^ j₂.1) ^ k.1 = hk1B e hm ^ j₁.1 := by
        rw [← pow_mul]
        conv_lhs =>
          rw [← Nat.div_add_mod (j₂.1 * k.1) (2 ^ (m - 1)), pow_add, pow_mul, hpowB,
            one_pow, one_mul, hmod_k]
      have hconj_k : h * hk1B e hm ^ k.1 * h⁻¹ = hk1B e hm ^ j₁.1 := by
        calc h * hk1B e hm ^ k.1 * h⁻¹ = (h * hk1B e hm * h⁻¹) ^ k.1 := by rw [conj_pow]
          _ = (hk1B e hm ^ j₂.1 * hk1A e ^ i₂.1) ^ k.1 := by rw [hh.2]
          _ = (hk1B e hm ^ j₂.1) ^ k.1 := by simp [hi2_0]
          _ = hk1B e hm ^ j₁.1 := hpow_eq
      have ha_eq : h * hk1A e * h⁻¹ = h * hk1B e hm ^ k.1 * h⁻¹ := by
        calc h * hk1A e * h⁻¹ = hk1B e hm ^ j₁.1 * hk1A e ^ i₁.1 := hh.1
          _ = hk1B e hm ^ j₁.1 := by simp [hi1_0]
          _ = h * hk1B e hm ^ k.1 * h⁻¹ := hconj_k.symm
      have ha_b : hk1A e = hk1B e hm ^ k.1 := mul_left_cancel (mul_right_cancel ha_eq)
      exact hk1A_notMem_zpowers_hk1B e hm ⟨(k.1 : ℤ), by simpa using ha_b.symm⟩
    exact ⟨hi2, hcop, hi1⟩
  · rintro ⟨hi2, hcop, hi1⟩
    exact ⟨hk1BuildPiecePerm e hm j₁ j₂ hcop (e.symm 0),
      hk1BuildPiecePerm_mem e hm hi2 hcop hi1 (e.symm 0)⟩

/-- Exact cardinality of any nonempty normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of
`hk1Group e hm`. -/
theorem card_hk1NormalizerPiece_of_nonempty {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {i₁ : Fin 2} {j₁ : Fin (2 ^ (m - 1))} {i₂ : Fin 2} {j₂ : Fin (2 ^ (m - 1))}
    (hne : (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂).Nonempty) :
    Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂) = 2 ^ m := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  obtain ⟨hi2, hcop, hi1⟩ := (nonempty_hk1NormalizerPiece_iff e hm).mp hne
  let ι : F → hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ := fun x₀ ↦
    ⟨hk1BuildPiecePerm e hm j₁ j₂ hcop x₀, hk1BuildPiecePerm_mem e hm hi2 hcop hi1 x₀⟩
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h12
    have hpt := congrArg (fun p : hk1NormalizerPiece e hm i₁ j₁ i₂ j₂ ↦
      p.1 (e.symm (hk1CoordEquiv hm (0, 0)))) h12
    have hev : ∀ x, hk1BuildPiecePerm e hm j₁ j₂ hcop x
        (e.symm (hk1CoordEquiv hm (0, 0))) = x := fun x ↦ by
      rw [hk1BuildPiecePerm_apply]; simp
    simpa [ι, hev] using hpt
  have hge : 2 ^ m ≤ Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂) := by
    calc 2 ^ m = Nat.card F := by rw [Nat.card_eq_fintype_card, hk1_card_field_eq e]
      _ ≤ Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂) :=
          Nat.card_le_card_of_injective ι hι_inj
  exact le_antisymm (natCard_hk1NormalizerPiece_le e hm i₁ j₁ i₂ j₂) hge

/-- Exact characterization and cardinality of the normalizer fibers:
`\mathcal{N}(i_1, j_1, i_2, j_2) \neq \emptyset` iff `i_2 = 0`, `gcd(j_2, 2^{m-1}) = 1`, and
`i_1 = 1`, in which case `|\mathcal{N}(i_1, j_1, i_2, j_2)| = 2^m`. -/
theorem hk1NormalizerPiece_nonempty_and_card {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    (i₁ : Fin 2) (j₁ : Fin (2 ^ (m - 1))) (i₂ : Fin 2) (j₂ : Fin (2 ^ (m - 1))) :
    ((hk1NormalizerPiece e hm i₁ j₁ i₂ j₂).Nonempty ↔
        i₂.1 = 0 ∧ Nat.Coprime j₂.1 (2 ^ (m - 1)) ∧ i₁.1 = 1) ∧
      ((hk1NormalizerPiece e hm i₁ j₁ i₂ j₂).Nonempty →
        Nat.card (hk1NormalizerPiece e hm i₁ j₁ i₂ j₂) = 2 ^ m) :=
  ⟨nonempty_hk1NormalizerPiece_iff e hm, card_hk1NormalizerPiece_of_nonempty e hm⟩

private lemma card_fin_coprime_eq_totient (n : ℕ) :
    (Finset.univ.filter (fun j : Fin n ↦ Nat.Coprime j.1 n)).card = Nat.totient n := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    exact ⟨j.isLt, hj.symm⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, hk.1⟩, by simpa using hk.2.symm, rfl⟩

/-- Order of the normalizer of `hk1Group e hm` in `Equiv.Perm F`:
`|\mathfrak{N}_{\mathfrak{S}_q}(G)| = 2^{2m-1} \phi(2^{m-1})`. -/
theorem card_normalizer_hk1Group {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    Nat.card (Subgroup.normalizer (hk1Group e hm : Set (Equiv.Perm F))) =
      2 ^ (2 * m - 1) * Nat.totient (2 ^ (m - 1)) := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  classical
  rw [hk1Group_eq_closure e hm, card_normalizer_closure_pair]
  let G := Subgroup.closure ({hk1A e, hk1B e hm} : Set (Equiv.Perm F))
  let Gf : Finset (Equiv.Perm F) := Finset.univ.filter (fun σ : Equiv.Perm F ↦ σ ∈ G)
  let pairToG : Fin 2 × Fin (2 ^ (m - 1)) → Equiv.Perm F :=
    fun p ↦ hk1B e hm ^ p.2.1 * hk1A e ^ p.1.1
  have hbij : Set.BijOn pairToG (Finset.univ : Finset (Fin 2 × Fin (2 ^ (m - 1)))) Gf := by
    refine ⟨fun p _ ↦ ?_, fun p₁ _ p₂ _ h ↦ hk1B_pow_mul_hk1A_inj e hm h, fun σ hσ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gf, G]
      rw [← hk1Group_eq_closure e hm, mem_hk1Group_iff e hm]
      exact ⟨p.1, p.2, rfl⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gf, G] at hσ
      rw [← hk1Group_eq_closure e hm, mem_hk1Group_iff e hm] at hσ
      obtain ⟨i, j, rfl⟩ := hσ
      exact ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hsum1 :
      ∑ x ∈ Gf, ∑ y ∈ Gf, (normalizerPieceFinset (hk1A e) (hk1B e hm) x y).card =
        ∑ p₁ : Fin 2 × Fin (2 ^ (m - 1)), ∑ p₂ : Fin 2 × Fin (2 ^ (m - 1)),
          Nat.card (hk1NormalizerPiece e hm p₁.1 p₁.2 p₂.1 p₂.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ pairToG p) (fun p _ ↦ hbij.1 (Finset.mem_univ p))
      (fun p₁ _ p₂ _ h ↦ hbij.2.1 (Finset.mem_univ p₁) (Finset.mem_univ p₂) h)
      (fun σ hσ ↦ by obtain ⟨p, _, hp⟩ := hbij.2.2 hσ; exact ⟨p, Finset.mem_univ p, hp⟩) ?_
    intro p₁ _
    refine Finset.sum_bij (fun p _ ↦ pairToG p) (fun p _ ↦ hbij.1 (Finset.mem_univ p))
      (fun q₁ _ q₂ _ h ↦ hbij.2.1 (Finset.mem_univ q₁) (Finset.mem_univ q₂) h)
      (fun σ hσ ↦ by obtain ⟨p, _, hp⟩ := hbij.2.2 hσ; exact ⟨p, Finset.mem_univ p, hp⟩) ?_
    intro p₂ _
    change Nat.card (normalizerPiece (hk1A e) (hk1B e hm) (pairToG p₁) (pairToG p₂)) =
      (normalizerPieceFinset (hk1A e) (hk1B e hm) (pairToG p₁) (pairToG p₂)).card
    rw [← coe_normalizerPieceFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change ∑ x ∈ Gf, ∑ y ∈ Gf, (normalizerPieceFinset (hk1A e) (hk1B e hm) x y).card = _
  rw [hsum1]
  have hterm : ∀ p₁ p₂ : Fin 2 × Fin (2 ^ (m - 1)),
      Nat.card (hk1NormalizerPiece e hm p₁.1 p₁.2 p₂.1 p₂.2) =
        if p₂.1.1 = 0 ∧ Nat.Coprime p₂.2.1 (2 ^ (m - 1)) ∧ p₁.1.1 = 1 then 2 ^ m else 0 := by
    intro p₁ p₂
    by_cases hcond : p₂.1.1 = 0 ∧ Nat.Coprime p₂.2.1 (2 ^ (m - 1)) ∧ p₁.1.1 = 1
    · rw [ite_eq_left hcond]
      exact card_hk1NormalizerPiece_of_nonempty e hm
        ((nonempty_hk1NormalizerPiece_iff e hm).mpr hcond)
    · rw [ite_eq_right hcond]
      have hemp : ¬ (hk1NormalizerPiece e hm p₁.1 p₁.2 p₂.1 p₂.2).Nonempty :=
        fun hne ↦ hcond ((nonempty_hk1NormalizerPiece_iff e hm).mp hne)
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp]
  simp_rw [hterm, Fintype.sum_prod_type]
  have hi1 : ∀ _j₁ : Fin (2 ^ (m - 1)),
      (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin (2 ^ (m - 1)),
        if i₂.1 = 0 ∧ Nat.Coprime j₂.1 (2 ^ (m - 1)) ∧ i₁.1 = 1 then 2 ^ m else 0) =
      2 ^ m * Nat.totient (2 ^ (m - 1)) := by
    intro _j₁
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
      false_and, and_false, ite_false, Finset.sum_const_zero, add_zero, zero_add,
      true_and, and_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_fin_coprime_eq_totient, mul_comm]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j₁ _ ↦ hi1 j₁]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hexp : m + (m - 1) = 2 * m - 1 := by omega
  calc 2 ^ (m - 1) * (2 ^ m * Nat.totient (2 ^ (m - 1)))
      = (2 ^ m * 2 ^ (m - 1)) * Nat.totient (2 ^ (m - 1)) := by ring
    _ = 2 ^ (2 * m - 1) * Nat.totient (2 ^ (m - 1)) := by rw [← pow_add, hexp]

private theorem natCard_sameForm_eq_factorial_sq_div_normalizer
    {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
      (Fintype.card F)! ^ 2 /
        Nat.card (Subgroup.normalizer (associatedSubgroup c f : Set (Equiv.Perm F))) := by
  classical
  let G := associatedSubgroup c f
  let ConjG := {H : Subgroup (Equiv.Perm F) |
    ∃ σ : Equiv.Perm F, Subgroup.map (MulAut.conj σ).toMonoidHom G = H}
  let Target := {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g}
  have hConj_props (H : ConjG) :
      Nat.card H.1 = Fintype.card F ∧ (∀ x ∈ H.1, x ≠ 1 → ∀ y : F, x y ≠ y) := by
    obtain ⟨σ, hσ⟩ := H.2
    have hiso : G ≃* H.1 :=
      (G.equivMapOfInjective (MulAut.conj σ).toMonoidHom (MulAut.conj σ).injective).trans
        (MulEquiv.subgroupCongr hσ)
    refine ⟨(Nat.card_congr hiso.toEquiv).symm.trans (natCard_associatedSubgroup c hf), ?_⟩
    intro x hx hx1 y
    rw [← hσ, Subgroup.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hg1 : g ≠ 1 := by intro h1; apply hx1; simp [h1]
    change (σ * g * σ⁻¹) y ≠ y
    intro hfix
    apply associatedSubgroup_fixedPointFree hf g hg hg1 (σ⁻¹ y)
    apply σ.injective
    simpa [Equiv.Perm.mul_apply] using hfix
  let mkBeta (H : ConjG) (τ : Fin (Fintype.card F) ≃ H.1) :
      {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
    ⟨fun i ↦ (τ i : Equiv.Perm F), fun i j hij x hfix ↦ by
      have hmem : (τ i : Equiv.Perm F) * (τ j : Equiv.Perm F)⁻¹ ∈ H.1 :=
        H.1.mul_mem (τ i).2 (H.1.inv_mem (τ j).2)
      have hne : (τ i : Equiv.Perm F) * (τ j : Equiv.Perm F)⁻¹ ≠ 1 := fun h1 ↦
        hij (τ.injective (Subtype.ext (mul_inv_eq_one.mp h1)))
      exact (hConj_props H).2 _ hmem hne x hfix⟩
  have hmkBeta_range (H : ConjG) (τ : Fin (Fintype.card F) ≃ H.1) :
      Set.range (mkBeta H τ).1 = (H.1 : Set (Equiv.Perm F)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, mkBeta]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := τ.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let Ψ : (Σ H : ConjG, (Fin (Fintype.card F) ≃ H.1)) → Target := fun ⟨H, τ⟩ ↦
    have hpg := isPermutationGroupPoly_symm_of_eq c (mkBeta H τ) (hmkBeta_range H τ)
    have hsame : SameForm c f ((bivariateLPPEquivPPTuple c).symm (mkBeta H τ)) := by
      rw [sameForm_iff, hpg.2]
      obtain ⟨σ, hσ⟩ := H.2
      exact ⟨(G.equivMapOfInjective (MulAut.conj σ).toMonoidHom
        (MulAut.conj σ).injective).trans (MulEquiv.subgroupCongr hσ)⟩
    ⟨(bivariateLPPEquivPPTuple c).symm (mkBeta H τ), hpg.1, hsame⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨H₁, τ₁⟩ ⟨H₂, τ₂⟩ h
    have hval : (Ψ ⟨H₁, τ₁⟩).1 = (Ψ ⟨H₂, τ₂⟩).1 := congrArg Subtype.val h
    have hsub₁ : associatedSubgroup c (Ψ ⟨H₁, τ₁⟩).1 = H₁.1 :=
      (isPermutationGroupPoly_symm_of_eq c (mkBeta H₁ τ₁) (hmkBeta_range H₁ τ₁)).2
    have hsub₂ : associatedSubgroup c (Ψ ⟨H₂, τ₂⟩).1 = H₂.1 :=
      (isPermutationGroupPoly_symm_of_eq c (mkBeta H₂ τ₂) (hmkBeta_range H₂ τ₂)).2
    have hH : H₁ = H₂ :=
      Subtype.ext ((hsub₁.symm.trans (congrArg (associatedSubgroup c) hval)).trans hsub₂)
    rcases H₁ with ⟨H₁, hH₁⟩
    rcases H₂ with ⟨H₂, hH₂⟩
    cases hH
    have htup := congrArg (fun g ↦ (bivariateLPPEquivPPTuple c g).1) hval
    simp only [Ψ, Equiv.apply_symm_apply] at htup
    have hτ : τ₁ = τ₂ := Equiv.ext fun i ↦ Subtype.ext (congrFun htup i)
    subst hτ
    rfl
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨g, hg, hsame⟩
    let H := associatedSubgroup c g
    have hH_conj : H ∈ ConjG :=
      exists_conj_eq_of_mulEquiv_of_fixedPointFree (natCard_associatedSubgroup c hf)
        (natCard_associatedSubgroup c hg) (associatedSubgroup_fixedPointFree hf)
        (associatedSubgroup_fixedPointFree hg) hsame
    let β := (bivariateLPPEquivPPTuple c g).1
    let toH : Fin (Fintype.card F) → H := fun i ↦
      ⟨β i, (mem_associatedSubgroup_iff hg).mpr ⟨i, rfl⟩⟩
    have htoH_inj : Function.Injective toH := fun i₁ i₂ h ↦
      (bivariateLPPEquivPPTuple c g).2.injective (congrArg Subtype.val h)
    have htoH_bij : Function.Bijective toH :=
      (Fintype.bijective_iff_injective_and_card toH).mpr
        ⟨htoH_inj, by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card (α := H),
            natCard_associatedSubgroup c hg]⟩
    refine ⟨⟨⟨H, hH_conj⟩, Equiv.ofBijective toH htoH_bij⟩, ?_⟩
    apply Subtype.ext
    dsimp only [Ψ]
    apply (bivariateLPPEquivPPTuple c).injective
    rw [Equiv.apply_symm_apply]
    ext i x; rfl
  have hcard_sigma :
      Nat.card (Σ H : ConjG, (Fin (Fintype.card F) ≃ H.1)) =
        Nat.card ConjG * (Fintype.card F)! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hterm : ∀ H : ConjG,
        Fintype.card (Fin (Fintype.card F) ≃ H.1) = (Fintype.card F)! := by
      intro H
      have heq : Fintype.card H.1 = Fintype.card F :=
        Nat.card_eq_fintype_card.symm.trans (hConj_props H).1
      let eH : H.1 ≃ Fin (Fintype.card F) := Fintype.equivFinOfCardEq heq
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eH), Fintype.card_perm,
        Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm, hcard_sigma,
    card_conjugates_eq_factorial_div_normalizer G, sq]
  exact Nat.div_mul_right_comm (card_normalizer_dvd_factorial G) _

/-- For any permutation group polynomial `f` whose associated subgroup is `hk1Group e hm`,
the number of permutation group polynomials of the same form as `f` is
`(2 ^ m)! ^ 2 / (2 ^ (2 * m - 1) * Nat.totient (2 ^ (m - 1)))`. -/
theorem natCard_sameForm_hk1Group {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk1Group e hm) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
      (2 ^ m)! ^ 2 / (2 ^ (2 * m - 1) * Nat.totient (2 ^ (m - 1))) := by
  rw [natCard_sameForm_eq_factorial_sq_div_normalizer c hf, hk1_card_field_eq e, hsub,
    card_normalizer_hk1Group e hm]

/-- Cardinality of the centralizer of `hk1Group e hm` in `Equiv.Perm F` is `2 ^ m`. -/
theorem card_centralizer_hk1Group {F : Type*} {m : ℕ}
    (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m) :
    Nat.card (Subgroup.centralizer (hk1Group e hm : Set (Equiv.Perm F))) = 2 ^ m := by
  have h1 : 1 < 2 ^ (m - 1) := hk1_one_lt_pred hm
  have hset :
      (Subgroup.centralizer (hk1Group e hm : Set (Equiv.Perm F)) : Set (Equiv.Perm F)) =
        hk1NormalizerPiece e hm 1 0 0 ⟨1, h1⟩ := by
    rw [hk1Group_eq_closure e hm, centralizer_closure_pair_eq_normalizerPiece]
    simp [hk1NormalizerPiece_def]
  change Nat.card (Subgroup.centralizer (hk1Group e hm : Set (Equiv.Perm F)) :
    Set (Equiv.Perm F)) = 2 ^ m
  rw [hset]
  refine card_hk1NormalizerPiece_of_nonempty e hm ((nonempty_hk1NormalizerPiece_iff e hm).mpr ?_)
  exact ⟨rfl, Nat.coprime_one_left _, rfl⟩

/-- For any permutation group polynomial `f` whose associated subgroup is `hk1Group e hm`,
there are `(2 ^ m)!` permutation group polynomials equivalent to `f`. -/
theorem natCard_equiv_hk1Group {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (2 ^ m)) (hm : 3 ≤ m)
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk1Group e hm) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      (2 ^ m)! := by
  rw [natCard_equivPGP c hf, hsub, card_centralizer_hk1Group e hm, hk1_card_field_eq e,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]

end HK1Enumeration

end Papers.arxiv_2608_28118
