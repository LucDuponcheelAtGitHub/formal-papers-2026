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

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Construction and Enumeration of the `HK3` Family (Sections 2 and 4)

This module formalizes the `HK3` regular subgroup of order $q = 4k = 4 \cdot 2^\ell$ ($\ell \ge 2$)
from Hasan, Kaur, and Kumar, "Enumeration of certain permutation group polynomials"
(`arXiv:2608.28118`, Section 2), together with its complete normalizer analysis, centralizer
calculation, and enumeration results in Section 4, in Lean with standard Lean axioms.

## Main declarations

- `hk3Cycle1`, `hk3Cycle2`, `hk3AFin`, `hk3CoordEquiv`, `hk3BFin`: explicit generators $a$ and $b$
  on $\mathrm{Fin}(4 \cdot 2^\ell)$ matching Lemma `HK3`, with `hk3BFin_hk3Cycle1`,
  `hk3BFin_hk3Cycle2`, `orderOf_hk3AFin`, `orderOf_hk3BFin`, `hk3AFin_mul_bFin`, `hk3GroupFin`,
  `mem_hk3GroupFin_iff`, `card_hk3GroupFin`, and `hk3GroupFin_fixedPointFree`.
- `hk3A`, `hk3B`, `hk3Group`, `hk3EquivOfCard`, `hk3PPTuple`, `hk3PGP`,
  `isPermutationGroupPoly_hk3PGP`, `exists_hk3PGP_of_card_eq`, `exists_field_hk3PGP`: transported
  subgroup and explicit permutation group polynomial over any finite field $F$ with
  $F \simeq \mathrm{Fin}(4 \cdot 2^\ell)$.
- `hk3NormalizerPiece`, `natCard_hk3NormalizerPiece_le`, `nonempty_hk3NormalizerPiece_iff`,
  `card_hk3NormalizerPiece_of_nonempty`, `hk3NormalizerPiece_nonempty_and_card`,
  `card_normalizer_hk3Group`, `natCard_sameForm_hk3Group`, `card_centralizer_hk3Group`,
  `natCard_equiv_hk3Group`: normalizer-fiber bounds and exact characterization, normalizer
  cardinality $4 \cdot (2^\ell)^3 = q^2 \varphi(q/2) / 4$, same-form enumeration
  $\frac{4 (q!)^2}{q^2 \varphi(q/2)}$, centralizer cardinality $q$, and equivalence-class
  size $q!$.

## Source correspondence

- `LPP.tex`:
  - Section 2 (`\label{HK3}`): `hk3Cycle1`, `hk3Cycle2`, `hk3AFin`, `hk3CoordEquiv`, `hk3BFin`,
    `hk3BFin_hk3Cycle1`, `hk3BFin_hk3Cycle2`, `orderOf_hk3AFin`, `orderOf_hk3BFin`,
    `hk3AFin_mul_bFin`, `hk3GroupFin`, `mem_hk3GroupFin_iff`, `card_hk3GroupFin`,
    `hk3GroupFin_fixedPointFree`.
  - Section 4 (Lemma on line 1407): `hk3NormalizerPiece`, `natCard_hk3NormalizerPiece_le`,
    `nonempty_hk3NormalizerPiece_iff`, `card_hk3NormalizerPiece_of_nonempty`,
    `hk3NormalizerPiece_nonempty_and_card`.
  - Section 4 (`\label{Enumeration_HK3}`): `card_normalizer_hk3Group`,
    `natCard_sameForm_hk3Group`.
  - Section 4 (Proposition on line 1438): `card_centralizer_hk3Group`, `natCard_equiv_hk3Group`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

open scoped Nat

section FinConstruction

private lemma hk3_two_pow_ge_four {l : ℕ} (hl : 2 ≤ l) : 4 ≤ 2 ^ l :=
  le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos hl)

private lemma hk3_two_dvd_two_pow {l : ℕ} (hl : 2 ≤ l) : 2 ∣ 2 ^ l :=
  dvd_pow_self 2 (by omega)

private lemma hk3_two_mul_pred_two_pow {l : ℕ} (hl : 1 ≤ l) : 2 * 2 ^ (l - 1) = 2 ^ l := by
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hl]

private lemma hk3_sub_one_sq_mod {l : ℕ} (hl : 2 ≤ l) :
    ((2 ^ l - 1) * (2 ^ l - 1)) % (2 * 2 ^ l) = 1 := by
  have h1 : 2 ≤ 2 ^ (l - 1) :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
  let m : ℕ := 2 ^ (l - 1) - 1
  have hk_eq : 2 ^ l = 2 * (m + 1) := by
    have hp := hk3_two_mul_pred_two_pow (by omega : 1 ≤ l)
    omega
  rw [hk_eq, show 2 * (m + 1) - 1 = 2 * m + 1 from by omega]
  have hid : (2 * m + 1) * (2 * m + 1) = (2 * (2 * (m + 1))) * m + 1 := by ring
  rw [hid, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma hk3_coprime_sub_one {l : ℕ} (hl : 2 ≤ l) :
    Nat.Coprime (2 ^ l - 1) (2 * 2 ^ l) := by
  refine Nat.coprime_of_mul_modEq_one (2 ^ l - 1) ?_
  have hk := hk3_two_pow_ge_four hl
  rw [Nat.ModEq, hk3_sub_one_sq_mod hl, Nat.mod_eq_of_lt (by omega)]

/-- First `(2 * 2 ^ l)`-cycle sequence of the generator `b` on `Fin (4 * 2 ^ l)` for `2 ≤ l`. -/
def hk3Cycle1 (l : ℕ) (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  have hk : 4 ≤ 2 ^ l := (by exact hk3_two_pow_ge_four hl)
  have hj := j.isLt
  if hj1 : j.1 < 2 ^ l then
    if hm1 : j.1 % 2 = 0 then ⟨2 * (j.1 / 2), by omega⟩
    else ⟨2 * (j.1 / 2) + 2 * 2 ^ l + 1, by omega⟩
  else if hj2 : j.1 = 2 ^ l then ⟨2 ^ l + 1, by omega⟩
  else if hj3 : j.1 = 2 ^ l + 1 then ⟨3 * 2 ^ l, by omega⟩
  else if hm2 : (j.1 - (2 ^ l + 2)) % 2 = 0 then
    ⟨2 * ((j.1 - (2 ^ l + 2)) / 2 + 1) + 2 ^ l, by omega⟩
  else ⟨2 * ((j.1 - (2 ^ l + 2)) / 2 + 1) + 3 * 2 ^ l, by omega⟩

/-- Second `(2 * 2 ^ l)`-cycle sequence of the generator `b` on `Fin (4 * 2 ^ l)` for `2 ≤ l`. -/
def hk3Cycle2 (l : ℕ) (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  have hk : 4 ≤ 2 ^ l := (by exact hk3_two_pow_ge_four hl)
  have hj := j.isLt
  if hj1 : j.1 < 2 ^ l - 2 then
    if hm1 : j.1 % 2 = 0 then ⟨3 * 2 ^ l - 2 - 2 * (j.1 / 2), by omega⟩
    else ⟨2 * 2 ^ l - 1 - 2 * (j.1 / 2), by omega⟩
  else if hj2 : j.1 = 2 ^ l - 2 then ⟨2 * 2 ^ l, by omega⟩
  else if hj3 : j.1 = 2 ^ l - 1 then ⟨2 ^ l, by omega⟩
  else if hm2 : (j.1 - 2 ^ l) % 2 = 0 then ⟨4 * 2 ^ l - 1 - 2 * ((j.1 - 2 ^ l) / 2), by omega⟩
  else ⟨2 ^ l - 1 - 2 * ((j.1 - 2 ^ l) / 2), by omega⟩

private lemma hk3Cycle1_val_cases {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (j.1 < 2 ^ l ∧ j.1 % 2 = 0 ∧ (hk3Cycle1 l hl j).1 = j.1) ∨
    (j.1 < 2 ^ l ∧ j.1 % 2 = 1 ∧ (hk3Cycle1 l hl j).1 = j.1 + 2 * 2 ^ l) ∨
    (j.1 = 2 ^ l ∧ (hk3Cycle1 l hl j).1 = 2 ^ l + 1) ∨
    (j.1 = 2 ^ l + 1 ∧ (hk3Cycle1 l hl j).1 = 3 * 2 ^ l) ∨
    (2 ^ l + 2 ≤ j.1 ∧ j.1 % 2 = 0 ∧ (hk3Cycle1 l hl j).1 = j.1) ∨
    (2 ^ l + 2 ≤ j.1 ∧ j.1 % 2 = 1 ∧ (hk3Cycle1 l hl j).1 = j.1 + 2 * 2 ^ l - 1) := by
  have hk := hk3_two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hk3_two_dvd_two_pow hl)
  have hj := j.isLt
  dsimp only [hk3Cycle1]
  split_ifs with h1 h2 h3 h4 h5 <;>
    [exact Or.inl ⟨h1, h2, by dsimp; omega⟩;
     exact Or.inr (Or.inl ⟨h1, by omega, by dsimp; omega⟩);
     exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by dsimp; omega⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by dsimp; omega⟩))))]

private lemma hk3Cycle2_val_cases {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (j.1 < 2 ^ l - 2 ∧ j.1 % 2 = 0 ∧ (hk3Cycle2 l hl j).1 = 3 * 2 ^ l - 2 - j.1) ∨
    (j.1 < 2 ^ l - 2 ∧ j.1 % 2 = 1 ∧ (hk3Cycle2 l hl j).1 = 2 * 2 ^ l - j.1) ∨
    (j.1 = 2 ^ l - 2 ∧ (hk3Cycle2 l hl j).1 = 2 * 2 ^ l) ∨
    (j.1 = 2 ^ l - 1 ∧ (hk3Cycle2 l hl j).1 = 2 ^ l) ∨
    (2 ^ l ≤ j.1 ∧ j.1 % 2 = 0 ∧ (hk3Cycle2 l hl j).1 = 5 * 2 ^ l - 1 - j.1) ∨
    (2 ^ l ≤ j.1 ∧ j.1 % 2 = 1 ∧ (hk3Cycle2 l hl j).1 = 2 * 2 ^ l - j.1) := by
  have hk := hk3_two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hk3_two_dvd_two_pow hl)
  have hj := j.isLt
  dsimp only [hk3Cycle2]
  split_ifs with h1 h2 h3 h4 h5 <;>
    [exact Or.inl ⟨h1, h2, by dsimp; omega⟩;
     exact Or.inr (Or.inl ⟨h1, by omega, by dsimp; omega⟩);
     exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by dsimp; omega⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by dsimp; omega⟩))))]

/-- Auxiliary involution map on `Fin (4 * 2 ^ l)` swapping `2 * s` and `2 * s + 1`. -/
def hk3AFinFun (l : ℕ) (x : Fin (4 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  if hx : x.1 % 2 = 0 then
    ⟨x.1 + 1, by have hlt := x.isLt; have h4 : 4 * 2 ^ l = 2 * (2 * 2 ^ l) := (by ring); omega⟩
  else ⟨x.1 - 1, by omega⟩

@[simp]
lemma hk3AFinFun_val (l : ℕ) (x : Fin (4 * 2 ^ l)) :
    (hk3AFinFun l x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := by
  dsimp only [hk3AFinFun]; split_ifs <;> rfl

/-- The involution `a = (0, 1)(2, 3)...(4 * 2^l - 2, 4 * 2^l - 1)` on `Fin (4 * 2 ^ l)`. -/
def hk3AFin (l : ℕ) : Equiv.Perm (Fin (4 * 2 ^ l)) where
  toFun := hk3AFinFun l
  invFun := hk3AFinFun l
  left_inv x := by ext; rw [hk3AFinFun_val, hk3AFinFun_val]; split_ifs <;> omega
  right_inv x := by ext; rw [hk3AFinFun_val, hk3AFinFun_val]; split_ifs <;> omega

@[simp]
lemma hk3AFin_apply_val (l : ℕ) (x : Fin (4 * 2 ^ l)) :
    (hk3AFin l x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 :=
  hk3AFinFun_val l x

@[simp]
lemma hk3AFin_hk3AFin (l : ℕ) (x : Fin (4 * 2 ^ l)) : hk3AFin l (hk3AFin l x) = x := by
  ext; rw [hk3AFin_apply_val, hk3AFin_apply_val]; split_ifs <;> omega

@[simp]
lemma hk3AFin_sq (l : ℕ) : hk3AFin l ^ 2 = 1 := by
  ext x; rw [sq, Equiv.Perm.mul_apply, hk3AFin_hk3AFin, Equiv.Perm.one_apply]

/-- `hk3AFin l` is nontrivial for every `l`. -/
lemma hk3AFin_ne_one (l : ℕ) : hk3AFin l ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦ (σ ⟨0, by positivity⟩).1) h
  simp only [hk3AFin_apply_val, Nat.zero_mod, ↓reduceIte, zero_add, Equiv.Perm.coe_one,
    id_eq] at h0
  omega

/-- The order of `hk3AFin l` is `2`. -/
theorem orderOf_hk3AFin (l : ℕ) : orderOf (hk3AFin l) = 2 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨hk3AFin_sq l, fun m hm hm0 ↦ ?_⟩
  rw [show m = 1 from by omega]; simpa using hk3AFin_ne_one l

/-- Inverse block-index lookup mapping `x.1 / 2` to the index `j : Fin (2 * 2 ^ l)` in
`hk3CoordEquiv`. -/
def hk3CoordIdx (l s : ℕ) : ℕ :=
  if s < 2 ^ l then 2 * s else 2 * s - 2 * 2 ^ l + 1

/-- Boolean predicate telling whether `hk3Cycle1 l hl` takes the odd element `2 * s + 1` of the
pair `{2 * s, 2 * s + 1}`. -/
def hk3Cycle1OddPair (l s : ℕ) : Bool :=
  decide (s = 2 ^ (l - 1) ∨ (2 ^ l ≤ s ∧ s < 2 ^ l + 2 ^ (l - 1)))

private lemma hk3CoordIdx_hk3Cycle1 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3CoordIdx l ((hk3Cycle1 l hl j).1 / 2) = j.1 := by
  have hk := hk3_two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hk3_two_dvd_two_pow hl)
  rcases hk3Cycle1_val_cases hl j with
    ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ <;>
    (rw [hv]; dsimp only [hk3CoordIdx]; split_ifs <;> omega)

private lemma hk3Cycle1_mod_two {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (hk3Cycle1 l hl j).1 % 2 =
      if hk3Cycle1OddPair l ((hk3Cycle1 l hl j).1 / 2) = true then 1 else 0 := by
  have hk := hk3_two_pow_ge_four hl
  have hp := hk3_two_mul_pred_two_pow (by omega : 1 ≤ l)
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hk3_two_dvd_two_pow hl)
  dsimp only [hk3Cycle1OddPair]; simp only [decide_eq_true_eq]
  rcases hk3Cycle1_val_cases hl j with
    ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩
  · rw [hv]; split_ifs <;> omega
  · have hdiv : (j.1 + 2 * 2 ^ l) / 2 = j.1 / 2 + 2 ^ l := by omega
    rw [hv, hdiv]; split_ifs <;> omega
  · have hdiv : (2 ^ l + 1) / 2 = 2 ^ (l - 1) := by omega
    rw [hv, hdiv]; split_ifs <;> omega
  · have hdiv : (3 * 2 ^ l) / 2 = 2 ^ l + 2 ^ (l - 1) := by omega
    rw [hv, hdiv]; split_ifs <;> omega
  · rw [hv]; split_ifs <;> omega
  · have hdiv : (j.1 + 2 * 2 ^ l - 1) / 2 = j.1 / 2 + 2 ^ l := by omega
    rw [hv, hdiv]; split_ifs <;> omega

private lemma hk3Cycle1_hk3CoordIdx {l : ℕ} (hl : 2 ≤ l) {s : ℕ} (hs : s < 2 * 2 ^ l) :
    (hk3Cycle1 l hl ⟨hk3CoordIdx l s, by
      have _hk := hk3_two_pow_ge_four hl
      dsimp only [hk3CoordIdx]; split_ifs <;> omega⟩).1 =
      if hk3Cycle1OddPair l s = true then 2 * s + 1 else 2 * s := by
  have _hk := hk3_two_pow_ge_four hl
  have hp := hk3_two_mul_pred_two_pow (by omega : 1 ≤ l)
  let idx : Fin (2 * 2 ^ l) := ⟨hk3CoordIdx l s, by dsimp [hk3CoordIdx]; split_ifs <;> omega⟩
  change (hk3Cycle1 l hl idx).1 = _
  have hcases := hk3Cycle1_val_cases hl idx
  dsimp only [hk3Cycle1OddPair]; simp only [decide_eq_true_eq]
  by_cases hs1 : s < 2 ^ l
  · have hidx : idx.1 = 2 * s := by dsimp [idx, hk3CoordIdx]; exact ite_eq_left hs1
    split_ifs <;>
      rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · have hidx : idx.1 = 2 * s - 2 * 2 ^ l + 1 := by dsimp [idx, hk3CoordIdx]; exact ite_eq_right hs1
    split_ifs <;>
      rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

/-- Coordinate equivalence `Fin 2 × Fin (2 * 2 ^ l) ≃ Fin (4 * 2 ^ l)` sending `(0, j)` to
`hk3Cycle1 l hl j` and `(1, j)` to `hk3AFin l (hk3Cycle1 l hl j)`. -/
def hk3CoordEquiv {l : ℕ} (hl : 2 ≤ l) : Fin 2 × Fin (2 * 2 ^ l) ≃ Fin (4 * 2 ^ l) where
  toFun p := if p.1 = 0 then hk3Cycle1 l hl p.2 else hk3AFin l (hk3Cycle1 l hl p.2)
  invFun x :=
    let s := x.1 / 2
    let targetMod := if hk3Cycle1OddPair l s = true then 1 else 0
    let fst : Fin 2 := if x.1 % 2 = targetMod then 0 else 1
    (fst, ⟨hk3CoordIdx l s, by
      have hk := hk3_two_pow_ge_four hl
      have hs : s < 2 * 2 ^ l := by omega
      dsimp only [hk3CoordIdx]; split_ifs <;> omega⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hdiv_inv : ∀ y : Fin (4 * 2 ^ l), (hk3AFin l y).1 / 2 = y.1 / 2 := fun y ↦ by
      rw [hk3AFin_apply_val]; split_ifs <;> omega
    have hmod_inv : ∀ y : Fin (4 * 2 ^ l), (hk3AFin l y).1 % 2 = 1 - y.1 % 2 := fun y ↦ by
      rw [hk3AFin_apply_val]; split_ifs <;> omega
    have hmod := hk3Cycle1_mod_two hl j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp only; rw [ite_eq_left rfl]; ext
      · dsimp only; rw [hmod]
        by_cases h : hk3Cycle1OddPair l ((hk3Cycle1 l hl j).1 / 2) = true <;> simp [h]
      · exact hk3CoordIdx_hk3Cycle1 hl j
    · dsimp only; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; ext
      · dsimp only; rw [hdiv_inv, hmod_inv, hmod]
        by_cases h : hk3Cycle1OddPair l ((hk3Cycle1 l hl j).1 / 2) = true <;> simp [h]
      · dsimp only; rw [hdiv_inv]; exact hk3CoordIdx_hk3Cycle1 hl j
  right_inv x := by
    have hk := hk3_two_pow_ge_four hl
    have hs : x.1 / 2 < 2 * 2 ^ l := by omega
    have hcy := hk3Cycle1_hk3CoordIdx hl hs
    ext; dsimp only
    by_cases hodd : hk3Cycle1OddPair l (x.1 / 2) = true
    · simp only [hodd, ↓reduceIte]
      by_cases hm : x.1 % 2 = 1
      · simp [hm, hcy, hodd]; omega
      · simp [hm, hk3AFin_apply_val, hcy, hodd]; omega
    · simp only [hodd]
      by_cases hm : x.1 % 2 = 0
      · simp [hm, hcy, hodd]; omega
      · simp [hm, hk3AFin_apply_val, hcy, hodd]; omega

@[simp]
lemma hk3CoordEquiv_zero {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3CoordEquiv hl (0, j) = hk3Cycle1 l hl j := by
  simp [hk3CoordEquiv]

@[simp]
lemma hk3CoordEquiv_one {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3CoordEquiv hl (1, j) = hk3AFin l (hk3Cycle1 l hl j) := by
  simp [hk3CoordEquiv]

private lemma hk3AFin_hk3CoordEquiv {l : ℕ} (hl : 2 ≤ l) (s : Fin 2) (j : Fin (2 * 2 ^ l)) :
    hk3AFin l (hk3CoordEquiv hl (s, j)) = hk3CoordEquiv hl (s + 1, j) := by
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
  · simp
  · rw [(by decide : (1 : Fin 2) + 1 = 0), hk3CoordEquiv_zero, hk3CoordEquiv_one, hk3AFin_hk3AFin]

/-- Relation between `hk3Cycle1` and `hk3Cycle2`: `hk3AFin l (hk3Cycle1 l hl j)` equals
`hk3Cycle2 l hl ⟨(j.1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l), ...⟩`. -/
theorem hk3AFin_hk3Cycle1_eq_hk3Cycle2 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3AFin l (hk3Cycle1 l hl j) =
      hk3Cycle2 l hl ⟨(j.1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l),
        Nat.mod_lt _ (by positivity)⟩ := by
  have hk := hk3_two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hk3_two_dvd_two_pow hl)
  have hj := j.isLt
  let j2 : Fin (2 * 2 ^ l) :=
    ⟨(j.1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩
  have hj2_val : j2.1 =
      if j.1 % 2 = 0 then 2 * 2 ^ l - 1 - j.1
      else if j.1 < 2 ^ l then 2 ^ l - 1 - j.1
      else 3 * 2 ^ l - 1 - j.1 := by
    change (j.1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l) = _
    set t := j.1 / 2
    rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
    · rw [ite_eq_left hm, show j.1 = 2 * t from by omega]
      have hid : 2 * t * (2 ^ l - 1) + (2 * 2 ^ l - 1) =
          t * (2 * 2 ^ l) + (2 * 2 ^ l - 1 - 2 * t) := by
        zify [show 1 ≤ 2 ^ l by omega, show 1 ≤ 2 * 2 ^ l by omega,
          show 2 * t ≤ 2 * 2 ^ l - 1 by omega]; ring
      rw [hid, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (by omega : j.1 % 2 ≠ 0), show j.1 = 2 * t + 1 from by omega]
      by_cases hjlt : 2 * t + 1 < 2 ^ l
      · rw [ite_eq_left hjlt]
        have hid : (2 * t + 1) * (2 ^ l - 1) + (2 * 2 ^ l - 1) =
            (t + 1) * (2 * 2 ^ l) + (2 ^ l - 1 - (2 * t + 1)) := by
          zify [show 1 ≤ 2 ^ l by omega, show 1 ≤ 2 * 2 ^ l by omega,
            show 2 * t + 1 ≤ 2 ^ l - 1 by omega]; ring
        rw [hid, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hjlt]
        have hid : (2 * t + 1) * (2 ^ l - 1) + (2 * 2 ^ l - 1) =
            t * (2 * 2 ^ l) + (3 * 2 ^ l - 1 - (2 * t + 1)) := by
          zify [show 1 ≤ 2 ^ l by omega, show 1 ≤ 2 * 2 ^ l by omega,
            show 1 ≤ 3 * 2 ^ l by omega, show 2 * t + 1 ≤ 3 * 2 ^ l - 1 by omega]; ring
        rw [hid, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  ext; rw [hk3AFin_apply_val]
  have h1 := hk3Cycle1_val_cases hl j; have h2 := hk3Cycle2_val_cases hl j2
  change (if (hk3Cycle1 l hl j).1 % 2 = 0 then (hk3Cycle1 l hl j).1 + 1
    else (hk3Cycle1 l hl j).1 - 1) = (hk3Cycle2 l hl j2).1
  rcases h1 with ⟨_,_,hv1⟩ | ⟨_,_,hv1⟩ | ⟨_,hv1⟩ | ⟨_,hv1⟩ | ⟨_,_,hv1⟩ | ⟨_,_,hv1⟩ <;>
    · rw [hv1]; split_ifs at hj2_val ⊢ <;>
        rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

/-- The generator `b` on `Fin (4 * 2 ^ l)` defined in `hk3CoordEquiv` coordinates by
`(0, j) ↦ (0, j + 1)` and `(1, j) ↦ (1, j + (2 ^ l - 1))`. -/
def hk3BFin (l : ℕ) (hl : 2 ≤ l) : Equiv.Perm (Fin (4 * 2 ^ l)) :=
  have hk : 4 ≤ 2 ^ l := (by exact hk3_two_pow_ge_four hl)
  (hk3CoordEquiv hl).permCongr
    { toFun := fun p ↦
        if p.1 = 0 then (0, p.2 + ⟨1, by omega⟩) else (1, p.2 + ⟨2 ^ l - 1, by omega⟩)
      invFun := fun p ↦
        if p.1 = 0 then (0, p.2 - ⟨1, by omega⟩) else (1, p.2 - ⟨2 ^ l - 1, by omega⟩)
      left_inv := fun ⟨s, _⟩ ↦ by
        rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> simp
      right_inv := fun ⟨s, _⟩ ↦ by
        rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> simp }

private lemma hk3BFin_apply_coord {l : ℕ} (hl : 2 ≤ l) (s : Fin 2) (j : Fin (2 * 2 ^ l)) :
    hk3BFin l hl (hk3CoordEquiv hl (s, j)) =
      hk3CoordEquiv hl (if s = 0 then (0, j + ⟨1, by have := hk3_two_pow_ge_four hl; omega⟩)
        else (1, j + ⟨2 ^ l - 1, by have := hk3_two_pow_ge_four hl; omega⟩)) := by
  rw [hk3BFin, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private lemma hk3BFin_pow_apply_coord {l : ℕ} (hl : 2 ≤ l) (m : ℕ) (s : Fin 2)
    (j : Fin (2 * 2 ^ l)) :
    (hk3BFin l hl ^ m) (hk3CoordEquiv hl (s, j)) =
      hk3CoordEquiv hl (s, ⟨(j.1 + m * (if s = 0 then 1 else 2 ^ l - 1)) % (2 * 2 ^ l),
        Nat.mod_lt _ (by positivity)⟩) := by
  induction m with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, zero_mul, add_zero]
    exact congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm))
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hk3BFin_apply_coord]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · simp only [↓reduceIte]
      refine congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_))
      simp only [Fin.val_add]
      rw [Nat.add_mod ((j.1 + m * 1) % (2 * 2 ^ l)) 1, Nat.mod_mod, ← Nat.add_mod]
      congr 1
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      refine congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_))
      simp only [Fin.val_add]
      rw [Nat.add_mod ((j.1 + m * (2 ^ l - 1)) % (2 * 2 ^ l)) (2 ^ l - 1),
        Nat.mod_mod, ← Nat.add_mod]
      congr 1
      ring

/-- `hk3BFin l hl` shifts `hk3Cycle1` forward by `1`:
`hk3BFin l hl (hk3Cycle1 l hl j) = hk3Cycle1 l hl (j + 1)`. -/
@[simp]
theorem hk3BFin_hk3Cycle1 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3BFin l hl (hk3Cycle1 l hl j) = hk3Cycle1 l hl (j + 1) := by
  have hk := hk3_two_pow_ge_four hl
  rw [← hk3CoordEquiv_zero hl j, hk3BFin_apply_coord, ite_eq_left rfl,
    (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)).symm :
      (⟨1, by omega⟩ : Fin (2 * 2 ^ l)) = 1),
    hk3CoordEquiv_zero]

/-- `hk3BFin l hl` shifts `hk3Cycle2` forward by `1`:
`hk3BFin l hl (hk3Cycle2 l hl j) = hk3Cycle2 l hl (j + 1)`. -/
@[simp]
theorem hk3BFin_hk3Cycle2 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk3BFin l hl (hk3Cycle2 l hl j) = hk3Cycle2 l hl (j + 1) := by
  have hk := hk3_two_pow_ge_four hl
  have hinv : ∀ m : ℕ, ((m + 1) * (2 ^ l - 1) * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l) =
      m % (2 * 2 ^ l) := fun m ↦ by
    have h1 : (m + 1) * ((2 ^ l - 1) * (2 ^ l - 1)) ≡ m + 1 [MOD (2 * 2 ^ l)] := by
      simpa using Nat.ModEq.mul_left (m + 1)
        (show (2 ^ l - 1) * (2 ^ l - 1) ≡ 1 [MOD (2 * 2 ^ l)] from by
          rw [Nat.ModEq, hk3_sub_one_sq_mod hl, Nat.mod_eq_of_lt (by omega)])
    rw [mul_assoc]
    exact (h1.add_right (2 * 2 ^ l - 1)).trans (by
      rw [Nat.ModEq, show m + 1 + (2 * 2 ^ l - 1) = 1 * (2 * 2 ^ l) + m from by omega,
        Nat.mul_add_mod_self_right])
  let j' : Fin (2 * 2 ^ l) :=
    ⟨((j.1 + 1) * (2 ^ l - 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩
  let km1 : Fin (2 * 2 ^ l) := ⟨2 ^ l - 1, by omega⟩
  have hrel : hk3Cycle2 l hl j = hk3AFin l (hk3Cycle1 l hl j') := by
    have h := hk3AFin_hk3Cycle1_eq_hk3Cycle2 hl j'
    have hidx : (⟨(j'.1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l),
        Nat.mod_lt _ (by positivity)⟩ : Fin (2 * 2 ^ l)) = j := by
      ext; dsimp only [j']
      rw [Nat.add_mod, Nat.mul_mod (((j.1 + 1) * (2 ^ l - 1)) % (2 * 2 ^ l)),
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hinv, Nat.mod_eq_of_lt j.isLt]
    rw [hidx] at h; exact h.symm
  have hrel1 : hk3Cycle2 l hl (j + 1) = hk3AFin l (hk3Cycle1 l hl (j' + km1)) := by
    have h := hk3AFin_hk3Cycle1_eq_hk3Cycle2 hl (j' + km1)
    have hidx : (⟨((j' + km1).1 * (2 ^ l - 1) + (2 * 2 ^ l - 1)) % (2 * 2 ^ l),
        Nat.mod_lt _ (by positivity)⟩ : Fin (2 * 2 ^ l)) = j + 1 := by
      ext
      have hj'k : (j' + km1).1 = ((j.1 + 1 + 1) * (2 ^ l - 1)) % (2 * 2 ^ l) := by
        simp only [Fin.val_add, j', km1]
        rw [Nat.add_mod (((j.1 + 1) * (2 ^ l - 1)) % (2 * 2 ^ l)), Nat.mod_mod, ← Nat.add_mod]
        congr 1; ring
      dsimp only
      rw [hj'k, Nat.add_mod, Nat.mul_mod (((j.1 + 1 + 1) * (2 ^ l - 1)) % (2 * 2 ^ l)),
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hinv]
      have hval1 : (1 : Fin (2 * 2 ^ l)).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)
      simp only [Fin.val_add, hval1]
    rw [hidx] at h; exact h.symm
  rw [hrel, hrel1, ← hk3CoordEquiv_one hl j', hk3BFin_apply_coord,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hk3CoordEquiv_one]

/-- The order of `hk3BFin l hl` is `2 * 2 ^ l`. -/
theorem orderOf_hk3BFin {l : ℕ} (hl : 2 ≤ l) : orderOf (hk3BFin l hl) = 2 * 2 ^ l := by
  rw [orderOf_eq_iff (by positivity)]
  refine ⟨?_, fun m hm hm0 hm1 ↦ ?_⟩
  · ext x; obtain ⟨⟨s, j⟩, rfl⟩ := (hk3CoordEquiv hl).surjective x
    rw [hk3BFin_pow_apply_coord, Equiv.Perm.coe_one, id_eq]
    refine congrArg Fin.val (congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦
      (hk3CoordEquiv hl).symm (σ (hk3CoordEquiv hl (0, ⟨0, by positivity⟩)))) hm1
    rw [hk3BFin_pow_apply_coord, Equiv.symm_apply_apply] at h0
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply, ↓reduceIte, zero_add,
      mul_one, Nat.mod_eq_of_lt hm, Prod.mk.injEq, Fin.ext_iff, true_and] at h0
    exact hm0.ne' h0

/-- Conjugation relation `hk3AFin l * hk3BFin l hl = hk3BFin l hl ^ (2 ^ l - 1) * hk3AFin l`. -/
theorem hk3AFin_mul_bFin {l : ℕ} (hl : 2 ≤ l) :
    hk3AFin l * hk3BFin l hl = hk3BFin l hl ^ (2 ^ l - 1) * hk3AFin l := by
  have hk := hk3_two_pow_ge_four hl
  ext x; obtain ⟨⟨s, j⟩, rfl⟩ := (hk3CoordEquiv hl).surjective x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk3BFin_apply_coord]
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
  · rw [ite_eq_left rfl, hk3AFin_hk3CoordEquiv, hk3AFin_hk3CoordEquiv, hk3BFin_pow_apply_coord,
      (by decide : (0 : Fin 2) + 1 = 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    refine congrArg Fin.val (congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; rw [Fin.val_add]; dsimp only
    rw [Nat.add_mod j.1 1, Nat.add_mod j.1 ((2 ^ l - 1) * (2 ^ l - 1)), hk3_sub_one_sq_mod hl,
      Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)]
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hk3AFin_hk3CoordEquiv, hk3AFin_hk3CoordEquiv,
      (by decide : (1 : Fin 2) + 1 = 0), hk3BFin_pow_apply_coord, ite_eq_left rfl]
    refine congrArg Fin.val (congrArg (hk3CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    simp only [Fin.val_add, mul_one]

/-- The regular subgroup `⟨hk3AFin l, hk3BFin l hl⟩` of `Equiv.Perm (Fin (4 * 2 ^ l))`. -/
def hk3GroupFin (l : ℕ) (hl : 2 ≤ l) : Subgroup (Equiv.Perm (Fin (4 * 2 ^ l))) :=
  Subgroup.closure {hk3AFin l, hk3BFin l hl}

/-- Membership of `hk3AFin l` in `hk3GroupFin l hl`. -/
lemma hk3AFin_mem_hk3GroupFin {l : ℕ} (hl : 2 ≤ l) : hk3AFin l ∈ hk3GroupFin l hl :=
  Subgroup.subset_closure (by simp)

/-- Membership of `hk3BFin l hl` in `hk3GroupFin l hl`. -/
lemma hk3BFin_mem_hk3GroupFin {l : ℕ} (hl : 2 ≤ l) : hk3BFin l hl ∈ hk3GroupFin l hl :=
  Subgroup.subset_closure (by simp)

/-- Normal-form characterization of `hk3GroupFin l hl`: every element has the form `b ^ j * a ^ i`
with `i < 2` and `j < 2 * 2 ^ l`. -/
theorem mem_hk3GroupFin_iff {l : ℕ} (hl : 2 ≤ l) {g : Equiv.Perm (Fin (4 * 2 ^ l))} :
    g ∈ hk3GroupFin l hl ↔
      ∃ (i : Fin 2) (j : Fin (2 * 2 ^ l)), g = hk3BFin l hl ^ j.1 * hk3AFin l ^ i.1 := by
  have hk := hk3_two_pow_ge_four hl
  have hordB : hk3BFin l hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk3BFin hl]; exact pow_orderOf_eq_one _
  have hordA : hk3AFin l ^ 2 = 1 := hk3AFin_sq l
  have hcomm_pow : ∀ m : ℕ, hk3AFin l * hk3BFin l hl ^ m =
      hk3BFin l hl ^ (m * (2 ^ l - 1)) * hk3AFin l := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hk3AFin_mul_bFin hl, ← mul_assoc, ← pow_add,
        add_mul, one_mul]
  have hcomm_ai : ∀ i m : ℕ, ∃ m' : ℕ,
      hk3AFin l ^ i * hk3BFin l hl ^ m = hk3BFin l hl ^ m' * hk3AFin l ^ i := fun i m ↦ by
    induction i generalizing m with
    | zero => exact ⟨m, by simp⟩
    | succ i ih =>
      obtain ⟨m₁, hm₁⟩ := ih m
      exact ⟨m₁ * (2 ^ l - 1), by
        rw [pow_succ', mul_assoc, hm₁, ← mul_assoc, hcomm_pow, mul_assoc, ← pow_succ']⟩
  have hmod : ∀ j i : ℕ, ∃ (i' : Fin 2) (j' : Fin (2 * 2 ^ l)),
      hk3BFin l hl ^ j * hk3AFin l ^ i = hk3BFin l hl ^ j'.1 * hk3AFin l ^ i'.1 := fun j i ↦ by
    refine ⟨⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨j % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩, ?_⟩
    rw [show hk3BFin l hl ^ j = hk3BFin l hl ^ (j % (2 * 2 ^ l)) from by
        rw [← orderOf_hk3BFin hl]; exact (pow_mod_orderOf _ j).symm]
    conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hordA, one_pow, one_mul]
  constructor
  · intro hg
    have hraw : ∃ j i : ℕ, g = hk3BFin l hl ^ j * hk3AFin l ^ i := by
      refine Subgroup.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hg
      · rintro x (rfl | rfl) <;> [exact ⟨0, 1, by simp⟩; exact ⟨1, 0, by simp⟩]
      · rintro x y _ _ ⟨j₁, i₁, rfl⟩ ⟨j₂, i₂, rfl⟩
        obtain ⟨j', hj'⟩ := hcomm_ai i₁ j₂
        refine ⟨j₁ + j', i₁ + i₂, ?_⟩
        rw [mul_assoc (hk3BFin l hl ^ j₁) (hk3AFin l ^ i₁), ← mul_assoc (hk3AFin l ^ i₁), hj',
          mul_assoc (hk3BFin l hl ^ j'), ← mul_assoc (hk3BFin l hl ^ j₁), ← pow_add, ← pow_add]
      · rintro x _ ⟨j, i, rfl⟩
        have ha_inv : (hk3AFin l ^ i)⁻¹ = hk3AFin l ^ i := by
          rw [← inv_pow, inv_eq_of_mul_eq_one_right (by simpa [sq] using hordA)]
        have hb_inv_1 : (hk3BFin l hl)⁻¹ = hk3BFin l hl ^ (2 * 2 ^ l - 1) :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel (by omega), hordB])
        have hb_inv : (hk3BFin l hl ^ j)⁻¹ = hk3BFin l hl ^ (j * (2 * 2 ^ l - 1)) := by
          rw [← inv_pow, hb_inv_1, ← pow_mul, mul_comm j]
        rw [mul_inv_rev, ha_inv, hb_inv]
        obtain ⟨j', hj'⟩ := hcomm_ai i (j * (2 * 2 ^ l - 1))
        exact ⟨j', i, hj'⟩
    obtain ⟨j, i, rfl⟩ := hraw
    exact hmod j i
  · rintro ⟨i, j, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk3BFin_mem_hk3GroupFin hl) j.1)
      (Subgroup.pow_mem _ (hk3AFin_mem_hk3GroupFin hl) i.1)

private lemma hk3BFin_pow_mul_aFin_pow_inj {l : ℕ} (hl : 2 ≤ l) :
    Function.Injective (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦
      hk3BFin l hl ^ p.2.1 * hk3AFin l ^ p.1.1) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦
    (hk3CoordEquiv hl).symm (σ (hk3CoordEquiv hl (0, ⟨0, by positivity⟩)))) h
  have hval : ∀ (i : Fin 2) (j : Fin (2 * 2 ^ l)),
      (hk3CoordEquiv hl).symm ((hk3BFin l hl ^ j.1 * hk3AFin l ^ i.1)
        (hk3CoordEquiv hl (0, ⟨0, by positivity⟩))) =
      if i = 0 then (0, j)
      else (1, ⟨(j.1 * (2 ^ l - 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩) := fun i j ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.val_zero, pow_zero, mul_one, ↓reduceIte, hk3BFin_pow_apply_coord,
        zero_add, Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt))
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Fin.val_one, pow_one, Equiv.Perm.mul_apply,
        hk3AFin_hk3CoordEquiv, zero_add, hk3BFin_pow_apply_coord, Equiv.symm_apply_apply,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), zero_add]
  rw [hval i₁ j₁, hval i₂ j₂] at h0
  rcases (by fin_cases i₁ <;> simp : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl <;>
    simp only [↓reduceIte, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h0
  · exact Prod.ext rfl (Fin.ext (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) h0))
  · exact absurd (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) h0) (by simp)
  · exact absurd (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) h0) (by simp)
  · have hmod := Nat.ModEq.cancel_right_of_coprime (hk3_coprime_sub_one hl).symm
      (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) h0 :
        j₁.1 * (2 ^ l - 1) ≡ j₂.1 * (2 ^ l - 1) [MOD (2 * 2 ^ l)])
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact Prod.ext rfl (Fin.ext hmod)

/-- Order of `hk3GroupFin l hl`: `Nat.card (hk3GroupFin l hl) = 4 * 2 ^ l`. -/
theorem card_hk3GroupFin {l : ℕ} (hl : 2 ≤ l) : Nat.card (hk3GroupFin l hl) = 4 * 2 ^ l := by
  rw [Nat.card_congr (Equiv.ofBijective (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦
      (⟨hk3BFin l hl ^ p.2.1 * hk3AFin l ^ p.1.1, Subgroup.mul_mem _
        (Subgroup.pow_mem _ (hk3BFin_mem_hk3GroupFin hl) p.2.1)
        (Subgroup.pow_mem _ (hk3AFin_mem_hk3GroupFin hl) p.1.1)⟩ : hk3GroupFin l hl))
      ⟨fun _ _ hxy ↦ hk3BFin_pow_mul_aFin_pow_inj hl (congrArg Subtype.val hxy),
       fun ⟨_, hg⟩ ↦ by
         obtain ⟨i, j, rfl⟩ := (mem_hk3GroupFin_iff hl).mp hg
         exact ⟨(i, j), rfl⟩⟩).symm,
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- Every non-identity element of `hk3GroupFin l hl` acts without fixed points on
`Fin (4 * 2 ^ l)`. -/
theorem hk3GroupFin_fixedPointFree {l : ℕ} (hl : 2 ≤ l)
    {g : Equiv.Perm (Fin (4 * 2 ^ l))} (hg : g ∈ hk3GroupFin l hl) (hg1 : g ≠ 1)
    (x : Fin (4 * 2 ^ l)) : g x ≠ x := by
  obtain ⟨i, j, rfl⟩ := (mem_hk3GroupFin_iff hl).mp hg
  obtain ⟨⟨s, u⟩, rfl⟩ := (hk3CoordEquiv hl).surjective x
  intro hfix
  have hfix' := congrArg (hk3CoordEquiv hl).symm hfix
  rw [Equiv.symm_apply_apply] at hfix'
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hj0 : j.1 ≠ 0 := fun h0 ↦ hg1 (by simp [h0])
    rw [Fin.val_zero, pow_zero, mul_one, hk3BFin_pow_apply_coord, Equiv.symm_apply_apply] at hfix'
    have h2 := congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) hfix'
    dsimp only at h2
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · rw [ite_eq_left rfl, mul_one] at h2
      exact hj0 (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' u.1
        (by rw [Nat.ModEq, add_zero, h2, Nat.mod_eq_of_lt u.isLt] :
          u.1 + j.1 ≡ u.1 + 0 [MOD (2 * 2 ^ l)]))) j.isLt)
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h2
      exact hj0 (Nat.eq_zero_of_dvd_of_lt ((hk3_coprime_sub_one hl).symm.dvd_of_dvd_mul_right
        (Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' u.1 (by
          rw [Nat.ModEq, add_zero, h2, Nat.mod_eq_of_lt u.isLt] :
            u.1 + j.1 * (2 ^ l - 1) ≡ u.1 + 0 [MOD (2 * 2 ^ l)])))) j.isLt)
  · rw [Fin.val_one, pow_one, Equiv.Perm.mul_apply, hk3AFin_hk3CoordEquiv,
      hk3BFin_pow_apply_coord, Equiv.symm_apply_apply] at hfix'
    have h1 := congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) hfix'
    dsimp only at h1
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> exact absurd h1 (by decide)

end FinConstruction

section FieldConstruction

variable {F : Type*}

/-- Conjugation isomorphism `Equiv.Perm (Fin (4 * 2 ^ l)) ≃* Equiv.Perm F` induced by a bijection
`e : F ≃ Fin (4 * 2 ^ l)`. -/
def hk3PermCongrEquiv {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) :
    Equiv.Perm (Fin (4 * 2 ^ l)) ≃* Equiv.Perm F :=
  Equiv.permCongrHom e.symm

lemma hk3PermCongrEquiv_apply {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l))
    (σ : Equiv.Perm (Fin (4 * 2 ^ l))) (x : F) :
    hk3PermCongrEquiv e σ x = e.symm (σ (e x)) :=
  rfl

/-- The involution generator `a` in `Equiv.Perm F` transported from `hk3AFin l` via
`e : F ≃ Fin (4 * 2 ^ l)`. -/
def hk3A {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) : Equiv.Perm F :=
  hk3PermCongrEquiv e (hk3AFin l)

/-- The generator `b` in `Equiv.Perm F` transported from `hk3BFin l hl` via
`e : F ≃ Fin (4 * 2 ^ l)`. -/
def hk3B {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) : Equiv.Perm F :=
  hk3PermCongrEquiv e (hk3BFin l hl)

/-- The regular subgroup `⟨hk3A e, hk3B e hl⟩ ≤ Equiv.Perm F`. -/
def hk3Group {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) : Subgroup (Equiv.Perm F) :=
  (hk3GroupFin l hl).map (hk3PermCongrEquiv e).toMonoidHom

/-- Closure characterization of `hk3Group e hl`. -/
theorem hk3Group_eq_closure {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk3Group e hl = Subgroup.closure {hk3A e, hk3B e hl} := by
  simp only [hk3Group, hk3GroupFin, MonoidHom.map_closure, Set.image_insert_eq,
    Set.image_singleton, MulEquiv.coe_toMonoidHom]
  rfl

/-- Membership of `hk3A e` in `hk3Group e hl`. -/
lemma hk3A_mem_hk3Group {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk3A e ∈ hk3Group e hl :=
  ⟨hk3AFin l, hk3AFin_mem_hk3GroupFin hl, rfl⟩

/-- Membership of `hk3B e hl` in `hk3Group e hl`. -/
lemma hk3B_mem_hk3Group {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk3B e hl ∈ hk3Group e hl :=
  ⟨hk3BFin l hl, hk3BFin_mem_hk3GroupFin hl, rfl⟩

@[simp]
lemma hk3A_sq {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) : hk3A e ^ 2 = 1 := by
  rw [hk3A, ← map_pow, hk3AFin_sq, map_one]

/-- Order of `hk3A e`: `orderOf (hk3A e) = 2`. -/
theorem orderOf_hk3A {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) : orderOf (hk3A e) = 2 := by
  rw [hk3A, (hk3PermCongrEquiv e).orderOf_eq, orderOf_hk3AFin]

/-- Order of `hk3B e hl`: `orderOf (hk3B e hl) = 2 * 2 ^ l`. -/
theorem orderOf_hk3B {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    orderOf (hk3B e hl) = 2 * 2 ^ l := by
  rw [hk3B, (hk3PermCongrEquiv e).orderOf_eq, orderOf_hk3BFin hl]

/-- Conjugation relation `hk3A e * hk3B e hl = hk3B e hl ^ (2 ^ l - 1) * hk3A e`. -/
theorem hk3A_mul_hk3B {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk3A e * hk3B e hl = hk3B e hl ^ (2 ^ l - 1) * hk3A e := by
  simp only [hk3A, hk3B, ← map_mul, ← map_pow]
  exact congrArg (hk3PermCongrEquiv e) (hk3AFin_mul_bFin hl)

private lemma hk3A_mul_hk3B_pow {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) (m : ℕ) :
    hk3A e * hk3B e hl ^ m = hk3B e hl ^ (m * (2 ^ l - 1)) * hk3A e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hk3A_mul_hk3B e hl, ← mul_assoc, ← pow_add,
      add_mul, one_mul]

private lemma hk3B_pow_mul_hk3A_inj {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Function.Injective (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦
      hk3B e hl ^ p.2.1 * hk3A e ^ p.1.1) := by
  intro p₁ p₂ h
  apply hk3BFin_pow_mul_aFin_pow_inj hl
  apply (hk3PermCongrEquiv e).injective
  simpa only [hk3A, hk3B, map_mul, map_pow] using h

/-- Normal-form characterization of `hk3Group e hl`. -/
theorem mem_hk3Group_iff {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) {g : Equiv.Perm F} :
    g ∈ hk3Group e hl ↔
      ∃ (i : Fin 2) (j : Fin (2 * 2 ^ l)), g = hk3B e hl ^ j.1 * hk3A e ^ i.1 := by
  constructor
  · rintro ⟨g₀, hg₀, rfl⟩
    obtain ⟨i, j, rfl⟩ := (mem_hk3GroupFin_iff hl).mp hg₀
    exact ⟨i, j, by simp [hk3A, hk3B]⟩
  · rintro ⟨i, j, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk3B_mem_hk3Group e hl) j.1)
      (Subgroup.pow_mem _ (hk3A_mem_hk3Group e hl) i.1)

/-- Order of `hk3Group e hl`: `Nat.card (hk3Group e hl) = 4 * 2 ^ l`. -/
theorem card_hk3Group {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Nat.card (hk3Group e hl) = 4 * 2 ^ l := by
  have hmap : hk3GroupFin l hl ≃* hk3Group e hl :=
    (hk3PermCongrEquiv e).subgroupMap (hk3GroupFin l hl)
  rw [← Nat.card_congr hmap.toEquiv]
  exact card_hk3GroupFin hl

/-- Fixed-point-freeness of `hk3Group e hl` on `F`. -/
theorem hk3Group_fixedPointFree {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {g : Equiv.Perm F} (hg : g ∈ hk3Group e hl) (hg1 : g ≠ 1) (x : F) : g x ≠ x := by
  rcases hg with ⟨g₀, hg₀, rfl⟩
  have hg₀1 : g₀ ≠ 1 := fun h ↦ hg1 (by simp [h])
  intro hfix
  apply hk3GroupFin_fixedPointFree hl hg₀ hg₀1 (e x)
  exact e.symm.injective (by simpa [hk3PermCongrEquiv_apply] using hfix)

private lemma hk3A_notMem_zpowers_hk3B {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk3A e ∉ Subgroup.zpowers (hk3B e hl) := by
  have hk := hk3_two_pow_ge_four hl
  intro hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hfin : (hk3BFin l hl) ^ z = hk3AFin l := by
    apply (hk3PermCongrEquiv e).injective
    simpa [hk3A, hk3B] using hz
  have hpow : ∃ k : ℕ, hk3BFin l hl ^ k = hk3AFin l := by
    cases z with
    | ofNat k => exact ⟨k, by simpa using hfin⟩
    | negSucc k =>
      have hb_inv : (hk3BFin l hl)⁻¹ = hk3BFin l hl ^ (2 * 2 ^ l - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ← orderOf_hk3BFin hl,
          pow_orderOf_eq_one]
      refine ⟨(2 * 2 ^ l - 1) * (k + 1), ?_⟩
      rw [pow_mul, ← hb_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
      simpa [Int.negSucc_eq] using hfin
  obtain ⟨k, hk⟩ := hpow
  have hpt := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦
    ((hk3CoordEquiv hl).symm (σ (hk3CoordEquiv hl (0, ⟨0, by positivity⟩)))).1) hk
  rw [hk3BFin_pow_apply_coord hl k 0 ⟨0, by positivity⟩, hk3AFin_hk3CoordEquiv hl 0,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpt
  dsimp only at hpt
  exact absurd hpt (by decide)

/-- Field cardinality implied by an equivalence `e : F ≃ Fin (4 * 2 ^ l)`. -/
lemma hk3_card_field_eq {l : ℕ} [Fintype F] (e : F ≃ Fin (4 * 2 ^ l)) :
    Fintype.card F = 4 * 2 ^ l :=
  (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Canonical equivalence `F ≃ Fin (4 * 2 ^ l)` obtained from a field enumeration
`c : Fin (Fintype.card F) ≃ F` and cardinality proof `hq : Fintype.card F = 4 * 2 ^ l`. -/
def hk3EquivOfCard {l : ℕ} [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ l) : F ≃ Fin (4 * 2 ^ l) :=
  c.symm.trans (finCongr hq)

/-- Permutation polynomial tuple whose range equals the carrier of `hk3Group e hl`. -/
noncomputable def hk3PPTuple {l : ℕ} [Fintype F]
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
  let hcard : Fintype.card F = 2 * (2 * 2 ^ l) :=
    (hk3_card_field_eq e).trans (by ring)
  let idx : Fin (Fintype.card F) ≃ Fin 2 × Fin (2 * 2 ^ l) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  let β : Fin (Fintype.card F) → Equiv.Perm F :=
    fun k ↦ hk3B e hl ^ (idx k).2.1 * hk3A e ^ (idx k).1.1
  ⟨β, fun i j hij x hfix ↦ by
    have hmem : β i * (β j)⁻¹ ∈ hk3Group e hl :=
      (hk3Group e hl).mul_mem
        ((hk3Group e hl).mul_mem ((hk3Group e hl).pow_mem (hk3B_mem_hk3Group e hl) _)
          ((hk3Group e hl).pow_mem (hk3A_mem_hk3Group e hl) _))
        ((hk3Group e hl).inv_mem
          ((hk3Group e hl).mul_mem ((hk3Group e hl).pow_mem (hk3B_mem_hk3Group e hl) _)
            ((hk3Group e hl).pow_mem (hk3A_mem_hk3Group e hl) _)))
    have hne : β i * (β j)⁻¹ ≠ 1 := fun h1 ↦
      hij (idx.injective (hk3B_pow_mul_hk3A_inj e hl (mul_inv_eq_one.mp h1)))
    exact hk3Group_fixedPointFree e hl hmem hne x hfix⟩

/-- Explicit permutation group polynomial corresponding to `hk3Group e hl`. -/
noncomputable def hk3PGP {l : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    ReducedBivariateLPP F :=
  (bivariateLPPEquivPPTuple c).symm (hk3PPTuple e hl)

private lemma hk3PPTuple_range {l : ℕ} [Fintype F]
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Set.range (hk3PPTuple e hl).1 = (hk3Group e hl : Set (Equiv.Perm F)) := by
  let hcard : Fintype.card F = 2 * (2 * 2 ^ l) :=
    (hk3_card_field_eq e).trans (by ring)
  let idx : Fin (Fintype.card F) ≃ Fin 2 × Fin (2 * 2 ^ l) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  ext g
  simp only [Set.mem_range, SetLike.mem_coe, mem_hk3Group_iff e hl]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ⟨(idx k).1, (idx k).2, rfl⟩, fun ⟨i, j, hg⟩ ↦ ?_⟩
  refine ⟨idx.symm (i, j), ?_⟩
  change hk3B e hl ^ (idx (idx.symm (i, j))).2.1 *
    hk3A e ^ (idx (idx.symm (i, j))).1.1 = g
  rw [Equiv.apply_symm_apply, hg]

/-- `hk3PGP c e hl` is a permutation group polynomial with associated subgroup `hk3Group e hl`. -/
theorem isPermutationGroupPoly_hk3PGP {l : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    IsPermutationGroupPoly c (hk3PGP c e hl) ∧
      associatedSubgroup c (hk3PGP c e hl) = hk3Group e hl :=
  isPermutationGroupPoly_symm_of_eq c (hk3PPTuple e hl) (hk3PPTuple_range e hl)

/-- Existence of an explicit PGP for `hk3Group` given only `c : Fin (Fintype.card F) ≃ F` and
`hq : Fintype.card F = 4 * 2 ^ l` ($\ell \ge 2$). -/
theorem exists_hk3PGP_of_card_eq {l : ℕ} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ l) (hl : 2 ≤ l) :
    ∃ f : ReducedBivariateLPP F,
      IsPermutationGroupPoly c f ∧
        associatedSubgroup c f = hk3Group (hk3EquivOfCard c hq) hl :=
  ⟨hk3PGP c (hk3EquivOfCard c hq) hl,
    isPermutationGroupPoly_hk3PGP c (hk3EquivOfCard c hq) hl⟩

/-- Existence of a finite field `F` of cardinality `4 * 2 ^ l` and a permutation group polynomial
realizing `hk3Group` for every `l ≥ 2`. -/
theorem exists_field_hk3PGP {l : ℕ} (hl : 2 ≤ l) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (c : Fin (Fintype.card F) ≃ F)
      (e : F ≃ Fin (4 * 2 ^ l)) (f : ReducedBivariateLPP F),
      Fintype.card F = 4 * 2 ^ l ∧ IsPermutationGroupPoly c f ∧
        associatedSubgroup c f = hk3Group e hl := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 (l + 2)) := Fintype.ofFinite (GaloisField 2 (l + 2))
  have hcard : Fintype.card (GaloisField 2 (l + 2)) = 4 * 2 ^ l := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (l + 2) (by omega), pow_add]
    ring
  let c := (Fintype.equivFin (GaloisField 2 (l + 2))).symm
  let e := (Fintype.equivFin (GaloisField 2 (l + 2))).trans (finCongr hcard)
  obtain ⟨hf, hsub⟩ := isPermutationGroupPoly_hk3PGP c e hl
  exact ⟨GaloisField 2 (l + 2), inferInstance, inferInstance, c, e, hk3PGP c e hl, hcard, hf, hsub⟩

end FieldConstruction

section HK3Enumeration

/-- The normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of permutations `h : Equiv.Perm F`
conjugating `(hk3A e, hk3B e hl)` to `(b^{j_1} a^{i_1}, b^{j_2} a^{i_2})`. -/
noncomputable def hk3NormalizerPiece {F : Type*} {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    Set (Equiv.Perm F) :=
  normalizerPiece (hk3A e) (hk3B e hl)
    (hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1) (hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1)

/-- Unfolding lemma for `hk3NormalizerPiece`. -/
lemma hk3NormalizerPiece_def {F : Type*} {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ =
      normalizerPiece (hk3A e) (hk3B e hl)
        (hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1) (hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1) :=
  rfl

@[simp, grind =]
theorem mem_hk3NormalizerPiece_iff {F : Type*} {l : ℕ} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    {h : Equiv.Perm F} :
    h ∈ hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ ↔
      h * hk3A e * h⁻¹ = hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1 ∧
        h * hk3B e hl * h⁻¹ = hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1 :=
  Iff.rfl

private lemma hk3Group_transitive {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) (x₀ y : F) :
    ∃ g ∈ hk3Group e hl, g x₀ = y := by
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F; classical
  let _ := Fintype.ofFinite (hk3Group e hl)
  let orbit : hk3Group e hl → F := fun g ↦ (g : Equiv.Perm F) x₀
  have hinj : Function.Injective orbit := fun g₁ g₂ h12 ↦ by
    by_contra hne
    have hfix : ((g₂ : Equiv.Perm F)⁻¹ * (g₁ : Equiv.Perm F)) x₀ = x₀ := by
      change (g₂ : Equiv.Perm F).symm ((g₁ : Equiv.Perm F) x₀) = x₀
      rw [show (g₁ : Equiv.Perm F) x₀ = (g₂ : Equiv.Perm F) x₀ from h12]
      exact (g₂ : Equiv.Perm F).symm_apply_apply x₀
    exact hk3Group_fixedPointFree e hl
      ((hk3Group e hl).mul_mem ((hk3Group e hl).inv_mem g₂.2) g₁.2)
      (fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)) x₀ hfix
  obtain ⟨⟨g, hg⟩, hgx⟩ := ((Fintype.bijective_iff_injective_and_card orbit).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_hk3Group e hl, hk3_card_field_eq e]⟩).2 y
  exact ⟨g, hg, hgx⟩

/-- Each normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of `hk3Group e hl`
has cardinality at most `4 * 2 ^ l`. -/
theorem natCard_hk3NormalizerPiece_le {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂) ≤ 4 * 2 ^ l := by
  have : Finite F := Finite.of_equiv _ e.symm; let _ := Fintype.ofFinite F
  let x₀ : F := e.symm ⟨0, by positivity⟩
  let ψ : hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ → F := fun h ↦ h.1 x₀
  have hinj : Function.Injective ψ := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hpt; rw [mem_hk3NormalizerPiece_iff] at hh₁ hh₂
    have hcomm : ∀ x y : Equiv.Perm F, h₁ * x * h₁⁻¹ = y → h₂ * x * h₂⁻¹ = y →
        h₂⁻¹ * h₁ * x = x * (h₂⁻¹ * h₁) := fun x y hx1 hx2 ↦ by
      calc h₂⁻¹ * h₁ * x = h₂⁻¹ * (h₁ * x * h₁⁻¹) * h₁ := by group
        _ = h₂⁻¹ * (h₂ * x * h₂⁻¹) * h₁ := by rw [hx1, hx2]
        _ = x * (h₂⁻¹ * h₁) := by group
    have hcent : h₂⁻¹ * h₁ ∈ Subgroup.centralizer (hk3Group e hl : Set (Equiv.Perm F)) := by
      rw [hk3Group_eq_closure e hl, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
      rintro g (rfl | rfl) <;>
        [exact (hcomm _ _ hh₁.1 hh₂.1).symm; exact (hcomm _ _ hh₁.2 hh₂.2).symm]
    have hkx₀ : (h₂⁻¹ * h₁) x₀ = x₀ := by
      change h₂.symm (h₁ x₀) = x₀; rw [show h₁ x₀ = h₂ x₀ from hpt]; exact h₂.symm_apply_apply x₀
    exact Subtype.ext (eq_of_inv_mul_eq_one (Equiv.Perm.ext fun y ↦ by
      obtain ⟨g, hg, rfl⟩ := hk3Group_transitive e hl x₀ y
      change ((h₂⁻¹ * h₁) * g) x₀ = g x₀; rw [← hcent g hg]
      change g ((h₂⁻¹ * h₁) x₀) = _; rw [hkx₀])).symm
  calc Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂)
      ≤ Nat.card F := Nat.card_le_card_of_injective ψ hinj
    _ = 4 * 2 ^ l := by rw [Nat.card_eq_fintype_card, hk3_card_field_eq e]

private lemma hk3B_pow_mul_hk3A_sq {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) (k : ℕ) :
    (hk3B e hl ^ k * hk3A e) ^ 2 = hk3B e hl ^ (k * 2 ^ l) := by
  have hk := hk3_two_pow_ge_four hl; rw [sq]
  calc (hk3B e hl ^ k * hk3A e) * (hk3B e hl ^ k * hk3A e)
      = hk3B e hl ^ k * (hk3A e * hk3B e hl ^ k) * hk3A e := by group
    _ = hk3B e hl ^ k * (hk3B e hl ^ (k * (2 ^ l - 1)) * hk3A e) * hk3A e := by
        rw [hk3A_mul_hk3B_pow e hl k]
    _ = (hk3B e hl ^ k * hk3B e hl ^ (k * (2 ^ l - 1))) * (hk3A e ^ 2) := by rw [sq]; group
    _ = hk3B e hl ^ (k + k * (2 ^ l - 1)) := by rw [hk3A_sq, mul_one, ← pow_add]
    _ = hk3B e hl ^ (k * 2 ^ l) := by
        congr 1; rw [← mul_one_add, Nat.add_sub_cancel' (by omega)]

private lemma hk3_coprime_two_iff_two_mul_two_pow (l j : ℕ) :
    Nat.Coprime j 2 ↔ Nat.Coprime j (2 * 2 ^ l) := by
  rw [show 2 * 2 ^ l = 2 ^ (l + 1) from by ring, Nat.coprime_pow_right_iff (Nat.succ_pos l)]

private noncomputable def hk3BuildPiecePerm {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (j₁ j₂ : Fin (2 * 2 ^ l)) (hcop : Nat.Coprime j₂.1 2) (x₀ : F) : Equiv.Perm F :=
  let α : Equiv.Perm F := hk3B e hl ^ j₁.1 * hk3A e
  let β : Equiv.Perm F := hk3B e hl ^ j₂.1
  let f : Fin 2 × Fin (2 * 2 ^ l) → F := fun p ↦ (α ^ p.1.1 * β ^ p.2.1) x₀
  have : Finite F := Finite.of_equiv _ e.symm; let _ := Fintype.ofFinite F
  have hcop' : Nat.Coprime j₂.1 (2 * 2 ^ l) := (hk3_coprime_two_iff_two_mul_two_pow l j₂.1).mp hcop
  have hordβ : orderOf β = 2 * 2 ^ l := by
    rw [show β = hk3B e hl ^ j₂.1 from rfl, orderOf_pow, orderOf_hk3B e hl,
      hcop'.symm.gcd_eq_one, Nat.div_one]
  have hα_mem : α ∈ hk3Group e hl :=
    (hk3Group e hl).mul_mem ((hk3Group e hl).pow_mem (hk3B_mem_hk3Group e hl) _)
      (hk3A_mem_hk3Group e hl)
  have hβ_mem : β ∈ hk3Group e hl := (hk3Group e hl).pow_mem (hk3B_mem_hk3Group e hl) _
  have hfinj : Function.Injective f := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ hfx
    have hmem : (α ^ s₂.1 * β ^ k₂.1)⁻¹ * (α ^ s₁.1 * β ^ k₁.1) ∈ hk3Group e hl :=
      (hk3Group e hl).mul_mem ((hk3Group e hl).inv_mem ((hk3Group e hl).mul_mem
        ((hk3Group e hl).pow_mem hα_mem _) ((hk3Group e hl).pow_mem hβ_mem _)))
        ((hk3Group e hl).mul_mem ((hk3Group e hl).pow_mem hα_mem _)
          ((hk3Group e hl).pow_mem hβ_mem _))
    have hfix : ((α ^ s₂.1 * β ^ k₂.1)⁻¹ * (α ^ s₁.1 * β ^ k₁.1)) x₀ = x₀ := by
      rw [Equiv.Perm.mul_apply]; change (α ^ s₂.1 * β ^ k₂.1).symm (f (s₁, k₁)) = x₀
      rw [hfx]; exact (α ^ s₂.1 * β ^ k₂.1).symm_apply_apply x₀
    have heq : α ^ s₁.1 * β ^ k₁.1 = α ^ s₂.1 * β ^ k₂.1 := by
      refine (inv_mul_eq_one.mp ?_).symm; by_contra hne'
      exact hk3Group_fixedPointFree e hl hmem hne' x₀ hfix
    have hs : s₁ = s₂ := by
      by_contra hns
      have hα_in_zpow : α ∈ Subgroup.zpowers (hk3B e hl) := by
        have hdiff : ∀ a b : Fin (2 * 2 ^ l), β ^ a.1 * (β ^ b.1)⁻¹ =
            hk3B e hl ^ ((j₂.1 : ℤ) * (a.1 : ℤ) - (j₂.1 : ℤ) * (b.1 : ℤ)) := fun a b ↦ by
          rw [zpow_sub, zpow_mul, zpow_mul]; simp [β, zpow_natCast]
        rcases (by fin_cases s₁ <;> simp : s₁ = 0 ∨ s₁ = 1) with rfl | rfl <;>
          rcases (by fin_cases s₂ <;> simp : s₂ = 0 ∨ s₂ = 1) with rfl | rfl
        · exact absurd rfl hns
        · have heq' : β ^ k₁.1 = α * β ^ k₂.1 := by simpa using heq
          exact ⟨(j₂.1 : ℤ) * (k₁.1 : ℤ) - (j₂.1 : ℤ) * (k₂.1 : ℤ),
            Eq.symm (by dsimp only; rw [← hdiff, heq', mul_inv_cancel_right])⟩
        · have heq' : α * β ^ k₁.1 = β ^ k₂.1 := by simpa using heq
          exact ⟨(j₂.1 : ℤ) * (k₂.1 : ℤ) - (j₂.1 : ℤ) * (k₁.1 : ℤ),
            Eq.symm (by dsimp only; rw [← hdiff, ← heq', mul_inv_cancel_right])⟩
        · exact absurd rfl hns
      have ha_in_zpow : hk3A e ∈ Subgroup.zpowers (hk3B e hl) := by
        rw [show hk3A e = (hk3B e hl ^ j₁.1)⁻¹ * α by simp [α]]
        exact (Subgroup.zpowers (hk3B e hl)).mul_mem ((Subgroup.zpowers (hk3B e hl)).inv_mem
          ((Subgroup.zpowers (hk3B e hl)).pow_mem (Subgroup.mem_zpowers _) _)) hα_in_zpow
      exact hk3A_notMem_zpowers_hk3B e hl ha_in_zpow
    subst hs
    exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf
      (by simp [hordβ]) (by simp [hordβ]) (mul_left_cancel heq)))
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hk3_card_field_eq e]; ring⟩
  (e.trans (hk3CoordEquiv hl).symm).trans (Equiv.ofBijective f hfbij)

private lemma hk3BuildPiecePerm_apply {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (j₁ j₂ : Fin (2 * 2 ^ l)) (hcop : Nat.Coprime j₂.1 2)
    (x₀ : F) (s : Fin 2) (k : Fin (2 * 2 ^ l)) :
    hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (e.symm (hk3CoordEquiv hl (s, k))) =
      ((hk3B e hl ^ j₁.1 * hk3A e) ^ s.1 * (hk3B e hl ^ j₂.1) ^ k.1) x₀ := by
  dsimp only [hk3BuildPiecePerm, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [e.apply_symm_apply, (hk3CoordEquiv hl).symm_apply_apply]

private lemma hk3BuildPiecePerm_mem {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hi1 : i₁.1 = 1) (hi2 : i₂.1 = 0) (hj1 : 2 ∣ j₁.1) (hcop : Nat.Coprime j₂.1 2) (x₀ : F) :
    hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ ∈ hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ := by
  have hk := hk3_two_pow_ge_four hl
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  have hi1_1 : i₁ = 1 := Fin.ext hi1
  have hi2_0 : i₂ = 0 := Fin.ext hi2
  let α : Equiv.Perm F := hk3B e hl ^ j₁.1 * hk3A e
  let β : Equiv.Perm F := hk3B e hl ^ j₂.1
  have hordB : hk3B e hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk3B e hl]; exact pow_orderOf_eq_one _
  have hβ_pow_eq : β ^ (2 * 2 ^ l) = 1 := by
    rw [show β = hk3B e hl ^ j₂.1 from rfl, ← pow_mul, mul_comm j₂.1, pow_mul, hordB, one_pow]
  have hβ_mod : ∀ n : ℕ, β ^ n = β ^ (n % (2 * 2 ^ l)) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n (2 * 2 ^ l), pow_add, pow_mul, hβ_pow_eq,
      one_pow, one_mul]
  have hα_sq : α ^ 2 = 1 := by
    obtain ⟨t, ht⟩ := hj1
    rw [show α = hk3B e hl ^ j₁.1 * hk3A e from rfl, hk3B_pow_mul_hk3A_sq e hl j₁.1, ht,
      show 2 * t * 2 ^ l = (2 * 2 ^ l) * t from by ring, pow_mul, hordB, one_pow]
  have hαβ_km1 : α * β ^ (2 ^ l - 1) = β * α := by
    have hsq := hk3_sub_one_sq_mod hl
    have hpow_id : hk3B e hl ^ (j₂.1 * (2 ^ l - 1) * (2 ^ l - 1)) = hk3B e hl ^ j₂.1 := by
      rw [mul_assoc, ← Nat.div_add_mod ((2 ^ l - 1) * (2 ^ l - 1)) (2 * 2 ^ l), hsq,
        mul_add, mul_one, ← mul_assoc, mul_comm j₂.1 (2 * 2 ^ l), mul_assoc (2 * 2 ^ l),
        pow_add, pow_mul, hordB, one_pow, one_mul]
    have hcomm : Commute (hk3B e hl ^ j₁.1) (hk3B e hl ^ j₂.1) := Commute.pow_pow rfl _ _
    calc α * β ^ (2 ^ l - 1)
        = hk3B e hl ^ j₁.1 * (hk3A e * hk3B e hl ^ (j₂.1 * (2 ^ l - 1))) := by
            simp only [α, β, ← pow_mul, mul_assoc]
      _ = hk3B e hl ^ j₁.1 * (hk3B e hl ^ (j₂.1 * (2 ^ l - 1) * (2 ^ l - 1)) * hk3A e) := by
            rw [hk3A_mul_hk3B_pow e hl]
      _ = (hk3B e hl ^ j₁.1 * hk3B e hl ^ j₂.1) * hk3A e := by rw [hpow_id, mul_assoc]
      _ = (hk3B e hl ^ j₂.1 * hk3B e hl ^ j₁.1) * hk3A e := by rw [hcomm.eq]
      _ = β * α := by simp only [α, β, mul_assoc]
  rw [mem_hk3NormalizerPiece_iff, hi1_1, hi2_0]
  constructor
  · rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨⟨s, k⟩, rfl⟩ := (e.trans (hk3CoordEquiv hl).symm).symm.surjective y
    have ha_y : hk3A e (e.symm (hk3CoordEquiv hl (s, k))) =
        e.symm (hk3CoordEquiv hl (s + 1, k)) := by
      rw [hk3A, hk3PermCongrEquiv_apply, e.apply_symm_apply, hk3AFin_hk3CoordEquiv hl s k]
    change hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (hk3A e (e.symm (hk3CoordEquiv hl (s, k)))) =
      (α ^ (1 : Fin 2).1)
        (hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (e.symm (hk3CoordEquiv hl (s, k))))
    rw [ha_y, hk3BuildPiecePerm_apply, hk3BuildPiecePerm_apply, Fin.val_one, pow_one]
    change (α ^ (s + 1).1 * β ^ k.1) x₀ = α ((α ^ s.1 * β ^ k.1) x₀)
    rw [← Equiv.Perm.mul_apply, ← mul_assoc]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · simp
    · rw [(by decide : (1 : Fin 2) + 1 = 0), Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        ← sq, hα_sq]
  · rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨⟨s, k⟩, rfl⟩ := (e.trans (hk3CoordEquiv hl).symm).symm.surjective y
    change hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (hk3B e hl (e.symm (hk3CoordEquiv hl (s, k)))) =
      (hk3B e hl ^ j₂.1 * hk3A e ^ (0 : Fin 2).1)
        (hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (e.symm (hk3CoordEquiv hl (s, k))))
    rw [Fin.val_zero, pow_zero, mul_one]
    change _ = β (hk3BuildPiecePerm e hl j₁ j₂ hcop x₀ (e.symm (hk3CoordEquiv hl (s, k))))
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · have hb_y : hk3B e hl (e.symm (hk3CoordEquiv hl (0, k))) =
          e.symm (hk3CoordEquiv hl (0, k + 1)) := by
        rw [hk3B, hk3PermCongrEquiv_apply, e.apply_symm_apply, hk3BFin_apply_coord,
          ite_eq_left rfl, (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)).symm :
            (⟨1, by omega⟩ : Fin (2 * 2 ^ l)) = 1)]
      rw [hb_y, hk3BuildPiecePerm_apply, hk3BuildPiecePerm_apply, Fin.val_zero, pow_zero,
        one_mul, one_mul, ← Equiv.Perm.mul_apply]
      change (β ^ (k + 1).1) x₀ = (β * β ^ k.1) x₀
      have hadd : (k + 1).1 = (k.1 + 1) % (2 * 2 ^ l) := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)]
      rw [hadd, ← hβ_mod, pow_succ']
    · have hkm1_val : (⟨2 ^ l - 1, by omega⟩ : Fin (2 * 2 ^ l)).1 = 2 ^ l - 1 := rfl
      have hb_y : hk3B e hl (e.symm (hk3CoordEquiv hl (1, k))) =
          e.symm (hk3CoordEquiv hl (1, k + ⟨2 ^ l - 1, by omega⟩)) := by
        rw [hk3B, hk3PermCongrEquiv_apply, e.apply_symm_apply, hk3BFin_apply_coord,
          ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [hb_y, hk3BuildPiecePerm_apply, hk3BuildPiecePerm_apply, Fin.val_one, pow_one,
        ← Equiv.Perm.mul_apply]
      change (α * β ^ (k + ⟨2 ^ l - 1, by omega⟩).1) x₀ = (β * (α * β ^ k.1)) x₀
      have hadd : (k + ⟨2 ^ l - 1, by omega⟩).1 = (2 ^ l - 1 + k.1) % (2 * 2 ^ l) := by
        rw [Fin.val_add, hkm1_val, add_comm]
      rw [hadd, ← hβ_mod, pow_add, ← mul_assoc, hαβ_km1, mul_assoc]

/-- Necessary and sufficient nonemptiness condition for `hk3NormalizerPiece e hl i₁ j₁ i₂ j₂`. -/
theorem nonempty_hk3NormalizerPiece_iff {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)} :
    (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂).Nonempty ↔
      i₁.1 = 1 ∧ i₂.1 = 0 ∧ 2 ∣ j₁.1 ∧ Nat.Coprime j₂.1 2 := by
  have hk := hk3_two_pow_ge_four hl
  have : Finite F := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite F
  have hordB : orderOf (hk3B e hl) = 2 * 2 ^ l := orderOf_hk3B e hl
  have hpowB : hk3B e hl ^ (2 * 2 ^ l) = 1 := by rw [← hordB, pow_orderOf_eq_one]
  constructor
  · rintro ⟨h, hh⟩
    rw [mem_hk3NormalizerPiece_iff] at hh
    have hord_α : orderOf (hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1) = 2 := by
      have hconj : hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1 = MulAut.conj h (hk3A e) := hh.1.symm
      rw [hconj, (MulAut.conj h).orderOf_eq, orderOf_hk3A]
    have hord_β : orderOf (hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1) = 2 * 2 ^ l := by
      have hconj : hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1 = MulAut.conj h (hk3B e hl) := hh.2.symm
      rw [hconj, (MulAut.conj h).orderOf_eq, hordB]
    have hi2 : i₂.1 = 0 := by
      by_contra hne2
      have hi2_1 : i₂ = 1 := Fin.ext (by omega)
      subst hi2_1
      have hsq : (hk3B e hl ^ j₂.1 * hk3A e ^ (1 : Fin 2).1) ^ 2 = hk3B e hl ^ (j₂.1 * 2 ^ l) := by
        simpa using hk3B_pow_mul_hk3A_sq e hl j₂.1
      have hpow4 : (hk3B e hl ^ j₂.1 * hk3A e ^ (1 : Fin 2).1) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, ← pow_mul,
          show j₂.1 * 2 ^ l * 2 = (2 * 2 ^ l) * j₂.1 from by ring, pow_mul, hpowB, one_pow]
      have hle : 2 * 2 ^ l ≤ 4 :=
        hord_β ▸ Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow4)
      omega
    have hi2_0 : i₂ = 0 := Fin.ext hi2
    have hcop' : Nat.Coprime j₂.1 (2 * 2 ^ l) := by
      have hpow_ord : orderOf (hk3B e hl ^ j₂.1) = 2 * 2 ^ l := by simpa [hi2_0] using hord_β
      rw [orderOf_pow, hordB] at hpow_ord
      have hpos : 0 < Nat.gcd (2 * 2 ^ l) j₂.1 := Nat.gcd_pos_of_pos_left _ (by positivity)
      by_contra hncop
      have hgcd_ne1 : Nat.gcd (2 * 2 ^ l) j₂.1 ≠ 1 := fun h1 ↦
        hncop (by simpa [Nat.Coprime, Nat.gcd_comm] using h1)
      have hdiv_lt : (2 * 2 ^ l) / Nat.gcd (2 * 2 ^ l) j₂.1 < 2 * 2 ^ l :=
        Nat.div_lt_self (by positivity) (by omega)
      omega
    have hcop : Nat.Coprime j₂.1 2 := (hk3_coprime_two_iff_two_mul_two_pow l j₂.1).mpr hcop'
    have hi1 : i₁.1 = 1 := by
      by_contra hne1
      have hi1_0 : i₁ = 0 := Fin.ext (by omega)
      have hmulJ_inj : Function.Injective fun k : Fin (2 * 2 ^ l) ↦
          (⟨(j₂.1 * k.1) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩ : Fin (2 * 2 ^ l)) := by
        intro a b hab
        have hmod : j₂.1 * a.1 ≡ j₂.1 * b.1 [MOD (2 * 2 ^ l)] := congrArg Fin.val hab
        have hmod' := hmod.cancel_left_of_coprime hcop'.symm
        rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod'
        exact Fin.ext hmod'
      obtain ⟨k, hk_eq⟩ := (Finite.surjective_of_injective hmulJ_inj) j₁
      have hmod_k : (j₂.1 * k.1) % (2 * 2 ^ l) = j₁.1 := congrArg Fin.val hk_eq
      have hpow_eq : (hk3B e hl ^ j₂.1) ^ k.1 = hk3B e hl ^ j₁.1 := by
        rw [← pow_mul]
        conv_lhs =>
          rw [← Nat.div_add_mod (j₂.1 * k.1) (2 * 2 ^ l), pow_add, pow_mul, hpowB,
            one_pow, one_mul, hmod_k]
      have hconj_k : h * hk3B e hl ^ k.1 * h⁻¹ = hk3B e hl ^ j₁.1 := by
        calc h * hk3B e hl ^ k.1 * h⁻¹ = (h * hk3B e hl * h⁻¹) ^ k.1 := by rw [conj_pow]
          _ = (hk3B e hl ^ j₂.1 * hk3A e ^ i₂.1) ^ k.1 := by rw [hh.2]
          _ = (hk3B e hl ^ j₂.1) ^ k.1 := by simp [hi2_0]
          _ = hk3B e hl ^ j₁.1 := hpow_eq
      have ha_eq : h * hk3A e * h⁻¹ = h * hk3B e hl ^ k.1 * h⁻¹ := by
        calc h * hk3A e * h⁻¹ = hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1 := hh.1
          _ = hk3B e hl ^ j₁.1 := by simp [hi1_0]
          _ = h * hk3B e hl ^ k.1 * h⁻¹ := hconj_k.symm
      have ha_b : hk3A e = hk3B e hl ^ k.1 := mul_left_cancel (mul_right_cancel ha_eq)
      exact hk3A_notMem_zpowers_hk3B e hl ⟨(k.1 : ℤ), by simpa using ha_b.symm⟩
    have hi1_1 : i₁ = 1 := Fin.ext hi1
    have hj1 : 2 ∣ j₁.1 := by
      have hsq1 : (hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1) ^ 2 = 1 := by
        simpa [hord_α] using pow_orderOf_eq_one (hk3B e hl ^ j₁.1 * hk3A e ^ i₁.1)
      rw [hi1_1, Fin.val_one, pow_one, hk3B_pow_mul_hk3A_sq e hl j₁.1] at hsq1
      exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 2 ^ l)).mp
        ((dvd_of_eq hordB.symm).trans (orderOf_dvd_of_pow_eq_one hsq1))
    exact ⟨hi1, hi2, hj1, hcop⟩
  · rintro ⟨hi1, hi2, hj1, hcop⟩
    exact ⟨hk3BuildPiecePerm e hl j₁ j₂ hcop (e.symm ⟨0, by positivity⟩),
      hk3BuildPiecePerm_mem e hl hi1 hi2 hj1 hcop (e.symm ⟨0, by positivity⟩)⟩

/-- Exact cardinality of any nonempty normalizer fiber `\mathcal{N}(i_1, j_1, i_2, j_2)` of
`hk3Group e hl`. -/
theorem card_hk3NormalizerPiece_of_nonempty {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hne : (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂).Nonempty) :
    Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂) = 4 * 2 ^ l := by
  have : Finite F := Finite.of_equiv _ e.symm; let _ := Fintype.ofFinite F
  obtain ⟨hi1, hi2, hj1, hcop⟩ := (nonempty_hk3NormalizerPiece_iff e hl).mp hne
  let ι : F → hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ := fun x₀ ↦
    ⟨hk3BuildPiecePerm e hl j₁ j₂ hcop x₀, hk3BuildPiecePerm_mem e hl hi1 hi2 hj1 hcop x₀⟩
  have hι_inj : Function.Injective ι := fun x₁ x₂ h12 ↦ by
    have hpt : hk3BuildPiecePerm e hl j₁ j₂ hcop x₁
        (e.symm (hk3CoordEquiv hl (0, ⟨0, by positivity⟩))) =
        hk3BuildPiecePerm e hl j₁ j₂ hcop x₂
          (e.symm (hk3CoordEquiv hl (0, ⟨0, by positivity⟩))) :=
      congrArg (fun p : hk3NormalizerPiece e hl i₁ j₁ i₂ j₂ ↦
        p.1 (e.symm (hk3CoordEquiv hl (0, ⟨0, by positivity⟩)))) h12
    have hev : ∀ x, hk3BuildPiecePerm e hl j₁ j₂ hcop x
        (e.symm (hk3CoordEquiv hl (0, ⟨0, by positivity⟩))) = x := fun x ↦ by
      rw [hk3BuildPiecePerm_apply]; simp
    exact (hev x₁).symm.trans (hpt.trans (hev x₂))
  have hge : 4 * 2 ^ l ≤ Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂) := by
    calc 4 * 2 ^ l = Nat.card F := by rw [Nat.card_eq_fintype_card, hk3_card_field_eq e]
      _ ≤ Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂) :=
          Nat.card_le_card_of_injective ι hι_inj
  exact le_antisymm (natCard_hk3NormalizerPiece_le e hl i₁ j₁ i₂ j₂) hge

/-- Characterization and cardinality of `hk3NormalizerPiece e hl i₁ j₁ i₂ j₂`: nonempty iff
`i₁ = 1`, `i₂ = 0`, `2 ∣ j₁`, and `Nat.Coprime j₂ 2`, with cardinality `4 * 2 ^ l`. -/
theorem hk3NormalizerPiece_nonempty_and_card {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    ((hk3NormalizerPiece e hl i₁ j₁ i₂ j₂).Nonempty ↔
        i₁.1 = 1 ∧ i₂.1 = 0 ∧ 2 ∣ j₁.1 ∧ Nat.Coprime j₂.1 2) ∧
      ((hk3NormalizerPiece e hl i₁ j₁ i₂ j₂).Nonempty →
        Nat.card (hk3NormalizerPiece e hl i₁ j₁ i₂ j₂) = 4 * 2 ^ l) :=
  ⟨nonempty_hk3NormalizerPiece_iff e hl, card_hk3NormalizerPiece_of_nonempty e hl⟩

private lemma hk3_totient_two_mul_two_pow (l : ℕ) : Nat.totient (2 * 2 ^ l) = 2 ^ l := by
  rw [show 2 * 2 ^ l = 2 ^ (l + 1) from by ring,
    Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos l)]; simp

private lemma hk3_card_fin_even (l : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * 2 ^ l) ↦ 2 ∣ j.1)).card = 2 ^ l := by
  let S := Finset.univ.filter (fun j : Fin (2 * 2 ^ l) ↦ 2 ∣ j.1)
  have heq : Fintype.card S = Fintype.card (Fin (2 ^ l)) := Fintype.card_congr
    { toFun := fun ⟨j, _⟩ ↦ ⟨j.1 / 2, by omega⟩
      invFun := fun k ↦ ⟨⟨2 * k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2; ext; simp [ht]
      right_inv := fun k ↦ by ext; simp }
  simpa [S] using (Fintype.card_coe S).symm.trans heq

private lemma hk3_card_fin_coprime_two (l : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * 2 ^ l) ↦ Nat.Coprime j.1 2)).card = 2 ^ l := by
  let S := Finset.univ.filter (fun j : Fin (2 * 2 ^ l) ↦ Nat.Coprime j.1 2)
  have hodd : ∀ j : ℕ, Nat.Coprime j 2 ↔ j % 2 = 1 := fun j ↦ by
    rw [Nat.coprime_two_right, Nat.odd_iff]
  have heq : Fintype.card S = Fintype.card (Fin (2 ^ l)) := Fintype.card_congr
    { toFun := fun ⟨j, _⟩ ↦ ⟨j.1 / 2, by omega⟩
      invFun := fun k ↦ ⟨⟨2 * k.1 + 1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hodd (2 * k.1 + 1)).mpr (by omega)⟩⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        have hmod := (hodd j.1).mp (Finset.mem_filter.mp hj).2; ext; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  simpa [S] using (Fintype.card_coe S).symm.trans heq

/-- Order of the normalizer of `hk3Group e hl` in `Equiv.Perm F`:
`|\mathfrak{N}_{\mathfrak{S}_q}(G)| = 4 \cdot (2^\ell)^3 = q^2 \varphi(q/2) / 4`. -/
theorem card_normalizer_hk3Group {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Nat.card (Subgroup.normalizer (hk3Group e hl : Set (Equiv.Perm F))) = 4 * (2 ^ l) ^ 3 := by
  have : Finite F := Finite.of_equiv _ e.symm; let _ := Fintype.ofFinite F; classical
  rw [hk3Group_eq_closure e hl, card_normalizer_closure_pair]
  let G := Subgroup.closure ({hk3A e, hk3B e hl} : Set (Equiv.Perm F))
  let Gf : Finset (Equiv.Perm F) := Finset.univ.filter (fun σ : Equiv.Perm F ↦ σ ∈ G)
  let pairToG : Fin 2 × Fin (2 * 2 ^ l) → Equiv.Perm F :=
    fun p ↦ hk3B e hl ^ p.2.1 * hk3A e ^ p.1.1
  have hbij : Set.BijOn pairToG (Finset.univ : Finset (Fin 2 × Fin (2 * 2 ^ l))) Gf := by
    refine ⟨fun p _ ↦ ?_, fun p₁ _ p₂ _ h ↦ hk3B_pow_mul_hk3A_inj e hl h, fun σ hσ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gf, G]
      rw [← hk3Group_eq_closure e hl, mem_hk3Group_iff e hl]; exact ⟨p.1, p.2, rfl⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gf, G] at hσ
      rw [← hk3Group_eq_closure e hl, mem_hk3Group_iff e hl] at hσ
      obtain ⟨i, j, rfl⟩ := hσ; exact ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hsum1 :
      ∑ x ∈ Gf, ∑ y ∈ Gf, (normalizerPieceFinset (hk3A e) (hk3B e hl) x y).card =
        ∑ p₁ : Fin 2 × Fin (2 * 2 ^ l), ∑ p₂ : Fin 2 × Fin (2 * 2 ^ l),
          Nat.card (hk3NormalizerPiece e hl p₁.1 p₁.2 p₂.1 p₂.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ pairToG p) (fun p _ ↦ hbij.1 (Finset.mem_univ p))
      (fun p₁ _ p₂ _ h ↦ hbij.2.1 (Finset.mem_univ p₁) (Finset.mem_univ p₂) h)
      (fun σ hσ ↦ by obtain ⟨p, _, hp⟩ := hbij.2.2 hσ; exact ⟨p, Finset.mem_univ p, hp⟩) ?_
    intro p₁ _
    refine Finset.sum_bij (fun p _ ↦ pairToG p) (fun p _ ↦ hbij.1 (Finset.mem_univ p))
      (fun q₁ _ q₂ _ h ↦ hbij.2.1 (Finset.mem_univ q₁) (Finset.mem_univ q₂) h)
      (fun σ hσ ↦ by obtain ⟨p, _, hp⟩ := hbij.2.2 hσ; exact ⟨p, Finset.mem_univ p, hp⟩) ?_
    intro p₂ _
    change Nat.card (normalizerPiece (hk3A e) (hk3B e hl) (pairToG p₁) (pairToG p₂)) =
      (normalizerPieceFinset (hk3A e) (hk3B e hl) (pairToG p₁) (pairToG p₂)).card
    rw [← coe_normalizerPieceFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change ∑ x ∈ Gf, ∑ y ∈ Gf, (normalizerPieceFinset (hk3A e) (hk3B e hl) x y).card = _
  rw [hsum1]
  have hterm : ∀ p₁ p₂ : Fin 2 × Fin (2 * 2 ^ l),
      Nat.card (hk3NormalizerPiece e hl p₁.1 p₁.2 p₂.1 p₂.2) =
        if p₁.1.1 = 1 ∧ p₂.1.1 = 0 ∧ 2 ∣ p₁.2.1 ∧ Nat.Coprime p₂.2.1 2 then 4 * 2 ^ l
        else 0 := fun p₁ p₂ ↦ by
    by_cases hcond : p₁.1.1 = 1 ∧ p₂.1.1 = 0 ∧ 2 ∣ p₁.2.1 ∧ Nat.Coprime p₂.2.1 2
    · rw [ite_eq_left hcond]
      exact card_hk3NormalizerPiece_of_nonempty e hl
        ((nonempty_hk3NormalizerPiece_iff e hl).mpr hcond)
    · rw [ite_eq_right hcond]
      have hemp : ¬ (hk3NormalizerPiece e hl p₁.1 p₁.2 p₂.1 p₂.2).Nonempty :=
        fun hne ↦ hcond ((nonempty_hk3NormalizerPiece_iff e hl).mp hne)
      rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp]
  simp_rw [hterm, Fintype.sum_prod_type]
  have hinner : ∀ j₁ : Fin (2 * 2 ^ l),
      (∑ i₂ : Fin 2, ∑ j₂ : Fin (2 * 2 ^ l),
        if i₂.1 = 0 ∧ 2 ∣ j₁.1 ∧ Nat.Coprime j₂.1 2 then 4 * 2 ^ l else 0) =
      (if 2 ∣ j₁.1 then 4 * 2 ^ l * 2 ^ l else 0) := fun j₁ ↦ by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_ne_zero, false_and, ite_false,
      Finset.sum_const_zero, add_zero, true_and]
    by_cases hj1 : 2 ∣ j₁.1
    · simp only [hj1, true_and, ite_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        hk3_card_fin_coprime_two, mul_comm]
    · simp [hj1]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_ne_one, false_and, ite_false, Finset.sum_const_zero,
    zero_add, true_and]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hinner j₁, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hk3_card_fin_even]
  ring

/-- Totient expression for the normalizer cardinality of `hk3Group e hl`:
`|\mathfrak{N}_{\mathfrak{S}_q}(G)| = (4 * 2 ^ l) ^ 2 * Nat.totient (2 * 2 ^ l) / 4`. -/
theorem card_normalizer_hk3Group_eq_totient {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Nat.card (Subgroup.normalizer (hk3Group e hl : Set (Equiv.Perm F))) =
      (4 * 2 ^ l) ^ 2 * Nat.totient (2 * 2 ^ l) / 4 := by
  rw [card_normalizer_hk3Group e hl, hk3_totient_two_mul_two_pow,
    show (4 * 2 ^ l) ^ 2 * 2 ^ l = 4 * (4 * (2 ^ l) ^ 3) from by ring,
    Nat.mul_div_right _ (by decide : 0 < 4)]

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
    intro x hx hx1 y hfix
    rw [← hσ, Subgroup.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    apply associatedSubgroup_fixedPointFree hf g hg (fun h1 ↦ hx1 (by simp [h1])) (σ⁻¹ y)
    apply σ.injective
    simpa [Equiv.Perm.mul_apply] using hfix
  let mkBeta (H : ConjG) (τ : Fin (Fintype.card F) ≃ H.1) :
      {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
    ⟨fun i ↦ (τ i : Equiv.Perm F), fun i j hij x hfix ↦
      (hConj_props H).2 _ (H.1.mul_mem (τ i).2 (H.1.inv_mem (τ j).2))
        (fun h1 ↦ hij (τ.injective (Subtype.ext (mul_inv_eq_one.mp h1)))) x hfix⟩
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
    have hsub₁ := (isPermutationGroupPoly_symm_of_eq c (mkBeta H₁ τ₁) (hmkBeta_range H₁ τ₁)).2
    have hsub₂ := (isPermutationGroupPoly_symm_of_eq c (mkBeta H₂ τ₂) (hmkBeta_range H₂ τ₂)).2
    have hH : H₁ = H₂ :=
      Subtype.ext ((hsub₁.symm.trans (congrArg (associatedSubgroup c) hval)).trans hsub₂)
    rcases H₁ with ⟨H₁, hH₁⟩; rcases H₂ with ⟨H₂, hH₂⟩; cases hH
    have htup := congrArg (fun g ↦ (bivariateLPPEquivPPTuple c g).1) hval
    simp only [Ψ, Equiv.apply_symm_apply] at htup
    have hτ : τ₁ = τ₂ := Equiv.ext fun i ↦ Subtype.ext (congrFun htup i)
    subst hτ; rfl
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨g, hg, hsame⟩
    let H := associatedSubgroup c g
    have hH_conj : H ∈ ConjG :=
      exists_conj_eq_of_mulEquiv_of_fixedPointFree (natCard_associatedSubgroup c hf)
        (natCard_associatedSubgroup c hg) (associatedSubgroup_fixedPointFree hf)
        (associatedSubgroup_fixedPointFree hg) hsame
    let toH : Fin (Fintype.card F) → H := fun i ↦
      ⟨(bivariateLPPEquivPPTuple c g).1 i, (mem_associatedSubgroup_iff hg).mpr ⟨i, rfl⟩⟩
    have htoH_bij : Function.Bijective toH :=
      (Fintype.bijective_iff_injective_and_card toH).mpr
        ⟨fun i₁ i₂ h ↦ (bivariateLPPEquivPPTuple c g).2.injective (congrArg Subtype.val h),
         by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card (α := H),
            natCard_associatedSubgroup c hg]⟩
    refine ⟨⟨⟨H, hH_conj⟩, Equiv.ofBijective toH htoH_bij⟩, Subtype.ext ?_⟩
    apply (bivariateLPPEquivPPTuple c).injective
    dsimp only [Ψ]; rw [Equiv.apply_symm_apply]; ext i x; rfl
  have hcard_sigma :
      Nat.card (Σ H : ConjG, (Fin (Fintype.card F) ≃ H.1)) =
        Nat.card ConjG * (Fintype.card F)! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hterm : ∀ H : ConjG,
        Fintype.card (Fin (Fintype.card F) ≃ H.1) = (Fintype.card F)! := fun H ↦ by
      let eH : H.1 ≃ Fin (Fintype.card F) :=
        Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (hConj_props H).1)
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eH), Fintype.card_perm,
        Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm, hcard_sigma,
    card_conjugates_eq_factorial_div_normalizer G, sq]
  exact Nat.div_mul_right_comm (card_normalizer_dvd_factorial G) _

/-- For any permutation group polynomial `f` whose associated subgroup is `hk3Group e hl`,
the number of permutation group polynomials of the same form as `f` is
`4 * (4 * 2 ^ l)! ^ 2 / ((4 * 2 ^ l) ^ 2 * Nat.totient (2 * 2 ^ l))`. -/
theorem natCard_sameForm_hk3Group {F : Type*} [Field F] [Fintype F] {l : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk3Group e hl) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
      4 * (4 * 2 ^ l)! ^ 2 / ((4 * 2 ^ l) ^ 2 * Nat.totient (2 * 2 ^ l)) := by
  rw [natCard_sameForm_eq_factorial_sq_div_normalizer c hf, hk3_card_field_eq e, hsub,
    card_normalizer_hk3Group e hl, hk3_totient_two_mul_two_pow,
    show (4 * 2 ^ l) ^ 2 * 2 ^ l = 4 * (4 * (2 ^ l) ^ 3) from by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]

/-- Cardinality of the centralizer of `hk3Group e hl` in `Equiv.Perm F` is `4 * 2 ^ l`. -/
theorem card_centralizer_hk3Group {F : Type*} {l : ℕ}
    (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Nat.card (Subgroup.centralizer (hk3Group e hl : Set (Equiv.Perm F))) = 4 * 2 ^ l := by
  have hk := hk3_two_pow_ge_four hl
  have h1 : 1 < 2 * 2 ^ l := by omega
  have hset :
      (Subgroup.centralizer (hk3Group e hl : Set (Equiv.Perm F)) : Set (Equiv.Perm F)) =
        hk3NormalizerPiece e hl 1 0 0 ⟨1, h1⟩ := by
    rw [hk3Group_eq_closure e hl, centralizer_closure_pair_eq_normalizerPiece]
    simp [hk3NormalizerPiece_def]
  change Nat.card (Subgroup.centralizer (hk3Group e hl : Set (Equiv.Perm F)) :
    Set (Equiv.Perm F)) = 4 * 2 ^ l
  rw [hset]
  refine card_hk3NormalizerPiece_of_nonempty e hl ((nonempty_hk3NormalizerPiece_iff e hl).mpr ?_)
  exact ⟨rfl, rfl, dvd_zero 2, Nat.coprime_one_left _⟩

/-- For any permutation group polynomial `f` whose associated subgroup is `hk3Group e hl`,
there are `(4 * 2 ^ l)!` permutation group polynomials equivalent to `f`. -/
theorem natCard_equiv_hk3Group {F : Type*} [Field F] [Fintype F] {l : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk3Group e hl) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      (4 * 2 ^ l)! := by
  rw [natCard_equivPGP c hf, hsub, card_centralizer_hk3Group e hl, hk3_card_field_eq e,
    Nat.mul_div_cancel_left _ (by positivity)]

end HK3Enumeration

end Papers.arxiv_2608_28118
