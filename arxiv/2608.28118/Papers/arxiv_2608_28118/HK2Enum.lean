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
# The `HK2` Regular Subgroup and Section 4 Enumeration

This module formalizes the `HK2` regular subgroup construction (Section 2, Lemma `HK2`) and
Section 4 normalizer, enumeration, and equivalence-class results (Lemma `Lemma_HK2`, Theorem
`Enumeration_HK2`, and the following proposition) from Hasan, Kaur, and Kumar (`arXiv:2608.28118`),
inside `namespace Papers.«arxiv-2608.28118»`.

## Main declarations

- `hk2Cycle1`, `hk2Cycle2`, `hk2AFin`, `hk2CoordEquiv`, `hk2BFin`, `hk2GroupFin`: explicit regular
  subgroup $G = \langle a, b \rangle \le \mathfrak{S}_{4 \cdot 2^\ell}$ for $\ell \ge 2$, with
  $|a| = 2$, $|b| = 2 \cdot 2^\ell$, $a b = b^{2^\ell + 1} a$, and $|G| = 4 \cdot 2^\ell$.
- `hk2A`, `hk2B`, `hk2Group`, `hk2PPTuple`, `hk2PGP`, `exists_field_hk2PGP`: transport to any type
  $F \simeq \mathrm{Fin}(4 \cdot 2^\ell)$ and permutation group polynomial construction over
  $\mathbb{F}_{4 \cdot 2^\ell}$.
- `hk2NormalizerPiece`, `hk2NormalizerPiece_zero_k_eq_empty`,
  `lemma_hk2_erratum_counterexample_fin16`, `hk2NormalizerPiece_nonempty_iff`,
  `natCard_hk2NormalizerPiece_eq`: normalizer fibers, emptiness of `(0, 2^\ell, 1, j_2)`, and exact
  fiber size $4 \cdot 2^\ell$.
- `natCard_normalizer_hk2Group`, `natCard_sameForm_hk2Group`, `enumeration_hk2_erratum_ne`,
  `enumeration_hk2_erratum_l2`, `natCard_centralizer_hk2Group`, `natCard_equiv_hk2Group`:
  normalizer size $4 q \varphi(q/2)$, repaired count, disproof of `5 q \varphi(q/2)`, centralizer
  size $q$, and equivalence-class size $q!$.

## Source correspondence (`LPP.tex`)

- Section 2 (Lemma `HK2`): `hk2Cycle1`, `hk2Cycle2`, `hk2AFin`, `hk2CoordEquiv`, `hk2BFin`,
  `orderOf_hk2AFin`, `orderOf_hk2BFin`, `hk2AFin_mul_hk2BFin`, `hk2GroupFin`,
  `mem_hk2GroupFin_iff`, `card_hk2GroupFin`, `hk2GroupFin_fixedPointFree`.
- Section 4 (`Lemma_HK2`, `Enumeration_HK2`, and following proposition): `hk2NormalizerPiece`,
  `hk2NormalizerPiece_zero_k_eq_empty`, `lemma_hk2_erratum_counterexample_fin16`,
  `natCard_hk2NormalizerPiece_le`, `hk2NormalizerPiece_nonempty_iff`,
  `natCard_hk2NormalizerPiece_eq`, `natCard_normalizer_hk2Group`, `natCard_sameForm_hk2Group`,
  `enumeration_hk2_erratum_ne`, `enumeration_hk2_erratum_l2`, `natCard_centralizer_hk2Group`,
  `natCard_equiv_hk2Group`.

## Formalization notes

- Lemma `Lemma_HK2` claims $\mathcal{N}(0, q/4, 1, j_2) \neq \emptyset$ for $\gcd(j_2, q/2) = 1$,
  which does not hold since $b^{q/4}$ is central in $G$ and cannot conjugate to satisfy
  $(b^{q/4}) \beta = \beta^{k+1} (b^{q/4})$. Consequently Theorem `Enumeration_HK2` yields
  $(q!)^2 / (4 q \varphi(q/2))$ rather than $(q!)^2 / (5 q \varphi(q/2))$.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

section FinConstruction

private lemma two_pow_ge_four {l : ℕ} (hl : 2 ≤ l) : 4 ≤ 2 ^ l :=
  le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hl)

private lemma two_dvd_two_pow {l : ℕ} (hl : 2 ≤ l) : 2 ∣ 2 ^ l := dvd_pow_self 2 (by omega)

private lemma two_mul_two_pow_dvd_sq {l : ℕ} (hl : 2 ≤ l) : 2 * 2 ^ l ∣ (2 ^ l) ^ 2 := by
  rw [sq]; exact Nat.mul_dvd_mul_right (two_dvd_two_pow hl) (2 ^ l)

private lemma coprime_two_pow_add_one {l : ℕ} (hl : 2 ≤ l) :
    Nat.Coprime (2 ^ l + 1) (2 * 2 ^ l) := by
  refine Nat.coprime_of_mul_modEq_one (2 ^ l + 1) ?_
  rw [show (2 ^ l + 1) * (2 ^ l + 1) = (2 ^ l) ^ 2 + 2 * 2 ^ l + 1 from by ring, Nat.modEq_iff_dvd]
  convert (Int.natCast_dvd_natCast.mpr
    (dvd_add (two_mul_two_pow_dvd_sq hl) dvd_rfl)).neg_right using 1; push_cast; ring

/-- Entry `j` of the first `(2 * 2 ^ l)`-cycle on `Fin (4 * 2 ^ l)` for `l ≥ 2`. -/
def hk2Cycle1 (l : ℕ) (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  have hk : 4 ≤ 2 ^ l := (by exact two_pow_ge_four hl); have hj := j.isLt
  if hj1 : j.1 < 2 ^ l then
    if hm1 : j.1 % 2 = 0 then ⟨j.1, by omega⟩ else ⟨2 * (2 * (j.1 / 2) + 2 ^ l - 1), by omega⟩
  else if hj2 : j.1 < 2 * 2 ^ l - 2 then
    if hm2 : (j.1 - 2 ^ l) % 2 = 0 then ⟨2 * ((j.1 - 2 ^ l) / 2) + 2 ^ l, by omega⟩
    else ⟨2 * (2 * ((j.1 - 2 ^ l) / 2) + 2 ^ l), by omega⟩
  else if hj3 : j.1 = 2 * 2 ^ l - 2 then ⟨4 * 2 ^ l - 1, by omega⟩
  else ⟨4 * 2 ^ l - 4, by omega⟩

/-- Entry `j` of the second `(2 * 2 ^ l)`-cycle on `Fin (4 * 2 ^ l)` for `l ≥ 2`. -/
def hk2Cycle2 (l : ℕ) (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  have hk : 4 ≤ 2 ^ l := (by exact two_pow_ge_four hl); have hj := j.isLt
  if hj1 : j.1 < 2 ^ l then
    if hm1 : j.1 % 2 = 0 then ⟨2 * (j.1 / 2) + 1, by omega⟩
    else ⟨2 * (2 * (j.1 / 2) + 2 ^ l) + 1, by omega⟩
  else if hj2 : j.1 < 2 * 2 ^ l - 2 then
    if hm2 : (j.1 - 2 ^ l) % 2 = 0 then ⟨2 * ((j.1 - 2 ^ l) / 2) + 2 ^ l + 1, by omega⟩
    else ⟨2 * (2 * ((j.1 - 2 ^ l) / 2) + 2 ^ l) - 1, by omega⟩
  else if hj3 : j.1 = 2 * 2 ^ l - 2 then ⟨4 * 2 ^ l - 2, by omega⟩
  else ⟨4 * 2 ^ l - 5, by omega⟩

/-- Auxiliary index map on `Fin (4 * 2 ^ l)` underlying `hk2AFin`. -/
def hk2AFinFun (l : ℕ) (x : Fin (4 * 2 ^ l)) : Fin (4 * 2 ^ l) :=
  if hx : x.1 % 2 = 0 then
    ⟨x.1 + 1, by have h4 : 4 * 2 ^ l = 2 * (2 * 2 ^ l) := (by ring); omega⟩
  else ⟨x.1 - 1, by omega⟩

@[simp] lemma hk2AFinFun_val (l : ℕ) (x : Fin (4 * 2 ^ l)) :
    (hk2AFinFun l x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := by
  dsimp only [hk2AFinFun]; split_ifs <;> rfl

/-- The involution `a` on `Fin (4 * 2 ^ l)` swapping `2 * s` and `2 * s + 1`. -/
def hk2AFin (l : ℕ) : Equiv.Perm (Fin (4 * 2 ^ l)) where
  toFun := hk2AFinFun l
  invFun := hk2AFinFun l
  left_inv x := by ext; rw [hk2AFinFun_val, hk2AFinFun_val]; split_ifs <;> omega
  right_inv x := by ext; rw [hk2AFinFun_val, hk2AFinFun_val]; split_ifs <;> omega

@[simp] lemma hk2AFin_apply_val (l : ℕ) (x : Fin (4 * 2 ^ l)) :
    (hk2AFin l x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := hk2AFinFun_val l x

/-- Squaring `hk2AFin l` yields the identity permutation. -/
lemma hk2AFin_sq (l : ℕ) : hk2AFin l ^ 2 = 1 := by
  ext x; rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq, hk2AFin_apply_val,
    hk2AFin_apply_val]; split_ifs <;> omega

/-- `hk2AFin l` is nontrivial for every `l`. -/
lemma hk2AFin_ne_one (l : ℕ) : hk2AFin l ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦ (σ ⟨0, by positivity⟩).1) h
  simp only [hk2AFin_apply_val, Nat.zero_mod, ↓reduceIte, zero_add, Equiv.Perm.coe_one,
    id_eq] at h0; omega

/-- The order of `hk2AFin l` is `2`. -/
theorem orderOf_hk2AFin (l : ℕ) : orderOf (hk2AFin l) = 2 := by
  rw [orderOf_eq_iff (by omega)]; refine ⟨hk2AFin_sq l, fun m hm hm0 ↦ ?_⟩
  rw [show m = 1 from by omega]; simpa using hk2AFin_ne_one l

private lemma hk2Cycle1_val_cases {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (j.1 < 2 ^ l ∧ j.1 % 2 = 0 ∧ (hk2Cycle1 l hl j).1 = j.1) ∨
    (j.1 < 2 ^ l ∧ j.1 % 2 = 1 ∧ (hk2Cycle1 l hl j).1 = 2 * (j.1 + 2 ^ l - 2)) ∨
    (2 ^ l ≤ j.1 ∧ j.1 < 2 * 2 ^ l - 2 ∧ j.1 % 2 = 0 ∧ (hk2Cycle1 l hl j).1 = j.1) ∨
    (2 ^ l ≤ j.1 ∧ j.1 < 2 * 2 ^ l - 2 ∧ j.1 % 2 = 1 ∧ (hk2Cycle1 l hl j).1 = 2 * (j.1 - 1)) ∨
    (j.1 = 2 * 2 ^ l - 2 ∧ (hk2Cycle1 l hl j).1 = 4 * 2 ^ l - 1) ∨
    (j.1 = 2 * 2 ^ l - 1 ∧ (hk2Cycle1 l hl j).1 = 4 * 2 ^ l - 4) := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  have hj := j.isLt; dsimp only [hk2Cycle1]; split_ifs with h1 h2 h3 h4 h5 <;>
    [exact Or.inl ⟨h1, h2, rfl⟩; exact Or.inr (Or.inl ⟨h1, by omega, by dsimp; omega⟩);
     exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by dsimp; omega⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by dsimp; omega⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))]

private lemma hk2Cycle2_val_cases {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (j.1 < 2 ^ l ∧ j.1 % 2 = 0 ∧ (hk2Cycle2 l hl j).1 = j.1 + 1) ∨
    (j.1 < 2 ^ l ∧ j.1 % 2 = 1 ∧ (hk2Cycle2 l hl j).1 = 2 * (j.1 - 1 + 2 ^ l) + 1) ∨
    (2 ^ l ≤ j.1 ∧ j.1 < 2 * 2 ^ l - 2 ∧ j.1 % 2 = 0 ∧ (hk2Cycle2 l hl j).1 = j.1 + 1) ∨
    (2 ^ l ≤ j.1 ∧ j.1 < 2 * 2 ^ l - 2 ∧ j.1 % 2 = 1 ∧
      (hk2Cycle2 l hl j).1 = 2 * (j.1 - 1) - 1) ∨
    (j.1 = 2 * 2 ^ l - 2 ∧ (hk2Cycle2 l hl j).1 = 4 * 2 ^ l - 2) ∨
    (j.1 = 2 * 2 ^ l - 1 ∧ (hk2Cycle2 l hl j).1 = 4 * 2 ^ l - 5) := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  have hj := j.isLt; dsimp only [hk2Cycle2]; split_ifs with h1 h2 h3 h4 h5 <;>
    [exact Or.inl ⟨h1, h2, by dsimp; omega⟩; exact Or.inr (Or.inl ⟨h1, by omega, by dsimp; omega⟩);
     exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by dsimp; omega⟩));
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by dsimp; omega⟩)));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))]

/-- Inverse block-index map from `s = x.1 / 2` to `j : Fin (2 * 2 ^ l)` in `hk2CoordEquiv`. -/
def hk2CoordIdx (l : ℕ) (s : ℕ) : ℕ :=
  if s < 2 ^ l - 1 then 2 * s
  else if s < 2 * 2 ^ l - 2 then (if s % 2 = 1 then s + 2 - 2 ^ l else s + 1)
  else if s = 2 * 2 ^ l - 2 then 2 * 2 ^ l - 1
  else 2 * 2 ^ l - 2

private lemma hk2CoordIdx_hk2Cycle1 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2CoordIdx l ((hk2Cycle1 l hl j).1 / 2) = j.1 := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  rcases hk2Cycle1_val_cases hl j with
    ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;>
    (rw [hv]; dsimp only [hk2CoordIdx]; split_ifs <;> omega)

private lemma hk2Cycle1_hk2CoordIdx {l : ℕ} (hl : 2 ≤ l) {s : ℕ} (hs : s < 2 * 2 ^ l) :
    (hk2Cycle1 l hl ⟨hk2CoordIdx l s, by
      have hk := two_pow_ge_four hl; dsimp only [hk2CoordIdx]; split_ifs <;> omega⟩).1 =
      if s = 2 * 2 ^ l - 1 then 2 * s + 1 else 2 * s := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  let idx : Fin (2 * 2 ^ l) := ⟨hk2CoordIdx l s, by dsimp [hk2CoordIdx]; split_ifs <;> omega⟩
  change (hk2Cycle1 l hl idx).1 = _; have hcases := hk2Cycle1_val_cases hl idx
  by_cases hs1 : s < 2 ^ l - 1
  · have hidx : idx.1 = 2 * s := by dsimp [idx, hk2CoordIdx]; exact ite_eq_left hs1
    rw [ite_eq_right (by omega : s ≠ 2 * 2 ^ l - 1)]
    rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · by_cases hs2 : s < 2 * 2 ^ l - 2
    · rw [ite_eq_right (by omega : s ≠ 2 * 2 ^ l - 1)]
      rcases Nat.mod_two_eq_zero_or_one s with hm | hm
      · have hidx : idx.1 = s + 1 := by
          dsimp [idx, hk2CoordIdx]; rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_right (by omega)]
        rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      · have hidx : idx.1 = s + 2 - 2 ^ l := by
          dsimp [idx, hk2CoordIdx]; rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_left hm]
        rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    · by_cases hs3 : s = 2 * 2 ^ l - 2
      · have hidx : idx.1 = 2 * 2 ^ l - 1 := by
          dsimp [idx, hk2CoordIdx]; rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_left hs3]
        rw [ite_eq_right (by omega : s ≠ 2 * 2 ^ l - 1)]
        rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      · have hidx : idx.1 = 2 * 2 ^ l - 2 := by
          dsimp [idx, hk2CoordIdx]; rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_right hs3]
        rw [ite_eq_left (by omega : s = 2 * 2 ^ l - 1)]
        rcases hcases with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

private lemma hk2Cycle1_mod_two {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    (hk2Cycle1 l hl j).1 % 2 = if j.1 = 2 * 2 ^ l - 2 then 1 else 0 := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  split_ifs <;> rcases hk2Cycle1_val_cases hl j with
    ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Coordinate equivalence `Fin 2 × Fin (2 * 2 ^ l) ≃ Fin (4 * 2 ^ l)` mapping `(0, j)` to
`hk2Cycle1 l hl j` and `(1, j)` to `hk2AFin l (hk2Cycle1 l hl j)`. -/
def hk2CoordEquiv {l : ℕ} (hl : 2 ≤ l) : Fin 2 × Fin (2 * 2 ^ l) ≃ Fin (4 * 2 ^ l) where
  toFun p := if p.1 = 0 then hk2Cycle1 l hl p.2 else hk2AFin l (hk2Cycle1 l hl p.2)
  invFun x :=
    let fst : Fin 2 :=
      if x.1 / 2 = 2 * 2 ^ l - 1 then (if x.1 % 2 = 1 then 0 else 1)
      else (if x.1 % 2 = 0 then 0 else 1)
    (fst, ⟨hk2CoordIdx l (x.1 / 2), by
      have hk := two_pow_ge_four hl; have hs : x.1 / 2 < 2 * 2 ^ l := by omega
      dsimp only [hk2CoordIdx]; split_ifs <;> omega⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hdiv_inv : ∀ y : Fin (4 * 2 ^ l), (hk2AFin l y).1 / 2 = y.1 / 2 := fun y ↦ by
      rw [hk2AFin_apply_val]; split_ifs <;> omega
    have hmod_inv : ∀ y : Fin (4 * 2 ^ l), (hk2AFin l y).1 % 2 = 1 - y.1 % 2 := fun y ↦ by
      rw [hk2AFin_apply_val]; split_ifs <;> omega
    have hmod := hk2Cycle1_mod_two hl j; have hk := two_pow_ge_four hl; have hj := j.isLt
    have hs_eq : (hk2Cycle1 l hl j).1 / 2 = 2 * 2 ^ l - 1 ↔ j.1 = 2 * 2 ^ l - 2 := by
      rcases hk2Cycle1_val_cases hl j with
        ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp only; rw [ite_eq_left rfl]; ext
      · dsimp only; rw [hmod]; by_cases hj2 : j.1 = 2 * 2 ^ l - 2
        · simp [hj2, hs_eq.mpr hj2]
        · have hs : (hk2Cycle1 l hl j).1 / 2 ≠ 2 * 2 ^ l - 1 := fun h ↦ hj2 (hs_eq.mp h)
          simp [hj2, hs]
      · exact hk2CoordIdx_hk2Cycle1 hl j
    · dsimp only; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; ext
      · dsimp only; rw [hdiv_inv, hmod_inv, hmod]; by_cases hj2 : j.1 = 2 * 2 ^ l - 2
        · simp [hj2, hs_eq.mpr hj2]
        · have hs : (hk2Cycle1 l hl j).1 / 2 ≠ 2 * 2 ^ l - 1 := fun h ↦ hj2 (hs_eq.mp h)
          simp [hj2, hs]
      · dsimp only; rw [hdiv_inv]; exact hk2CoordIdx_hk2Cycle1 hl j
  right_inv x := by
    have hk := two_pow_ge_four hl; have hs : x.1 / 2 < 2 * 2 ^ l := by omega
    have hcy := hk2Cycle1_hk2CoordIdx hl hs; ext; dsimp only
    by_cases h1 : x.1 / 2 = 2 * 2 ^ l - 1
    · have hcy'' : (hk2Cycle1 l hl ⟨hk2CoordIdx l (2 * 2 ^ l - 1), by
          have : 2 * 2 ^ l - 1 < 2 * 2 ^ l := by omega
          dsimp only [hk2CoordIdx]; split_ifs <;> omega⟩).1 = 2 * (2 * 2 ^ l - 1) + 1 := by
        have hcy' : (hk2Cycle1 l hl ⟨hk2CoordIdx l (x.1 / 2), by
            dsimp only [hk2CoordIdx]; split_ifs <;> omega⟩).1 = 2 * (x.1 / 2) + 1 := by
          rw [hcy, ite_eq_left h1]
        convert hcy' using 2 <;> simp [h1]
      rcases Nat.mod_two_eq_zero_or_one x.1 with hm | hm
      · have hne : x.1 % 2 ≠ 1 := by omega
        have hodd : (2 * (2 * 2 ^ l - 1) + 1) % 2 ≠ 0 := by omega
        simp only [h1, hne, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), hk2AFin_apply_val, hcy'']
        rw [ite_eq_right hodd]; omega
      · simp only [h1, hm, ↓reduceIte, hcy'']; omega
    · rcases Nat.mod_two_eq_zero_or_one x.1 with hm | hm
      · simp only [h1, hm, ↓reduceIte, hcy]; omega
      · have hne : x.1 % 2 ≠ 0 := by omega
        simp only [h1, hne, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), hk2AFin_apply_val, hcy,
          Nat.mul_mod_right]; omega

@[simp] lemma hk2CoordEquiv_zero {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2CoordEquiv hl (0, j) = hk2Cycle1 l hl j := by simp [hk2CoordEquiv]

@[simp] lemma hk2CoordEquiv_one {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2CoordEquiv hl (1, j) = hk2AFin l (hk2Cycle1 l hl j) := by simp [hk2CoordEquiv]

private lemma hk2AFin_hk2CoordEquiv {l : ℕ} (hl : 2 ≤ l) (s : Fin 2) (j : Fin (2 * 2 ^ l)) :
    hk2AFin l (hk2CoordEquiv hl (s, j)) = hk2CoordEquiv hl (s + 1, j) := by
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
  · simp
  · rw [(by decide : (1 : Fin 2) + 1 = 0), hk2CoordEquiv_zero, hk2CoordEquiv_one]
    simpa [sq] using congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦ σ (hk2Cycle1 l hl j))
      (hk2AFin_sq l)

/-- Relation between `hk2Cycle1` and `hk2Cycle2`:
`hk2AFin l (hk2Cycle1 l hl j) = hk2Cycle2 l hl (⟨(j.1 * (2 ^ l + 1)) % (2 * 2 ^ l), ...⟩)`. -/
theorem hk2AFin_hk2Cycle1_eq_hk2Cycle2 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2AFin l (hk2Cycle1 l hl j) =
      hk2Cycle2 l hl ⟨(j.1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩ := by
  have hk := two_pow_ge_four hl
  have hk_even : 2 ^ l % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)
  have hj := j.isLt
  have hmod_cases : ∀ a b : ℕ, b < 2 * 2 ^ l →
      (a * 2 ^ l + b) % (2 * 2 ^ l) = if a % 2 = 0 then b else (b + 2 ^ l) % (2 * 2 ^ l) := by
    intro a b hb
    rw [show a * 2 ^ l + b = (a / 2) * (2 * 2 ^ l) + ((a % 2) * 2 ^ l + b) from by
      (conv_lhs => rw [← Nat.div_add_mod a 2]); ring, Nat.mul_add_mod']
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · rw [ite_eq_left h0, h0, zero_mul, zero_add, Nat.mod_eq_of_lt hb]
    · rw [ite_eq_right (by omega : a % 2 ≠ 0), h1, one_mul, add_comm]
  let j2 : Fin (2 * 2 ^ l) := ⟨(j.1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩
  have hj2_val : j2.1 = if j.1 % 2 = 0 then j.1 else (j.1 + 2 ^ l) % (2 * 2 ^ l) := by
    change (j.1 * (2 ^ l + 1)) % (2 * 2 ^ l) = _
    rw [show j.1 * (2 ^ l + 1) = j.1 * 2 ^ l + j.1 from by ring]; exact hmod_cases j.1 j.1 hj
  ext; rw [hk2AFin_apply_val]
  have h1 := hk2Cycle1_val_cases hl j; have h2 := hk2Cycle2_val_cases hl j2
  change (if (hk2Cycle1 l hl j).1 % 2 = 0 then (hk2Cycle1 l hl j).1 + 1
    else (hk2Cycle1 l hl j).1 - 1) = (hk2Cycle2 l hl j2).1
  rcases h1 with ⟨_, hm, hv1⟩ | ⟨_, hm, hv1⟩ | ⟨_, _, hm, hv1⟩ |
    ⟨_, _, hm, hv1⟩ | ⟨_, hv1⟩ | ⟨_, hv1⟩
  · have hj2 : j2.1 = j.1 := by rw [hj2_val, ite_eq_left hm]
    rw [hv1, ite_eq_left hm]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · have hj2 : j2.1 = j.1 + 2 ^ l := by
      rw [hj2_val, ite_eq_right (by omega : j.1 % 2 ≠ 0), Nat.mod_eq_of_lt (by omega)]
    rw [hv1, ite_eq_left (by omega : (2 * (j.1 + 2 ^ l - 2)) % 2 = 0)]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · have hj2 : j2.1 = j.1 := by rw [hj2_val, ite_eq_left hm]
    rw [hv1, ite_eq_left hm]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · have hj2 : j2.1 = j.1 - 2 ^ l := by
      rw [hj2_val, ite_eq_right (by omega : j.1 % 2 ≠ 0),
        show j.1 + 2 ^ l = 1 * (2 * 2 ^ l) + (j.1 - 2 ^ l) from by omega,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    rw [hv1, ite_eq_left (by omega : (2 * (j.1 - 1)) % 2 = 0)]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · have hj2 : j2.1 = j.1 := by rw [hj2_val, ite_eq_left (by omega : j.1 % 2 = 0)]
    rw [hv1, ite_eq_right (by omega : (4 * 2 ^ l - 1) % 2 ≠ 0)]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · have hj2 : j2.1 = 2 ^ l - 1 := by
      rw [hj2_val, ite_eq_right (by omega : j.1 % 2 ≠ 0),
        show j.1 + 2 ^ l = 1 * (2 * 2 ^ l) + (2 ^ l - 1) from by omega,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    rw [hv1, ite_eq_left (by omega : (4 * 2 ^ l - 4) % 2 = 0)]
    rcases h2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

/-- The permutation `b` on `Fin (4 * 2 ^ l)` defined in `hk2CoordEquiv` coordinates by
`(0, j) ↦ (0, j + 1)` and `(1, j) ↦ (1, j + (2 ^ l + 1))`. -/
def hk2BFin (l : ℕ) (hl : 2 ≤ l) : Equiv.Perm (Fin (4 * 2 ^ l)) :=
  have hk : 4 ≤ 2 ^ l := by exact two_pow_ge_four hl
  (hk2CoordEquiv hl).permCongr
    { toFun := fun p ↦
        if p.1 = 0 then (0, p.2 + ⟨1, by omega⟩) else (1, p.2 + ⟨2 ^ l + 1, by omega⟩)
      invFun := fun p ↦
        if p.1 = 0 then (0, p.2 - ⟨1, by omega⟩) else (1, p.2 - ⟨2 ^ l + 1, by omega⟩)
      left_inv := fun ⟨s, _⟩ ↦ by
        rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> simp
      right_inv := fun ⟨s, _⟩ ↦ by
        rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> simp }

private lemma hk2BFin_apply_coord {l : ℕ} (hl : 2 ≤ l) (s : Fin 2) (j : Fin (2 * 2 ^ l)) :
    hk2BFin l hl (hk2CoordEquiv hl (s, j)) =
      hk2CoordEquiv hl (if s = 0 then (0, j + ⟨1, by have := two_pow_ge_four hl; omega⟩)
        else (1, j + ⟨2 ^ l + 1, by have := two_pow_ge_four hl; omega⟩)) := by
  rw [hk2BFin, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private lemma hk2BFin_pow_apply_coord {l : ℕ} (hl : 2 ≤ l) (m : ℕ) (s : Fin 2)
    (j : Fin (2 * 2 ^ l)) :
    (hk2BFin l hl ^ m) (hk2CoordEquiv hl (s, j)) =
      hk2CoordEquiv hl (s, ⟨(j.1 + m * (if s = 0 then 1 else 2 ^ l + 1)) % (2 * 2 ^ l),
        Nat.mod_lt _ (by positivity)⟩) := by
  induction m with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, zero_mul, add_zero]
    exact congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm))
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hk2BFin_apply_coord]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · simp only [↓reduceIte]; refine congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_))
      simp only [Fin.val_add]
      rw [Nat.add_mod ((j.1 + m * 1) % (2 * 2 ^ l)) 1, Nat.mod_mod, ← Nat.add_mod]; congr 1
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      refine congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)); simp only [Fin.val_add]
      rw [Nat.add_mod ((j.1 + m * (2 ^ l + 1)) % (2 * 2 ^ l)) (2 ^ l + 1), Nat.mod_mod,
        ← Nat.add_mod]; congr 1; ring

/-- Action of `hk2BFin l hl` on `hk2Cycle1 l hl`: it shifts the cycle index by `1`. -/
@[simp] theorem hk2BFin_apply_hk2Cycle1 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2BFin l hl (hk2Cycle1 l hl j) = hk2Cycle1 l hl (j + 1) := by
  have hk := two_pow_ge_four hl
  rw [← hk2CoordEquiv_zero hl j, hk2BFin_apply_coord, ite_eq_left rfl,
    (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)).symm :
      (⟨1, by omega⟩ : Fin (2 * 2 ^ l)) = 1), hk2CoordEquiv_zero]

/-- Action of `hk2BFin l hl` on `hk2Cycle2 l hl`: it shifts the cycle index by `1`. -/
@[simp] theorem hk2BFin_apply_hk2Cycle2 {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 * 2 ^ l)) :
    hk2BFin l hl (hk2Cycle2 l hl j) = hk2Cycle2 l hl (j + 1) := by
  have hk := two_pow_ge_four hl; let k1 : Fin (2 * 2 ^ l) := ⟨2 ^ l + 1, by omega⟩
  have hsq : ∀ m : ℕ, (m * (2 ^ l + 1) * (2 ^ l + 1)) % (2 * 2 ^ l) = m % (2 * 2 ^ l) := fun m ↦ by
    have hdvd := dvd_mul_of_dvd_right (dvd_add (two_mul_two_pow_dvd_sq hl) dvd_rfl) m
    rw [show m * (2 ^ l + 1) * (2 ^ l + 1) = m * ((2 ^ l) ^ 2 + 2 * 2 ^ l) + m from by ring,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  let j' : Fin (2 * 2 ^ l) := ⟨(j.1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩
  have hrel : hk2Cycle2 l hl j = hk2AFin l (hk2Cycle1 l hl j') := by
    have h := hk2AFin_hk2Cycle1_eq_hk2Cycle2 hl j'
    rw [show (⟨(j'.1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩ :
        Fin (2 * 2 ^ l)) = j from Fin.ext (by
      dsimp only [j']; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hsq, Nat.mod_eq_of_lt j.isLt])]
      at h; exact h.symm
  have hrel1 : hk2Cycle2 l hl (j + 1) = hk2AFin l (hk2Cycle1 l hl (j' + k1)) := by
    have h := hk2AFin_hk2Cycle1_eq_hk2Cycle2 hl (j' + k1)
    rw [show (⟨((j' + k1).1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩ :
        Fin (2 * 2 ^ l)) = j + 1 from Fin.ext (by
      have hj'k1 : (j' + k1).1 = (j.1 * (2 ^ l + 1) + (2 ^ l + 1)) % (2 * 2 ^ l) := by
        simp only [Fin.val_add, j', k1]
        rw [Nat.add_mod ((j.1 * (2 ^ l + 1)) % (2 * 2 ^ l)), Nat.mod_mod, ← Nat.add_mod]
      dsimp only
      rw [hj'k1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        show (j.1 * (2 ^ l + 1) + (2 ^ l + 1)) * (2 ^ l + 1) =
          (j.1 + 1) * (2 ^ l + 1) * (2 ^ l + 1) from by ring, hsq]
      have hval1 : (1 : Fin (2 * 2 ^ l)).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ l)
      simp only [Fin.val_add, hval1])] at h; exact h.symm
  rw [hrel, hrel1, ← hk2CoordEquiv_one hl j', hk2BFin_apply_coord,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hk2CoordEquiv_one]

/-- The order of `hk2BFin l hl` is `2 * 2 ^ l`. -/
theorem orderOf_hk2BFin {l : ℕ} (hl : 2 ≤ l) : orderOf (hk2BFin l hl) = 2 * 2 ^ l := by
  rw [orderOf_eq_iff (by positivity)]; refine ⟨?_, fun m hm hm0 hm1 ↦ ?_⟩
  · ext x; obtain ⟨⟨s, j⟩, rfl⟩ := (hk2CoordEquiv hl).surjective x
    rw [hk2BFin_pow_apply_coord, Equiv.Perm.coe_one, id_eq]
    refine congrArg Fin.val (congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦
      (hk2CoordEquiv hl).symm (σ (hk2CoordEquiv hl (0, ⟨0, by positivity⟩)))) hm1
    rw [hk2BFin_pow_apply_coord, Equiv.symm_apply_apply] at h0
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply, ↓reduceIte, zero_add,
      mul_one, Nat.mod_eq_of_lt hm, Prod.mk.injEq, Fin.ext_iff, true_and] at h0
    exact hm0.ne' h0

/-- Conjugation relation `hk2AFin l * hk2BFin l hl = hk2BFin l hl ^ (2 ^ l + 1) * hk2AFin l`. -/
theorem hk2AFin_mul_hk2BFin {l : ℕ} (hl : 2 ≤ l) :
    hk2AFin l * hk2BFin l hl = hk2BFin l hl ^ (2 ^ l + 1) * hk2AFin l := by
  ext x; obtain ⟨⟨s, j⟩, rfl⟩ := (hk2CoordEquiv hl).surjective x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk2BFin_apply_coord]
  have hdvd : 2 * 2 ^ l ∣ (2 ^ l) ^ 2 + 2 * 2 ^ l := dvd_add (two_mul_two_pow_dvd_sq hl) dvd_rfl
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
  · rw [ite_eq_left rfl, hk2AFin_hk2CoordEquiv, hk2AFin_hk2CoordEquiv, hk2BFin_pow_apply_coord,
      (by decide : (0 : Fin 2) + 1 = 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    refine congrArg Fin.val (congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; simp only [Fin.val_add]
    rw [show j.1 + (2 ^ l + 1) * (2 ^ l + 1) = ((2 ^ l) ^ 2 + 2 * 2 ^ l) + (j.1 + 1) from by ring,
      Nat.add_mod ((2 ^ l) ^ 2 + 2 * 2 ^ l), Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hk2AFin_hk2CoordEquiv, hk2AFin_hk2CoordEquiv,
      (by decide : (1 : Fin 2) + 1 = 0), hk2BFin_pow_apply_coord, ite_eq_left rfl]
    refine congrArg Fin.val (congrArg (hk2CoordEquiv hl) (Prod.ext rfl (Fin.ext ?_)))
    simp only [Fin.val_add, mul_one]

/-- Regular subgroup `⟨hk2AFin l, hk2BFin l hl⟩ ≤ Equiv.Perm (Fin (4 * 2 ^ l))` for `l ≥ 2`. -/
def hk2GroupFin (l : ℕ) (hl : 2 ≤ l) : Subgroup (Equiv.Perm (Fin (4 * 2 ^ l))) :=
  Subgroup.closure {hk2AFin l, hk2BFin l hl}

/-- Membership of `hk2AFin l` in `hk2GroupFin l hl`. -/
lemma hk2AFin_mem_hk2GroupFin {l : ℕ} (hl : 2 ≤ l) : hk2AFin l ∈ hk2GroupFin l hl :=
  Subgroup.subset_closure (by simp)

/-- Membership of `hk2BFin l hl` in `hk2GroupFin l hl`. -/
lemma hk2BFin_mem_hk2GroupFin {l : ℕ} (hl : 2 ≤ l) : hk2BFin l hl ∈ hk2GroupFin l hl :=
  Subgroup.subset_closure (by simp)

/-- Normal-form characterization of `hk2GroupFin l hl`: every element has the form `b ^ j * a ^ i`
with `j < 2 * 2 ^ l` and `i < 2`. -/
theorem mem_hk2GroupFin_iff {l : ℕ} (hl : 2 ≤ l) {g : Equiv.Perm (Fin (4 * 2 ^ l))} :
    g ∈ hk2GroupFin l hl ↔
      ∃ (j : Fin (2 * 2 ^ l)) (i : Fin 2), g = hk2BFin l hl ^ j.1 * hk2AFin l ^ i.1 := by
  have hk := two_pow_ge_four hl
  have hordB : hk2BFin l hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk2BFin hl]; exact pow_orderOf_eq_one _
  have hordA : hk2AFin l ^ 2 = 1 := hk2AFin_sq l
  have hcomm_pow : ∀ m : ℕ, hk2AFin l * hk2BFin l hl ^ m =
      hk2BFin l hl ^ (m * (2 ^ l + 1)) * hk2AFin l := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hk2AFin_mul_hk2BFin hl, ← mul_assoc, ← pow_add,
        add_mul, one_mul]
  have hcomm_ai : ∀ i m : ℕ, ∃ m' : ℕ,
      hk2AFin l ^ i * hk2BFin l hl ^ m = hk2BFin l hl ^ m' * hk2AFin l ^ i := fun i m ↦ by
    induction i generalizing m with
    | zero => exact ⟨m, by simp⟩
    | succ i ih =>
      obtain ⟨m₁, hm₁⟩ := ih m
      exact ⟨m₁ * (2 ^ l + 1), by
        rw [pow_succ', mul_assoc, hm₁, ← mul_assoc, hcomm_pow, mul_assoc, ← pow_succ']⟩
  have hmod : ∀ j i : ℕ, ∃ (j' : Fin (2 * 2 ^ l)) (i' : Fin 2),
      hk2BFin l hl ^ j * hk2AFin l ^ i = hk2BFin l hl ^ j'.1 * hk2AFin l ^ i'.1 := fun j i ↦ by
    refine ⟨⟨j % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩, ⟨i % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [show hk2BFin l hl ^ j = hk2BFin l hl ^ (j % (2 * 2 ^ l)) from by
        rw [← orderOf_hk2BFin hl]; exact (pow_mod_orderOf _ j).symm]
    conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hordA, one_pow, one_mul]
  constructor
  · intro hg
    have hraw : ∃ j i : ℕ, g = hk2BFin l hl ^ j * hk2AFin l ^ i := by
      refine Subgroup.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hg
      · rintro x (rfl | rfl) <;> [exact ⟨0, 1, by simp⟩; exact ⟨1, 0, by simp⟩]
      · rintro x y _ _ ⟨j₁, i₁, rfl⟩ ⟨j₂, i₂, rfl⟩
        obtain ⟨j', hj'⟩ := hcomm_ai i₁ j₂; refine ⟨j₁ + j', i₁ + i₂, ?_⟩
        rw [mul_assoc (hk2BFin l hl ^ j₁) (hk2AFin l ^ i₁), ← mul_assoc (hk2AFin l ^ i₁), hj',
          mul_assoc (hk2BFin l hl ^ j'), ← mul_assoc (hk2BFin l hl ^ j₁), ← pow_add, ← pow_add]
      · rintro x _ ⟨j, i, rfl⟩
        have ha_inv : (hk2AFin l ^ i)⁻¹ = hk2AFin l ^ i := by
          rw [← inv_pow, inv_eq_of_mul_eq_one_right (by simpa [sq] using hordA)]
        have hb_inv_1 : (hk2BFin l hl)⁻¹ = hk2BFin l hl ^ (2 * 2 ^ l - 1) :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel (by omega), hordB])
        have hb_inv : (hk2BFin l hl ^ j)⁻¹ = hk2BFin l hl ^ (j * (2 * 2 ^ l - 1)) := by
          rw [← inv_pow, hb_inv_1, ← pow_mul, mul_comm j]
        rw [mul_inv_rev, ha_inv, hb_inv]
        obtain ⟨j', hj'⟩ := hcomm_ai i (j * (2 * 2 ^ l - 1)); exact ⟨j', i, hj'⟩
    obtain ⟨j, i, rfl⟩ := hraw; exact hmod j i
  · rintro ⟨j, i, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (hk2BFin_mem_hk2GroupFin hl) j.1)
      (Subgroup.pow_mem _ (hk2AFin_mem_hk2GroupFin hl) i.1)

private lemma hk2BFin_pow_mul_aFin_pow_inj {l : ℕ} (hl : 2 ≤ l) :
    Function.Injective (fun p : Fin (2 * 2 ^ l) × Fin 2 ↦
      hk2BFin l hl ^ p.1.1 * hk2AFin l ^ p.2.1) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (4 * 2 ^ l)) ↦
    (hk2CoordEquiv hl).symm (σ (hk2CoordEquiv hl (0, ⟨0, by positivity⟩)))) h
  have hval : ∀ (j : Fin (2 * 2 ^ l)) (i : Fin 2),
      (hk2CoordEquiv hl).symm ((hk2BFin l hl ^ j.1 * hk2AFin l ^ i.1)
        (hk2CoordEquiv hl (0, ⟨0, by positivity⟩))) =
      if i = 0 then (0, j)
      else (1, ⟨(j.1 * (2 ^ l + 1)) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩) := fun j i ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.val_zero, pow_zero, mul_one, ↓reduceIte, hk2BFin_pow_apply_coord,
        zero_add, Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt))
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Fin.val_one, pow_one, Equiv.Perm.mul_apply,
        hk2AFin_hk2CoordEquiv, zero_add, hk2BFin_pow_apply_coord, Equiv.symm_apply_apply,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), zero_add]
  rw [hval j₁ i₁, hval j₂ i₂] at h0
  rcases (by fin_cases i₁ <;> simp : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl <;>
    simp only [↓reduceIte, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h0
  · exact Prod.ext (Fin.ext (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) h0)) rfl
  · exact absurd (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) h0) (by simp)
  · exact absurd (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) h0) (by simp)
  · have hmod := Nat.ModEq.cancel_right_of_coprime (coprime_two_pow_add_one hl).symm
      (congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) h0 :
        j₁.1 * (2 ^ l + 1) ≡ j₂.1 * (2 ^ l + 1) [MOD (2 * 2 ^ l)])
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact Prod.ext (Fin.ext hmod) rfl

/-- Order of `hk2GroupFin l hl`: `Nat.card (hk2GroupFin l hl) = 4 * 2 ^ l`. -/
theorem card_hk2GroupFin {l : ℕ} (hl : 2 ≤ l) : Nat.card (hk2GroupFin l hl) = 4 * 2 ^ l := by
  rw [Nat.card_congr (Equiv.ofBijective (fun p : Fin (2 * 2 ^ l) × Fin 2 ↦
      (⟨hk2BFin l hl ^ p.1.1 * hk2AFin l ^ p.2.1, Subgroup.mul_mem _
        (Subgroup.pow_mem _ (hk2BFin_mem_hk2GroupFin hl) p.1.1)
        (Subgroup.pow_mem _ (hk2AFin_mem_hk2GroupFin hl) p.2.1)⟩ : hk2GroupFin l hl))
      ⟨fun _ _ hxy ↦ hk2BFin_pow_mul_aFin_pow_inj hl (congrArg Subtype.val hxy),
       fun ⟨_, hg⟩ ↦ by
         obtain ⟨j, i, rfl⟩ := (mem_hk2GroupFin_iff hl).mp hg; exact ⟨(j, i), rfl⟩⟩).symm,
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]; ring

/-- Every element `≠ 1` of `hk2GroupFin l hl` acts fixed-point-freely on `Fin (4 * 2 ^ l)`. -/
theorem hk2GroupFin_fixedPointFree {l : ℕ} (hl : 2 ≤ l)
    {g : Equiv.Perm (Fin (4 * 2 ^ l))} (hg : g ∈ hk2GroupFin l hl) (hg1 : g ≠ 1)
    (x : Fin (4 * 2 ^ l)) : g x ≠ x := by
  obtain ⟨j, i, rfl⟩ := (mem_hk2GroupFin_iff hl).mp hg
  obtain ⟨⟨s, u⟩, rfl⟩ := (hk2CoordEquiv hl).surjective x; intro hfix
  have hfix' := congrArg (hk2CoordEquiv hl).symm hfix; rw [Equiv.symm_apply_apply] at hfix'
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hj0 : j.1 ≠ 0 := fun h0 ↦ hg1 (by simp [h0])
    rw [Fin.val_zero, pow_zero, mul_one, hk2BFin_pow_apply_coord, Equiv.symm_apply_apply] at hfix'
    have h2 := congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) hfix'; dsimp only at h2
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · rw [ite_eq_left rfl, mul_one] at h2
      exact hj0 (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' u.1
        (by rw [Nat.ModEq, add_zero, h2, Nat.mod_eq_of_lt u.isLt] :
          u.1 + j.1 ≡ u.1 + 0 [MOD (2 * 2 ^ l)]))) j.isLt)
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h2
      exact hj0 (Nat.eq_zero_of_dvd_of_lt ((coprime_two_pow_add_one hl).symm.dvd_of_dvd_mul_right
        (Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' u.1 (by
          rw [Nat.ModEq, add_zero, h2, Nat.mod_eq_of_lt u.isLt] :
            u.1 + j.1 * (2 ^ l + 1) ≡ u.1 + 0 [MOD (2 * 2 ^ l)])))) j.isLt)
  · rw [Fin.val_one, pow_one, Equiv.Perm.mul_apply, hk2AFin_hk2CoordEquiv,
      hk2BFin_pow_apply_coord, Equiv.symm_apply_apply] at hfix'
    have h1 := congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.1) hfix'; dsimp only at h1
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;> exact absurd h1 (by decide)

end FinConstruction

/-! ### Transport to arbitrary `4 * 2 ^ l`-element fields and PGP construction -/

section FieldConstruction

open scoped Nat

/-- Group isomorphism `S_{4 * 2^l} ≃* S_F` induced by a bijection `e : F ≃ Fin (4 * 2 ^ l)`. -/
def permCongrHK2Equiv {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) :
    Equiv.Perm (Fin (4 * 2 ^ l)) ≃* Equiv.Perm F := Equiv.permCongrHom e.symm

lemma permCongrHK2Equiv_apply {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l))
    (σ : Equiv.Perm (Fin (4 * 2 ^ l))) (x : F) : permCongrHK2Equiv e σ x = e.symm (σ (e x)) := rfl

/-- The involution generator `a` in `Equiv.Perm F` transported via `e : F ≃ Fin (4 * 2 ^ l)`. -/
def hk2A {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) : Equiv.Perm F :=
  permCongrHK2Equiv e (hk2AFin l)

/-- The generator `b` in `Equiv.Perm F` transported via `e : F ≃ Fin (4 * 2 ^ l)`. -/
def hk2B {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) : Equiv.Perm F :=
  permCongrHK2Equiv e (hk2BFin l hl)

/-- Regular subgroup `⟨hk2A e, hk2B e hl⟩ ≤ Equiv.Perm F` transported along `e` for `l ≥ 2`. -/
def hk2Group {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Subgroup (Equiv.Perm F) := (hk2GroupFin l hl).map (permCongrHK2Equiv e).toMonoidHom

/-- `hk2Group e hl` is the subgroup of `Equiv.Perm F` generated by `hk2A e` and `hk2B e hl`. -/
theorem hk2Group_eq_closure {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk2Group e hl = Subgroup.closure {hk2A e, hk2B e hl} := by
  simp only [hk2Group, hk2GroupFin, MonoidHom.map_closure, Set.image_insert_eq,
    Set.image_singleton, MulEquiv.coe_toMonoidHom]; rfl

/-- Membership of `hk2A e` in `hk2Group e hl`. -/
lemma hk2A_mem_hk2Group {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk2A e ∈ hk2Group e hl := ⟨hk2AFin l, hk2AFin_mem_hk2GroupFin hl, rfl⟩

/-- Membership of `hk2B e hl` in `hk2Group e hl`. -/
lemma hk2B_mem_hk2Group {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk2B e hl ∈ hk2Group e hl := ⟨hk2BFin l hl, hk2BFin_mem_hk2GroupFin hl, rfl⟩

/-- Order of `hk2A e`: `orderOf (hk2A e) = 2`. -/
theorem orderOf_hk2A {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) : orderOf (hk2A e) = 2 := by
  rw [hk2A, (permCongrHK2Equiv e).orderOf_eq, orderOf_hk2AFin]

/-- Order of `hk2B e hl`: `orderOf (hk2B e hl) = 2 * 2 ^ l`. -/
theorem orderOf_hk2B {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    orderOf (hk2B e hl) = 2 * 2 ^ l := by
  rw [hk2B, (permCongrHK2Equiv e).orderOf_eq, orderOf_hk2BFin hl]

/-- Conjugation relation `hk2A e * hk2B e hl = hk2B e hl ^ (2 ^ l + 1) * hk2A e`. -/
theorem hk2A_mul_hk2B {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    hk2A e * hk2B e hl = hk2B e hl ^ (2 ^ l + 1) * hk2A e := by
  simp only [hk2A, hk2B, ← map_mul, ← map_pow]
  exact congrArg (permCongrHK2Equiv e) (hk2AFin_mul_hk2BFin hl)

/-- Order of `hk2Group e hl`: `Nat.card (hk2Group e hl) = 4 * 2 ^ l`. -/
theorem card_hk2Group {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l) :
    Nat.card (hk2Group e hl) = 4 * 2 ^ l := by
  have hmap : hk2GroupFin l hl ≃* hk2Group e hl :=
    (permCongrHK2Equiv e).subgroupMap (hk2GroupFin l hl)
  rw [← Nat.card_congr hmap.toEquiv]; exact card_hk2GroupFin hl

/-- Fixed-point-freeness of `hk2Group e hl` on `F`. -/
theorem hk2Group_fixedPointFree {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    {g : Equiv.Perm F} (hg : g ∈ hk2Group e hl) (hg1 : g ≠ 1) (x : F) : g x ≠ x := by
  rcases hg with ⟨g₀, hg₀, rfl⟩; intro hfix
  apply hk2GroupFin_fixedPointFree hl hg₀ (fun h ↦ hg1 (by simp [h])) (e x)
  exact e.symm.injective (by simpa [permCongrHK2Equiv_apply] using hfix)

/-- Transitivity of `hk2Group e hl` on `F`. -/
theorem hk2Group_transitive {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l)) (hl : 2 ≤ l)
    (x₀ y : F) : ∃ g ∈ hk2Group e hl, g x₀ = y := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let _ : Fintype (hk2Group e hl) := Fintype.ofFinite (hk2Group e hl)
  let orbit : hk2Group e hl → F := fun g ↦ (g : Equiv.Perm F) x₀
  have hinj : Function.Injective orbit := fun g₁ g₂ h12 ↦ by
    by_contra hne
    have hfix : (((g₁ : Equiv.Perm F)⁻¹ * (g₂ : Equiv.Perm F)) x₀) = x₀ := by
      change (g₁ : Equiv.Perm F).symm ((g₂ : Equiv.Perm F) x₀) = x₀
      rw [← show (g₁ : Equiv.Perm F) x₀ = (g₂ : Equiv.Perm F) x₀ from h12]
      exact (g₁ : Equiv.Perm F).symm_apply_apply x₀
    exact hk2Group_fixedPointFree e hl ((hk2Group e hl).mul_mem
      ((hk2Group e hl).inv_mem g₁.2) g₂.2) (fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1)))
      x₀ hfix
  obtain ⟨g, hg⟩ := ((Fintype.bijective_iff_injective_and_card orbit).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card, card_hk2Group e hl, ← Nat.card_eq_fintype_card,
      Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]⟩).2 y
  exact ⟨g.1, g.2, hg⟩

/-- Bijection `Fin 2 × Fin (2 * 2 ^ l) ≃ hk2Group e hl` via normal form `b ^ j * a ^ i`. -/
noncomputable def hk2GroupEquivProd {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l))
    (hl : 2 ≤ l) : Fin 2 × Fin (2 * 2 ^ l) ≃ hk2Group e hl := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let _ : Fintype (hk2Group e hl) := Fintype.ofFinite (hk2Group e hl)
  let psi : Fin 2 × Fin (2 * 2 ^ l) → hk2Group e hl := fun sj ↦
    ⟨hk2B e hl ^ sj.2.1 * hk2A e ^ sj.1.1,
      (hk2Group e hl).mul_mem ((hk2Group e hl).pow_mem (hk2B_mem_hk2Group e hl) sj.2.1)
        ((hk2Group e hl).pow_mem (hk2A_mem_hk2Group e hl) sj.1.1)⟩
  have hsurj : Function.Surjective psi := fun ⟨g, hg⟩ ↦ by
    have hg_fin : (permCongrHK2Equiv e).symm g ∈ hk2GroupFin l hl := by
      rcases hg with ⟨g₀, hg₀, rfl⟩
      change (permCongrHK2Equiv e).symm (permCongrHK2Equiv e g₀) ∈ hk2GroupFin l hl
      rwa [(permCongrHK2Equiv e).symm_apply_apply]
    obtain ⟨j, i, hij⟩ := (mem_hk2GroupFin_iff hl).mp hg_fin
    refine ⟨(i, j), Subtype.ext ?_⟩; change hk2B e hl ^ j.1 * hk2A e ^ i.1 = g
    rw [hk2A, hk2B, ← map_pow, ← map_pow, ← map_mul, ← hij]
    exact (permCongrHK2Equiv e).apply_symm_apply g
  exact Equiv.ofBijective psi ((Fintype.bijective_iff_surjective_and_card psi).mpr ⟨hsurj, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_hk2Group e hl]; ring⟩)

lemma hk2GroupEquivProd_apply {l : ℕ} {F : Type*} (e : F ≃ Fin (4 * 2 ^ l))
    (hl : 2 ≤ l) (i : Fin 2) (j : Fin (2 * 2 ^ l)) :
    (hk2GroupEquivProd e hl (i, j) : Equiv.Perm F) = hk2B e hl ^ j.1 * hk2A e ^ i.1 := rfl

/-- Permutation polynomial tuple realizing `hk2Group e hl` over any finite type `F` equipped
with `e : F ≃ Fin (4 * 2 ^ l)`. -/
noncomputable def hk2PPTuple {l : ℕ} {F : Type*} [Fintype F]
    (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l)) :
    {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
  let hcard : Fintype.card F = 4 * 2 ^ l := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ := ((finCongr hcard).trans (hk2CoordEquiv hl).symm).trans (hk2GroupEquivProd e hl)
  ⟨fun i ↦ (ψ i : Equiv.Perm F), fun i j hij x ↦
    hk2Group_fixedPointFree e hl ((hk2Group e hl).mul_mem (ψ i).2 ((hk2Group e hl).inv_mem (ψ j).2))
      (fun h1 ↦ hij (ψ.injective (Subtype.ext (mul_inv_eq_one.mp h1)))) x⟩

/-- Reduced bivariate permutation group polynomial realizing `hk2Group e hl`. -/
noncomputable def hk2PGP {l : ℕ} {F : Type*} [Field F] [Fintype F]
    (hl : 2 ≤ l) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) :
    ReducedBivariateLPP F := (bivariateLPPEquivPPTuple c).symm (hk2PPTuple hl e)

/-- `hk2PGP hl c e` is a permutation group polynomial with associated subgroup `hk2Group e hl`. -/
theorem isPermutationGroupPoly_hk2PGP {l : ℕ} {F : Type*} [Field F] [Fintype F]
    (hl : 2 ≤ l) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l)) :
    IsPermutationGroupPoly c (hk2PGP hl c e) ∧
      associatedSubgroup c (hk2PGP hl c e) = hk2Group e hl := by
  have hcard : Fintype.card F = 4 * 2 ^ l := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ := ((finCongr hcard).trans (hk2CoordEquiv hl).symm).trans (hk2GroupEquivProd e hl)
  refine isPermutationGroupPoly_symm_of_eq c (hk2PPTuple hl e) ?_
  ext x; simp only [hk2PPTuple, Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ψ i).2, fun hx ↦ by
    obtain ⟨i, hi⟩ := ψ.surjective ⟨x, hx⟩; exact ⟨i, congrArg Subtype.val hi⟩⟩

/-- Existence of a finite field `F` of cardinality `4 * 2 ^ l` and a permutation group polynomial
realizing `hk2Group` for every `l ≥ 2`. -/
theorem exists_field_hk2PGP {l : ℕ} (hl : 2 ≤ l) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (c : Fin (Fintype.card F) ≃ F)
      (e : F ≃ Fin (4 * 2 ^ l)) (f : ReducedBivariateLPP F),
      Fintype.card F = 4 * 2 ^ l ∧ IsPermutationGroupPoly c f ∧
        associatedSubgroup c f = hk2Group e hl := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 (l + 2)) := Fintype.ofFinite (GaloisField 2 (l + 2))
  have hcard : Fintype.card (GaloisField 2 (l + 2)) = 4 * 2 ^ l := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (l + 2) (by omega), pow_add]; ring
  let c := (Fintype.equivFin (GaloisField 2 (l + 2))).symm
  let e := (Fintype.equivFin (GaloisField 2 (l + 2))).trans (finCongr hcard)
  obtain ⟨hf, hsub⟩ := isPermutationGroupPoly_hk2PGP hl c e
  exact ⟨GaloisField 2 (l + 2), inferInstance, inferInstance, c, e, hk2PGP hl c e, hcard, hf, hsub⟩

end FieldConstruction

/-! ### Section 4: Normalizer fibers, erratum disproofs, and enumeration for `HK2` -/

section Section4HK2

open scoped Nat

/-- Normalizer fiber `N(i₁, j₁, i₂, j₂)` for `hk2Group e hl`. -/
def hk2NormalizerPiece {l : ℕ} {F : Type*} (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l))
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    Set (Equiv.Perm F) :=
  normalizerPiece (hk2A e) (hk2B e hl)
    (hk2B e hl ^ j₁.1 * hk2A e ^ i₁.1) (hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1)

/-- Unfolding lemma for `hk2NormalizerPiece`. -/
lemma hk2NormalizerPiece_def {l : ℕ} {F : Type*} (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l))
    (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l)) (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ =
      {h : Equiv.Perm F | h * hk2A e * h⁻¹ = hk2B e hl ^ j₁.1 * hk2A e ^ i₁.1 ∧
        h * hk2B e hl * h⁻¹ = hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1} := rfl

@[simp, grind =] theorem mem_hk2NormalizerPiece_iff {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)}
    {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)} {h : Equiv.Perm F} :
    h ∈ hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ ↔
      h * hk2A e * h⁻¹ = hk2B e hl ^ j₁.1 * hk2A e ^ i₁.1 ∧
        h * hk2B e hl * h⁻¹ = hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1 := Iff.rfl

private lemma hk2_normalForm_eq_iff {l : ℕ} {F : Type*} (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l))
    {j₁ i₁ j₂ i₂ : ℕ} :
    hk2B e hl ^ j₁ * hk2A e ^ i₁ = hk2B e hl ^ j₂ * hk2A e ^ i₂ ↔
      j₁ % (2 * 2 ^ l) = j₂ % (2 * 2 ^ l) ∧ i₁ % 2 = i₂ % 2 := by
  have hk := two_pow_ge_four hl
  have hordA : hk2A e ^ 2 = 1 := by rw [← orderOf_hk2A e]; exact pow_orderOf_eq_one _
  have hred : ∀ j i : ℕ, hk2B e hl ^ j * hk2A e ^ i =
      hk2B e hl ^ (j % (2 * 2 ^ l)) * hk2A e ^ (i % 2) := fun j i ↦ by
    rw [show hk2B e hl ^ j = hk2B e hl ^ (j % (2 * 2 ^ l)) from by
        rw [← orderOf_hk2B e hl]; exact (pow_mod_orderOf _ j).symm]
    conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hordA, one_pow, one_mul]
  refine ⟨fun h ↦ ?_, fun ⟨hj, hi⟩ ↦ by rw [hred j₁ i₁, hred j₂ i₂, hj, hi]⟩
  rw [hred j₁ i₁, hred j₂ i₂] at h
  have hp := hk2BFin_pow_mul_aFin_pow_inj hl
    (a₁ := (⟨j₁ % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩, ⟨i₁ % 2, Nat.mod_lt _ (by omega)⟩))
    (a₂ := (⟨j₂ % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩, ⟨i₂ % 2, Nat.mod_lt _ (by omega)⟩))
    ((permCongrHK2Equiv e).injective (by simpa [hk2A, hk2B] using h))
  exact ⟨congrArg (fun p ↦ p.1.1) hp, congrArg (fun p ↦ p.2.1) hp⟩

private lemma hk2A_mul_hk2B_pow {l : ℕ} {F : Type*} (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l))
    (m : ℕ) : hk2A e * hk2B e hl ^ m = hk2B e hl ^ (m * (2 ^ l + 1)) * hk2A e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hk2A_mul_hk2B e hl, ← mul_assoc, ← pow_add,
      add_mul, one_mul]

private lemma hk2B_pow_two_pow_comm_a {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) : Commute (hk2B e hl ^ (2 ^ l)) (hk2A e) := by
  have hordB : hk2B e hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk2B e hl]; exact pow_orderOf_eq_one _
  obtain ⟨q, hq⟩ := two_mul_two_pow_dvd_sq hl
  exact ((show hk2B e hl ^ (2 ^ l * (2 ^ l + 1)) = hk2B e hl ^ (2 ^ l) from by
    rw [show 2 ^ l * (2 ^ l + 1) = (2 * 2 ^ l) * q + 2 ^ l from by rw [← hq]; ring,
      pow_add, pow_mul, hordB, one_pow, one_mul]) ▸ hk2A_mul_hk2B_pow hl e (2 ^ l)).symm

private lemma hk2_b_pow_mul_a_pow_mul {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) (j₁ i₁ j₂ i₂ : ℕ) :
    (hk2B e hl ^ j₁ * hk2A e ^ i₁) * (hk2B e hl ^ j₂ * hk2A e ^ i₂) =
      hk2B e hl ^ (j₁ + j₂ + i₁ * j₂ * 2 ^ l) * hk2A e ^ (i₁ + i₂) := by
  have hordB : hk2B e hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk2B e hl]; exact pow_orderOf_eq_one _
  have hordA : hk2A e ^ 2 = 1 := by rw [← orderOf_hk2A e]; exact pow_orderOf_eq_one _
  have hai : hk2A e ^ i₁ * hk2B e hl ^ j₂ = hk2B e hl ^ (j₂ + i₁ * j₂ * 2 ^ l) * hk2A e ^ i₁ := by
    have hpow_mod : hk2B e hl ^ (j₂ + i₁ * j₂ * 2 ^ l) =
        hk2B e hl ^ (j₂ + (i₁ % 2) * j₂ * 2 ^ l) := by
      rw [show j₂ + i₁ * j₂ * 2 ^ l =
          (2 * 2 ^ l) * ((i₁ / 2) * j₂) + (j₂ + (i₁ % 2) * j₂ * 2 ^ l) from by
        (conv_lhs => rw [← Nat.div_add_mod i₁ 2]); ring, pow_add, pow_mul, hordB, one_pow, one_mul]
    have ha_red : hk2A e ^ i₁ = hk2A e ^ (i₁ % 2) := by
      conv_lhs => rw [← Nat.div_add_mod i₁ 2, pow_add, pow_mul, hordA, one_pow, one_mul]
    rw [ha_red, hpow_mod]; rcases Nat.mod_two_eq_zero_or_one i₁ with h0 | h1
    · simp [h0]
    · rw [h1, pow_one, hk2A_mul_hk2B_pow hl e j₂]; congr 2; ring
  rw [mul_assoc (hk2B e hl ^ j₁), ← mul_assoc (hk2A e ^ i₁), hai, mul_assoc (hk2B e hl ^ _),
    ← mul_assoc (hk2B e hl ^ j₁), ← pow_add, ← pow_add, add_assoc]

private lemma hk2_b_pow_a_sq {l : ℕ} {F : Type*} (hl : 2 ≤ l) (e : F ≃ Fin (4 * 2 ^ l))
    (j : ℕ) : (hk2B e hl ^ j * hk2A e) ^ 2 = hk2B e hl ^ (j * (2 ^ l + 2)) := by
  have hordA : hk2A e ^ 2 = 1 := by rw [← orderOf_hk2A e]; exact pow_orderOf_eq_one _
  rw [sq, ← pow_one (hk2A e), hk2_b_pow_mul_a_pow_mul hl e j 1 j 1, one_mul, one_add_one_eq_two,
    hordA, mul_one]; congr 1; ring

private lemma hk2_b_pow_a_pow_two_pow {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) (j : ℕ) :
    (hk2B e hl ^ j * hk2A e) ^ (2 ^ l) = hk2B e hl ^ (j * 2 ^ l) := by
  have hordB : hk2B e hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk2B e hl]; exact pow_orderOf_eq_one _
  have hp1 : 2 ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l), pow_succ']
  have hp : (2 ^ l + 2) * 2 ^ (l - 1) = (2 * 2 ^ l) * 2 ^ (l - 2) + 2 ^ l := by
    rw [hp1, show 2 ^ (l - 1) = 2 * 2 ^ (l - 2) from by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l - 1), pow_succ']
      rw [show l - 1 - 1 = l - 2 from by omega]]; ring
  rw [hp1, pow_mul, hk2_b_pow_a_sq hl e j, ← pow_mul, mul_assoc j, hp, mul_add, ← mul_assoc,
    mul_comm j (2 * 2 ^ l), mul_assoc (2 * 2 ^ l), pow_add, pow_mul, hordB, one_pow, one_mul,
    ← hp1]

/-- For `l ≥ 2` and `j₂ : Fin (2 * 2 ^ l)`, the `(0, 2 ^ l, 1, j₂)` normalizer fiber is empty. -/
theorem hk2NormalizerPiece_zero_k_eq_empty {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) (j₂ : Fin (2 * 2 ^ l)) :
    hk2NormalizerPiece hl e 0 ⟨2 ^ l, by have := two_pow_ge_four hl; omega⟩ 1 j₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro h ⟨ha, hb⟩
  have hordB : orderOf (hk2B e hl ^ j₂.1 * hk2A e) = 2 * 2 ^ l := by
    rw [← show h * hk2B e hl * h⁻¹ = hk2B e hl ^ j₂.1 * hk2A e from by simpa using hb,
      show h * hk2B e hl * h⁻¹ = MulAut.conj h (hk2B e hl) from rfl,
      (MulAut.conj h).orderOf_eq, orderOf_hk2B e hl]
  have hconj := congrArg (MulAut.conj h) (hk2A_mul_hk2B e hl)
  have hcomm : Commute (hk2B e hl ^ (2 ^ l)) (hk2B e hl ^ j₂.1 * hk2A e) :=
    (Commute.pow_pow rfl (2 ^ l) j₂.1).mul_right (hk2B_pow_two_pow_comm_a hl e)
  rw [map_mul, map_mul, map_pow, show MulAut.conj h (hk2A e) = hk2B e hl ^ (2 ^ l) from by
      simpa [MulAut.conj_apply] using ha,
    show MulAut.conj h (hk2B e hl) = hk2B e hl ^ j₂.1 * hk2A e from by
      simpa [MulAut.conj_apply] using hb, hcomm.eq, pow_succ', mul_assoc] at hconj
  have h4 := mul_right_cancel (by simpa [mul_assoc] using hconj :
    (hk2B e hl ^ j₂.1 * hk2A e) * hk2B e hl ^ (2 ^ l) =
      ((hk2B e hl ^ j₂.1 * hk2A e) * (hk2B e hl ^ j₂.1 * hk2A e) ^ (2 ^ l)) *
        hk2B e hl ^ (2 ^ l))
  nth_rw 1 [← mul_one (hk2B e hl ^ j₂.1 * hk2A e)] at h4
  have hdvd : 2 * 2 ^ l ∣ 2 ^ l := by
    rw [← hordB]; exact orderOf_dvd_of_pow_eq_one (mul_left_cancel h4).symm
  have hle := Nat.le_of_dvd (by positivity) hdvd; have hk := two_pow_ge_four hl; omega

/-- On `Fin 16` (`l = 2`), the normalizer fiber `(0, 4, 1, 1)` is empty despite `gcd(1, 8) = 1`. -/
theorem lemma_hk2_erratum_counterexample_fin16 :
    hk2NormalizerPiece (by omega : 2 ≤ 2) (Equiv.refl (Fin (4 * 2 ^ 2)))
      0 ⟨2 ^ 2, by omega⟩ 1 ⟨1, by omega⟩ = ∅ :=
  hk2NormalizerPiece_zero_k_eq_empty (by omega) (Equiv.refl _) ⟨1, by omega⟩

/-- Upper bound `Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) ≤ 4 * 2 ^ l`. -/
theorem natCard_hk2NormalizerPiece_le {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l))
    (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) ≤ 4 * 2 ^ l := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let _ : Finite (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) := Subtype.finite
  let x₀ : F := e.symm ⟨0, by positivity⟩
  have hinj : Function.Injective (fun h : hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ ↦
      (h : Equiv.Perm F) x₀) := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ h12 ↦ by
    rw [mem_hk2NormalizerPiece_iff] at hh₁ hh₂
    have hcomm : ∀ x y : Equiv.Perm F, h₁ * x * h₁⁻¹ = y → h₂ * x * h₂⁻¹ = y →
        h₁⁻¹ * h₂ * x = x * (h₁⁻¹ * h₂) := fun x y hx1 hx2 ↦ by
      calc h₁⁻¹ * h₂ * x = h₁⁻¹ * (h₂ * x * h₂⁻¹) * h₂ := by group
        _ = h₁⁻¹ * (h₁ * x * h₁⁻¹) * h₂ := by rw [hx2, ← hx1]
        _ = x * (h₁⁻¹ * h₂) := by group
    have hcent : h₁⁻¹ * h₂ ∈ Subgroup.centralizer (hk2Group e hl : Set (Equiv.Perm F)) := by
      rw [hk2Group_eq_closure, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
      rintro g (rfl | rfl) <;>
        [exact (hcomm _ _ hh₁.1 hh₂.1).symm; exact (hcomm _ _ hh₁.2 hh₂.2).symm]
    have hfix0 : (h₁⁻¹ * h₂) x₀ = x₀ := by
      change h₁.symm (h₂ x₀) = x₀; rw [← show h₁ x₀ = h₂ x₀ from h12]; exact h₁.symm_apply_apply x₀
    exact Subtype.ext (inv_mul_eq_one.mp (Equiv.Perm.ext fun y ↦ by
      obtain ⟨g, hg, rfl⟩ := hk2Group_transitive e hl x₀ y
      change ((h₁⁻¹ * h₂) * g) x₀ = g x₀; rw [← hcent g hg]
      change g ((h₁⁻¹ * h₂) x₀) = _; rw [hfix0]))
  calc Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) ≤ Nat.card F :=
        Nat.card_le_card_of_injective _ hinj
    _ = 4 * 2 ^ l := by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma hk2NormalizerPiece_nonempty_mp {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)}
    {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hne : (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂).Nonempty) :
    i₁ = 1 ∧ (j₁.1 = 0 ∨ j₁.1 = 2 ^ l) ∧ j₂.1 % 2 = 1 := by
  have hk := two_pow_ge_four hl; obtain ⟨h, hh⟩ := hne; rw [mem_hk2NormalizerPiece_iff] at hh
  set J₁ := j₁.1; set J₂ := j₂.1
  let α := hk2B e hl ^ J₁ * hk2A e ^ i₁.1; let β := hk2B e hl ^ J₂ * hk2A e ^ i₂.1
  have hord_α : orderOf α = 2 := by
    dsimp only [α]; rw [← hh.1, show h * hk2A e * h⁻¹ = MulAut.conj h (hk2A e) from rfl,
      (MulAut.conj h).orderOf_eq, orderOf_hk2A]
  have hord_β : orderOf β = 2 * 2 ^ l := by
    dsimp only [β]; rw [← hh.2, show h * hk2B e hl * h⁻¹ = MulAut.conj h (hk2B e hl) from rfl,
      (MulAut.conj h).orderOf_eq, orderOf_hk2B e hl]
  have hα2 : α ^ 2 = 1 := by rw [← hord_α]; exact pow_orderOf_eq_one _
  have hβ_pow_ne1 : β ^ (2 ^ l) ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd (by positivity)
      (by rw [← hord_β]; exact orderOf_dvd_of_pow_eq_one h1 : 2 * 2 ^ l ∣ 2 ^ l); omega
  have hi1 : i₁ = 1 := by
    rcases (by fin_cases i₁ <;> simp : i₁ = 0 ∨ i₁ = 1) with rfl | rfl
    · exfalso; have hα_eq : α = hk2B e hl ^ J₁ := by simp [α]
      rw [hα_eq, ← pow_mul] at hα2
      have hdvd_j : 2 ^ l ∣ J₁ := (Nat.mul_dvd_mul_iff_right (by omega : 0 < 2)).mp
        (by rw [mul_comm (2 ^ l) 2, ← orderOf_hk2B e hl]; exact orderOf_dvd_of_pow_eq_one hα2)
      have hj1_nz : J₁ ≠ 0 := fun h0 ↦ by
        have h1 : α = 1 := by simp [hα_eq, h0]
        rw [h1, orderOf_one] at hord_α; omega
      have hj1_eq : J₁ = 2 ^ l := by
        obtain ⟨q, hq⟩ := hdvd_j; rcases q with _ | _ | q
        · exact False.elim (hj1_nz (by simpa using hq))
        · omega
        · have := j₁.isLt; nlinarith
      rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
      · have hcomm : α * β = β * α := by
          simp only [α, β, hα_eq, Fin.val_zero, pow_zero, mul_one]; exact Commute.pow_pow rfl _ _
        have hconj := congrArg (MulAut.conj h) (hk2A_mul_hk2B e hl)
        rw [map_mul, map_mul, map_pow, show MulAut.conj h (hk2A e) = α from by
            dsimp only [α]; simpa [MulAut.conj_apply] using hh.1,
          show MulAut.conj h (hk2B e hl) = β from by
            dsimp only [β]; simpa [MulAut.conj_apply] using hh.2,
          hcomm, pow_succ', mul_assoc] at hconj
        dsimp only [β] at hconj; rw [Fin.val_zero, pow_zero, mul_one, ← mul_assoc] at hconj
        have h4 := mul_right_cancel hconj; nth_rw 1 [← mul_one (hk2B e hl ^ J₂)] at h4
        apply hβ_pow_ne1; dsimp only [β]; rw [Fin.val_zero, pow_zero, mul_one]
        exact (mul_left_cancel h4).symm
      · have hemp := hk2NormalizerPiece_zero_k_eq_empty hl e j₂
        rw [← (Fin.ext hj1_eq : j₁ = ⟨2 ^ l, by omega⟩)] at hemp
        have hmem : h ∈ hk2NormalizerPiece hl e 0 j₁ 1 j₂ := hh; rw [hemp] at hmem; exact hmem
    · rfl
  subst hi1
  have hj1 : J₁ = 0 ∨ J₁ = 2 ^ l := by
    have hdvd := orderOf_dvd_of_pow_eq_one
      (by simpa [α, hk2_b_pow_a_sq hl e J₁] using hα2 : hk2B e hl ^ (J₁ * (2 ^ l + 2)) = 1)
    rw [orderOf_hk2B e hl, show J₁ * (2 ^ l + 2) = 2 * (J₁ * (2 ^ (l - 1) + 1)) from by
      rw [show 2 ^ l = 2 * 2 ^ (l - 1) from by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l), pow_succ']]; ring] at hdvd
    have hodd : (2 ^ (l - 1) + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ (l - 1) := dvd_pow_self 2 (by omega); omega
    obtain ⟨q, hq⟩ := ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (by omega)).pow_left l).dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd)
    rcases q with _ | _ | q
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · have := j₁.isLt; nlinarith
  have hj2 : J₂ % 2 = 1 := by
    by_contra hne2; obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (by omega : J₂ % 2 = 0)
    have hordB : hk2B e hl ^ (2 * 2 ^ l) = 1 := by
      rw [← orderOf_hk2B e hl]; exact pow_orderOf_eq_one _
    have hpow_b : hk2B e hl ^ (J₂ * 2 ^ l) = 1 := by
      rw [hm, show 2 * m * 2 ^ l = (2 * 2 ^ l) * m from by ring, pow_mul, hordB, one_pow]
    rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl <;>
      [exact hβ_pow_ne1 (by simpa [β, ← pow_mul] using hpow_b);
       exact hβ_pow_ne1 (by simpa [β, hk2_b_pow_a_pow_two_pow hl e J₂] using hpow_b)]
  exact ⟨rfl, hj1, hj2⟩

private lemma hk2_alpha_beta_conj_rel {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hj₁ : j₁.1 = 0 ∨ j₁.1 = 2 ^ l) :
    let α := hk2B e hl ^ j₁.1 * hk2A e
    let β := hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1
    α ^ 2 = 1 ∧ β ^ (2 * 2 ^ l) = 1 ∧ α * β = β ^ (2 ^ l + 1) * α ∧
      β * α = α * β ^ (2 ^ l + 1) := by
  set J₁ := j₁.1; set J₂ := j₂.1
  have hordB : hk2B e hl ^ (2 * 2 ^ l) = 1 := by
    rw [← orderOf_hk2B e hl]; exact pow_orderOf_eq_one _
  have hα2 : (hk2B e hl ^ J₁ * hk2A e) ^ 2 = 1 := by
    rw [hk2_b_pow_a_sq hl e J₁]; rcases hj₁ with h0 | hk_eq
    · simp [h0]
    · have hp : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l), pow_succ']
      rw [hk_eq, show 2 ^ l * (2 ^ l + 2) = (2 * 2 ^ l) * (2 ^ (l - 1) + 1) from by rw [hp]; ring,
        pow_mul, hordB, one_pow]
  have hβ_ord : (hk2B e hl ^ J₂ * hk2A e ^ i₂.1) ^ (2 * 2 ^ l) = 1 := by
    rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · rw [Fin.val_zero, pow_zero, mul_one, ← pow_mul, mul_comm J₂, pow_mul, hordB, one_pow]
    · rw [Fin.val_one, pow_one, mul_comm 2 (2 ^ l), pow_mul, hk2_b_pow_a_pow_two_pow hl e J₂,
        ← pow_mul, show J₂ * 2 ^ l * 2 = (2 * 2 ^ l) * J₂ from by ring, pow_mul, hordB, one_pow]
  have hrel : (hk2B e hl ^ J₁ * hk2A e) * (hk2B e hl ^ J₂ * hk2A e ^ i₂.1) =
      (hk2B e hl ^ J₂ * hk2A e ^ i₂.1) ^ (2 ^ l + 1) * (hk2B e hl ^ J₁ * hk2A e) := by
    rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · rw [Fin.val_zero, pow_zero, mul_one, ← pow_mul, ← pow_one (hk2A e),
        ← mul_one (hk2B e hl ^ J₂), ← pow_zero (hk2A e), hk2_b_pow_mul_a_pow_mul hl e J₁ 1 J₂ 0,
        ← mul_one (hk2B e hl ^ (J₂ * (2 ^ l + 1))), ← pow_zero (hk2A e),
        hk2_b_pow_mul_a_pow_mul hl e (J₂ * (2 ^ l + 1)) 0 J₁ 1]; congr 2; ring
    · rw [Fin.val_one, pow_one, show (hk2B e hl ^ J₂ * hk2A e) ^ (2 ^ l + 1) =
          hk2B e hl ^ (J₂ * (2 ^ l + 1)) * hk2A e from by
        rw [pow_succ, hk2_b_pow_a_pow_two_pow hl e J₂, ← mul_assoc, ← pow_add,
          show J₂ * 2 ^ l + J₂ = J₂ * (2 ^ l + 1) from by ring],
        ← pow_one (hk2A e), hk2_b_pow_mul_a_pow_mul hl e J₁ 1 J₂ 1,
        hk2_b_pow_mul_a_pow_mul hl e (J₂ * (2 ^ l + 1)) 1 J₁ 1, hk2_normalForm_eq_iff hl e]
      refine ⟨?_, rfl⟩; rcases hj₁ with h0 | hk_eq
      · simp [h0]; ring_nf
      · rw [hk_eq]
        have hdvd1 : 2 * 2 ^ l ∣ 2 ^ l * 2 ^ l := by simpa [sq] using two_mul_two_pow_dvd_sq hl
        rw [show J₂ * (2 ^ l + 1) + 2 ^ l + 1 * 2 ^ l * 2 ^ l =
            2 ^ l * 2 ^ l + (2 ^ l + J₂ + 1 * J₂ * 2 ^ l) from by ring,
          Nat.add_mod (2 ^ l * 2 ^ l), Nat.mod_eq_zero_of_dvd hdvd1, zero_add, Nat.mod_mod]
  have hrel2 : (hk2B e hl ^ J₂ * hk2A e ^ i₂.1) * (hk2B e hl ^ J₁ * hk2A e) =
      (hk2B e hl ^ J₁ * hk2A e) * (hk2B e hl ^ J₂ * hk2A e ^ i₂.1) ^ (2 ^ l + 1) := by
    let α := hk2B e hl ^ J₁ * hk2A e; let β := hk2B e hl ^ J₂ * hk2A e ^ i₂.1
    change β * α = α * β ^ (2 ^ l + 1)
    have hαβm : ∀ m : ℕ, α * β ^ m = β ^ (m * (2 ^ l + 1)) * α := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← mul_assoc, show α * β ^ m = β ^ (m * (2 ^ l + 1)) * α from ih, mul_assoc,
          hrel, ← mul_assoc, ← pow_add, add_mul, one_mul]
    obtain ⟨q, hq⟩ := dvd_add (two_mul_two_pow_dvd_sq hl) dvd_rfl
    rw [hαβm (2 ^ l + 1), show β ^ ((2 ^ l + 1) * (2 ^ l + 1)) = β from by
      rw [show (2 ^ l + 1) * (2 ^ l + 1) = (2 * 2 ^ l) * q + 1 from by rw [← hq]; ring,
        pow_add, pow_mul, hβ_ord, one_pow, one_mul, pow_one]]
  exact ⟨hα2, hβ_ord, hrel, hrel2⟩

private lemma hk2_alpha_pow_mul_beta_pow_inj {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {j₁ : Fin (2 * 2 ^ l)} {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hj₁ : j₁.1 = 0 ∨ j₁.1 = 2 ^ l) (hj₂ : j₂.1 % 2 = 1) :
    Function.Injective (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦
      (hk2B e hl ^ j₁.1 * hk2A e) ^ p.1.1 * (hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1) ^ p.2.1) := by
  have hk := two_pow_ge_four hl; set J₁ := j₁.1; set J₂ := j₂.1
  let α := hk2B e hl ^ J₁ * hk2A e; let β := hk2B e hl ^ J₂ * hk2A e ^ i₂.1
  obtain ⟨hα2, hβ_ord, _, _⟩ := hk2_alpha_beta_conj_rel hl e (i₂ := i₂) hj₁
  have hβ_ord' : β ^ (2 * 2 ^ l) = 1 := hβ_ord
  have hβ_nf : ∀ D : ℕ, (hk2B e hl ^ J₂ * hk2A e) ^ D =
      hk2B e hl ^ ((D / 2) * J₂ * (2 ^ l + 2) + (D % 2) * J₂) * hk2A e ^ (D % 2) := fun D ↦ by
    have heven : ∀ m : ℕ, (hk2B e hl ^ J₂ * hk2A e) ^ (2 * m) =
        hk2B e hl ^ (m * J₂ * (2 ^ l + 2)) := fun m ↦ by
      rw [pow_mul, hk2_b_pow_a_sq hl e J₂, ← pow_mul]; congr 1; ring
    conv_lhs => rw [← Nat.div_add_mod D 2, pow_add, heven (D / 2)]
    rcases Nat.mod_two_eq_zero_or_one D with h0 | h1
    · simp [h0]
    · rw [h1, pow_one, ← mul_assoc, ← pow_add]; congr 2; ring
  have hβ_pow_eq_one : ∀ d : Fin (2 * 2 ^ l), β ^ d.1 = 1 → d.1 = 0 := fun d hd ↦ by
    set D := d.1; rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · have hd' : hk2B e hl ^ (D * J₂) * hk2A e ^ 0 = hk2B e hl ^ 0 * hk2A e ^ 0 := by
        simpa [β, ← pow_mul, mul_comm J₂ D] using hd
      rw [hk2_normalForm_eq_iff hl e, Nat.zero_mod] at hd'
      have hcop : Nat.Coprime (2 * 2 ^ l) J₂ := by
        rw [show 2 * 2 ^ l = 2 ^ (l + 1) from by ring]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (l + 1)
      exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hd'.1))
        d.isLt
    · have hd' : hk2B e hl ^ ((D / 2) * J₂ * (2 ^ l + 2) + (D % 2) * J₂) * hk2A e ^ (D % 2) =
          hk2B e hl ^ 0 * hk2A e ^ 0 := by simpa [β, hβ_nf D] using hd
      rw [hk2_normalForm_eq_iff hl e, Nat.zero_mod] at hd'
      have hD2 : D % 2 = 0 := by have := Nat.mod_lt D (by omega : 0 < 2); omega
      have hpow1 : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ l), pow_succ']
      have hdvd := Nat.dvd_of_mod_eq_zero hd'.1
      rw [hD2, zero_mul, add_zero, show (D / 2) * J₂ * (2 ^ l + 2) =
          2 * ((D / 2) * (J₂ * (2 ^ (l - 1) + 1))) from by rw [hpow1]; ring] at hdvd
      have hodd_c : (J₂ * (2 ^ (l - 1) + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hj₂, Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (l - 1))]
      have hcop : Nat.Coprime (2 ^ l) (J₂ * (2 ^ (l - 1) + 1)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left l
      exact Nat.eq_zero_of_dvd_of_lt (by
        rw [← Nat.div_add_mod D 2, hD2, add_zero]
        exact Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_right
          ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd))) d.isLt
  have hs_ne : ∀ d : Fin (2 * 2 ^ l), α ≠ β ^ d.1 := fun d hd ↦ by
    set D := d.1; rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · have hd' : hk2B e hl ^ J₁ * hk2A e ^ 1 = hk2B e hl ^ (D * J₂) * hk2A e ^ 0 := by
        simpa [α, β, ← pow_mul, mul_comm J₂ D] using hd
      rw [hk2_normalForm_eq_iff hl e] at hd'; simp at hd'
    · have hd' : hk2B e hl ^ J₁ * hk2A e ^ 1 =
          hk2B e hl ^ ((D / 2) * J₂ * (2 ^ l + 2) + (D % 2) * J₂) * hk2A e ^ (D % 2) := by
        simpa [α, β, hβ_nf D] using hd
      rw [hk2_normalForm_eq_iff hl e] at hd'
      have hD2 : D % 2 = 1 := by have := Nat.mod_lt D (by omega : 0 < 2); omega
      have h2d : 2 ∣ 2 * 2 ^ l := dvd_mul_right 2 _
      have hmod2 : J₁ % 2 = ((D / 2) * J₂ * (2 ^ l + 2) + 1 * J₂) % 2 := by
        rw [← Nat.mod_mod_of_dvd J₁ h2d, hd'.1, hD2, Nat.mod_mod_of_dvd _ h2d]
      have h2k : (2 ^ l + 2) % 2 = 0 := by have := two_dvd_two_pow hl; omega
      have hj1_even : J₁ % 2 = 0 := by
        rcases hj₁ with h0 | hk_eq <;> [simp [h0];
          exact hk_eq ▸ Nat.dvd_iff_mod_eq_zero.mp (two_dvd_two_pow hl)]
      rw [hj1_even, one_mul, Nat.add_mod, Nat.mul_mod _ (2 ^ l + 2), h2k, mul_zero,
        Nat.zero_mod, zero_add, Nat.mod_mod, hj₂] at hmod2; omega
  rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
  have hu : u₁ = u₂ := by
    let d : Fin (2 * 2 ^ l) :=
      ⟨(u₂.1 + 2 * 2 ^ l - u₁.1) % (2 * 2 ^ l), Nat.mod_lt _ (by positivity)⟩
    have hbu : β ^ u₁.1 * β ^ d.1 = β ^ u₂.1 := by
      rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod (u₁.1 + d.1) (2 * 2 ^ l), pow_add,
        mul_comm (2 * 2 ^ l), pow_mul, pow_right_comm]
      rw [hβ_ord', one_pow, one_mul, show (u₁.1 + d.1) % (2 * 2 ^ l) = u₂.1 from by
        change (u₁.1 + (u₂.1 + 2 * 2 ^ l - u₁.1) % (2 * 2 ^ l)) % (2 * 2 ^ l) = u₂.1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show u₁.1 + (u₂.1 + 2 * 2 ^ l - u₁.1) = 1 * (2 * 2 ^ l) + u₂.1 from by omega,
          Nat.mul_add_mod', Nat.mod_eq_of_lt u₂.isLt]]
    have ha' : α ^ (s₁.1 + s₂.1) * β ^ u₁.1 = β ^ u₂.1 := by
      change α ^ s₁.1 * β ^ u₁.1 = α ^ s₂.1 * β ^ u₂.1 at h
      rw [add_comm, pow_add, mul_assoc, h, ← mul_assoc]
      rcases (by fin_cases s₂ <;> simp : s₂ = 0 ∨ s₂ = 1) with rfl | rfl <;>
        [simp; simpa [sq] using hα2]
    have hd0 : d.1 = 0 := by
      have hpow_d : α ^ (s₁.1 + s₂.1) = β ^ d.1 :=
        mul_right_cancel (b := β ^ u₁.1) (by rw [ha', ← pow_add, add_comm d.1 u₁.1, pow_add, hbu])
      rcases (by fin_cases s₁ <;> simp : s₁ = 0 ∨ s₁ = 1) with rfl | rfl <;>
        rcases (by fin_cases s₂ <;> simp : s₂ = 0 ∨ s₂ = 1) with rfl | rfl <;>
        [exact hβ_pow_eq_one d (by simpa using hpow_d.symm);
         exact absurd (by simpa using hpow_d) (hs_ne d);
         exact absurd (by simpa using hpow_d) (hs_ne d);
         exact hβ_pow_eq_one d (by rw [← hpow_d, Fin.val_one, ← two_mul, pow_mul, hα2, one_pow])]
    ext; change (u₂.1 + 2 * 2 ^ l - u₁.1) % (2 * 2 ^ l) = 0 at hd0
    have := u₁.isLt; have := u₂.isLt
    by_cases hu : u₁.1 ≤ u₂.1
    · rw [show u₂.1 + 2 * 2 ^ l - u₁.1 = 1 * (2 * 2 ^ l) + (u₂.1 - u₁.1) from by omega,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hd0; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
  subst hu; have hs_eq : α ^ s₁.1 = α ^ s₂.1 := mul_right_cancel h
  refine Prod.ext ?_ rfl
  rcases (by fin_cases s₁ <;> simp : s₁ = 0 ∨ s₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases s₂ <;> simp : s₂ = 0 ∨ s₂ = 1) with rfl | rfl
  · rfl
  · have hs' : hk2B e hl ^ J₁ * hk2A e ^ 1 = hk2B e hl ^ 0 * hk2A e ^ 0 := by
      simpa [α] using hs_eq.symm
    rw [hk2_normalForm_eq_iff hl e] at hs'; simp at hs'
  · have hs' : hk2B e hl ^ J₁ * hk2A e ^ 1 = hk2B e hl ^ 0 * hk2A e ^ 0 := by
      simpa [α] using hs_eq
    rw [hk2_normalForm_eq_iff hl e] at hs'; simp at hs'
  · rfl

private lemma hk2NormalizerPiece_nonempty_mpr {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)}
    {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hi₁ : i₁ = 1) (hj₁ : j₁.1 = 0 ∨ j₁.1 = 2 ^ l) (hj₂ : j₂.1 % 2 = 1) (x₀ : F) :
    ∃ h ∈ hk2NormalizerPiece hl e i₁ j₁ i₂ j₂,
      h (e.symm (hk2CoordEquiv hl (0, ⟨0, by positivity⟩))) = x₀ := by
  classical
  subst hi₁; have hk := two_pow_ge_four hl
  let α := hk2B e hl ^ j₁.1 * hk2A e; let β := hk2B e hl ^ j₂.1 * hk2A e ^ i₂.1
  obtain ⟨hα2, hβ_ord, _, hβα⟩ := hk2_alpha_beta_conj_rel hl e (i₂ := i₂) hj₁
  have hβ_ord' : β ^ (2 * 2 ^ l) = 1 := hβ_ord
  have hinj_su := hk2_alpha_pow_mul_beta_pow_inj hl e (i₂ := i₂) hj₁ hj₂
  let f_raw : Fin (4 * 2 ^ l) → F := fun t ↦
    let su := (hk2CoordEquiv hl).symm t; (α ^ su.1.1 * β ^ su.2.1) x₀
  have hinj_raw : Function.Injective f_raw := fun t₁ t₂ h12 ↦ by
    let su₁ := (hk2CoordEquiv hl).symm t₁; let su₂ := (hk2CoordEquiv hl).symm t₂
    have hmem : ∀ s : Fin 2, ∀ u : Fin (2 * 2 ^ l), α ^ s.1 * β ^ u.1 ∈ hk2Group e hl :=
      fun s u ↦ (hk2Group e hl).mul_mem ((hk2Group e hl).pow_mem ((hk2Group e hl).mul_mem
        ((hk2Group e hl).pow_mem (hk2B_mem_hk2Group e hl) j₁.1) (hk2A_mem_hk2Group e hl)) s.1)
        ((hk2Group e hl).pow_mem ((hk2Group e hl).mul_mem
          ((hk2Group e hl).pow_mem (hk2B_mem_hk2Group e hl) j₂.1)
          ((hk2Group e hl).pow_mem (hk2A_mem_hk2Group e hl) i₂.1)) u.1)
    have hfix : ((α ^ su₂.1.1 * β ^ su₂.2.1)⁻¹ * (α ^ su₁.1.1 * β ^ su₁.2.1)) x₀ = x₀ := by
      change (α ^ su₂.1.1 * β ^ su₂.2.1).symm (f_raw t₁) = x₀
      rw [h12]; exact (α ^ su₂.1.1 * β ^ su₂.2.1).symm_apply_apply x₀
    exact (hk2CoordEquiv hl).symm.injective (hinj_su (by_contra fun hne ↦
      hk2Group_fixedPointFree e hl ((hk2Group e hl).mul_mem ((hk2Group e hl).inv_mem
        (hmem su₂.1 su₂.2)) (hmem su₁.1 su₁.2))
        (fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm) x₀ hfix))
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let h : Equiv.Perm F := e.trans (Equiv.ofBijective f_raw
    ((Fintype.bijective_iff_injective_and_card f_raw).mpr ⟨hinj_raw, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e]⟩))
  have hh_apply : ∀ s : Fin 2, ∀ u : Fin (2 * 2 ^ l),
      h (e.symm (hk2CoordEquiv hl (s, u))) = (α ^ s.1 * β ^ u.1) x₀ := fun s u ↦ by simp [h, f_raw]
  have hha : h * hk2A e * h⁻¹ = α := by
    rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨t, rfl⟩ := e.symm.surjective y; obtain ⟨⟨s, u⟩, rfl⟩ := (hk2CoordEquiv hl).surjective t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show hk2A e (e.symm (hk2CoordEquiv hl (s, u))) =
        e.symm (hk2CoordEquiv hl (s + 1, u)) from by
      change permCongrHK2Equiv e (hk2AFin l) (e.symm (hk2CoordEquiv hl (s, u))) = _
      rw [permCongrHK2Equiv_apply, Equiv.apply_symm_apply, hk2AFin_hk2CoordEquiv hl s u],
      hh_apply, hh_apply]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · simp [Equiv.Perm.mul_apply]
    · rw [(by decide : (1 : Fin 2) + 1 = 0), Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_mul, ← Equiv.Perm.mul_apply, ← mul_assoc, ← sq, hα2, one_mul]
  have hhb : h * hk2B e hl * h⁻¹ = β := by
    rw [mul_inv_eq_iff_eq_mul]; ext y
    obtain ⟨t, rfl⟩ := e.symm.surjective y; obtain ⟨⟨s, u⟩, rfl⟩ := (hk2CoordEquiv hl).surjective t
    have hpow_β : ∀ m : ℕ, β ^ (m % (2 * 2 ^ l)) = β ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.div_add_mod m (2 * 2 ^ l), pow_add, mul_comm (2 * 2 ^ l), pow_mul,
        pow_right_comm]
      rw [hβ_ord', one_pow, one_mul]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      show hk2B e hl (e.symm (hk2CoordEquiv hl (s, u))) =
          e.symm (hk2BFin l hl (hk2CoordEquiv hl (s, u))) from by
        change permCongrHK2Equiv e (hk2BFin l hl) (e.symm _) = _
        rw [permCongrHK2Equiv_apply, Equiv.apply_symm_apply], hk2BFin_apply_coord]
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · simp only [↓reduceIte, hh_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_add]
      rw [hpow_β, pow_succ', Equiv.Perm.mul_apply]
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh_apply, hh_apply, Fin.val_one, pow_one,
        Fin.val_add, hpow_β, add_comm u.1 (2 ^ l + 1), pow_add, ← mul_assoc α, hβα.symm,
        mul_assoc β α, Equiv.Perm.mul_apply]
  refine ⟨h, (mem_hk2NormalizerPiece_iff hl e).mpr ⟨by simpa [α] using hha, hhb⟩, ?_⟩
  rw [hh_apply]; simp

/-- Characterization of nonempty fibers: `i₁ = 1`, `j₁.1 ∈ {0, 2 ^ l}`, and `j₂.1 % 2 = 1`. -/
theorem hk2NormalizerPiece_nonempty_iff {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) (i₁ : Fin 2) (j₁ : Fin (2 * 2 ^ l))
    (i₂ : Fin 2) (j₂ : Fin (2 * 2 ^ l)) :
    (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂).Nonempty ↔
      i₁ = 1 ∧ (j₁.1 = 0 ∨ j₁.1 = 2 ^ l) ∧ j₂.1 % 2 = 1 := by
  refine ⟨hk2NormalizerPiece_nonempty_mp hl e, fun ⟨hi₁, hj₁, hj₂⟩ ↦ ?_⟩
  obtain ⟨h, hh, _⟩ := hk2NormalizerPiece_nonempty_mpr hl e hi₁ hj₁ hj₂ (e.symm ⟨0, by positivity⟩)
  exact ⟨h, hh⟩

/-- Exact cardinality of every nonempty normalizer fiber: `|N(i₁, j₁, i₂, j₂)| = 4 * 2 ^ l`. -/
theorem natCard_hk2NormalizerPiece_eq {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) {i₁ : Fin 2} {j₁ : Fin (2 * 2 ^ l)}
    {i₂ : Fin 2} {j₂ : Fin (2 * 2 ^ l)}
    (hi₁ : i₁ = 1) (hj₁ : j₁.1 = 0 ∨ j₁.1 = 2 ^ l) (hj₂ : j₂.1 % 2 = 1) :
    Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) = 4 * 2 ^ l := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let _ : Finite (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) := Subtype.finite
  apply le_antisymm (natCard_hk2NormalizerPiece_le hl e i₁ j₁ i₂ j₂)
  let w : F → hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ := fun x₀ ↦
    ⟨Classical.choose (hk2NormalizerPiece_nonempty_mpr hl e (i₂ := i₂) hi₁ hj₁ hj₂ x₀),
      (Classical.choose_spec (hk2NormalizerPiece_nonempty_mpr hl e (i₂ := i₂) hi₁ hj₁ hj₂ x₀)).1⟩
  have hinj : Function.Injective w := fun x₁ x₂ h12 ↦
    (Classical.choose_spec
      (hk2NormalizerPiece_nonempty_mpr hl e (i₂ := i₂) hi₁ hj₁ hj₂ x₁)).2.symm.trans
      ((congrArg (fun σ : hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ ↦ (σ : Equiv.Perm F)
        (e.symm (hk2CoordEquiv hl (0, ⟨0, by positivity⟩)))) h12).trans
        (Classical.choose_spec (hk2NormalizerPiece_nonempty_mpr hl e (i₂ := i₂) hi₁ hj₁ hj₂ x₂)).2)
  calc 4 * 2 ^ l = Nat.card F := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) := Nat.card_le_card_of_injective w hinj

private lemma totient_two_mul_two_pow (l : ℕ) : Nat.totient (2 * 2 ^ l) = 2 ^ l := by
  rw [show 2 * 2 ^ l = 2 ^ (l + 1) from by ring,
    Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos l)]; simp

private lemma coprime_two_mul_two_pow_iff (l j : ℕ) : Nat.Coprime (2 * 2 ^ l) j ↔ j % 2 = 1 := by
  rw [show 2 * 2 ^ l = 2 ^ (l + 1) from by ring, Nat.coprime_pow_left_iff (Nat.succ_pos l),
    Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega

private lemma card_filter_hk2Normalizer_cond {l : ℕ} (hl : 2 ≤ l) :
    (Finset.univ.filter (fun xy : (Fin 2 × Fin (2 * 2 ^ l)) × (Fin 2 × Fin (2 * 2 ^ l)) ↦
      xy.1.1 = 1 ∧ (xy.1.2.1 = 0 ∨ xy.1.2.1 = 2 ^ l) ∧ xy.2.2.1 % 2 = 1)).card =
      4 * Nat.totient (2 * 2 ^ l) := by
  have hk := two_pow_ge_four hl
  let good1 := Finset.univ.filter (fun x : Fin 2 × Fin (2 * 2 ^ l) ↦
    x.1 = 1 ∧ (x.2.1 = 0 ∨ x.2.1 = 2 ^ l))
  let odds := Finset.univ.filter (fun j : Fin (2 * 2 ^ l) ↦ j.1 % 2 = 1)
  have hgood1_card : good1.card = 2 := by
    rw [show good1 = {(1, ⟨0, by positivity⟩), (1, ⟨2 ^ l, by omega⟩)} from by
      ext ⟨i, j⟩; simp only [good1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; omega, Finset.card_pair]
    intro h; have h2 := congrArg (fun p : Fin 2 × Fin (2 * 2 ^ l) ↦ p.2.1) h; dsimp at h2; omega
  have hodds_card : odds.card = Nat.totient (2 * 2 ^ l) := by
    let eCop : odds ≃ Finset.filter (Nat.Coprime (2 * 2 ^ l)) (Finset.range (2 * 2 ^ l)) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
          (coprime_two_mul_two_pow_iff l j.1).mpr (Finset.mem_filter.mp hj).2⟩⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (coprime_two_mul_two_pow_iff l j).mp (Finset.mem_filter.mp hj).2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eCop, Fintype.card_coe, Nat.totient_eq_card_coprime]
  rw [show Finset.univ.filter (fun xy : (Fin 2 × Fin (2 * 2 ^ l)) × (Fin 2 × Fin (2 * 2 ^ l)) ↦
        xy.1.1 = 1 ∧ (xy.1.2.1 = 0 ∨ xy.1.2.1 = 2 ^ l) ∧ xy.2.2.1 % 2 = 1) =
      good1 ×ˢ ((Finset.univ : Finset (Fin 2)) ×ˢ odds) from by
        ext ⟨x, y⟩; simp [good1, odds, and_assoc],
    Finset.card_product, hgood1_card, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    hodds_card]; ring

/-- Exact normalizer cardinality `|N_{S_q}(G)| = 4 * (4 * 2 ^ l) * φ(2 * 2 ^ l)`. -/
theorem natCard_normalizer_hk2Group {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) :
    Nat.card (Subgroup.normalizer (hk2Group e hl : Set (Equiv.Perm F))) =
      4 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l) := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let _ : DecidableEq F := Classical.decEq F
  have hsum := card_normalizer_closure_pair (hk2A e) (hk2B e hl); rw [← hk2Group_eq_closure] at hsum
  let Gf := @Finset.filter (Equiv.Perm F) (· ∈ hk2Group e hl)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  let equivG : Fin 2 × Fin (2 * 2 ^ l) ≃ Gf :=
    (hk2GroupEquivProd e hl).trans (Equiv.subtypeEquivRight fun x ↦ by simp [Gf])
  let P (x y : Fin 2 × Fin (2 * 2 ^ l)) : Prop :=
    x.1 = 1 ∧ (x.2.1 = 0 ∨ x.2.1 = 2 ^ l) ∧ y.2.1 % 2 = 1
  have hpiece_card : ∀ x y : Fin 2 × Fin (2 * 2 ^ l),
      (normalizerPieceFinset (hk2A e) (hk2B e hl) (equivG x).1 (equivG y).1).card =
        if P x y then 4 * 2 ^ l else 0 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    have hset : (normalizerPieceFinset (hk2A e) (hk2B e hl)
          (equivG (i₁, j₁)).1 (equivG (i₂, j₂)).1 : Set (Equiv.Perm F)) =
        hk2NormalizerPiece hl e i₁ j₁ i₂ j₂ := by
      rw [coe_normalizerPieceFinset]
      change normalizerPiece (hk2A e) (hk2B e hl)
        (hk2GroupEquivProd e hl (i₁, j₁) : Equiv.Perm F)
        (hk2GroupEquivProd e hl (i₂, j₂) : Equiv.Perm F) = _
      rw [hk2GroupEquivProd_apply, hk2GroupEquivProd_apply]; rfl
    rw [show (normalizerPieceFinset (hk2A e) (hk2B e hl)
        (equivG (i₁, j₁)).1 (equivG (i₂, j₂)).1).card =
      Nat.card (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂) from by
        rw [← Fintype.card_coe, ← hset, ← Nat.card_eq_fintype_card]; rfl]
    by_cases hP : P (i₁, j₁) (i₂, j₂)
    · rw [ite_eq_left hP]; exact natCard_hk2NormalizerPiece_eq hl e hP.1 hP.2.1 hP.2.2
    · have hempty : ¬ (hk2NormalizerPiece hl e i₁ j₁ i₂ j₂).Nonempty := by
        rwa [hk2NormalizerPiece_nonempty_iff hl e i₁ j₁ i₂ j₂]
      rw [ite_eq_right hP, Set.not_nonempty_iff_eq_empty.mp hempty]; simp
  rw [hsum, ← Finset.sum_coe_sort Gf,
    Finset.sum_congr rfl fun x _ ↦ (Finset.sum_coe_sort Gf _).symm,
    ← Equiv.sum_comp equivG, Finset.sum_congr rfl fun x _ ↦ (Equiv.sum_comp equivG _).symm,
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpiece_card x y,
    ← Fintype.sum_prod_type (fun xy : (Fin 2 × Fin (2 * 2 ^ l)) ×
      (Fin 2 × Fin (2 * 2 ^ l)) ↦ if P xy.1 xy.2 then 4 * 2 ^ l else 0),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
    card_filter_hk2Normalizer_cond hl]; ring

/-- For `l ≥ 2` and any permutation group polynomial `f` whose associated subgroup is
`hk2Group e hl`, there are `(4 * 2 ^ l)! ^ 2 / (4 * (4 * 2 ^ l) * φ(2 * 2 ^ l))` permutation
group polynomials of the same form as `f`. -/
theorem natCard_sameForm_hk2Group {l : ℕ} {F : Type*} [Field F] [Fintype F]
    (hl : 2 ≤ l) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l))
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk2Group e hl) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
      (4 * 2 ^ l)! ^ 2 / (4 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l)) := by
  classical
  have hcardF : Fintype.card F = 4 * 2 ^ l := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let S := {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g}
  let Conj := {H : Subgroup (Equiv.Perm F) |
    ∃ σ : Equiv.Perm F, Subgroup.map (MulAut.conj σ).toMonoidHom (hk2Group e hl) = H}
  let conjIso (H : Conj) : hk2Group e hl ≃* H.1 :=
    let σ := Classical.choose H.2
    ((hk2Group e hl).equivMapOfInjective (MulAut.conj σ).toMonoidHom
      (MulAut.conj σ).injective).trans (MulEquiv.subgroupCongr (Classical.choose_spec H.2))
  have hconj_prop : ∀ H ∈ Conj, ∀ x ∈ H, x ≠ 1 → ∀ y : F, x y ≠ y := by
    rintro H ⟨σ, rfl⟩ x ⟨z, hz, rfl⟩ hx1 y hfix
    apply hk2Group_fixedPointFree e hl hz (fun hz1 ↦ hx1 (by simp [hz1])) (σ⁻¹ y)
    simpa [Equiv.Perm.inv_def] using congrArg (⇑σ⁻¹) (hfix : σ (z (σ⁻¹ y)) = y)
  have hmem_conj : ∀ g : ReducedBivariateLPP F,
      IsPermutationGroupPoly c g → SameForm c f g → associatedSubgroup c g ∈ Conj := by
    intro g hg hsame; rw [sameForm_iff] at hsame; rcases hsame with ⟨iso⟩
    exact exists_conj_eq_of_mulEquiv_of_fixedPointFree
      (hsub ▸ natCard_associatedSubgroup c hf) (natCard_associatedSubgroup c hg)
      (hsub ▸ associatedSubgroup_fixedPointFree hf)
      (associatedSubgroup_fixedPointFree hg) ⟨(MulEquiv.subgroupCongr hsub.symm).trans iso⟩
  let baseEquiv (H : Conj) : Fin (Fintype.card F) ≃ H.1 :=
    ((finCongr hcardF).trans ((hk2CoordEquiv hl).symm.trans (hk2GroupEquivProd e hl))).trans
      (conjIso H).toEquiv
  let toFun : S → Conj × Equiv.Perm (Fin (Fintype.card F)) := fun ⟨g, hg, hsame⟩ ↦
    let H : Conj := ⟨associatedSubgroup c g, hmem_conj g hg hsame⟩
    ⟨H, (Equiv.ofBijective (fun i : Fin (Fintype.card F) ↦
        (⟨(bivariateLPPEquivPPTuple c g).1 i, (mem_associatedSubgroup_iff hg).mpr ⟨i, rfl⟩⟩ : H.1))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ (bivariateLPPEquivPPTuple c g).2.injective (congrArg Subtype.val h),
          by rw [Fintype.card_fin, card_associatedSubgroup c hg]⟩)).trans (baseEquiv H).symm⟩
  let mkInv : (q : Conj × Equiv.Perm (Fin (Fintype.card F))) →
      {g : ReducedBivariateLPP F // associatedSubgroup c g = q.1.1 ∧ IsPermutationGroupPoly c g ∧
        SameForm c f g} := fun ⟨H, π⟩ ↦
    let ψ := π.trans (baseEquiv H); let βFun : Fin (Fintype.card F) → Equiv.Perm F := fun i ↦ ψ i
    have hβ_pp : IsPPTuple βFun := fun i j hij x ↦
      hconj_prop H.1 H.2 _ (H.1.mul_mem (ψ i).2 (H.1.inv_mem (ψ j).2))
        (fun h1 ↦ hij (ψ.injective (Subtype.ext (mul_inv_eq_one.mp h1)))) x
    have hpgp := isPermutationGroupPoly_symm_of_eq c ⟨βFun, hβ_pp⟩ (by
      ext x; simp only [Set.mem_range, SetLike.mem_coe, βFun]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ψ i).2, fun hx ↦ by
        obtain ⟨i, hi⟩ := ψ.surjective ⟨x, hx⟩; exact ⟨i, congrArg Subtype.val hi⟩⟩)
    ⟨(bivariateLPPEquivPPTuple c).symm ⟨βFun, hβ_pp⟩, hpgp.2, hpgp.1, by
      rw [sameForm_iff]; exact ⟨(MulEquiv.subgroupCongr hsub).trans
        ((conjIso H).trans (MulEquiv.subgroupCongr hpgp.2.symm))⟩⟩
  let invFun : Conj × Equiv.Perm (Fin (Fintype.card F)) → S := fun q ↦ ⟨(mkInv q).1, (mkInv q).2.2⟩
  have hEquiv : S ≃ Conj × Equiv.Perm (Fin (Fintype.card F)) :=
    { toFun := toFun, invFun := invFun
      left_inv := fun ⟨g, hg, hsame⟩ ↦ by
        ext1; apply (bivariateLPPEquivPPTuple c).injective; ext i x
        dsimp only [toFun, invFun, mkInv]; rw [Equiv.apply_symm_apply]; simp [Equiv.trans_apply]
      right_inv := fun ⟨H, π⟩ ↦ by
        have hg_sub : associatedSubgroup c (invFun (H, π)).1 = H.1 := (mkInv (H, π)).2.1
        refine Prod.ext (Subtype.ext hg_sub) (Equiv.Perm.ext fun i ↦ ?_)
        have hval : (bivariateLPPEquivPPTuple c (invFun (H, π)).1).1 i =
            (baseEquiv H (π i) : Equiv.Perm F) := by
          dsimp only [invFun, mkInv]; rw [Equiv.apply_symm_apply]; rfl
        have hbase : ∀ {H₁ H₂ : Conj}, H₁ = H₂ → ∀ x : H₁.1, ∀ y : H₂.1,
            (x : Equiv.Perm F) = (y : Equiv.Perm F) →
              (baseEquiv H₁).symm x = (baseEquiv H₂).symm y := by
          rintro H₁ H₂ rfl x y hxy; congr 1; exact Subtype.ext hxy
        exact (hbase (Subtype.ext hg_sub) _ (baseEquiv H (π i)) hval).trans
          ((baseEquiv H).symm_apply_apply (π i)) }
  have hdvd := card_normalizer_dvd_factorial (hk2Group e hl)
  rw [← Nat.card_eq_fintype_card, natCard_normalizer_hk2Group hl e,
    Nat.card_eq_fintype_card, hcardF] at hdvd
  rw [Nat.card_congr hEquiv, Nat.card_prod,
    card_conjugates_eq_factorial_div_normalizer (hk2Group e hl),
    natCard_normalizer_hk2Group hl e, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin, hcardF, Nat.div_mul_right_comm hdvd, sq]

/-- For every `l : ℕ` with `q = 4 * 2 ^ l`, `q!^2 / (4 * q * φ(q/2)) ≠ q!^2 / (5 * q * φ(q/2))`. -/
theorem enumeration_hk2_erratum_ne (l : ℕ) :
    (4 * 2 ^ l)! ^ 2 / (4 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l)) ≠
      (4 * 2 ^ l)! ^ 2 / (5 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l)) := by
  rw [totient_two_mul_two_pow]; set q := 4 * 2 ^ l
  have hdvd : q ^ 2 ∣ q ! ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial (by positivity) le_rfl) 2
  have hpos : 0 < q ! ^ 2 := pow_pos (Nat.factorial_pos q) 2
  have hd1 : 4 * q * 2 ^ l = q ^ 2 := by dsimp [q]; ring
  intro heq; rw [hd1] at heq
  have hmul : q ! ^ 2 = q ^ 2 * (q ! ^ 2 / (5 * q * 2 ^ l)) := by
    rw [← heq]; exact (Nat.mul_div_cancel' hdvd).symm
  have hle : (q ! ^ 2 / (5 * q * 2 ^ l)) * (5 * q * 2 ^ l) ≤ q ^ 2 * (q ! ^ 2 / (5 * q * 2 ^ l)) :=
    hmul ▸ Nat.div_mul_le_self _ _
  have hzero : q ! ^ 2 / (5 * q * 2 ^ l) = 0 := by
    by_contra hnz; have := Nat.pos_of_ne_zero hnz; have : 0 < q * 2 ^ l := by positivity
    nlinarith [hd1]
  rw [hzero, mul_zero] at hmul; omega

/-- Concrete `l = 2` (`q = 16`) case: `16!^2 / (4 * 16 * φ(8)) ≠ 16!^2 / (5 * 16 * φ(8))`. -/
theorem enumeration_hk2_erratum_l2 :
    (4 * 2 ^ 2)! ^ 2 / (4 * (4 * 2 ^ 2) * Nat.totient (2 * 2 ^ 2)) ≠
      (4 * 2 ^ 2)! ^ 2 / (5 * (4 * 2 ^ 2) * Nat.totient (2 * 2 ^ 2)) :=
  enumeration_hk2_erratum_ne 2

/-- Exact centralizer cardinality `|C_{S_q}(G)| = 4 * 2 ^ l` for `hk2Group e hl`. -/
theorem natCard_centralizer_hk2Group {l : ℕ} {F : Type*} (hl : 2 ≤ l)
    (e : F ≃ Fin (4 * 2 ^ l)) :
    Nat.card (Subgroup.centralizer (hk2Group e hl : Set (Equiv.Perm F))) = 4 * 2 ^ l := by
  have hk := two_pow_ge_four hl
  rw [show Nat.card (Subgroup.centralizer (hk2Group e hl : Set (Equiv.Perm F))) =
      Nat.card (hk2NormalizerPiece hl e 1 ⟨0, by positivity⟩ 0 ⟨1, by omega⟩) from
    congrArg (fun S : Set (Equiv.Perm F) ↦ Nat.card S) (by
      rw [hk2Group_eq_closure, centralizer_closure_pair_eq_normalizerPiece]
      simp [normalizerPiece_def, hk2NormalizerPiece_def])]
  exact natCard_hk2NormalizerPiece_eq hl e rfl (Or.inl rfl) (by simp)

/-- For `l ≥ 2` and a permutation group polynomial `f` with associated subgroup `hk2Group e hl`,
exactly `(4 * 2 ^ l)!` permutation group polynomials are equivalent to `f`. -/
theorem natCard_equiv_hk2Group {l : ℕ} {F : Type*} [Field F] [Fintype F]
    (hl : 2 ≤ l) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (4 * 2 ^ l))
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = hk2Group e hl) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      (4 * 2 ^ l)! := by
  rw [natCard_equivPGP c hf, hsub, natCard_centralizer_hk2Group hl e,
    show Fintype.card F = 4 * 2 ^ l from by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin],
    Nat.mul_div_right _ (by positivity)]

end Section4HK2
end Papers.arxiv_2608_28118
