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

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2608_28118.Conjugacy
public import Papers.arxiv_2608_28118.OddCharGroup
public import Papers.arxiv_2608_28118.Preliminaries

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Odd-Characteristic Permutation Group Polynomials: Companions and Enumeration

This module formalizes the remaining Section 3 and Section 4 enumeration results for the
odd-characteristic subgroup `oddCharGroup` of order `p ^ 3` from Hasan, Kaur, and Kumar,
*Enumeration of certain permutation group polynomials* (`arXiv:2608.28118`).

## Main declarations

- `oddCharTupleEquiv`: bijection `Fin p × Fin p × Fin p ≃ Fin (p ^ 3)` sending `(i, j, k)` to
  `((i + j * k) % p) * p + j * p ^ 2 + k`.
- `oddCharPPTuple`, `oddCharPGP`: explicit permutation polynomial tuple and permutation group
  polynomial over any finite field `F` of cardinality `p ^ 3` realizing `oddCharGroup`.
- `not_lppEquiv_of_associatedSubgroup_eq_oddCharGroup_of_commutative`,
  `oddChar_inequivalence`: Section 3 inequivalence proposition showing non-equivalence to any
  abelian-subgroup PGP and non-existence over characteristic-`2` fields.
- `oddCharCompanionUniPoly`, `isPermutation_oddCharCompanionUniPoly`,
  `simpleIntersectLPP_oddCharCompanionUniPoly`, `isOrthogonalPair_oddCharCompanionUniPoly`:
  Lagrange-interpolated univariate companion polynomial and orthogonal companion construction.
- `oddCharNormalizerPiece`, `natCard_oddCharNormalizerPiece_le`,
  `oddCharNormalizerPiece_nonempty_iff`, `natCard_oddCharNormalizerPiece_eq`,
  `natCard_normalizer_oddCharGroup`: normalizer-fiber analysis and exact normalizer size
  `p ^ 3 * (p ^ 4 - p ^ 3)`.
- `natCard_sameForm_oddCharGroup`, `natCard_centralizer_oddCharGroup`,
  `natCard_equiv_oddCharGroup`: exact counts `(p ^ 3)! ^ 2 / (p ^ 3 * (p ^ 4 - p ^ 3))` of
  same-form PGPs, `p ^ 3` for the centralizer, and `(p ^ 3)!` for equivalent PGPs.

## Source correspondence

- `LPP.tex`:
  - Section 3 existence and inequivalence proposition (line 516): `oddCharPGP`,
    `not_lppEquiv_of_associatedSubgroup_eq_oddCharGroup_of_commutative`, `oddChar_inequivalence`.
  - Section 3 Theorem `T34` (`\label{T34}`): `oddCharTupleEquiv`, `oddCharCompanionUniPoly`,
    `isPermutation_oddCharCompanionUniPoly`, `simpleIntersectLPP_oddCharCompanionUniPoly`,
    `isOrthogonalPair_oddCharCompanionUniPoly`.
  - Section 4 Lemma `Atmost_lemma_T31` (`\label{Atmost_lemma_T31}`):
    `oddCharNormalizerPiece`, `natCard_oddCharNormalizerPiece_le`.
  - Section 4 Lemma `Atleast_lemma_T31` (`\label{Atleast_lemma_T31}`):
    `oddCharNormalizerPiece_nonempty_iff`, `natCard_oddCharNormalizerPiece_eq`.
  - Section 4 Theorem `Enumeration_T31` (`\label{Enumeration_T31}`):
    `natCard_normalizer_oddCharGroup`, `natCard_sameForm_oddCharGroup`.
  - Section 4 equivalence-class proposition (line 1157):
    `natCard_centralizer_oddCharGroup`, `natCard_equiv_oddCharGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

open Polynomial
open scoped Nat

/-! ### Auxiliary coordinate and group-transport lemmas -/

section AuxTransport

private lemma triple_extract {p : ℕ} (hp : p.Prime) (r s k : ℕ) (hs : s < p) (hk : k < p) :
    (r * p ^ 2 + s * p + k) / p ^ 2 = r ∧
      ((r * p ^ 2 + s * p + k) / p) % p = s ∧ (r * p ^ 2 + s * p + k) % p = k := by
  have hsk : s * p + k < p ^ 2 := by nlinarith
  refine ⟨by rw [add_assoc, Nat.add_comm (r * p ^ 2),
      Nat.add_mul_div_right _ _ (pow_pos hp.pos 2), Nat.div_eq_of_lt hsk, zero_add], ?_,
    by rw [show r * p ^ 2 + s * p + k = (r * p + s) * p + k from by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]⟩
  rw [show r * p ^ 2 + s * p + k = (r * p + s) * p + k from by ring, Nat.add_comm,
    Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hk, zero_add, Nat.add_comm (r * p),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

private lemma decomp_mod_p2_digits {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    (a * p + b) % p ^ 2 = (a % p) * p + b := by
  have h1 : a * p + b = (a / p) * p ^ 2 + ((a % p) * p + b) := by
    rw [show (a / p) * p ^ 2 + ((a % p) * p + b) = (a / p * p + a % p) * p + b from by ring,
      Nat.div_add_mod']
  have := Nat.mod_lt a hp.pos
  rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]

private lemma decomp_p3_digits {p : ℕ} (t : ℕ) :
    (t / p ^ 2) * p ^ 2 + ((t / p) % p) * p + t % p = t := by
  rw [show t / p ^ 2 = (t / p) / p from by rw [Nat.div_div_eq_div_mul, sq],
    show (t / p / p) * p ^ 2 + (t / p % p) * p = ((t / p / p) * p + t / p % p) * p from by ring,
    Nat.div_add_mod', Nat.div_add_mod']

private lemma oddCharBkFin_apply_triple {p : ℕ} (hp : p.Prime) (k : Fin p) (t : Fin (p ^ 3))
    (ht : t.1 % p = k.1) :
    (oddCharBkFin p k t).1 = ((t.1 / p ^ 2 + 1) % p) * p ^ 2 +
      (((t.1 / p) % p + (t.1 / p ^ 2 + 1) / p) % p) * p + t.1 % p := by
  have hp_pos := hp.pos; set r := t.1 / p ^ 2; set s := (t.1 / p) % p; set m := t.1 % p
  have hr : r < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact t.isLt)
  have hs : s < p := Nat.mod_lt (t.1 / p) hp_pos; have hm : m < p := Nat.mod_lt t.1 hp_pos
  have ht_eq : t.1 = r * p ^ 2 + s * p + m := (decomp_p3_digits t.1).symm
  have hp_sub : p = p - 1 + 1 := (Nat.sub_add_cancel hp_pos).symm
  have hp3_eq : p ^ 3 = (p - 1) * p ^ 2 + p ^ 2 := by
    rw [show p ^ 3 = (p - 1 + 1) * p ^ 2 from by rw [← hp_sub]; ring]; ring
  have hp3_p2 : p ^ 3 - p ^ 2 = (p - 1) * p ^ 2 := Nat.sub_eq_of_eq_add hp3_eq
  have hp3_p : p ^ 3 - p = (p - 1) * p ^ 2 + (p - 1) * p := Nat.sub_eq_of_eq_add <| by
    rw [hp3_eq]; zify [hp_pos]; ring
  have hsp : s * p + m < p ^ 2 := by nlinarith
  rw [oddCharBkFin_apply hp k t, ite_eq_right (not_not.mpr ht)]
  split_ifs with h1 h2
  · have : r < p - 1 := lt_of_mul_lt_mul_right (by omega : r * p ^ 2 < (p - 1) * p ^ 2)
      (Nat.zero_le _)
    rw [Nat.mod_eq_of_lt (by omega : r + 1 < p), Nat.div_eq_of_lt (by omega : r + 1 < p),
      add_zero, Nat.mod_eq_of_lt hs]; nlinarith
  · have hr_eq : r = p - 1 := by have : p - 1 ≤ r := (by nlinarith); omega
    have : s < p - 1 := by nlinarith
    rw [hr_eq, ← hp_sub, Nat.mod_self, Nat.div_self hp_pos, Nat.mod_eq_of_lt (by omega : s + 1 < p),
      zero_mul, zero_add]
    exact Nat.sub_eq_of_eq_add (by rw [ht_eq, hr_eq, hp3_eq]; ring)
  · have hge : (p - 1) * p ^ 2 + (p - 1) * p ≤ r * p ^ 2 + s * p + m := by omega
    have hr_eq : r = p - 1 := by have : p - 1 ≤ r := (by nlinarith); omega
    have hs_eq : s = p - 1 := by rw [hr_eq] at hge; have : p - 1 ≤ s := (by nlinarith); omega
    simp only [hr_eq, hs_eq, ← hp_sub, Nat.mod_self, Nat.div_self hp_pos, zero_mul, zero_add]
    exact Nat.sub_eq_of_eq_add <| by
      have hp3' : p ^ 3 = (p - 1) * p ^ 2 + (p - 1) * p + p := by
        rw [← hp3_p, Nat.sub_add_cancel (Nat.le_self_pow (by omega : 3 ≠ 0) p)]
      rw [ht_eq, hr_eq, hs_eq, hp3']; ring

private lemma oddCharBkFin_pow_triple {p : ℕ} (hp : p.Prime) (k : Fin p) (d : ℕ)
    (t : Fin (p ^ 3)) (ht : t.1 % p = k.1) :
    ((oddCharBkFin p k ^ d) t).1 = ((t.1 / p ^ 2 + d) % p) * p ^ 2 +
      (((t.1 / p) % p + (t.1 / p ^ 2 + d) / p) % p) * p + t.1 % p := by
  have hp_pos := hp.pos
  induction d with
  | zero =>
    have hr : t.1 / p ^ 2 < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact t.isLt)
    rw [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr,
      add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]; exact (decomp_p3_digits t.1).symm
  | succ d ih =>
    rw [pow_succ' (oddCharBkFin p k) d, Equiv.Perm.mul_apply,
      oddCharBkFin_apply_triple hp k _ ((oddCharBkFin_pow_mod_p hp k d t).trans ht), ih]
    rcases triple_extract hp ((t.1 / p ^ 2 + d) % p)
        (((t.1 / p) % p + (t.1 / p ^ 2 + d) / p) % p) (t.1 % p)
        (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) with ⟨h_r, h_s, h_m⟩
    rw [h_r, h_s, h_m, show ((t.1 / p ^ 2 + d) % p + 1) % p = (t.1 / p ^ 2 + (d + 1)) % p from by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]]
    have hn_div : (t.1 / p ^ 2 + d) / p + ((t.1 / p ^ 2 + d) % p + 1) / p =
        (t.1 / p ^ 2 + (d + 1)) / p := by
      set n := t.1 / p ^ 2 + d; have hn : n = (n / p) * p + n % p := (Nat.div_add_mod' n p).symm
      rw [show t.1 / p ^ 2 + (d + 1) = n + 1 from by dsimp only [n]; ring]
      by_cases hwrap : n % p + 1 < p
      · rw [Nat.div_eq_of_lt hwrap, add_zero]; symm; conv_lhs => rw [hn, add_assoc,
          Nat.add_comm ((n / p) * p), Nat.add_mul_div_right _ _ hp_pos,
          Nat.div_eq_of_lt hwrap, zero_add]
      · have hw : n % p + 1 = p := by have := Nat.mod_lt n hp_pos; omega
        rw [hw, Nat.div_self hp_pos]; symm; conv_lhs => rw [hn, add_assoc, hw,
          show (n / p) * p + p = (n / p + 1) * p from by ring, Nat.mul_div_left _ hp_pos]
    rw [Nat.add_mod _ (((t.1 / p ^ 2 + d) % p + 1) / p), Nat.mod_mod, ← Nat.add_mod,
      add_assoc ((t.1 / p) % p), hn_div]

private lemma oddCharBFin_pow_triple {p : ℕ} (hp : p.Prime) (m : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharBFin p ^ m) t).1 = ((t.1 / p ^ 2 + m) % p) * p ^ 2 +
      (((t.1 / p) % p + m * (t.1 % p) + (t.1 / p ^ 2 + m) / p) % p) * p + t.1 % p := by
  rw [oddCharBFin_pow_apply hp m t, oddCharBkFin_pow_triple hp _ _ t rfl,
    show m * (1 + t.1 % p * p) = m + (m * (t.1 % p)) * p from by ring,
    ← add_assoc (t.1 / p ^ 2) m _, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hp.pos]
  congr 2; congr 1; congr 1; ring

end AuxTransport

/-! ### Section 3 existence and tuple bijection -/

section OddCharTupleAndPGP

/-- Bijection `Fin p × Fin p × Fin p ≃ Fin (p ^ 3)` sending `(i, j, k)` to
`((i + j * k) % p) * p + j * p ^ 2 + k`. -/
def oddCharTupleEquiv {p : ℕ} (hp : p.Prime) : Fin p × Fin p × Fin p ≃ Fin (p ^ 3) where
  toFun ijk :=
    ⟨((ijk.1.1 + ijk.2.1.1 * ijk.2.2.1) % p) * p + ijk.2.1.1 * p ^ 2 + ijk.2.2.1, by
      have := Nat.mod_lt (ijk.1.1 + ijk.2.1.1 * ijk.2.2.1) hp.pos
      have := ijk.2.2.isLt; have := ijk.2.1.isLt; nlinarith⟩
  invFun t :=
    ⟨⟨((t.1 / p) % p + p - (t.1 / p ^ 2 * (t.1 % p)) % p) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨⟨t.1 / p ^ 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact t.isLt)⟩,
      ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩⟩⟩
  left_inv := fun ⟨i, j, k⟩ ↦ by
    have hp_pos := hp.pos
    have hval : ((i.1 + j.1 * k.1) % p) * p + j.1 * p ^ 2 + k.1 =
        j.1 * p ^ 2 + ((i.1 + j.1 * k.1) % p) * p + k.1 := by ring
    rcases triple_extract hp j.1 ((i.1 + j.1 * k.1) % p) k.1 (Nat.mod_lt _ hp_pos) k.isLt with
      ⟨hr, hs, hk⟩
    rw [← hval] at hr hs hk; ext <;> dsimp only
    · rw [hr, hs, hk]; set r := (j.1 * k.1) % p; have := Nat.mod_lt (j.1 * k.1) hp_pos
      rw [show (i.1 + j.1 * k.1) % p = (i.1 + r) % p from by
        rw [Nat.add_mod i.1, Nat.mod_eq_of_lt i.isLt]]
      by_cases h : i.1 + r < p
      · rw [Nat.mod_eq_of_lt h, show i.1 + r + p - r = i.1 + p from by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i.1 + r),
          Nat.mod_eq_of_lt (by omega : i.1 + r - p < p),
          show i.1 + r - p + p - r = i.1 from by omega, Nat.mod_eq_of_lt i.isLt]
    · exact hr
    · exact hk
  right_inv t := by
    have hp_pos := hp.pos; ext; dsimp only
    set j := t.1 / p ^ 2; set s := (t.1 / p) % p; set k := t.1 % p; set r := (j * k) % p
    have hs_lt := Nat.mod_lt (t.1 / p) hp_pos; have := Nat.mod_lt (j * k) hp_pos
    have hmod : ((s + p - r) % p + j * k) % p = s := by
      rw [Nat.add_mod ((s + p - r) % p), Nat.mod_mod]; change ((s + p - r) % p + r) % p = s
      by_cases h : r ≤ s
      · rw [show s + p - r = (s - r) + p from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : s - r < p), show s - r + r = s from by omega,
          Nat.mod_eq_of_lt hs_lt]
      · rw [Nat.mod_eq_of_lt (by omega : s + p - r < p),
          show s + p - r + r = s + p from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    rw [hmod, show s * p + j * p ^ 2 + k = j * p ^ 2 + s * p + k from by ring, decomp_p3_digits]

/-- Unfolding formula for `oddCharTupleEquiv`. -/
@[simp, grind =]
lemma oddCharTupleEquiv_apply {p : ℕ} (hp : p.Prime) (i j k : Fin p) :
    (oddCharTupleEquiv hp (i, j, k)).1 = ((i.1 + j.1 * k.1) % p) * p + j.1 * p ^ 2 + k.1 := rfl

private lemma oddCharAFin_pow_mul_bFin_pow_apply_zero_mod_p {p : ℕ} (hp : p.Prime)
    (k : Fin p) (m : ℕ) :
    ((oddCharAFin p ^ k.1 * oddCharBFin p ^ m) ⟨0, pow_pos hp.pos 3⟩).1 % p = k.1 := by
  rw [Equiv.Perm.mul_apply, oddCharAFin_pow_apply hp]
  set y := (oddCharBFin p ^ m) ⟨0, pow_pos hp.pos 3⟩
  have hymod : y.1 % p = 0 := by
    simpa [y] using oddCharBFin_pow_mod_p hp m ⟨0, pow_pos hp.pos 3⟩
  have h1 : ((y.1 / p ^ 2) * p ^ 2 + (y.1 % p ^ 2 + k.1) % p ^ 2) % p =
      ((y.1 % p ^ 2 + k.1) % p ^ 2) % p := by
    rw [show (y.1 / p ^ 2) * p ^ 2 = (y.1 / p ^ 2 * p) * p from by ring, Nat.mul_add_mod_self_right]
  have hmod_p2_p : ∀ x : ℕ, (x % p ^ 2) % p = x % p := fun x ↦ Nat.mod_mod_of_dvd x ⟨p, sq p⟩
  rw [h1, hmod_p2_p, Nat.add_mod, hmod_p2_p, hymod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]

private lemma oddCharAFin_pow_mul_bFin_pow_inj {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun ijk : Fin p × Fin p × Fin p ↦
      oddCharAFin p ^ ijk.2.2.1 * oddCharBFin p ^ (ijk.1.1 * p + ijk.2.1.1)) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hk_eq : k₁ = k₂ := Fin.ext <| by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) ↦
      (σ ⟨0, pow_pos hp.pos 3⟩).1 % p) h
    rwa [oddCharAFin_pow_mul_bFin_pow_apply_zero_mod_p hp,
      oddCharAFin_pow_mul_bFin_pow_apply_zero_mod_p hp] at h0
  subst hk_eq
  have hij1 : i₁.1 * p + j₁.1 < p ^ 2 := by have := i₁.isLt; have := j₁.isLt; nlinarith
  have hij2 : i₂.1 * p + j₂.1 < p ^ 2 := by have := i₂.isLt; have := j₂.isLt; nlinarith
  have heq_sum : i₁.1 * p + j₁.1 = i₂.1 * p + j₂.1 := by
    have hmeq := pow_eq_pow_iff_modEq.mp (mul_left_cancel h); rw [orderOf_oddCharBFin hp] at hmeq
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hij1, Nat.mod_eq_of_lt hij2] using hmeq
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl)
  · have h1 := congrArg (· / p) heq_sum
    rwa [Nat.add_comm (i₁.1 * p), Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt j₁.isLt,
      zero_add, Nat.add_comm (i₂.1 * p), Nat.add_mul_div_right _ _ hp.pos,
      Nat.div_eq_of_lt j₂.isLt, zero_add] at h1
  · simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt]
      using congrArg (· % p) heq_sum

/-- Injectivity of `(i, j, k) ↦ a ^ k * b ^ (i * p + j)` in `Equiv.Perm F`. -/
theorem oddCharA_pow_mul_oddCharB_pow_inj {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) :
    Function.Injective (fun ijk : Fin p × Fin p × Fin p ↦
      oddCharA e ^ ijk.2.2.1 * oddCharB e ^ (ijk.1.1 * p + ijk.2.1.1)) := fun _ _ hxy ↦
  oddCharAFin_pow_mul_bFin_pow_inj hp ((permCongrFinEquiv e).injective (by
    have ha : oddCharA e = permCongrFinEquiv e (oddCharAFin p) := rfl
    have hb : oddCharB e = permCongrFinEquiv e (oddCharBFin p) := rfl
    simpa only [ha, hb, map_mul, map_pow] using hxy))

/-- Every element `oddCharA e ^ k * oddCharB e ^ (i * p + j)` lies in `oddCharGroup e`. -/
theorem oddCharA_pow_mul_oddCharB_pow_mem_oddCharGroup {p : ℕ} {F : Type*}
    (e : F ≃ Fin (p ^ 3)) (i j k : Fin p) :
    oddCharA e ^ k.1 * oddCharB e ^ (i.1 * p + j.1) ∈ oddCharGroup e :=
  (oddCharGroup e).mul_mem ((oddCharGroup e).pow_mem (oddCharA_mem_oddCharGroup e) k.1)
    ((oddCharGroup e).pow_mem (oddCharB_mem_oddCharGroup e) (i.1 * p + j.1))

/-- Every element of `oddCharGroup e` is uniquely of the form
`oddCharA e ^ k * oddCharB e ^ (i * p + j)` with `i, j, k : Fin p`. -/
theorem range_oddCharA_pow_mul_oddCharB_pow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) :
    Set.range (fun ijk : Fin p × Fin p × Fin p ↦
      oddCharA e ^ ijk.2.2.1 * oddCharB e ^ (ijk.1.1 * p + ijk.2.1.1)) =
      (oddCharGroup e : Set (Equiv.Perm F)) := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm; let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype (oddCharGroup e) := Fintype.ofFinite (oddCharGroup e)
  let psi : Fin p × Fin p × Fin p → oddCharGroup e := fun ijk ↦
    ⟨oddCharA e ^ ijk.2.2.1 * oddCharB e ^ (ijk.1.1 * p + ijk.2.1.1),
      oddCharA_pow_mul_oddCharB_pow_mem_oddCharGroup e ijk.1 ijk.2.1 ijk.2.2⟩
  have hsurj := ((Fintype.bijective_iff_injective_and_card psi).mpr
    ⟨fun _ _ hxy ↦ oddCharA_pow_mul_oddCharB_pow_inj hp e (congrArg Subtype.val hxy), by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        card_oddCharGroup hp e]; ring⟩).2
  ext g; simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨⟨i, j, k⟩, h⟩ ↦ h ▸ oddCharA_pow_mul_oddCharB_pow_mem_oddCharGroup e i j k,
    fun hg ↦ by obtain ⟨ijk, hijk⟩ := hsurj ⟨g, hg⟩; exact ⟨ijk, congrArg Subtype.val hijk⟩⟩

/-- Explicit `|F|`-tuple of permutations indexing `oddCharGroup` according to
`((i + j * k) % p) * p + j * p ^ 2 + k ↦ a ^ k * b ^ (i * p + j)`. -/
noncomputable def oddCharPPTupleFun {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    Fin (Fintype.card F) → Equiv.Perm F := fun t ↦
  let e := c.symm.trans (finCongr hq); let ijk := (oddCharTupleEquiv hp).symm (finCongr hq t)
  oddCharA e ^ ijk.2.2.1 * oddCharB e ^ (ijk.1.1 * p + ijk.2.1.1)

/-- Definitional unfolding of `oddCharPPTupleFun`. -/
lemma oddCharPPTupleFun_def {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    oddCharPPTupleFun hp c hq = fun t ↦
      let e := c.symm.trans (finCongr hq); let ijk := (oddCharTupleEquiv hp).symm (finCongr hq t)
      oddCharA e ^ ijk.2.2.1 * oddCharB e ^ (ijk.1.1 * p + ijk.2.1.1) := rfl

/-- Evaluation of `oddCharPPTupleFun` at `(finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))`. -/
theorem oddCharPPTupleFun_tuple_apply {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) (i j k : Fin p) :
    oddCharPPTupleFun hp c hq ((finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))) =
      oddCharA (c.symm.trans (finCongr hq)) ^ k.1 *
        oddCharB (c.symm.trans (finCongr hq)) ^ (i.1 * p + j.1) := by simp [oddCharPPTupleFun_def]

/-- The tuple `oddCharPPTupleFun hp c hq` is injective. -/
theorem oddCharPPTupleFun_injective {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    Function.Injective (oddCharPPTupleFun hp c hq) := fun _ _ h ↦ (finCongr hq).injective
  ((oddCharTupleEquiv hp).symm.injective
    (oddCharA_pow_mul_oddCharB_pow_inj hp (c.symm.trans (finCongr hq)) h))

/-- The tuple `oddCharPPTupleFun hp c hq` is a permutation polynomial tuple (`IsPPTuple`). -/
theorem isPPTuple_oddCharPPTupleFun {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    IsPPTuple (oddCharPPTupleFun hp c hq) := fun t₁ t₂ hne x ↦
  let e := c.symm.trans (finCongr hq); let u := (oddCharTupleEquiv hp).symm (finCongr hq t₁)
  let v := (oddCharTupleEquiv hp).symm (finCongr hq t₂)
  oddCharGroup_fixedPointFree hp e ((oddCharGroup e).mul_mem
    (oddCharA_pow_mul_oddCharB_pow_mem_oddCharGroup e u.1 u.2.1 u.2.2)
    ((oddCharGroup e).inv_mem (oddCharA_pow_mul_oddCharB_pow_mem_oddCharGroup e v.1 v.2.1 v.2.2)))
    (fun h1 ↦ hne (oddCharPPTupleFun_injective hp c hq (mul_inv_eq_one.mp h1))) x

/-- The range of `oddCharPPTupleFun hp c hq` is `oddCharGroup (c.symm.trans (finCongr hq))`. -/
theorem range_oddCharPPTupleFun {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    Set.range (oddCharPPTupleFun hp c hq) =
      (oddCharGroup (c.symm.trans (finCongr hq)) : Set (Equiv.Perm F)) := by
  let e := c.symm.trans (finCongr hq)
  rw [← range_oddCharA_pow_mul_oddCharB_pow hp e]; ext g; simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(oddCharTupleEquiv hp).symm (finCongr hq t), ht⟩,
    fun ⟨ijk, hijk⟩ ↦ ⟨(finCongr hq).symm (oddCharTupleEquiv hp ijk), by
      simpa [oddCharPPTupleFun_def, e] using hijk⟩⟩

/-- Bundled permutation polynomial tuple for `oddCharGroup`. -/
noncomputable def oddCharPPTuple {p : ℕ} {F : Type*} [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
  ⟨oddCharPPTupleFun hp c hq, isPPTuple_oddCharPPTupleFun hp c hq⟩

/-- Explicit permutation group polynomial over `F` realizing `oddCharGroup`. -/
noncomputable def oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) : ReducedBivariateLPP F :=
  (bivariateLPPEquivPPTuple c).symm (oddCharPPTuple hp c hq)

/-- Definitional unfolding of `oddCharPGP`. -/
lemma oddCharPGP_def {p : ℕ} {F : Type*} [Field F] [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) : oddCharPGP hp c hq =
    (bivariateLPPEquivPPTuple c).symm (oddCharPPTuple hp c hq) := rfl

/-- The permutation polynomial tuple of `oddCharPGP hp c hq` is `oddCharPPTupleFun hp c hq`. -/
@[simp]
theorem bivariateLPPEquivPPTuple_oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    (bivariateLPPEquivPPTuple c (oddCharPGP hp c hq)).1 = oddCharPPTupleFun hp c hq := by
  rw [oddCharPGP_def, Equiv.apply_symm_apply]; rfl

/-- `oddCharPGP hp c hq` is a permutation group polynomial. -/
theorem isPermutationGroupPoly_oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    IsPermutationGroupPoly c (oddCharPGP hp c hq) :=
  (isPermutationGroupPoly_symm_of_eq c (oddCharPPTuple hp c hq) (range_oddCharPPTupleFun hp c hq)).1

/-- The associated subgroup of `oddCharPGP hp c hq` equals
`oddCharGroup (c.symm.trans (finCongr hq))`. -/
theorem associatedSubgroup_oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    associatedSubgroup c (oddCharPGP hp c hq) = oddCharGroup (c.symm.trans (finCongr hq)) :=
  (isPermutationGroupPoly_symm_of_eq c (oddCharPPTuple hp c hq) (range_oddCharPPTupleFun hp c hq)).2

end OddCharTupleAndPGP

/-! ### Section 3 Inequivalence Proposition -/

section Inequivalence

/-- Any permutation group polynomial `f` whose associated subgroup is `oddCharGroup e` is not
equivalent (`LPPEquiv`) to any permutation group polynomial `g` with commutative associated
subgroup. -/
theorem not_lppEquiv_of_associatedSubgroup_eq_oddCharGroup_of_commutative {p : ℕ} {F : Type*}
    [Field F] [Fintype F] (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F)
    (e : F ≃ Fin (p ^ 3)) {f g : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) (hsub : associatedSubgroup c f = oddCharGroup e)
    (hg : IsPermutationGroupPoly c g)
    (hcomm : Std.Commutative (fun x y : associatedSubgroup c g ↦ x * y)) :
    ¬ LPPEquiv c f g := fun heq ↦ by
  obtain ⟨iso⟩ := sameForm_of_lppEquiv c hf hg heq
  let psi : oddCharGroup e ≃* associatedSubgroup c g := (MulEquiv.subgroupCongr hsub.symm).trans iso
  exact not_isMulCommutative_oddCharGroup hp e ⟨fun x y ↦ psi.injective (by
    rw [map_mul, map_mul]; exact hcomm.comm (psi x) (psi y))⟩

/-- Inequivalence proposition for permutation group polynomials associated to `oddCharGroup`: over a
field `F` of cardinality `p ^ 3` (`p` an odd prime), `f` is inequivalent to any PGP with abelian
associated subgroup, and `|F| ≠ 2 ^ n` for all `n`. -/
theorem oddChar_inequivalence {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F)
    (hq : Fintype.card F = p ^ 3) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = oddCharGroup (c.symm.trans (finCongr hq))) :
    (∀ g : ReducedBivariateLPP F, IsPermutationGroupPoly c g →
      Std.Commutative (fun x y : associatedSubgroup c g ↦ x * y) → ¬ LPPEquiv c f g) ∧
      ∀ n : ℕ, Fintype.card F ≠ 2 ^ n :=
  ⟨fun _ hg hcomm ↦
      not_lppEquiv_of_associatedSubgroup_eq_oddCharGroup_of_commutative hp c _ hf hsub hg hcomm,
    fun n ↦ by rw [hq]; exact prime_cube_ne_two_pow hp hp2 n⟩

end Inequivalence

/-! ### Section 3 Companion Construction -/

section CompanionConstruction

/-- The univariate Lagrange interpolant `h ∈ F[X]` mapping each `c_t` with
`t = ((i + j * k) % p) * p + j * p ^ 2 + k` to `(a ^ k * b ^ (i * p + j)) (c_t)`. -/
noncomputable def oddCharCompanionUniPoly {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) : F[X] :=
  Lagrange.interpolate Finset.univ c (fun t ↦ oddCharPPTupleFun hp c hq t (c t))

/-- Definitional unfolding of `oddCharCompanionUniPoly`. -/
lemma oddCharCompanionUniPoly_def {p : ℕ} {F : Type*} [Field F] [Fintype F] (hp : p.Prime)
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) : oddCharCompanionUniPoly hp c hq =
      Lagrange.interpolate Finset.univ c (fun t ↦ oddCharPPTupleFun hp c hq t (c t)) := rfl

/-- Evaluation of `oddCharCompanionUniPoly hp c hq` at `c t`. -/
@[simp, grind =]
theorem eval_oddCharCompanionUniPoly {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3)
    (t : Fin (Fintype.card F)) :
    (oddCharCompanionUniPoly hp c hq).eval (c t) = oddCharPPTupleFun hp c hq t (c t) :=
  Lagrange.eval_interpolate_at_node _ c.injective.injOn (Finset.mem_univ t)

/-- Evaluation formula for `oddCharCompanionUniPoly` at the index corresponding to `(i, j, k)`. -/
theorem eval_oddCharCompanionUniPoly_tuple {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) (i j k : Fin p) :
    let e := c.symm.trans (finCongr hq)
    let t := (finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))
    (oddCharCompanionUniPoly hp c hq).eval (c t) =
      (oddCharA e ^ k.1 * oddCharB e ^ (i.1 * p + j.1)) (c t) := by
  dsimp only; rw [eval_oddCharCompanionUniPoly, oddCharPPTupleFun_tuple_apply]

private lemma oddCharAFin_pow_mul_bFin_pow_on_tuple {p : ℕ} (hp : p.Prime) (i j k : Fin p) :
    ((oddCharAFin p ^ k.1 * oddCharBFin p ^ (i.1 * p + j.1)) (oddCharTupleEquiv hp (i, j, k))).1 =
      ((2 * j.1) % p) * p ^ 2 +
        ((2 * i.1 + 2 * j.1 * k.1 + (2 * j.1) / p + (2 * k.1) / p) % p) * p + (2 * k.1) % p := by
  have hp_pos := hp.pos
  have hab : oddCharAFin p ^ k.1 * oddCharBFin p ^ (i.1 * p + j.1) =
      oddCharAFin p ^ (k.1 + i.1 * p) * oddCharBFin p ^ j.1 := by
    rw [pow_add (oddCharBFin p), mul_comm i.1 p, pow_mul, ← oddCharAFin_pow_eq_bFin_pow hp,
      ← pow_mul, mul_comm p i.1, ← mul_assoc, ← pow_add]
  rw [hab, Equiv.Perm.mul_apply, oddCharAFin_pow_apply hp]
  set t := oddCharTupleEquiv hp (i, j, k); set y := (oddCharBFin p ^ j.1) t
  have ht_val : t.1 = j.1 * p ^ 2 + ((i.1 + j.1 * k.1) % p) * p + k.1 := by
    dsimp only [t]; rw [oddCharTupleEquiv_apply]; ring
  rcases triple_extract hp j.1 ((i.1 + j.1 * k.1) % p) k.1 (Nat.mod_lt _ hp_pos) k.isLt with
    ⟨ht_r, ht_s, ht_k⟩
  rw [← ht_val] at ht_r ht_s ht_k
  set r' := (2 * j.1) % p; set s' := ((i.1 + j.1 * k.1) % p + j.1 * k.1 + (2 * j.1) / p) % p
  have hy_val : y.1 = r' * p ^ 2 + s' * p + k.1 := by
    dsimp only [y, r', s']
    rw [oddCharBFin_pow_triple hp j.1 t, ht_r, ht_s, ht_k, show j.1 + j.1 = 2 * j.1 from by ring]
  have hy_ext := triple_extract hp r' s' k.1 (Nat.mod_lt _ hp_pos) k.isLt; rw [← hy_val] at hy_ext
  have hy_mod_p2 : y.1 % p ^ 2 = s' * p + k.1 := by
    have h1 := decomp_p3_digits (p := p) y.1
    have h2 := (Nat.div_add_mod' y.1 (p ^ 2)).symm
    rw [hy_ext.1, hy_ext.2.1, hy_ext.2.2] at h1; rw [hy_ext.1] at h2; omega
  rw [hy_ext.1, hy_mod_p2, show s' * p + k.1 + (k.1 + i.1 * p) =
      (s' + i.1 + (2 * k.1) / p) * p + (2 * k.1) % p from by
    have hdiv := (Nat.div_add_mod' (2 * k.1) p).symm; nlinarith,
    decomp_mod_p2_digits hp _ _ (Nat.mod_lt _ hp_pos)]
  have hmod1 : ∀ a b : ℕ, (a % p + b) % p = (a + b) % p := fun a b ↦ by
    rw [Nat.add_mod (a % p), Nat.mod_mod, ← Nat.add_mod]
  have hs'' : (s' + i.1 + (2 * k.1) / p) % p =
      (2 * i.1 + 2 * j.1 * k.1 + (2 * j.1) / p + (2 * k.1) / p) % p := by
    have hs1 : (s' + (i.1 + (2 * k.1) / p)) % p =
        ((i.1 + j.1 * k.1) % p + (j.1 * k.1 + (2 * j.1) / p + (i.1 + (2 * k.1) / p))) % p := by
      dsimp only [s']; rw [hmod1, add_assoc]; congr 1; ring
    rw [add_assoc s', hs1, hmod1]; congr 1; ring
  rw [hs'']; ring

/-- For an odd prime `p`, `oddCharCompanionUniPoly hp c hq` is a univariate permutation polynomial
over `F`. -/
theorem isPermutation_oddCharCompanionUniPoly {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    (oddCharCompanionUniPoly hp c hq).IsPermutation := by
  rw [Polynomial.isPermutation_iff_injective]
  let e := c.symm.trans (finCongr hq); let equivTuple := (oddCharTupleEquiv hp).trans e.symm
  have hinj_tuple : Function.Injective (fun ijk : Fin p × Fin p × Fin p ↦
      (oddCharCompanionUniPoly hp c hq).eval (equivTuple ijk)) := by
    rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
    have eval_eq : ∀ i j k : Fin p, (oddCharCompanionUniPoly hp c hq).eval (equivTuple (i, j, k)) =
        e.symm ((oddCharAFin p ^ k.1 * oddCharBFin p ^ (i.1 * p + j.1))
          (oddCharTupleEquiv hp (i, j, k))) := fun i j k ↦ by
      have hspec := eval_oddCharCompanionUniPoly_tuple hp c hq i j k; dsimp only at hspec
      have heq_c : c ((finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))) =
          equivTuple (i, j, k) := by simp [equivTuple, e]
      have he_c : e (equivTuple (i, j, k)) = oddCharTupleEquiv hp (i, j, k) := by
        simp [equivTuple, e]
      rw [← heq_c, hspec, show oddCharA e = permCongrFinEquiv e (oddCharAFin p) from rfl,
        show oddCharB e = permCongrFinEquiv e (oddCharBFin p) from rfl, ← map_pow, ← map_pow,
        ← map_mul, permCongrFinEquiv_apply, heq_c, he_c]
    dsimp only at heq; rw [eval_eq, eval_eq] at heq
    have hfin := congrArg Fin.val (e.symm.injective heq)
    rw [oddCharAFin_pow_mul_bFin_pow_on_tuple hp, oddCharAFin_pow_mul_bFin_pow_on_tuple hp] at hfin
    have hp_pos := hp.pos
    have hex := fun i j k : Fin p ↦ triple_extract hp ((2 * j.1) % p)
      ((2 * i.1 + 2 * j.1 * k.1 + (2 * j.1) / p + (2 * k.1) / p) % p)
      ((2 * k.1) % p) (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 <| by
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
    have cancel2 : ∀ a b : Fin p, (2 * a.1) % p = (2 * b.1) % p → a = b := fun a b hab ↦ by
      have hz := mul_left_cancel₀ h2 (by simpa [Nat.cast_mul] using
        (ZMod.natCast_eq_natCast_iff (2 * a.1) (2 * b.1) p).mpr hab)
      exact Fin.ext (by rw [← Nat.mod_eq_of_lt a.isLt, ← Nat.mod_eq_of_lt b.isLt,
        ← ZMod.val_natCast p a.1, ← ZMod.val_natCast p b.1, hz])
    have hj_eq : j₁ = j₂ := cancel2 j₁ j₂ (by rw [← (hex i₁ j₁ k₁).1, ← (hex i₂ j₂ k₂).1, hfin])
    have hk_eq : k₁ = k₂ :=
      cancel2 k₁ k₂ (by rw [← (hex i₁ j₁ k₁).2.2, ← (hex i₂ j₂ k₂).2.2, hfin])
    have hs_mod : (2 * i₁.1 + 2 * j₁.1 * k₁.1 + (2 * j₁.1) / p + (2 * k₁.1) / p) % p =
        (2 * i₂.1 + 2 * j₂.1 * k₂.1 + (2 * j₂.1) / p + (2 * k₂.1) / p) % p := by
      rw [← (hex i₁ j₁ k₁).2.1, ← (hex i₂ j₂ k₂).2.1, hfin]
    subst hj_eq; subst hk_eq
    have hi_eq := cancel2 i₁ i₂ <| Nat.ModEq.add_right_cancel'
      (2 * j₁.1 * k₁.1 + (2 * j₁.1) / p + (2 * k₁.1) / p)
      (by simpa [Nat.ModEq, add_assoc] using hs_mod)
    subst hi_eq; rfl
  intro x₁ x₂ hx
  rw [← equivTuple.apply_symm_apply x₁, ← equivTuple.apply_symm_apply x₂] at hx ⊢
  exact congrArg equivTuple (hinj_tuple hx)

private lemma oddChar_tupleFun_eq_of_htup {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3)
    {f : ReducedBivariateLPP F}
    (htup : ∀ i j k : Fin p,
      (bivariateLPPEquivPPTuple c f).1 ((finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))) =
        oddCharA (c.symm.trans (finCongr hq)) ^ k.1 *
          oddCharB (c.symm.trans (finCongr hq)) ^ (i.1 * p + j.1))
    (t : Fin (Fintype.card F)) :
    (bivariateLPPEquivPPTuple c f).1 t = oddCharPPTupleFun hp c hq t := by
  rw [show t = (finCongr hq).symm (oddCharTupleEquiv hp
      ((oddCharTupleEquiv hp).symm (finCongr hq t))) from by simp,
    htup, oddCharPPTupleFun_tuple_apply]

/-- If a reduced bivariate LPP `f` has tuple entries `a ^ k * b ^ (i * p + j)` at the indices
`((i + j * k) % p) * p + j * p ^ 2 + k`, then `oddCharCompanionUniPoly hp c hq` intersects `f`
simply (`SimpleIntersectLPP`). -/
theorem simpleIntersectLPP_oddCharCompanionUniPoly {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3)
    {f : ReducedBivariateLPP F}
    (htup : ∀ i j k : Fin p,
      (bivariateLPPEquivPPTuple c f).1 ((finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))) =
        oddCharA (c.symm.trans (finCongr hq)) ^ k.1 *
          oddCharB (c.symm.trans (finCongr hq)) ^ (i.1 * p + j.1)) :
    SimpleIntersectLPP c (oddCharCompanionUniPoly hp c hq) f := by
  have hβ_eq := oddChar_tupleFun_eq_of_htup hp c hq htup
  refine ⟨isPermutation_oddCharCompanionUniPoly hp hp2 c hq, fun t ↦ ⟨c t, ?_, fun x' hx' ↦ ?_⟩⟩
  · dsimp only; rw [eval_oddCharCompanionUniPoly, hβ_eq t]
  · set t' := c.symm x'; have hx'_eq : x' = c t' := (c.apply_symm_apply x').symm
    rw [hx'_eq, eval_oddCharCompanionUniPoly, ← hβ_eq t'] at hx'; by_contra hne
    exact (isPPTuple_iff_ne.mp (bivariateLPPEquivPPTuple c f).2) t' t
      (fun ht ↦ hne (by rw [hx'_eq, ht])) (c t') hx'

/-- Companion construction theorem: for any reduced bivariate LPP `f` whose tuple satisfies
`β_t = a ^ k * b ^ (i * p + j)` at `t = ((i + j * k) % p) * p + j * p ^ 2 + k`, the LPP
`companionPoly c (oddCharCompanionUniPoly hp c hq) f hh` is an orthogonal companion of `f`. -/
theorem isOrthogonalPair_oddCharCompanionUniPoly {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3)
    {f : ReducedBivariateLPP F}
    (htup : ∀ i j k : Fin p,
      (bivariateLPPEquivPPTuple c f).1 ((finCongr hq).symm (oddCharTupleEquiv hp (i, j, k))) =
        oddCharA (c.symm.trans (finCongr hq)) ^ k.1 *
          oddCharB (c.symm.trans (finCongr hq)) ^ (i.1 * p + j.1)) :
    IsOrthogonalPair f.1 (companionPoly c (oddCharCompanionUniPoly hp c hq) f
      (isPermutation_oddCharCompanionUniPoly hp hp2 c hq)).1 :=
  companion_of_simpleIntersectLPP c ⟨oddCharGroup (c.symm.trans (finCongr hq)), by
    rw [← range_oddCharPPTupleFun hp c hq]; ext g
    simp [oddChar_tupleFun_eq_of_htup hp c hq htup]⟩
    (simpleIntersectLPP_oddCharCompanionUniPoly hp hp2 c hq htup)

/-- Specialization of `simpleIntersectLPP_oddCharCompanionUniPoly` to `oddCharPGP hp c hq`. -/
theorem simpleIntersectLPP_oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    SimpleIntersectLPP c (oddCharCompanionUniPoly hp c hq) (oddCharPGP hp c hq) :=
  simpleIntersectLPP_oddCharCompanionUniPoly hp hp2 c hq fun i j k ↦ by
    rw [bivariateLPPEquivPPTuple_oddCharPGP, oddCharPPTupleFun_tuple_apply]

/-- Specialization of `isOrthogonalPair_oddCharCompanionUniPoly` to `oddCharPGP hp c hq`. -/
theorem isOrthogonalPair_oddCharPGP {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ 3) :
    IsOrthogonalPair (oddCharPGP hp c hq).1 (companionPoly c (oddCharCompanionUniPoly hp c hq)
      (oddCharPGP hp c hq) (isPermutation_oddCharCompanionUniPoly hp hp2 c hq)).1 :=
  isOrthogonalPair_oddCharCompanionUniPoly hp hp2 c hq fun i j k ↦ by
    rw [bivariateLPPEquivPPTuple_oddCharPGP, oddCharPPTupleFun_tuple_apply]

end CompanionConstruction

/-! ### Section 4 Normalizer, Centralizer, and Enumeration for `oddCharGroup` -/

section NormalizerAndEnumeration

/-- The normalizer fiber `N(i₁, j₁, i₂, j₂)` of permutations conjugating `(a, b)` to
`(b ^ j₁ * a ^ i₁, b ^ j₂ * a ^ i₂)`. -/
def oddCharNormalizerPiece {p : ℕ} {F : Type*} (e : F ≃ Fin (p ^ 3))
    (i₁ : Fin p) (j₁ : Fin (p ^ 2)) (i₂ : Fin p) (j₂ : Fin (p ^ 2)) : Set (Equiv.Perm F) :=
  normalizerPiece (oddCharA e) (oddCharB e)
    (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1)

/-- Definitional unfolding of `oddCharNormalizerPiece`. -/
lemma oddCharNormalizerPiece_def {p : ℕ} {F : Type*} (e : F ≃ Fin (p ^ 3))
    (i₁ : Fin p) (j₁ : Fin (p ^ 2)) (i₂ : Fin p) (j₂ : Fin (p ^ 2)) :
    oddCharNormalizerPiece e i₁ j₁ i₂ j₂ = normalizerPiece (oddCharA e) (oddCharB e)
      (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) := rfl

/-- Membership characterization for `oddCharNormalizerPiece`. -/
@[simp, grind =]
lemma mem_oddCharNormalizerPiece_iff {p : ℕ} {F : Type*} {e : F ≃ Fin (p ^ 3)}
    {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)} {h : Equiv.Perm F} :
    h ∈ oddCharNormalizerPiece e i₁ j₁ i₂ j₂ ↔
      h * oddCharA e * h⁻¹ = oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1 ∧
        h * oddCharB e * h⁻¹ = oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1 := Iff.rfl

private lemma oddCharGroup_transitive {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (x₀ y : F) : ∃ g ∈ oddCharGroup e, g x₀ = y := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm; let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype (oddCharGroup e) := Fintype.ofFinite (oddCharGroup e)
  let orbit : oddCharGroup e → F := fun g ↦ (g : Equiv.Perm F) x₀
  have hinj : Function.Injective orbit := fun g₁ g₂ h12 ↦ by_contra fun hne ↦
    oddCharGroup_fixedPointFree hp e ((oddCharGroup e).mul_mem ((oddCharGroup e).inv_mem g₁.2) g₂.2)
      (fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1))) x₀ (by
        change (g₁ : Equiv.Perm F).symm ((g₂ : Equiv.Perm F) x₀) = x₀
        rw [← show (g₁ : Equiv.Perm F) x₀ = (g₂ : Equiv.Perm F) x₀ from h12]
        exact (g₁ : Equiv.Perm F).symm_apply_apply x₀)
  obtain ⟨g, hg⟩ := ((Fintype.bijective_iff_injective_and_card orbit).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card, card_oddCharGroup hp e, ← Nat.card_eq_fintype_card,
      Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]⟩).2 y
  exact ⟨g.1, g.2, hg⟩

/-- Upper bound `Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) ≤ p ^ 3`. -/
theorem natCard_oddCharNormalizerPiece_le {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (i₁ : Fin p) (j₁ : Fin (p ^ 2)) (i₂ : Fin p) (j₂ : Fin (p ^ 2)) :
    Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) ≤ p ^ 3 := by
  let _ : Finite F := Finite.of_equiv _ e.symm
  let x₀ : F := e.symm ⟨0, pow_pos hp.pos 3⟩
  let ψ : oddCharNormalizerPiece e i₁ j₁ i₂ j₂ → F := fun h ↦ (h : Equiv.Perm F) x₀
  have hinj : Function.Injective ψ := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ h12; rw [mem_oddCharNormalizerPiece_iff] at hh₁ hh₂
    have hcomm : ∀ x y : Equiv.Perm F, h₁ * x * h₁⁻¹ = y → h₂ * x * h₂⁻¹ = y →
        x * (h₁⁻¹ * h₂) = h₁⁻¹ * h₂ * x := fun x y hx1 hx2 ↦ by
      calc x * (h₁⁻¹ * h₂) = h₁⁻¹ * (h₁ * x * h₁⁻¹) * h₂ := by group
        _ = _ := by rw [hx1, ← hx2]; group
    have hcent : h₁⁻¹ * h₂ ∈ Subgroup.centralizer (oddCharGroup e : Set (Equiv.Perm F)) := by
      rw [oddCharGroup_eq_closure, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
      rintro g (rfl | rfl) <;> first | exact hcomm _ _ hh₁.1 hh₂.1 | exact hcomm _ _ hh₁.2 hh₂.2
    have hfix0 : (h₁⁻¹ * h₂) x₀ = x₀ := by
      change h₁.symm (h₂ x₀) = x₀
      rw [← show h₁ x₀ = h₂ x₀ from h12]; exact h₁.symm_apply_apply x₀
    exact Subtype.ext (inv_mul_eq_one.mp (Equiv.Perm.ext fun y ↦ by
      obtain ⟨g, hg, rfl⟩ := oddCharGroup_transitive hp e x₀ y
      calc (h₁⁻¹ * h₂) (g x₀) = (g * (h₁⁻¹ * h₂)) x₀ := by
              change ((h₁⁻¹ * h₂) * g) x₀ = _; rw [hcent g hg]
        _ = g x₀ := by change g ((h₁⁻¹ * h₂) x₀) = _; rw [hfix0]))
  exact (Nat.card_le_card_of_injective ψ hinj).trans_eq
    (by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin])

/-! #### Algebraic normal-form and central-power toolkit in `oddCharGroup` -/

section GroupToolkit

private lemma oddCharB_pow_p_comm_a {p : ℕ} {F : Type*} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    Commute (oddCharB e ^ p) (oddCharA e) := by
  rw [← oddCharA_pow_eq_oddCharB_pow hp e]; exact Commute.pow_left rfl p

private lemma oddCharB_pow_p_orderOf {p : ℕ} {F : Type*} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    orderOf (oddCharB e ^ p) = p := by
  have hfin := orderOf_pos_iff.mp (by rw [orderOf_oddCharB hp e]; exact pow_pos hp.pos 2)
  rw [hfin.orderOf_pow, orderOf_oddCharB hp e, sq, Nat.gcd_eq_right (dvd_mul_left p p),
    Nat.mul_div_right _ hp.pos]

private lemma oddCharB_pow_p_pow_p {p : ℕ} {F : Type*} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    (oddCharB e ^ p) ^ p = 1 := by
  rw [← pow_mul, ← sq, ← orderOf_oddCharB hp e, pow_orderOf_eq_one]

private lemma oddCharB_pow_p_zpow_eq_one_iff {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (k : ℤ) : (oddCharB e ^ p) ^ k = 1 ↔ (k : ZMod p) = 0 := by
  rw [← orderOf_dvd_iff_zpow_eq_one, oddCharB_pow_p_orderOf hp e, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma oddCharB_mul_oddCharA {p : ℕ} {F : Type*} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    oddCharB e * oddCharA e = (oddCharB e ^ p) * oddCharA e * oddCharB e := by
  have : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
  have hord : oddCharB e ^ p ^ 2 = 1 := by rw [← orderOf_oddCharB hp e]; exact pow_orderOf_eq_one _
  (conv_lhs => rw [← show oddCharB e ^ p * oddCharB e ^ (p ^ 2 - p + 1) = oddCharB e from by
    rw [← pow_add, show p + (p ^ 2 - p + 1) = p ^ 2 + 1 from by omega, pow_add, hord, one_mul,
      pow_one]])
  rw [mul_assoc, ← oddCharA_mul_oddCharB hp e, ← mul_assoc]

private lemma oddCharB_pow_mul_oddCharA_pow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (j i : ℕ) :
    oddCharB e ^ j * oddCharA e ^ i =
      (oddCharB e ^ p) ^ (i * j) * oddCharA e ^ i * oddCharB e ^ j := by
  have hstep : ∀ i' : ℕ, oddCharB e * oddCharA e ^ i' =
      (oddCharB e ^ p) ^ i' * oddCharA e ^ i' * oddCharB e := fun i' ↦ by
    induction i' with
    | zero => simp
    | succ i' ih =>
      calc oddCharB e * oddCharA e ^ (i' + 1) = (oddCharB e ^ p) ^ i' *
            (oddCharA e ^ i' * oddCharB e ^ p) * (oddCharA e * oddCharB e) := by
            rw [pow_succ, ← mul_assoc, ih, mul_assoc, oddCharB_mul_oddCharA hp e]
            simp only [mul_assoc]
        _ = _ := by rw [((oddCharB_pow_p_comm_a hp e).pow_right i').symm]
                    simp only [mul_assoc, pow_succ]
  induction j with
  | zero => simp
  | succ j ih =>
    calc oddCharB e ^ (j + 1) * oddCharA e ^ i
        = (oddCharB e ^ j * (oddCharB e ^ p) ^ i) * (oddCharA e ^ i * oddCharB e) := by
            rw [pow_succ, mul_assoc, hstep i]; simp only [mul_assoc]
      _ = (oddCharB e ^ p) ^ i * (oddCharB e ^ j * oddCharA e ^ i) * oddCharB e := by
            rw [((Commute.pow_left rfl p).pow_pow i j).symm]; simp only [mul_assoc]
      _ = _ := by
            rw [ih, show i * (j + 1) = i + i * j from by ring, pow_add, pow_succ]
            simp only [mul_assoc]

private lemma oddCharA_pow_mul_oddCharB_pow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (i j : ℕ) :
    oddCharA e ^ i * oddCharB e ^ j =
      (oddCharB e ^ p) ^ (-((i * j : ℕ) : ℤ)) * oddCharB e ^ j * oddCharA e ^ i := by
  calc oddCharA e ^ i * oddCharB e ^ j
      = ((oddCharB e ^ p) ^ (-((i * j : ℕ) : ℤ)) * (oddCharB e ^ p) ^ ((i * j : ℕ) : ℤ)) *
          (oddCharA e ^ i * oddCharB e ^ j) := by
          rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    _ = (oddCharB e ^ p) ^ (-((i * j : ℕ) : ℤ)) *
          ((oddCharB e ^ p) ^ (i * j) * oddCharA e ^ i * oddCharB e ^ j) := by
          rw [zpow_natCast]; simp only [mul_assoc]
    _ = _ := by rw [← oddCharB_pow_mul_oddCharA_pow hp e j i, mul_assoc]

private lemma oddCharB_pow_mul_oddCharA_pow_pow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (j i n : ℕ) :
    (oddCharB e ^ j * oddCharA e ^ i) ^ n =
      (oddCharB e ^ p) ^ (-((n * (n - 1) / 2 * i * j : ℕ) : ℤ)) *
        oddCharB e ^ (n * j) * oddCharA e ^ (n * i) := by
  have tri_succ : ∀ m : ℕ, m * (m - 1) / 2 + m = (m + 1) * m / 2 := fun m ↦ by
    rcases m with _ | m; · simp
    · rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) from by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm_b := ((Commute.pow_left (Commute.refl (oddCharB e)) p).zpow_left
      (-((n * i * j : ℕ) : ℤ))).pow_right (n * j)
    calc (oddCharB e ^ j * oddCharA e ^ i) ^ (n + 1)
        = (oddCharB e ^ p) ^ (-((n * (n - 1) / 2 * i * j : ℕ) : ℤ)) *
            (oddCharB e ^ (n * j) * (oddCharB e ^ p) ^ (-((n * i * j : ℕ) : ℤ))) *
            (oddCharB e ^ j * (oddCharA e ^ (n * i) * oddCharA e ^ i)) := by
            rw [pow_succ, ih, mul_assoc _ (oddCharA e ^ (n * i)),
              ← mul_assoc (oddCharA e ^ (n * i)), oddCharA_pow_mul_oddCharB_pow hp e (n * i) j]
            simp only [mul_assoc]
      _ = _ := by
            rw [hcomm_b.symm, ← mul_assoc,
              ← mul_assoc _ ((oddCharB e ^ p) ^ (-((n * i * j : ℕ) : ℤ))), ← zpow_add,
              mul_assoc _ (oddCharB e ^ (n * j)), ← pow_add, ← pow_add,
              show n * j + j = (n + 1) * j from by ring, show n * i + i = (n + 1) * i from by ring,
              Nat.add_sub_cancel,
              show -((n * (n - 1) / 2 * i * j : ℕ) : ℤ) + -((n * i * j : ℕ) : ℤ) =
                  -(((n + 1) * n / 2 * i * j : ℕ) : ℤ) from by
                rw [← neg_add, ← Nat.cast_add]; congr 2; rw [← tri_succ n]; ring]

private lemma oddCharB_pow_mul_oddCharA_pow_prime_pow {p : ℕ} {F : Type*}
    (hp : p.Prime) (hp2 : p ≠ 2) (e : F ≃ Fin (p ^ 3)) (j i : ℕ) :
    (oddCharB e ^ j * oddCharA e ^ i) ^ p = (oddCharB e ^ p) ^ (j + i) := by
  rw [oddCharB_pow_mul_oddCharA_pow_pow hp e j i p]
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have htri : p * (p - 1) / 2 = p * m := by
    rw [show p - 1 = 2 * m from by omega, show p * (2 * m) = (p * m) * 2 from by ring,
      Nat.mul_div_cancel _ (by omega : 0 < 2)]
  have hzp : (oddCharB e ^ p) ^ (-((p * (p - 1) / 2 * i * j : ℕ) : ℤ)) = 1 := by
    rw [htri, oddCharB_pow_p_zpow_eq_one_iff hp e]; push_cast; simp [CharP.cast_eq_zero]
  rw [hzp, one_mul, pow_mul, pow_mul, oddCharA_pow_eq_oddCharB_pow hp e, ← pow_add]

private lemma zmod_proj_eq_of_b_pow_mul_a_pow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) {J₁ I₁ J₂ I₂ : ℕ}
    (h : oddCharB e ^ J₁ * oddCharA e ^ I₁ = oddCharB e ^ J₂ * oddCharA e ^ I₂) :
    (J₁ : ZMod p) = (J₂ : ZMod p) ∧ (I₁ : ZMod p) = (I₂ : ZMod p) := by
  have hp_pos := hp.pos
  have ha : oddCharA e = permCongrFinEquiv e (oddCharAFin p) := rfl
  have hb : oddCharB e = permCongrFinEquiv e (oddCharBFin p) := rfl
  have hfin : oddCharBFin p ^ J₁ * oddCharAFin p ^ I₁ =
      oddCharBFin p ^ J₂ * oddCharAFin p ^ I₂ := (permCongrFinEquiv e).injective (by
    simpa only [ha, hb, map_mul, map_pow] using h)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) ↦ (σ ⟨0, pow_pos hp.pos 3⟩).1) hfin
  have eval0 : ∀ J I : ℕ,
      ((oddCharBFin p ^ J * oddCharAFin p ^ I) ⟨0, pow_pos hp.pos 3⟩).1 / p ^ 2 = J % p ∧
      ((oddCharBFin p ^ J * oddCharAFin p ^ I) ⟨0, pow_pos hp.pos 3⟩).1 % p = I % p := by
    intro J I
    have haI : oddCharAFin p ^ I = oddCharBFin p ^ ((I / p) * p) * oddCharAFin p ^ (I % p) := by
      conv_lhs => rw [← Nat.div_add_mod' I p]
      rw [pow_add, mul_comm (I / p) p, pow_mul, oddCharAFin_pow_eq_bFin_pow hp, ← pow_mul, mul_comm]
    rw [haI, ← mul_assoc, ← pow_add, Equiv.Perm.mul_apply]
    have hlt2 : I % p < p ^ 2 := lt_of_lt_of_le (Nat.mod_lt _ hp_pos) (by nlinarith)
    have ha_mod : ((oddCharAFin p ^ (I % p)) ⟨0, pow_pos hp.pos 3⟩).1 = I % p := by
      rw [oddCharAFin_pow_apply hp]; simp only [Nat.zero_div, zero_mul, Nat.zero_mod, zero_add]
      exact Nat.mod_eq_of_lt hlt2
    rw [oddCharBFin_pow_triple hp, ha_mod, Nat.div_eq_of_lt hlt2,
      Nat.div_eq_of_lt (Nat.mod_lt _ hp_pos), Nat.zero_mod, zero_add, zero_add, Nat.mod_mod,
      Nat.add_mul_mod_self_right]
    have hex := triple_extract hp (J % p)
      (((J + I / p * p) * (I % p) + (J + I / p * p) / p) % p) (I % p)
      (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
    exact ⟨hex.1, hex.2.2⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨(ZMod.natCast_eq_natCast_iff J₁ J₂ p).mpr
      (show J₁ % p = J₂ % p by rw [← (eval0 J₁ I₁).1, ← (eval0 J₂ I₂).1, h0]),
    (ZMod.natCast_eq_natCast_iff I₁ I₂ p).mpr
      (show I₁ % p = I₂ % p by rw [← (eval0 J₁ I₁).2, ← (eval0 J₂ I₂).2, h0])⟩

private lemma oddCharB_pow_mul_oddCharA_pow_zpow {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) (j₁ i₁ j₂ i₂ : ℕ) :
    (oddCharB e ^ j₂ * oddCharA e ^ i₂) * (oddCharB e ^ j₁ * oddCharA e ^ i₁) =
      (oddCharB e ^ p) ^ (-((i₂ * j₁ : ℕ) : ℤ)) *
        oddCharB e ^ (j₁ + j₂) * oddCharA e ^ (i₁ + i₂) := by
  have hcomm_b := ((Commute.pow_left (Commute.refl (oddCharB e)) p).zpow_left
    (-((i₂ * j₁ : ℕ) : ℤ))).pow_right j₂
  calc (oddCharB e ^ j₂ * oddCharA e ^ i₂) * (oddCharB e ^ j₁ * oddCharA e ^ i₁)
      = (oddCharB e ^ j₂ * (oddCharB e ^ p) ^ (-((i₂ * j₁ : ℕ) : ℤ))) * oddCharB e ^ j₁ *
          (oddCharA e ^ i₂ * oddCharA e ^ i₁) := by
          rw [mul_assoc _ (oddCharA e ^ i₂), ← mul_assoc (oddCharA e ^ i₂),
            oddCharA_pow_mul_oddCharB_pow hp e i₂ j₁]; simp only [mul_assoc]
    _ = _ := by rw [hcomm_b.symm, mul_assoc _ (oddCharB e ^ j₂), ← pow_add, ← pow_add,
                    add_comm j₂ j₁, add_comm i₂ i₁]

private lemma oddChar_ab_pair_props {p : ℕ} {F : Type*} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : F ≃ Fin (p ^ 3)) {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)}
    (hi_mod : (i₂.1 + 1) % p = i₁.1 % p) (hj_mod : j₂.1 % p = (j₁.1 + 1) % p) :
    let α := oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1
    let β := oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1
    α ^ p = β ^ p ∧ α ^ (p ^ 2) = 1 ∧ β ^ (p ^ 2) = 1 ∧
      ((j₁.1 : ZMod p) + i₁.1 = (j₂.1 : ZMod p) + i₂.1) ∧ β * α = β ^ p * α * β := by
  have : Fact p.Prime := ⟨hp⟩
  have hi1 : (i₂.1 : ZMod p) + 1 = (i₁.1 : ZMod p) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (i₂.1 + 1) i₁.1 p).mpr hi_mod
  have hj1 : (j₂.1 : ZMod p) = (j₁.1 : ZMod p) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff j₂.1 (j₁.1 + 1) p).mpr hj_mod
  have hsum_zmod : (j₁.1 : ZMod p) + i₁.1 = (j₂.1 : ZMod p) + i₂.1 := by
    linear_combination -(hi1 + hj1)
  have hα_p := oddCharB_pow_mul_oddCharA_pow_prime_pow hp hp2 e j₁.1 i₁.1
  have hβ_p := oddCharB_pow_mul_oddCharA_pow_prime_pow hp hp2 e j₂.1 i₂.1
  have hαp_eq_βp : (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) ^ p =
      (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) ^ p := by
    have hz1 : (oddCharB e ^ p) ^ (((j₁.1 + i₁.1 : ℕ) : ℤ) - ((j₂.1 + i₂.1 : ℕ) : ℤ)) = 1 := by
      rw [oddCharB_pow_p_zpow_eq_one_iff hp e]; push_cast; exact sub_eq_zero.mpr hsum_zmod
    rw [hα_p, hβ_p, ← zpow_natCast (oddCharB e ^ p), ← zpow_natCast (oddCharB e ^ p),
      ← one_mul ((oddCharB e ^ p) ^ ((j₂.1 + i₂.1 : ℕ) : ℤ)), ← hz1, ← zpow_add, sub_add_cancel]
  have hpow_p2 : ∀ c : ℕ, ((oddCharB e ^ p) ^ c) ^ p = 1 := fun c ↦ by
    rw [← pow_mul, mul_comm c p, pow_mul, oddCharB_pow_p_pow_p hp e, one_pow]
  have hβα_rel : (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) * (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) =
      (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) ^ p * (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) *
        (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) := by
    have hz1 : (oddCharB e ^ p) ^ ((((j₂.1 + i₂.1 : ℕ) : ℤ) - ((i₁.1 * j₂.1 : ℕ) : ℤ)) -
        (-((i₂.1 * j₁.1 : ℕ) : ℤ))) = 1 := by
      rw [oddCharB_pow_p_zpow_eq_one_iff hp e]; push_cast; rw [← hi1, hj1]; ring
    calc _ = (oddCharB e ^ p) ^ (-((i₂.1 * j₁.1 : ℕ) : ℤ)) *
            oddCharB e ^ (j₁.1 + j₂.1) * oddCharA e ^ (i₁.1 + i₂.1) :=
            oddCharB_pow_mul_oddCharA_pow_zpow hp e j₁.1 i₁.1 j₂.1 i₂.1
      _ = (oddCharB e ^ p) ^ (((j₂.1 + i₂.1 : ℕ) : ℤ) - ((i₁.1 * j₂.1 : ℕ) : ℤ)) *
            oddCharB e ^ (j₁.1 + j₂.1) * oddCharA e ^ (i₁.1 + i₂.1) := by
          rw [← one_mul ((oddCharB e ^ p) ^ (-((i₂.1 * j₁.1 : ℕ) : ℤ))), ← hz1, ← zpow_add,
            sub_add_cancel]
      _ = (oddCharB e ^ p) ^ ((j₂.1 + i₂.1 : ℕ) : ℤ) *
            ((oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) *
              (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1)) := by
          rw [oddCharB_pow_mul_oddCharA_pow_zpow hp e j₂.1 i₂.1 j₁.1 i₁.1, sub_eq_add_neg, zpow_add,
            add_comm j₂.1 j₁.1, add_comm i₂.1 i₁.1]; simp only [mul_assoc]
      _ = _ := by rw [zpow_natCast, ← hβ_p]; simp only [mul_assoc]
  have hsq : ∀ x : Equiv.Perm F, x ^ (p ^ 2) = (x ^ p) ^ p := fun x ↦ by rw [← pow_mul, sq]
  exact ⟨hαp_eq_βp, by rw [hsq, hα_p]; exact hpow_p2 _,
    by rw [hsq, hβ_p]; exact hpow_p2 _, hsum_zmod, hβα_rel⟩

end GroupToolkit

/-! #### `Atleast_lemma_T31` and normalizer/centralizer/enumeration theorems -/

private lemma oddCharNormalizerPiece_nonempty_mp {p : ℕ} {F : Type*}
    (hp : p.Prime) (hp2 : p ≠ 2) (e : F ≃ Fin (p ^ 3))
    {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)}
    (hne : (oddCharNormalizerPiece e i₁ j₁ i₂ j₂).Nonempty) :
    (j₁.1 + i₁.1) % p ≠ 0 ∧ (j₂.1 + i₂.1) % p ≠ 0 ∧
      (i₂.1 + 1) % p = i₁.1 % p ∧ j₂.1 % p = (j₁.1 + 1) % p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hh⟩ := hne; rw [mem_oddCharNormalizerPiece_iff] at hh
  have hord : ∀ x y : Equiv.Perm F, h * x * h⁻¹ = y → orderOf x = p ^ 2 → orderOf y = p ^ 2 :=
    fun x y hx hox ↦ by rw [← hx, show h * x * h⁻¹ = MulAut.conj h x from rfl,
      (MulAut.conj h).orderOf_eq, hox]
  have hα_p := oddCharB_pow_mul_oddCharA_pow_prime_pow hp hp2 e j₁.1 i₁.1
  have hβ_p := oddCharB_pow_mul_oddCharA_pow_prime_pow hp hp2 e j₂.1 i₂.1
  have hnz_of : ∀ (γ : Equiv.Perm F) (c : ℕ), orderOf γ = p ^ 2 →
      γ ^ p = (oddCharB e ^ p) ^ c → c % p ≠ 0 := fun γ c hγo hγ h0 ↦ by
    have h1 : γ ^ p = 1 := by
      rw [hγ, ← orderOf_dvd_iff_pow_eq_one, oddCharB_pow_p_orderOf hp e]
      exact Nat.dvd_of_mod_eq_zero h0
    have := Nat.le_of_dvd hp.pos (hγo ▸ orderOf_dvd_iff_pow_eq_one.mpr h1); nlinarith [hp.one_lt]
  have hnz1 := hnz_of _ (j₁.1 + i₁.1) (hord _ _ hh.1 (orderOf_oddCharA hp e)) hα_p
  have hnz2 := hnz_of _ (j₂.1 + i₂.1) (hord _ _ hh.2 (orderOf_oddCharB hp e)) hβ_p
  have hαp_eq_βp : (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) ^ p =
      (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) ^ p := by
    calc (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) ^ p
        = MulAut.conj h (oddCharA e ^ p) := by rw [← hh.1, map_pow]; rfl
      _ = _ := by rw [oddCharA_pow_eq_oddCharB_pow hp e, map_pow, ← hh.2]; rfl
  have hsum_zmod : (j₁.1 : ZMod p) + i₁.1 = (j₂.1 : ZMod p) + i₂.1 := by
    have hz1 : (oddCharB e ^ p) ^ (((j₁.1 + i₁.1 : ℕ) : ℤ) - ((j₂.1 + i₂.1 : ℕ) : ℤ)) = 1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, ← hα_p, ← hβ_p,
        hαp_eq_βp, mul_inv_cancel]
    rw [oddCharB_pow_p_zpow_eq_one_iff hp e] at hz1; push_cast at hz1; exact sub_eq_zero.mp hz1
  have hconj_rel : (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) *
      (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) = (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) ^ p *
        (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) * (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) := by
    have h1 : (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) * (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) =
        MulAut.conj h (oddCharB e * oddCharA e) := by rw [map_mul, ← hh.1, ← hh.2]; rfl
    rw [h1, oddCharB_mul_oddCharA hp e, map_mul, map_mul, map_pow, ← hh.1, ← hh.2]; rfl
  have hcomb : (oddCharB e ^ p) ^ (-((i₂.1 * j₁.1 : ℕ) : ℤ)) * oddCharB e ^ (j₁.1 + j₂.1) *
        oddCharA e ^ (i₁.1 + i₂.1) =
      (oddCharB e ^ p) ^ (((j₂.1 + i₂.1 : ℕ) : ℤ) - ((i₁.1 * j₂.1 : ℕ) : ℤ)) *
        oddCharB e ^ (j₁.1 + j₂.1) * oddCharA e ^ (i₁.1 + i₂.1) := by
    rw [← oddCharB_pow_mul_oddCharA_pow_zpow hp e j₁.1 i₁.1 j₂.1 i₂.1, hconj_rel, mul_assoc,
      oddCharB_pow_mul_oddCharA_pow_zpow hp e j₂.1 i₂.1 j₁.1 i₁.1, hβ_p,
      ← zpow_natCast (oddCharB e ^ p), sub_eq_add_neg, zpow_add, add_comm j₂.1 j₁.1,
      add_comm i₂.1 i₁.1]; simp only [mul_assoc]
  have hz_diff : (oddCharB e ^ p) ^ (((j₂.1 + i₂.1 : ℕ) : ℤ) - ((i₁.1 * j₂.1 : ℕ) : ℤ) +
      ((i₂.1 * j₁.1 : ℕ) : ℤ)) = 1 := by
    rw [zpow_add, ← mul_right_cancel (mul_right_cancel hcomb), zpow_neg, inv_mul_cancel]
  rw [oddCharB_pow_p_zpow_eq_one_iff hp e] at hz_diff; push_cast at hz_diff
  have hsum_mod : (j₂.1 : ZMod p) + i₂.1 ≠ 0 := fun h0 ↦ hnz2 <| Nat.dvd_iff_mod_eq_zero.mp
    ((ZMod.natCast_eq_zero_iff (j₂.1 + i₂.1) p).mp (by push_cast; exact h0))
  have hr_eq : (i₁.1 : ZMod p) - i₂.1 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    have : (j₁.1 : ZMod p) = (j₂.1 : ZMod p) + i₂.1 - i₁.1 := by linear_combination hsum_zmod
    rw [this] at hz_diff; linear_combination -hz_diff)).resolve_right hsum_mod
  have hj_eq : (j₂.1 : ZMod p) - j₁.1 = 1 := by linear_combination -hsum_zmod + hr_eq
  exact ⟨hnz1, hnz2,
    (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; linear_combination -hr_eq),
    (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; linear_combination hj_eq)⟩

private lemma oddCharNormalizerPiece_converse_inj {p : ℕ} {F : Type*}
    (hp : p.Prime) (hp2 : p ≠ 2) (e : F ≃ Fin (p ^ 3))
    {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)}
    (hnz1 : (j₁.1 + i₁.1) % p ≠ 0)
    (hi_mod : (i₂.1 + 1) % p = i₁.1 % p) (hj_mod : j₂.1 % p = (j₁.1 + 1) % p) :
    Function.Injective (fun uv : Fin p × Fin (p ^ 2) ↦
      (oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1) ^ uv.2.1 *
        (oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1) ^ uv.1.1) := by
  have : Fact p.Prime := ⟨hp⟩
  set α := oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1; set β := oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1
  rcases oddChar_ab_pair_props hp hp2 e hi_mod hj_mod with ⟨_, hα_p2, _, hsum_zmod, _⟩
  have hnz1_zmod : (j₁.1 : ZMod p) + i₁.1 ≠ 0 := fun h0 ↦ hnz1 <| Nat.dvd_iff_mod_eq_zero.mp
    ((ZMod.natCast_eq_zero_iff (j₁.1 + i₁.1) p).mp (by push_cast; exact h0))
  have hα_p_ne : α ^ p ≠ 1 := fun h1 ↦ by
    dsimp only [α] at h1
    rw [oddCharB_pow_mul_oddCharA_pow_prime_pow hp hp2 e j₁.1 i₁.1,
      ← orderOf_dvd_iff_pow_eq_one, oddCharB_pow_p_orderOf hp e] at h1
    exact hnz1 (Nat.mod_eq_zero_of_dvd h1)
  have hord_α : orderOf α = p ^ 2 :=
    orderOf_eq_prime_pow (n := 1) (by simpa using hα_p_ne) (by simpa using hα_p2)
  have hexp_nat : ∀ j i n : ℕ, ∃ c : ℕ, (oddCharB e ^ j * oddCharA e ^ i) ^ n =
      oddCharB e ^ (n * j + p * c) * oddCharA e ^ (n * i) := fun j i n ↦ by
    rw [oddCharB_pow_mul_oddCharA_pow_pow hp e j i n]
    set t := ((n * (n - 1) / 2 * i * j : ℕ) : ℤ)
    have hrem : (0 : ℤ) ≤ (-t) % p := Int.emod_nonneg (-t) (Int.natCast_ne_zero.mpr hp.ne_zero)
    refine ⟨((-t) % p).toNat, ?_⟩
    rw [show (oddCharB e ^ p) ^ (-t) = oddCharB e ^ (p * ((-t) % p).toNat) from by
      conv_lhs => rw [(Int.ediv_mul_add_emod (-t) p).symm, mul_comm ((-t) / p), zpow_add, zpow_mul]
      rw [zpow_natCast, oddCharB_pow_p_pow_p hp e, one_zpow, one_mul]
      (conv_lhs => rw [← Int.toNat_of_nonneg hrem, zpow_natCast, ← pow_mul]),
      ← pow_add, add_comm (p * ((-t) % p).toNat) (n * j)]
  have aux : ∀ (u₁ u₂ : Fin p) (v₁ v₂ : Fin (p ^ 2)), u₁.1 ≤ u₂.1 →
      α ^ v₁.1 * β ^ u₁.1 = α ^ v₂.1 * β ^ u₂.1 → (u₁, v₁) = (u₂, v₂) := fun u₁ u₂ v₁ v₂ hu h ↦ by
    set k := (p ^ 2 - v₂.1 + v₁.1) % p ^ 2; set m := u₂.1 - u₁.1
    have hα_k_eq_β_m : α ^ k = β ^ m := by
      have hα_inv : α ^ (p ^ 2 - v₂.1) = (α ^ v₂.1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel v₂.isLt.le, hα_p2])
      calc α ^ k = α ^ ((p ^ 2 - v₂.1 + v₁.1) % orderOf α) := by rw [hord_α]
        _ = (α ^ v₂.1)⁻¹ * (α ^ v₁.1 * β ^ u₁.1) * (β ^ u₁.1)⁻¹ := by
            rw [pow_mod_orderOf, pow_add, hα_inv]; group
        _ = β ^ m := by
            rw [h, ← Nat.sub_add_cancel hu, pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
              one_mul, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨c₁, hc₁⟩ := hexp_nat j₁.1 i₁.1 k; obtain ⟨c₂, hc₂⟩ := hexp_nat j₂.1 i₂.1 m
    obtain ⟨hJ, hI⟩ := zmod_proj_eq_of_b_pow_mul_a_pow hp e (hc₁.symm.trans (hα_k_eq_β_m.trans hc₂))
    push_cast at hJ hI; simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hJ
    have hk_eq_m : (k : ZMod p) = (m : ZMod p) := mul_right_cancel₀ hnz1_zmod (by
      linear_combination hJ + hI - (m : ZMod p) * hsum_zmod)
    rw [hk_eq_m] at hI
    have hi_diff : (i₁.1 : ZMod p) - i₂.1 = 1 := by
      have h1 := (ZMod.natCast_eq_natCast_iff (i₂.1 + 1) i₁.1 p).mpr hi_mod
      push_cast at h1; linear_combination -h1
    have hm0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff m p).mp <| by
      simpa [hi_diff] using (show (m : ZMod p) * ((i₁.1 : ZMod p) - i₂.1) = 0 from by
        linear_combination hI)) (by omega)
    have hu_eq : u₁ = u₂ := Fin.ext (by omega)
    subst hu_eq
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt (by
      rw [← hord_α, orderOf_dvd_iff_pow_eq_one, hα_k_eq_β_m, show m = 0 from hm0, pow_zero])
      (Nat.mod_lt _ (pow_pos hp.pos 2))
    have hv_eq : v₁ = v₂ := Fin.ext <| by
      rcases Nat.dvd_of_mod_eq_zero hk0 with ⟨q, hq⟩
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp only [zero_add, mul_one] at hq; omega
      · have : 2 * p ^ 2 ≤ p ^ 2 * (q + 1 + 1) := (by nlinarith); omega
    exact Prod.ext rfl hv_eq
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  rcases le_total u₁.1 u₂.1 with hle | hle
  · exact aux u₁ u₂ v₁ v₂ hle heq
  · exact (aux u₂ u₁ v₂ v₁ hle heq.symm).symm

private lemma oddCharBlockEquiv_oddCharAFin {p : ℕ} (hp : p.Prime) (t : Fin (p ^ 3)) :
    let uv := oddCharBlockEquiv hp t
    oddCharBlockEquiv hp (oddCharAFin p t) =
      (uv.1, ⟨(uv.2.1 + 1) % p ^ 2, Nat.mod_lt _ (pow_pos hp.pos 2)⟩) := by
  set uv := oddCharBlockEquiv hp t
  have ht_val : t.1 = uv.1.1 * p ^ 2 + uv.2.1 :=
    (congrArg Fin.val ((oddCharBlockEquiv hp).symm_apply_apply t)).symm
  apply (oddCharBlockEquiv hp).symm.injective; ext
  rw [Equiv.symm_apply_apply, oddCharAFin_apply_block hp t,
    show t.1 / p ^ 2 = uv.1.1 from by rw [ht_val, Nat.add_comm,
      Nat.add_mul_div_right _ _ (pow_pos hp.pos 2), Nat.div_eq_of_lt uv.2.isLt, zero_add],
    show t.1 % p ^ 2 = uv.2.1 from by
      rw [ht_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt uv.2.isLt]]
  rfl

private lemma oddCharBlockEquiv_oddCharBFin {p : ℕ} (hp : p.Prime) (t : Fin (p ^ 3)) :
    let uv := oddCharBlockEquiv hp t; let k := uv.2.1 % p
    oddCharBlockEquiv hp (oddCharBFin p t) = (⟨(uv.1.1 + 1) % p, Nat.mod_lt _ hp.pos⟩,
       ⟨(uv.2.1 + k * p + ((uv.1.1 + 1) / p) * p) % p ^ 2,
         Nat.mod_lt _ (pow_pos hp.pos 2)⟩) := by
  set u := (oddCharBlockEquiv hp t).1; set v := (oddCharBlockEquiv hp t).2; set k := v.1 % p
  have hv : v.1 = (v.1 / p) * p + k := (Nat.div_add_mod' v.1 p).symm
  have ht_val : t.1 = u.1 * p ^ 2 + (v.1 / p) * p + k := by
    have h' : t.1 = u.1 * p ^ 2 + v.1 :=
      (congrArg Fin.val ((oddCharBlockEquiv hp).symm_apply_apply t)).symm
    conv_lhs => rw [h', hv, ← add_assoc]
  have htr := triple_extract hp u.1 (v.1 / p) k
    (Nat.div_lt_of_lt_mul (by simpa [sq] using v.isLt)) (Nat.mod_lt _ hp.pos)
  rw [← ht_val] at htr
  have hbt_triple : (oddCharBFin p t).1 =
      ((u.1 + 1) % p) * p ^ 2 + ((v.1 / p + k + (u.1 + 1) / p) % p) * p + k := by
    simpa [htr.1, htr.2.1, htr.2.2] using oddCharBFin_pow_triple hp 1 t
  have hv'_mod : ((v.1 / p + k + (u.1 + 1) / p) % p) * p + k =
      (v.1 + k * p + ((u.1 + 1) / p) * p) % p ^ 2 := by
    have hsum : v.1 + k * p + ((u.1 + 1) / p) * p = (v.1 / p + k + (u.1 + 1) / p) * p + k := by
      (conv_lhs => rw [hv]); ring
    rw [hsum, decomp_mod_p2_digits hp _ _ (Nat.mod_lt _ hp.pos)]
  apply (oddCharBlockEquiv hp).symm.injective; ext
  rw [Equiv.symm_apply_apply, hbt_triple, add_assoc, hv'_mod]; rfl

private lemma oddCharNormalizerPiece_nonempty_mpr {p : ℕ} {F : Type*}
    (hp : p.Prime) (hp2 : p ≠ 2) (e : F ≃ Fin (p ^ 3))
    {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)}
    (hnz1 : (j₁.1 + i₁.1) % p ≠ 0)
    (hi_mod : (i₂.1 + 1) % p = i₁.1 % p) (hj_mod : j₂.1 % p = (j₁.1 + 1) % p) :
    ∀ x₀ : F, ∃ h ∈ oddCharNormalizerPiece e i₁ j₁ i₂ j₂,
      h (e.symm ⟨0, pow_pos hp.pos 3⟩) = x₀ := by
  set α := oddCharB e ^ j₁.1 * oddCharA e ^ i₁.1; set β := oddCharB e ^ j₂.1 * oddCharA e ^ i₂.1
  rcases oddChar_ab_pair_props hp hp2 e hi_mod hj_mod with ⟨hαp_eq_βp, hα_p2, hβ_p2, _, hβα_rel⟩
  have hcomm_βp_α : Commute (β ^ p) α := by
    rw [show β ^ p = α ^ p from hαp_eq_βp.symm]; exact Commute.pow_left rfl p
  have hβα_pow : ∀ v : ℕ, β * α ^ v = α ^ v * β ^ (v * p + 1) := fun v ↦ by
    induction v with
    | zero => simp
    | succ v ih =>
      calc β * α ^ (v + 1) = α ^ v * ((β ^ p) ^ v * (β * α)) := by
              rw [pow_succ, ← mul_assoc, ih, show β ^ (v * p + 1) = (β ^ p) ^ v * β from by
                rw [pow_succ, ← pow_mul, mul_comm v p]]; simp only [mul_assoc]
        _ = α ^ v * ((β ^ p) ^ v * α * (β ^ p * β)) := by
              rw [show β * α = β ^ p * α * β from hβα_rel, hcomm_βp_α.eq]; simp only [mul_assoc]
        _ = _ := by
              rw [← mul_assoc (α ^ v), (hcomm_βp_α.pow_left v).eq, ← mul_assoc (α ^ v),
                ← pow_succ, mul_assoc (α ^ (v + 1)),
                show (β ^ p) ^ v * (β ^ p * β) = β ^ ((v + 1) * p + 1) from by
                  rw [← mul_assoc, ← pow_succ, ← pow_mul, mul_comm p (v + 1), pow_succ]]
  have hinj_uv := oddCharNormalizerPiece_converse_inj hp hp2 e hnz1 hi_mod hj_mod
  intro x₀; let f_raw : Fin (p ^ 3) → F := fun t ↦
    let uv := oddCharBlockEquiv hp t; (α ^ uv.2.1 * β ^ uv.1.1) x₀
  have hmem : ∀ u : Fin p, ∀ v : Fin (p ^ 2), α ^ v.1 * β ^ u.1 ∈ oddCharGroup e := fun u v ↦
    (oddCharGroup e).mul_mem ((oddCharGroup e).pow_mem ((oddCharGroup e).mul_mem
      ((oddCharGroup e).pow_mem (oddCharB_mem_oddCharGroup e) j₁.1)
      ((oddCharGroup e).pow_mem (oddCharA_mem_oddCharGroup e) i₁.1)) v.1)
      ((oddCharGroup e).pow_mem ((oddCharGroup e).mul_mem
        ((oddCharGroup e).pow_mem (oddCharB_mem_oddCharGroup e) j₂.1)
        ((oddCharGroup e).pow_mem (oddCharA_mem_oddCharGroup e) i₂.1)) u.1)
  have hinj_raw : Function.Injective f_raw := fun t₁ t₂ h12 ↦ by
    let uv₁ := oddCharBlockEquiv hp t₁; let uv₂ := oddCharBlockEquiv hp t₂
    have hfix : ((α ^ uv₂.2.1 * β ^ uv₂.1.1)⁻¹ * (α ^ uv₁.2.1 * β ^ uv₁.1.1)) x₀ = x₀ := by
      change (α ^ uv₂.2.1 * β ^ uv₂.1.1).symm (f_raw t₁) = x₀
      rw [h12]; exact (α ^ uv₂.2.1 * β ^ uv₂.1.1).symm_apply_apply x₀
    refine (oddCharBlockEquiv hp).injective (hinj_uv (by_contra fun hne ↦ ?_))
    exact oddCharGroup_fixedPointFree hp e
      ((oddCharGroup e).mul_mem ((oddCharGroup e).inv_mem (hmem uv₂.1 uv₂.2)) (hmem uv₁.1 uv₁.2))
      (fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm) x₀ hfix
  let _ : Fintype F := Fintype.ofEquiv _ e.symm
  let g : Equiv.Perm F := e.trans (Equiv.ofBijective f_raw
    ((Fintype.bijective_iff_injective_and_card f_raw).mpr ⟨hinj_raw, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e]⟩))
  have hg_apply : ∀ t : Fin (p ^ 3), g (e.symm t) =
      (α ^ (oddCharBlockEquiv hp t).2.1 * β ^ (oddCharBlockEquiv hp t).1.1) x₀ := fun t ↦ by
    simp [g, f_raw]
  have hmod_α : ∀ n : ℕ, α ^ (n % p ^ 2) = α ^ n := fun n ↦ by
    conv_rhs => rw [(Nat.div_add_mod' n (p ^ 2)).symm, pow_add, mul_comm _ (p ^ 2),
      pow_mul, show α ^ (p ^ 2) = 1 from hα_p2, one_pow, one_mul]
  have hga : g * oddCharA e * g⁻¹ = α := by
    rw [mul_inv_eq_iff_eq_mul]; ext y; obtain ⟨t, rfl⟩ := e.symm.surjective y
    have ha : oddCharA e (e.symm t) = e.symm (oddCharAFin p t) := by
      change permCongrFinEquiv e (oddCharAFin p) (e.symm t) = _
      rw [permCongrFinEquiv_apply, Equiv.apply_symm_apply]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg_apply, ha, hg_apply,
      oddCharBlockEquiv_oddCharAFin hp t, hmod_α, pow_succ', mul_assoc, Equiv.Perm.mul_apply]
  have hgb : g * oddCharB e * g⁻¹ = β := by
    rw [mul_inv_eq_iff_eq_mul]; ext y; obtain ⟨t, rfl⟩ := e.symm.surjective y
    have hb : oddCharB e (e.symm t) = e.symm (oddCharBFin p t) := by
      change permCongrFinEquiv e (oddCharBFin p) (e.symm t) = _
      rw [permCongrFinEquiv_apply, Equiv.apply_symm_apply]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg_apply, hb, hg_apply,
      oddCharBlockEquiv_oddCharBFin hp t, hmod_α]
    set u := (oddCharBlockEquiv hp t).1; set v := (oddCharBlockEquiv hp t).2; set k := v.1 % p
    have hpow_β : β ^ (v.1 * p + 1) = β ^ (k * p + 1) := by
      rw [show v.1 * p + 1 = (v.1 / p) * p ^ 2 + (k * p + 1) from by
          (conv_lhs => rw [(Nat.div_add_mod' v.1 p).symm]); ring,
        pow_add, mul_comm (v.1 / p) (p ^ 2), pow_mul, show β ^ (p ^ 2) = 1 from hβ_p2,
        one_pow, one_mul]
    rw [show α ^ (v.1 + k * p + ((u.1 + 1) / p) * p) * β ^ ((u.1 + 1) % p) =
        β * (α ^ v.1 * β ^ u.1) from by
      calc _ = α ^ v.1 * (α ^ p) ^ (k + (u.1 + 1) / p) * β ^ ((u.1 + 1) % p) := by
              rw [pow_add, pow_add, mul_assoc (α ^ v.1), ← pow_add,
                show k * p + (u.1 + 1) / p * p = p * (k + (u.1 + 1) / p) from by ring, pow_mul,
                mul_assoc]
        _ = α ^ v.1 * ((β ^ p) ^ k * ((β ^ p) ^ ((u.1 + 1) / p) * β ^ ((u.1 + 1) % p))) := by
              rw [show α ^ p = β ^ p from hαp_eq_βp, pow_add]; simp only [mul_assoc]
        _ = α ^ v.1 * (β ^ (k * p + 1) * β ^ u.1) := by
              rw [← pow_mul, mul_comm p k, ← pow_mul, mul_comm p ((u.1 + 1) / p), ← pow_add,
                Nat.div_add_mod' (u.1 + 1) p, pow_succ' β u.1, ← mul_assoc (β ^ (k * p)),
                ← pow_succ]
        _ = _ := by rw [← hpow_β, ← mul_assoc, ← hβα_pow v.1, mul_assoc], Equiv.Perm.mul_apply]
  refine ⟨g, (mem_oddCharNormalizerPiece_iff).mpr ⟨hga, hgb⟩, ?_⟩
  have h0 : oddCharBlockEquiv hp ⟨0, pow_pos hp.pos 3⟩ =
      (⟨0, hp.pos⟩, ⟨0, pow_pos hp.pos 2⟩) :=
    Prod.ext (Fin.ext (Nat.zero_div _)) (Fin.ext (Nat.zero_mod _))
  rw [hg_apply, h0]; simp

/-- Nonemptiness of `oddCharNormalizerPiece e i₁ j₁ i₂ j₂` for an odd prime `p`. -/
theorem oddCharNormalizerPiece_nonempty_iff {p : ℕ} {F : Type*} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : F ≃ Fin (p ^ 3)) (i₁ : Fin p) (j₁ : Fin (p ^ 2)) (i₂ : Fin p) (j₂ : Fin (p ^ 2)) :
    (oddCharNormalizerPiece e i₁ j₁ i₂ j₂).Nonempty ↔
      (j₁.1 + i₁.1) % p ≠ 0 ∧ (j₂.1 + i₂.1) % p ≠ 0 ∧
        (i₂.1 + 1) % p = i₁.1 % p ∧ j₂.1 % p = (j₁.1 + 1) % p := by
  refine ⟨oddCharNormalizerPiece_nonempty_mp hp hp2 e, fun ⟨hnz1, _, hi_mod, hj_mod⟩ ↦ ?_⟩
  rcases oddCharNormalizerPiece_nonempty_mpr hp hp2 e hnz1 hi_mod hj_mod
    (e.symm ⟨0, pow_pos hp.pos 3⟩) with ⟨h, hh, _⟩
  exact ⟨h, hh⟩

/-- Exact cardinality of every nonempty normalizer fiber `oddCharNormalizerPiece e i₁ j₁ i₂ j₂`:
`|N(i₁, j₁, i₂, j₂)| = p ^ 3`. -/
theorem natCard_oddCharNormalizerPiece_eq {p : ℕ} {F : Type*} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : F ≃ Fin (p ^ 3)) {i₁ : Fin p} {j₁ : Fin (p ^ 2)} {i₂ : Fin p} {j₂ : Fin (p ^ 2)}
    (hnz1 : (j₁.1 + i₁.1) % p ≠ 0)
    (hi_mod : (i₂.1 + 1) % p = i₁.1 % p) (hj_mod : j₂.1 % p = (j₁.1 + 1) % p) :
    Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) = p ^ 3 := by
  let _ : Finite F := Finite.of_equiv _ e.symm
  apply le_antisymm (natCard_oddCharNormalizerPiece_le hp e i₁ j₁ i₂ j₂)
  let witness : F → oddCharNormalizerPiece e i₁ j₁ i₂ j₂ := fun x₀ ↦
    ⟨Classical.choose (oddCharNormalizerPiece_nonempty_mpr hp hp2 e hnz1 hi_mod hj_mod x₀),
      (Classical.choose_spec
        (oddCharNormalizerPiece_nonempty_mpr hp hp2 e hnz1 hi_mod hj_mod x₀)).1⟩
  have hinj : Function.Injective witness := fun x₁ x₂ h12 ↦
    (Classical.choose_spec (oddCharNormalizerPiece_nonempty_mpr hp hp2 e hnz1 hi_mod hj_mod x₁)).2
      |>.symm.trans <| (congrArg (fun σ : oddCharNormalizerPiece e i₁ j₁ i₂ j₂ ↦
        (σ : Equiv.Perm F) (e.symm ⟨0, pow_pos hp.pos 3⟩)) h12).trans
      (Classical.choose_spec (oddCharNormalizerPiece_nonempty_mpr hp hp2 e hnz1 hi_mod hj_mod x₂)).2
  calc p ^ 3 = Nat.card F := by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) :=
        Nat.card_le_card_of_injective witness hinj

private noncomputable def oddCharGroup_equiv_fin_prod {p : ℕ} {F : Type*} (hp : p.Prime)
    (e : F ≃ Fin (p ^ 3)) : Fin p × Fin (p ^ 2) ≃ oddCharGroup e := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm; let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype (oddCharGroup e) := Fintype.ofFinite (oddCharGroup e)
  let psi : Fin p × Fin (p ^ 2) → oddCharGroup e := fun ij ↦
    ⟨oddCharB e ^ ij.2.1 * oddCharA e ^ ij.1.1,
      (oddCharGroup e).mul_mem ((oddCharGroup e).pow_mem (oddCharB_mem_oddCharGroup e) ij.2.1)
        ((oddCharGroup e).pow_mem (oddCharA_mem_oddCharGroup e) ij.1.1)⟩
  have hsurj : Function.Surjective psi := fun ⟨g, hg⟩ ↦ by
    have hg_fin : (permCongrFinEquiv e).symm g ∈ oddCharGroupFin p := by
      rcases hg with ⟨g₀, hg₀, rfl⟩; simpa using hg₀
    obtain ⟨u, v, huv⟩ := (mem_oddCharGroupFin_iff hp).mp hg_fin
    refine ⟨(v, u), Subtype.ext ?_⟩
    have ha : oddCharA e = permCongrFinEquiv e (oddCharAFin p) := rfl
    have hb : oddCharB e = permCongrFinEquiv e (oddCharBFin p) := rfl
    simpa [psi, ha, hb, map_mul, map_pow] using (congrArg (permCongrFinEquiv e) huv).symm
  exact Equiv.ofBijective psi ((Fintype.bijective_iff_surjective_and_card psi).mpr ⟨hsurj, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_oddCharGroup hp e]; ring⟩)

private lemma card_filter_oddCharNormalizer_cond {p : ℕ} (hp : p.Prime) :
    (Finset.univ.filter (fun xy : (Fin p × Fin (p ^ 2)) × (Fin p × Fin (p ^ 2)) ↦
      (xy.1.2.1 + xy.1.1.1) % p ≠ 0 ∧ (xy.2.2.1 + xy.2.1.1) % p ≠ 0 ∧
        (xy.2.1.1 + 1) % p = xy.1.1.1 % p ∧ xy.2.2.1 % p = (xy.1.2.1 + 1) % p)).card =
      p ^ 4 - p ^ 3 := by
  let good1 := Finset.univ.filter (fun x : Fin p × Fin (p ^ 2) ↦ (x.2.1 + x.1.1) % p ≠ 0)
  let bad1 := Finset.univ.filter (fun x : Fin p × Fin (p ^ 2) ↦ (x.2.1 + x.1.1) % p = 0)
  have hbad1_card : bad1.card = p ^ 2 := by
    let eBad : bad1 ≃ Fin (p ^ 2) :=
      { toFun := fun x ↦ x.1.2
        invFun := fun j ↦ ⟨(⟨(p - j.1 % p) % p, Nat.mod_lt _ hp.pos⟩, j), by
          simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and]
          have := Nat.mod_lt j.1 hp.pos
          by_cases hj0 : j.1 % p = 0
          · rw [Nat.add_mod j.1]; simp [hj0]
          · rw [Nat.add_mod j.1, Nat.mod_eq_of_lt (by omega : p - j.1 % p < p),
              Nat.mod_eq_of_lt (by omega : p - j.1 % p < p),
              show j.1 % p + (p - j.1 % p) = p from by omega, Nat.mod_self]⟩
        left_inv := fun ⟨⟨i, j⟩, hx⟩ ↦ by
          simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and] at hx; ext <;> dsimp only
          have := Nat.mod_lt j.1 hp.pos
          have hx' : (j.1 % p + i.1) % p = 0 := by
            rwa [Nat.add_mod j.1, Nat.mod_eq_of_lt i.isLt] at hx
          by_cases hj0 : j.1 % p = 0
          · rw [hj0, Nat.sub_zero, Nat.mod_self]; rw [hj0, zero_add, Nat.mod_eq_of_lt i.isLt] at hx'
            exact hx'.symm
          · rcases Nat.dvd_of_mod_eq_zero hx' with ⟨q, hq⟩
            have hq1 : q = 1 := by
              rcases q with _ | _ | q <;> [ (simp at hq; omega); rfl; nlinarith [i.isLt] ]
            rw [hq1, mul_one] at hq; rw [Nat.mod_eq_of_lt (by omega : p - j.1 % p < p)]; omega
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eBad, Fintype.card_fin]
  have hgood1_card : good1.card = p ^ 3 - p ^ 2 := by
    have hsplit : good1.card + bad1.card = (Finset.univ : Finset (Fin p × Fin (p ^ 2))).card := by
      simpa [good1, bad1] using Finset.card_filter_add_card_filter_not
        (fun x : Fin p × Fin (p ^ 2) ↦ (x.2.1 + x.1.1) % p ≠ 0) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hbad1_card,
      show p * p ^ 2 = p ^ 3 from by ring] at hsplit; omega
  let P (x y : Fin p × Fin (p ^ 2)) : Prop :=
    (x.2.1 + x.1.1) % p ≠ 0 ∧ (y.2.1 + y.1.1) % p ≠ 0 ∧
      (y.1.1 + 1) % p = x.1.1 % p ∧ y.2.1 % p = (x.2.1 + 1) % p
  let goodAll := Finset.univ.filter
    (fun xy : (Fin p × Fin (p ^ 2)) × (Fin p × Fin (p ^ 2)) ↦ P xy.1 xy.2)
  have hi_prev : ∀ a : Fin p, ((a.1 + p - 1) % p + 1) % p = a.1 % p := fun a ↦ by
    by_cases ha : a.1 = 0
    · rw [ha, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p),
        show p - 1 + 1 = p from by omega, Nat.mod_self, Nat.zero_mod]
    · rw [show a.1 + p - 1 = (a.1 - 1) + p from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.1 - 1 < p), show a.1 - 1 + 1 = a.1 from by omega]
  have hi_succ : ∀ a b : Fin p, (b.1 + 1) % p = a.1 % p → (a.1 + p - 1) % p = b.1 := fun a b h ↦ by
    rw [Nat.mod_eq_of_lt a.isLt] at h
    by_cases hb : b.1 + 1 = p
    · rw [hb, Nat.mod_self] at h; rw [← h, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : b.1 + 1 < p)] at h
      rw [← h, show b.1 + 1 + p - 1 = b.1 + p from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
  let eAll : good1 × Fin p ≃ goodAll :=
    { toFun := fun ⟨⟨⟨i₁, j₁⟩, hi₁⟩, d⟩ ↦
        let i₂ : Fin p := ⟨(i₁.1 + p - 1) % p, Nat.mod_lt _ hp.pos⟩
        let j₂ : Fin (p ^ 2) := ⟨d.1 * p + (j₁.1 + 1) % p, by
          have := d.isLt; have := Nat.mod_lt (j₁.1 + 1) hp.pos; nlinarith⟩
        ⟨((i₁, j₁), (i₂, j₂)), by
          simp only [good1, goodAll, P, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ ⊢
          have hj_mod : j₂.1 % p = (j₁.1 + 1) % p := by
            dsimp only [j₂]; rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
          refine ⟨hi₁, fun h0 ↦ hi₁ ?_, hi_prev i₁, hj_mod⟩
          have : Fact p.Prime := ⟨hp⟩
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
          have h0z : ((j₂.1 + i₂.1 : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h0)
          have h1z := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hi_prev i₁)
          have h2z := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hj_mod
          push_cast at h0z h1z h2z ⊢; linear_combination h0z - h1z - h2z⟩
      invFun := fun ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hxy⟩ ↦
        have hP : P (i₁, j₁) (i₂, j₂) := by simpa [goodAll] using hxy
        ⟨⟨(i₁, j₁), by simpa [good1] using hP.1⟩,
          ⟨j₂.1 / p, Nat.div_lt_of_lt_mul (by simpa [sq] using j₂.isLt)⟩⟩
      left_inv := fun ⟨⟨⟨i₁, j₁⟩, _⟩, d⟩ ↦ by
        ext <;> dsimp only; rw [Nat.add_comm (d.1 * p), Nat.add_mul_div_right _ _ hp.pos,
          Nat.div_eq_of_lt (Nat.mod_lt _ hp.pos), zero_add]
      right_inv := fun ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hxy⟩ ↦ by
        have hP : P (i₁, j₁) (i₂, j₂) := by simpa [goodAll] using hxy
        ext <;> dsimp only
        · exact hi_succ i₁ i₂ hP.2.2.1
        · rw [← hP.2.2.2]; exact Nat.div_add_mod' j₂.1 p }
  rw [← Fintype.card_coe]; change Fintype.card goodAll = p ^ 4 - p ^ 3
  rw [← Fintype.card_congr eAll, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hgood1_card]
  have : p ^ 2 ≤ p ^ 3 := by nlinarith [hp.pos]
  have : p ^ 3 ≤ p ^ 4 := by nlinarith [hp.pos]
  zify [‹p ^ 2 ≤ p ^ 3›, ‹p ^ 3 ≤ p ^ 4›]; ring

/-- Exact cardinality of the normalizer of `oddCharGroup e` in `Equiv.Perm F`:
`|N_{S_q}(G)| = p ^ 3 * (p ^ 4 - p ^ 3)`. -/
theorem natCard_normalizer_oddCharGroup {p : ℕ} {F : Type*} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : F ≃ Fin (p ^ 3)) :
    Nat.card (Subgroup.normalizer (oddCharGroup e : Set (Equiv.Perm F))) =
      p ^ 3 * (p ^ 4 - p ^ 3) := by
  classical
  let _ : Fintype F := Fintype.ofEquiv _ e.symm; let _ : DecidableEq F := Classical.decEq F
  have hsum := card_normalizer_closure_pair (oddCharA e) (oddCharB e)
  rw [← oddCharGroup_eq_closure] at hsum
  let Gf := @Finset.filter (Equiv.Perm F) (· ∈ oddCharGroup e)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  let equivG : Fin p × Fin (p ^ 2) ≃ Gf :=
    (oddCharGroup_equiv_fin_prod hp e).trans (Equiv.subtypeEquivRight fun x ↦ by simp [Gf])
  let P (x y : Fin p × Fin (p ^ 2)) : Prop :=
    (x.2.1 + x.1.1) % p ≠ 0 ∧ (y.2.1 + y.1.1) % p ≠ 0 ∧
      (y.1.1 + 1) % p = x.1.1 % p ∧ y.2.1 % p = (x.2.1 + 1) % p
  have hpiece : ∀ x y : Fin p × Fin (p ^ 2),
      (normalizerPieceFinset (oddCharA e) (oddCharB e) (equivG x).1 (equivG y).1).card =
        if P x y then p ^ 3 else 0 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    have hset : (normalizerPieceFinset (oddCharA e) (oddCharB e)
          (equivG (i₁, j₁)).1 (equivG (i₂, j₂)).1 : Set (Equiv.Perm F)) =
        oddCharNormalizerPiece e i₁ j₁ i₂ j₂ := by rw [coe_normalizerPieceFinset]; rfl
    rw [show (normalizerPieceFinset (oddCharA e) (oddCharB e) (equivG (i₁, j₁)).1
        (equivG (i₂, j₂)).1).card = Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) from by
      rw [← Fintype.card_coe, ← hset, ← Nat.card_eq_fintype_card]; rfl]
    by_cases hP : P (i₁, j₁) (i₂, j₂)
    · rw [ite_eq_left hP]
      exact natCard_oddCharNormalizerPiece_eq hp hp2 e hP.1 hP.2.2.1 hP.2.2.2
    · have hempty : ¬ (oddCharNormalizerPiece e i₁ j₁ i₂ j₂).Nonempty := by
        rwa [oddCharNormalizerPiece_nonempty_iff hp hp2 e i₁ j₁ i₂ j₂]
      rw [ite_eq_right hP, Set.not_nonempty_iff_eq_empty.mp hempty]; simp
  rw [hsum, show (∑ x ∈ Gf, ∑ y ∈ Gf, (normalizerPieceFinset (oddCharA e) (oddCharB e) x y).card) =
      ∑ xy ∈ (Finset.univ : Finset ((Fin p × Fin (p ^ 2)) × (Fin p × Fin (p ^ 2)))),
        if P xy.1 xy.2 then p ^ 3 else 0 from by
    rw [← Finset.sum_coe_sort Gf, Fintype.sum_prod_type]
    calc ∑ x : Gf, ∑ y ∈ Gf, (normalizerPieceFinset (oddCharA e) (oddCharB e) x.1 y).card
        = ∑ x : Gf, ∑ y : Gf, (normalizerPieceFinset (oddCharA e) (oddCharB e) x.1 y.1).card :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.sum_coe_sort Gf _).symm
      _ = ∑ x : Fin p × Fin (p ^ 2), ∑ y : Gf,
            (normalizerPieceFinset (oddCharA e) (oddCharB e) (equivG x).1 y.1).card :=
            (Fintype.sum_equiv equivG _ _ fun _ ↦ rfl).symm
      _ = ∑ x : Fin p × Fin (p ^ 2), ∑ y : Fin p × Fin (p ^ 2),
            (normalizerPieceFinset (oddCharA e) (oddCharB e) (equivG x).1 (equivG y).1).card :=
            Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_equiv equivG _ _ fun _ ↦ rfl).symm
      _ = _ := Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpiece x y]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_comm, card_filter_oddCharNormalizer_cond hp]

/-- Same-form enumeration theorem: for any permutation group polynomial `f` whose associated
subgroup is `oddCharGroup e`, the number of permutation group polynomials of the same form as `f`
is `(p ^ 3)! ^ 2 / (p ^ 3 * (p ^ 4 - p ^ 3))`. -/
theorem natCard_sameForm_oddCharGroup {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (p ^ 3))
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = oddCharGroup e) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g} =
      (p ^ 3)! ^ 2 / (p ^ 3 * (p ^ 4 - p ^ 3)) := by
  classical
  have hcardF : Fintype.card F = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let S := {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ SameForm c f g}
  let Conj := {H : Subgroup (Equiv.Perm F) |
    ∃ σ : Equiv.Perm F, Subgroup.map (MulAut.conj σ).toMonoidHom (oddCharGroup e) = H}
  have hconj_prop : ∀ H ∈ Conj, Nat.card H = Fintype.card F ∧
      ∀ x ∈ H, x ≠ 1 → ∀ y : F, x y ≠ y := by
    rintro H ⟨σ, rfl⟩
    have hiso := (oddCharGroup e).equivMapOfInjective (MulAut.conj σ).toMonoidHom
      (MulAut.conj σ).injective
    refine ⟨by rw [← Nat.card_congr hiso.toEquiv, card_oddCharGroup hp e, hcardF], ?_⟩
    rintro x ⟨z, hz, rfl⟩ hx1 y hfix
    apply oddCharGroup_fixedPointFree hp e hz (fun hz1 ↦ hx1 (by simp [hz1])) (σ⁻¹ y)
    simpa [Equiv.Perm.inv_def] using congrArg (⇑σ⁻¹) (show σ (z (σ⁻¹ y)) = y from hfix)
  have hmem_conj : ∀ g, IsPermutationGroupPoly c g → SameForm c f g →
      associatedSubgroup c g ∈ Conj := fun g hg hsame ↦ by
    rw [sameForm_iff] at hsame; rcases hsame with ⟨iso⟩
    exact exists_conj_eq_of_mulEquiv_of_fixedPointFree
      (hsub ▸ natCard_associatedSubgroup c hf) (natCard_associatedSubgroup c hg)
      (hsub ▸ associatedSubgroup_fixedPointFree hf)
      (associatedSubgroup_fixedPointFree hg) ⟨(MulEquiv.subgroupCongr hsub.symm).trans iso⟩
  let eG : Fin (Fintype.card F) ≃ oddCharGroup e :=
    (finCongr hcardF).trans ((oddCharBlockEquiv hp).trans (oddCharGroup_equiv_fin_prod hp e))
  let conjIso (H : Conj) : oddCharGroup e ≃* H.1 :=
    ((oddCharGroup e).equivMapOfInjective (MulAut.conj (Classical.choose H.2)).toMonoidHom
      (MulAut.conj (Classical.choose H.2)).injective).trans
      (MulEquiv.subgroupCongr (Classical.choose_spec H.2))
  let baseEquiv (H : Conj) : Fin (Fintype.card F) ≃ H.1 := eG.trans (conjIso H).toEquiv
  let mkPPTup (H : Conj) (π : Equiv.Perm (Fin (Fintype.card F))) :
      {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
    let ψ := π.trans (baseEquiv H)
    ⟨fun i ↦ (ψ i : Equiv.Perm F), fun i j hij x ↦
      (hconj_prop H.1 H.2).2 _ (H.1.mul_mem (ψ i).2 (H.1.inv_mem (ψ j).2))
        (fun h1 ↦ hij (ψ.injective (Subtype.ext (mul_inv_eq_one.mp h1)))) x⟩
  have hmk_range : ∀ H π, Set.range (mkPPTup H π).1 = (H.1 : Set (Equiv.Perm F)) := fun H π ↦ by
    let ψ := π.trans (baseEquiv H); ext x; simp only [Set.mem_range, SetLike.mem_coe, mkPPTup]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ψ i).2, fun hx ↦ by
      obtain ⟨i, hi⟩ := ψ.surjective ⟨x, hx⟩; exact ⟨i, congrArg Subtype.val hi⟩⟩
  let toFun : S → Conj × Equiv.Perm (Fin (Fintype.card F)) := fun ⟨g, hg, hsame⟩ ↦
    let H : Conj := ⟨associatedSubgroup c g, hmem_conj g hg hsame⟩
    let tupMap : Fin (Fintype.card F) → H.1 := fun i ↦
      ⟨(bivariateLPPEquivPPTuple c g).1 i, (mem_associatedSubgroup_iff hg).mpr ⟨i, rfl⟩⟩
    have hbij := (Fintype.bijective_iff_injective_and_card tupMap).mpr
      ⟨fun _ _ h ↦ (bivariateLPPEquivPPTuple c g).2.injective (congrArg Subtype.val h),
        by rw [Fintype.card_fin, card_associatedSubgroup c hg]⟩
    ⟨H, (Equiv.ofBijective tupMap hbij).trans (baseEquiv H).symm⟩
  let invFun : Conj × Equiv.Perm (Fin (Fintype.card F)) → S := fun ⟨H, π⟩ ↦
    have hpgp := isPermutationGroupPoly_symm_of_eq c (mkPPTup H π) (hmk_range H π)
    ⟨(bivariateLPPEquivPPTuple c).symm (mkPPTup H π), hpgp.1, by
      rw [sameForm_iff]
      exact ⟨(MulEquiv.subgroupCongr hsub).trans
        ((conjIso H).trans (MulEquiv.subgroupCongr hpgp.2.symm))⟩⟩
  have hbase_symm : ∀ {H₁ H₂ : Conj}, H₁ = H₂ → ∀ x : H₁.1, ∀ y : H₂.1,
      (x : Equiv.Perm F) = (y : Equiv.Perm F) → (baseEquiv H₁).symm x = (baseEquiv H₂).symm y := by
    rintro H₁ H₂ rfl x y hxy; congr 1; exact Subtype.ext hxy
  have hEquiv : S ≃ Conj × Equiv.Perm (Fin (Fintype.card F)) :=
    { toFun := toFun, invFun := invFun
      left_inv := fun ⟨g, hg, hsame⟩ ↦ by
        ext1; apply (bivariateLPPEquivPPTuple c).injective; ext i x
        dsimp only [toFun, invFun, mkPPTup]; rw [Equiv.apply_symm_apply]; simp [Equiv.trans_apply]
      right_inv := fun ⟨H, π⟩ ↦ by
        have hg_sub : associatedSubgroup c (invFun (H, π)).1 = H.1 :=
          (isPermutationGroupPoly_symm_of_eq c (mkPPTup H π) (hmk_range H π)).2
        refine Prod.ext (Subtype.ext hg_sub) (Equiv.Perm.ext fun i ↦ ?_)
        have hval : (bivariateLPPEquivPPTuple c (invFun (H, π)).1).1 i =
            ((baseEquiv H (π i) : Equiv.Perm F)) := by
          dsimp only [invFun, mkPPTup]; rw [Equiv.apply_symm_apply]; rfl
        exact (hbase_symm (Subtype.ext hg_sub) _ (baseEquiv H (π i)) hval).trans
          ((baseEquiv H).symm_apply_apply (π i)) }
  rw [Nat.card_congr hEquiv, Nat.card_prod,
    card_conjugates_eq_factorial_div_normalizer (oddCharGroup e),
    natCard_normalizer_oddCharGroup hp hp2 e, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin, hcardF]
  have hdvd := card_normalizer_dvd_factorial (oddCharGroup e)
  rw [← Nat.card_eq_fintype_card, natCard_normalizer_oddCharGroup hp hp2 e,
    Nat.card_eq_fintype_card, hcardF] at hdvd
  rw [Nat.div_mul_right_comm hdvd, sq]

/-- Exact cardinality of the centralizer of `oddCharGroup e` in `Equiv.Perm F`:
`|C_{S_q}(G)| = p ^ 3`. -/
theorem natCard_centralizer_oddCharGroup {p : ℕ} {F : Type*} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : F ≃ Fin (p ^ 3)) :
    Nat.card (Subgroup.centralizer (oddCharGroup e : Set (Equiv.Perm F))) = p ^ 3 := by
  let i₁ : Fin p := ⟨1, hp.one_lt⟩; let j₁ : Fin (p ^ 2) := ⟨0, pow_pos hp.pos 2⟩
  let i₂ : Fin p := ⟨0, hp.pos⟩; let j₂ : Fin (p ^ 2) := ⟨1, by nlinarith [hp.one_lt]⟩
  have hcent : (Subgroup.centralizer (oddCharGroup e : Set (Equiv.Perm F)) : Set (Equiv.Perm F)) =
      oddCharNormalizerPiece e i₁ j₁ i₂ j₂ := by
    rw [oddCharGroup_eq_closure, centralizer_closure_pair_eq_normalizerPiece]
    simp [oddCharNormalizerPiece_def, i₁, j₁, i₂, j₂]
  rw [show Nat.card (Subgroup.centralizer (oddCharGroup e : Set (Equiv.Perm F))) =
      Nat.card (oddCharNormalizerPiece e i₁ j₁ i₂ j₂) from by rw [← hcent]; rfl]
  refine natCard_oddCharNormalizerPiece_eq hp hp2 e ?_ ?_ ?_ <;>
    simp [i₁, j₁, i₂, j₂, Nat.mod_eq_of_lt hp.one_lt]

/-- Equivalence-class enumeration: `(p ^ 3)!` PGPs are equivalent to `f`. -/
theorem natCard_equiv_oddCharGroup {p : ℕ} {F : Type*} [Field F] [Fintype F]
    (hp : p.Prime) (hp2 : p ≠ 2) (c : Fin (Fintype.card F) ≃ F) (e : F ≃ Fin (p ^ 3))
    {f : ReducedBivariateLPP F} (hf : IsPermutationGroupPoly c f)
    (hsub : associatedSubgroup c f = oddCharGroup e) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      (p ^ 3)! := by
  rw [natCard_equivPGP c hf, hsub, natCard_centralizer_oddCharGroup hp hp2 e,
    show Fintype.card F = p ^ 3 from by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin],
    Nat.mul_div_right _ (pow_pos hp.pos 3)]

end NormalizerAndEnumeration

end Papers.arxiv_2608_28118
