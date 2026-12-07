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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.NoncommProd
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Odd-characteristic permutation group construction (Section 3)

This module formalizes the odd-characteristic subgroup construction of Section 3 in Hasan, Kaur,
and Kumar, *Enumeration of certain permutation group polynomials* (`arXiv:2608.28118`).

## Main declarations

- `oddCharAFin`: the permutation $a$ on $\mathrm{Fin}(p^3)$ cycling each block of size $p^2$.
- `oddCharBkFin`: the cycle $b_k$ on residue class $k \pmod p$ inside $\mathrm{Fin}(p^3)$.
- `oddCharBFin`: the product $b = \prod_{k=0}^{p-1} b_k^{1+kp}$.
- `oddCharAFin_mul_bFin`, `oddCharAFin_mul_bFin_pow_succ`: the commutation relations
  $ab = b^{p^2-p+1}a$ and $ab^{p+1} = ba$.
- `oddCharAFin_pow_eq_bFin_pow`: the $p$-th power relation $a^p = b^p$.
- `oddCharGroupFin`: the subgroup $\langle a, b \rangle \le \mathfrak{S}_{p^3}$ of order $p^3$
  with every non-identity element fixed-point-free.
- `oddCharA`, `oddCharBk`, `oddCharB`, `oddCharGroup`, and the transported relations, order,
  fixed-point-free property, non-commutativity (`not_isMulCommutative_oddCharGroup`), and
  characteristic obstruction (`prime_cube_ne_two_pow`) over any finite field $F$ with $|F| = p^3$.

## Source correspondence

- `oddCharAFin`, `oddCharBkFin`, `oddCharBFin`, `oddCharAFin_mul_bFin`: Lemma `RR1`
  (Equations `\eqref{e21}` and `\eqref{e22}`).
- `oddCharAFin_pow_eq_bFin_pow`: Lemma `RR2`.
- `oddCharGroupFin`, `card_oddCharGroupFin`, `oddCharGroupFin_fixedPointFree`: Theorem `T31`.
- `not_isMulCommutative_oddCharGroup`, `prime_cube_ne_two_pow`: non-abelian and
  odd-characteristic ingredients of the Section 3 inequivalence proposition.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

section FinConstruction

variable {p : ℕ}

/-! ### Auxiliary coordinate decompositions on `Fin (p ^ 3)` -/

/-- Positivity of `p ^ 2` for a prime `p`. -/
lemma pow_two_pos_of_prime (hp : p.Prime) : 0 < p ^ 2 :=
  pow_pos hp.pos 2

/-- Positivity of `p ^ 3` for a prime `p`. -/
lemma pow_three_pos_of_prime (hp : p.Prime) : 0 < p ^ 3 :=
  pow_pos hp.pos 3

private lemma div_p2_mul_p2_add_mod (q t : ℕ) : (t / q ^ 2) * q ^ 2 + t % q ^ 2 = t := by
  simpa [Nat.mul_comm] using Nat.div_add_mod' t (q ^ 2)

private lemma decomp_p3_of_nat (t : ℕ) :
    (t / p ^ 2) * p ^ 2 + ((t / p) % p) * p + t % p = t := by
  have h1 : t / p ^ 2 = (t / p) / p := by rw [Nat.div_div_eq_div_mul, sq]
  have h2 : (t / p ^ 2) * p ^ 2 + ((t / p) % p) * p = (t / p) * p := by
    rw [h1]
    calc ((t / p) / p) * p ^ 2 + ((t / p) % p) * p
        = (((t / p) / p) * p + (t / p) % p) * p := by ring
      _ = (t / p) * p := by rw [Nat.div_add_mod']
  rw [h2]
  exact Nat.div_add_mod' t p

/-- Coordinates `(r, s)` in `Fin p × Fin (p ^ 2)` representing `r * p ^ 2 + s` in `Fin (p ^ 3)`. -/
def oddCharBlockEquiv (hp : p.Prime) : Fin (p ^ 3) ≃ Fin p × Fin (p ^ 2) where
  toFun t :=
    ⟨⟨t.1 / p ^ 2, Nat.div_lt_of_lt_mul (by
      calc t.1 < p ^ 3 := t.isLt
        _ = p ^ 2 * p := by ring)⟩,
     ⟨t.1 % p ^ 2, Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩⟩
  invFun rs :=
    ⟨rs.1.1 * p ^ 2 + rs.2.1, by
      have hr : rs.1.1 + 1 ≤ p := rs.1.isLt
      calc rs.1.1 * p ^ 2 + rs.2.1
          < rs.1.1 * p ^ 2 + p ^ 2 := Nat.add_lt_add_left rs.2.isLt _
        _ = (rs.1.1 + 1) * p ^ 2 := by ring
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hr
        _ = p ^ 3 := by ring⟩
  left_inv t := by
    ext
    dsimp only
    exact div_p2_mul_p2_add_mod p t.1
  right_inv rs := by
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_two_pos_of_prime hp),
        Nat.div_eq_of_lt rs.2.isLt, zero_add]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rs.2.isLt]

/-- Coordinates `(j, k)` in `Fin (p ^ 2) × Fin p` representing `(j % p) * p ^ 2 + (j / p) * p + k`
in `Fin (p ^ 3)`. Adding `1` to `j` modulo `p ^ 2` corresponds precisely to the `p ^ 2`-cycle
`oddCharBkFin p k`. -/
def oddCharCycleEquiv (hp : p.Prime) : Fin (p ^ 3) ≃ Fin (p ^ 2) × Fin p where
  toFun t :=
    let r := t.1 / p ^ 2
    let s := (t.1 / p) % p
    ⟨⟨s * p + r, by
      have hr : r < p := Nat.div_lt_of_lt_mul (by
        calc t.1 < p ^ 3 := t.isLt
          _ = p ^ 2 * p := by ring)
      have hs : s < p := Nat.mod_lt _ hp.pos
      calc s * p + r < s * p + p := Nat.add_lt_add_left hr _
        _ = (s + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right _ hs
        _ = p ^ 2 := (sq p).symm⟩,
     ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩⟩
  invFun jk :=
    let r := jk.1.1 % p
    let s := jk.1.1 / p
    ⟨r * p ^ 2 + s * p + jk.2.1, by
      have hr : r < p := Nat.mod_lt _ hp.pos
      have hs : s < p := Nat.div_lt_of_lt_mul (by simpa [sq] using jk.1.isLt)
      calc r * p ^ 2 + s * p + jk.2.1
          < r * p ^ 2 + s * p + p := Nat.add_lt_add_left jk.2.isLt _
        _ = r * p ^ 2 + (s + 1) * p := by ring
        _ ≤ r * p ^ 2 + p * p := Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
        _ = (r + 1) * p ^ 2 := by ring
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hr
        _ = p ^ 3 := by ring⟩
  left_inv t := by
    ext
    dsimp only
    have hp_pos := hp.pos
    have hr : t.1 / p ^ 2 < p := Nat.div_lt_of_lt_mul (by
      calc t.1 < p ^ 3 := t.isLt
        _ = p ^ 2 * p := by ring)
    have h1 : (((t.1 / p) % p) * p + t.1 / p ^ 2) % p = t.1 / p ^ 2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have h2 : (((t.1 / p) % p) * p + t.1 / p ^ 2) / p = (t.1 / p) % p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hr, zero_add]
    rw [h1, h2]
    exact decomp_p3_of_nat t.1
  right_inv jk := by
    rcases jk with ⟨j, k⟩
    ext <;> dsimp only
    · have hp2 := pow_two_pos_of_prime hp
      have hp_pos := hp.pos
      have hk : (j.1 / p) * p + k.1 < p ^ 2 := by
        have hs : j.1 / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using j.isLt)
        calc (j.1 / p) * p + k.1 < (j.1 / p) * p + p := Nat.add_lt_add_left k.isLt _
          _ = (j.1 / p + 1) * p := by ring
          _ ≤ p * p := Nat.mul_le_mul_right _ hs
          _ = p ^ 2 := (sq p).symm
      have hdiv2 : ((j.1 % p) * p ^ 2 + (j.1 / p) * p + k.1) / p ^ 2 = j.1 % p := by
        rw [add_assoc, Nat.add_comm ((j.1 % p) * p ^ 2), Nat.add_mul_div_right _ _ hp2,
          Nat.div_eq_of_lt hk, zero_add]
      have hdiv1 : ((j.1 % p) * p ^ 2 + (j.1 / p) * p + k.1) / p = (j.1 % p) * p + j.1 / p := by
        have h : (j.1 % p) * p ^ 2 + (j.1 / p) * p + k.1 = ((j.1 % p) * p + j.1 / p) * p + k.1 := by
          ring
        rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt k.isLt, zero_add]
      have hs : j.1 / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using j.isLt)
      rw [hdiv2, hdiv1, Nat.add_comm ((j.1 % p) * p), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hs]
      simpa [Nat.mul_comm] using Nat.div_add_mod' j.1 p
    · have h : (j.1 % p) * p ^ 2 + (j.1 / p) * p + k.1 = ((j.1 % p) * p + j.1 / p) * p + k.1 := by
        ring
      rw [h, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]

@[simp]
private lemma oddCharCycleEquiv_symm_val (hp : p.Prime) (j : Fin (p ^ 2)) (k : Fin p) :
    ((oddCharCycleEquiv hp).symm (j, k)).1 = (j.1 % p) * p ^ 2 + (j.1 / p) * p + k.1 := rfl

@[simp]
private lemma oddCharCycleEquiv_fst_val (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharCycleEquiv hp t).1.1 = (t.1 / p) % p * p + t.1 / p ^ 2 := rfl

@[simp]
private lemma oddCharCycleEquiv_snd_val (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharCycleEquiv hp t).2.1 = t.1 % p := rfl

/-! ### The permutation `a` (`oddCharAFin`) -/

/-- For a prime `p`, the permutation on `Fin (p ^ 3)` cycling each block
`{r * p ^ 2, ..., r * p ^ 2 + p ^ 2 - 1}` (`0 ≤ r < p`) of length `p ^ 2` by adding `1` modulo
`p ^ 2` within the block (via `oddCharBlockEquiv`). Defaults to `1` when `¬ p.Prime`. -/
def oddCharAFin (p : ℕ) : Equiv.Perm (Fin (p ^ 3)) :=
  if hp : p.Prime then
    have : NeZero (p ^ 2) := ⟨(pow_two_pos_of_prime hp).ne'⟩
    let e := oddCharBlockEquiv hp
    let step : Fin p × Fin (p ^ 2) ≃ Fin p × Fin (p ^ 2) :=
      Equiv.prodCongr (Equiv.refl (Fin p)) (Equiv.addRight (1 : Fin (p ^ 2)))
    e.trans (step.trans e.symm)
  else 1

/-- Block-coordinate formula for `oddCharAFin p t`. -/
lemma oddCharAFin_apply_block (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharAFin p t).1 = (t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + 1) % p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨(pow_two_pos_of_prime hp).ne'⟩
  have hdef : oddCharAFin p t = (oddCharBlockEquiv hp).symm
      ((oddCharBlockEquiv hp t).1, (oddCharBlockEquiv hp t).2 + 1) := by
    rw [oddCharAFin, dite_eq_left hp]
    rfl
  rw [hdef]
  dsimp only [oddCharBlockEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 1
  have hlt : 1 < p ^ 2 := by
    have : 1 < p := hp.one_lt
    nlinarith
  simp [Fin.val_add, Nat.mod_eq_of_lt hlt]

lemma oddCharAFin_apply (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharAFin p t).1 =
      if (t.1 + 1) % p ^ 2 = 0 then t.1 + 1 - p ^ 2 else t.1 + 1 := by
  rw [oddCharAFin_apply_block hp t]
  have hp2 := pow_two_pos_of_prime hp
  have hdiv : t.1 = (t.1 / p ^ 2) * p ^ 2 + t.1 % p ^ 2 := (div_p2_mul_p2_add_mod p t.1).symm
  have hmod : (t.1 + 1) % p ^ 2 = (t.1 % p ^ 2 + 1) % p ^ 2 := by
    conv_lhs => rw [hdiv, add_assoc]
    rw [Nat.mul_add_mod_self_right]
  rw [hmod]
  have hrem : t.1 % p ^ 2 < p ^ 2 := Nat.mod_lt _ hp2
  split_ifs with h0
  · have hsum : t.1 % p ^ 2 + 1 = p ^ 2 := by
      by_contra hne
      have hlt : t.1 % p ^ 2 + 1 < p ^ 2 := lt_of_le_of_ne hrem hne
      rw [Nat.mod_eq_of_lt hlt] at h0
      exact absurd h0 (Nat.succ_ne_zero _)
    rw [h0, add_zero]
    have ht_eq : t.1 + 1 = (t.1 / p ^ 2) * p ^ 2 + p ^ 2 := by
      calc t.1 + 1 = (t.1 / p ^ 2) * p ^ 2 + t.1 % p ^ 2 + 1 := by rw [div_p2_mul_p2_add_mod]
        _ = (t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + 1) := by ring
        _ = (t.1 / p ^ 2) * p ^ 2 + p ^ 2 := by rw [hsum]
    rw [ht_eq, Nat.add_sub_cancel]
  · have hlt : t.1 % p ^ 2 + 1 < p ^ 2 := by
      by_contra hge
      have hsum : t.1 % p ^ 2 + 1 = p ^ 2 := by omega
      rw [hsum, Nat.mod_self] at h0
      exact h0 rfl
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma oddCharAFin_pow_apply (hp : p.Prime) (d : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharAFin p ^ d) t).1 = (t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + d) % p ^ 2 := by
  have hp2 := pow_two_pos_of_prime hp
  induction d with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp2)]
    exact (div_p2_mul_p2_add_mod p t.1).symm
  | succ d ih =>
    rw [pow_succ' (oddCharAFin p) d, Equiv.Perm.mul_apply, oddCharAFin_apply_block hp, ih]
    have hmod_lt : (t.1 % p ^ 2 + d) % p ^ 2 < p ^ 2 := Nat.mod_lt _ hp2
    have hdiv : ((t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + d) % p ^ 2) / p ^ 2 = t.1 / p ^ 2 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp2, Nat.div_eq_of_lt hmod_lt, zero_add]
    have hrem : ((t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + d) % p ^ 2) % p ^ 2 =
        (t.1 % p ^ 2 + d) % p ^ 2 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
    rw [hdiv, hrem, Nat.mod_add_mod, add_assoc]

/-- The order of `oddCharAFin p` is `p ^ 2`. -/
lemma orderOf_oddCharAFin (hp : p.Prime) : orderOf (oddCharAFin p) = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime_pow (n := 1) ?_ ?_
  · rw [pow_one]
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) =>
      (σ ⟨0, pow_three_pos_of_prime hp⟩).1) h
    rw [oddCharAFin_pow_apply hp] at h0
    simp only [Equiv.Perm.one_apply, Nat.zero_div, zero_mul, Nat.zero_mod, zero_add] at h0
    have hp2 : p < p ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_left hp.pos hp.one_lt
    rw [Nat.mod_eq_of_lt hp2] at h0
    exact hp.ne_zero h0
  · rw [show 1 + 1 = 2 by rfl]
    ext t
    rw [oddCharAFin_pow_apply hp, Equiv.Perm.one_apply]
    have hp2 := pow_two_pos_of_prime hp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp2)]
    exact div_p2_mul_p2_add_mod p t.1

/-! ### The permutations `b_k` (`oddCharBkFin`) -/

/-- For a prime `p` and `k : Fin p`, the `p ^ 2`-cycle on `Fin (p ^ 3)` fixing elements `t` with
`t % p ≠ k` and incrementing `j = ((t / p) % p) * p + t / p ^ 2` by `1` modulo `p ^ 2` (via
`oddCharCycleEquiv`) when `t % p = k`. Defaults to `1` when `¬ p.Prime`. -/
def oddCharBkFin (p : ℕ) (k : Fin p) : Equiv.Perm (Fin (p ^ 3)) :=
  if hp : p.Prime then
    have : NeZero (p ^ 2) := ⟨(pow_two_pos_of_prime hp).ne'⟩
    let e := oddCharCycleEquiv hp
    let step : Fin (p ^ 2) × Fin p ≃ Fin (p ^ 2) × Fin p :=
      { toFun := fun ⟨j, m⟩ => if m = k then ⟨j + 1, m⟩ else ⟨j, m⟩
        invFun := fun ⟨j, m⟩ => if m = k then ⟨j - 1, m⟩ else ⟨j, m⟩
        left_inv := fun ⟨j, m⟩ => by
          dsimp only
          split_ifs with hm <;> simp
        right_inv := fun ⟨j, m⟩ => by
          dsimp only
          split_ifs with hm <;> simp }
    e.trans (step.trans e.symm)
  else 1

private lemma oddCharBkFin_eq_trans (hp : p.Prime) (k : Fin p) (t : Fin (p ^ 3)) :
    oddCharBkFin p k t = (oddCharCycleEquiv hp).symm
      (if (oddCharCycleEquiv hp t).2 = k then
        ⟨⟨((oddCharCycleEquiv hp t).1.1 + 1) % p ^ 2, Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩,
         (oddCharCycleEquiv hp t).2⟩
       else oddCharCycleEquiv hp t) := by
  have : NeZero (p ^ 2) := ⟨(pow_two_pos_of_prime hp).ne'⟩
  have hdef : oddCharBkFin p k t = (oddCharCycleEquiv hp).symm
      (if (oddCharCycleEquiv hp t).2 = k then
        ((oddCharCycleEquiv hp t).1 + 1, (oddCharCycleEquiv hp t).2)
       else ((oddCharCycleEquiv hp t).1, (oddCharCycleEquiv hp t).2)) := by
    rw [oddCharBkFin, dite_eq_left hp]
    rfl
  rw [hdef]
  congr 1
  split_ifs with h
  · ext
    · have hlt : 1 < p ^ 2 := by
        have : 1 < p := hp.one_lt
        nlinarith
      simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
    · rfl
  · rfl

/-- `oddCharBkFin p k` fixes elements whose remainder mod `p` differs from `k`. -/
lemma oddCharBkFin_apply_of_ne (hp : p.Prime) (k : Fin p) (t : Fin (p ^ 3))
    (ht : t.1 % p ≠ k.1) : oddCharBkFin p k t = t := by
  rw [oddCharBkFin_eq_trans hp k t]
  have hne : (oddCharCycleEquiv hp t).2 ≠ k := by
    intro h
    exact ht (congrArg Fin.val h)
  rw [ite_eq_right hne, Equiv.symm_apply_apply]

/-- Iterates of `oddCharBkFin p k` fix elements with remainder mod `p` distinct from `k`. -/
lemma oddCharBkFin_pow_apply_of_ne (hp : p.Prime) (k : Fin p) (d : ℕ) (t : Fin (p ^ 3))
    (ht : t.1 % p ≠ k.1) : (oddCharBkFin p k ^ d) t = t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' (oddCharBkFin p k) d, Equiv.Perm.mul_apply, ih,
      oddCharBkFin_apply_of_ne hp k t ht]

/-- `oddCharBkFin p k` preserves residue class modulo `p`. -/
lemma oddCharBkFin_mod_p (hp : p.Prime) (k : Fin p) (t : Fin (p ^ 3)) :
    (oddCharBkFin p k t).1 % p = t.1 % p := by
  rw [oddCharBkFin_eq_trans hp k t]
  split_ifs with h
  · rw [oddCharCycleEquiv_symm_val]
    have hmul : (((((oddCharCycleEquiv hp t).1.1 + 1) % p ^ 2 % p) * p ^ 2 +
        ((oddCharCycleEquiv hp t).1.1 + 1) % p ^ 2 / p * p + (oddCharCycleEquiv hp t).2.1)) =
      ((((oddCharCycleEquiv hp t).1.1 + 1) % p ^ 2 % p) * p +
        ((oddCharCycleEquiv hp t).1.1 + 1) % p ^ 2 / p) * p + t.1 % p := by
      simp only [oddCharCycleEquiv_snd_val]; ring
    rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)]
  · rw [Equiv.symm_apply_apply]

/-- Iterates of `oddCharBkFin p k` preserve residue class modulo `p`. -/
lemma oddCharBkFin_pow_mod_p (hp : p.Prime) (k : Fin p) (d : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharBkFin p k ^ d) t).1 % p = t.1 % p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' (oddCharBkFin p k) d, Equiv.Perm.mul_apply, oddCharBkFin_mod_p hp, ih]

private lemma oddCharCycleEquiv_add_apply (hp : p.Prime) (k : Fin p) (d : ℕ) (t : Fin (p ^ 3))
    (ht : t.1 % p = k.1) :
    ((oddCharBkFin p k ^ d) t) = (oddCharCycleEquiv hp).symm
      ⟨⟨((oddCharCycleEquiv hp t).1.1 + d) % p ^ 2, Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩,
       k⟩ := by
  have hp2 := pow_two_pos_of_prime hp
  have h2 : (oddCharCycleEquiv hp t).2 = k := Fin.ext ht
  induction d with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    have hpair : (⟨⟨(oddCharCycleEquiv hp t).1.1 % p ^ 2, Nat.mod_lt _ hp2⟩, k⟩ :
        Fin (p ^ 2) × Fin p) = oddCharCycleEquiv hp t := by
      ext
      · exact Nat.mod_eq_of_lt (oddCharCycleEquiv hp t).1.isLt
      · exact congrArg Fin.val h2.symm
    rw [hpair, Equiv.symm_apply_apply]
  | succ d ih =>
    rw [pow_succ' (oddCharBkFin p k) d, Equiv.Perm.mul_apply, ih, oddCharBkFin_eq_trans hp k]
    simp only [Equiv.apply_symm_apply, ite_true]
    congr 2
    ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]

lemma oddCharBkFin_apply (hp : p.Prime) (k : Fin p) (t : Fin (p ^ 3)) :
    (oddCharBkFin p k t).1 =
      if t.1 % p ≠ k.1 then t.1
      else if t.1 < p ^ 3 - p ^ 2 then t.1 + p ^ 2
      else if t.1 < p ^ 3 - p then t.1 + p ^ 2 + p - p ^ 3
      else t.1 + p - p ^ 3 := by
  have hp_pos := hp.pos
  have hp2 := pow_two_pos_of_prime hp
  split_ifs with hne h1 h2
  · rw [oddCharBkFin_apply_of_ne hp k t hne]
  · have ht : t.1 % p = k.1 := Classical.not_not.mp hne
    have hpow := oddCharCycleEquiv_add_apply hp k 1 t ht
    rw [pow_one] at hpow
    rw [hpow, oddCharCycleEquiv_symm_val, oddCharCycleEquiv_fst_val]
    have hp3_sub_p2 : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, show p ^ 2 * p = p ^ 3 from by ring]
    have hr_lt : t.1 / p ^ 2 < p - 1 := Nat.div_lt_of_lt_mul (by rwa [← hp3_sub_p2])
    have hs_lt : (t.1 / p) % p < p := Nat.mod_lt _ hp_pos
    have hj_lt : (t.1 / p) % p * p + t.1 / p ^ 2 + 1 < p ^ 2 := by
      have h1' : (t.1 / p) % p ≤ p - 1 := Nat.le_pred_of_lt hs_lt
      have h2' : t.1 / p ^ 2 + 1 ≤ p - 1 := hr_lt
      have hp2_eq : p ^ 2 = (p - 1) * p + p := by
        calc p ^ 2 = p * p := sq p
          _ = (p - 1 + 1) * p := by congr 1; omega
          _ = (p - 1) * p + p := by ring
      nlinarith
    have hmod_j : ((t.1 / p) % p * p + t.1 / p ^ 2 + 1) % p ^ 2 =
        (t.1 / p) % p * p + t.1 / p ^ 2 + 1 := Nat.mod_eq_of_lt hj_lt
    have hfin_j : (⟨((t.1 / p) % p * p + t.1 / p ^ 2 + 1) % p ^ 2,
        Nat.mod_lt _ hp2⟩ : Fin (p ^ 2)).1 = (t.1 / p) % p * p + (t.1 / p ^ 2 + 1) := by
      dsimp only
      rw [hmod_j, add_assoc]
    rw [hfin_j]
    have hrem : ((t.1 / p) % p * p + (t.1 / p ^ 2 + 1)) % p = t.1 / p ^ 2 + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : t.1 / p ^ 2 + 1 < p)]
    have hdiv : ((t.1 / p) % p * p + (t.1 / p ^ 2 + 1)) / p = (t.1 / p) % p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos,
        Nat.div_eq_of_lt (by omega : t.1 / p ^ 2 + 1 < p), zero_add]
    rw [hrem, hdiv]
    have hback := decomp_p3_of_nat (p := p) t.1
    rw [ht] at hback
    nlinarith
  · have ht : t.1 % p = k.1 := Classical.not_not.mp hne
    have hpow := oddCharCycleEquiv_add_apply hp k 1 t ht
    rw [pow_one] at hpow
    rw [hpow, oddCharCycleEquiv_symm_val, oddCharCycleEquiv_fst_val]
    have hge1 : (p - 1) * p ^ 2 ≤ t.1 := by
      have : p ^ 3 - p ^ 2 = (p - 1) * p ^ 2 := by
        rw [Nat.sub_mul, one_mul, show p * p ^ 2 = p ^ 3 from by ring]
      omega
    have hr_eq : t.1 / p ^ 2 = p - 1 := by
      have hle : p - 1 ≤ t.1 / p ^ 2 := (Nat.le_div_iff_mul_le hp2).mpr hge1
      have hlt : t.1 / p ^ 2 < p := Nat.div_lt_of_lt_mul (by
        calc t.1 < p ^ 3 := t.isLt
          _ = p ^ 2 * p := by ring)
      omega
    have hs_lt : (t.1 / p) % p < p - 1 := by
      have ht_mod : t.1 = (p - 1) * p ^ 2 + (t.1 % p ^ 2) := by
        have h := div_p2_mul_p2_add_mod p t.1
        rw [hr_eq] at h
        omega
      have hrem_lt : t.1 % p ^ 2 < (p - 1) * p := by
        have hp3 : p ^ 3 = (p - 1) * p ^ 2 + p ^ 2 := by
          calc p ^ 3 = p * p ^ 2 := by ring
            _ = ((p - 1) + 1) * p ^ 2 := by congr 1; omega
            _ = (p - 1) * p ^ 2 + p ^ 2 := by ring
        have hp2_p : p ^ 2 = (p - 1) * p + p := by
          calc p ^ 2 = p * p := sq p
            _ = ((p - 1) + 1) * p := by congr 1; omega
            _ = (p - 1) * p + p := by ring
        omega
      have hs_eq : (t.1 / p) % p = (t.1 % p ^ 2) / p := by
        have hdiv_t : t.1 / p = (p - 1) * p + (t.1 % p ^ 2) / p := by
          conv_lhs => rw [ht_mod]
          have hsq : (p - 1) * p ^ 2 = ((p - 1) * p) * p := by ring
          rw [hsq, Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.add_comm]
        rw [hdiv_t, Nat.add_comm ((p - 1) * p), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        exact Nat.div_lt_of_lt_mul (by
          calc t.1 % p ^ 2 < (p - 1) * p := hrem_lt
            _ ≤ p * p := Nat.mul_le_mul_right p (Nat.sub_le p 1))
      rw [hs_eq]
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj_lt : (t.1 / p) % p * p + t.1 / p ^ 2 + 1 < p ^ 2 := by
      rw [hr_eq]
      have : (t.1 / p) % p ≤ p - 2 := Nat.le_pred_of_lt hs_lt
      have hp2_eq : p ^ 2 = (p - 1) * p + p := by
        calc p ^ 2 = p * p := sq p
          _ = (p - 1 + 1) * p := by congr 1; omega
          _ = (p - 1) * p + p := by ring
      nlinarith
    have hmod_j : ((t.1 / p) % p * p + t.1 / p ^ 2 + 1) % p ^ 2 =
        (t.1 / p) % p * p + t.1 / p ^ 2 + 1 := Nat.mod_eq_of_lt hj_lt
    have hfin_j : (⟨((t.1 / p) % p * p + t.1 / p ^ 2 + 1) % p ^ 2,
        Nat.mod_lt _ hp2⟩ : Fin (p ^ 2)).1 = ((t.1 / p) % p + 1) * p := by
      dsimp only
      rw [hmod_j, hr_eq]
      calc (t.1 / p) % p * p + (p - 1) + 1 = (t.1 / p) % p * p + p := by omega
        _ = ((t.1 / p) % p + 1) * p := by ring
    rw [hfin_j, Nat.mul_mod_left, Nat.mul_div_left _ hp_pos, zero_mul, zero_add]
    have hback := decomp_p3_of_nat (p := p) t.1
    rw [hr_eq, ht] at hback
    have hp3_le : p ^ 3 ≤ t.1 + p ^ 2 + p := by
      calc p ^ 3 = (p - 1) * p ^ 2 + p ^ 2 := by
            calc p ^ 3 = p * p ^ 2 := by ring
              _ = ((p - 1) + 1) * p ^ 2 := by congr 1; omega
              _ = (p - 1) * p ^ 2 + p ^ 2 := by ring
        _ ≤ t.1 + p ^ 2 := Nat.add_le_add_right hge1 _
        _ ≤ t.1 + p ^ 2 + p := Nat.le_add_right _ _
    have hcancel : (t.1 / p % p + 1) * p = (t.1 / p % p) * p + p := by ring
    rw [hcancel]
    have hsub2 : p ^ 3 - p ^ 2 = (p - 1) * p ^ 2 := by
      rw [Nat.sub_mul, one_mul, show p * p ^ 2 = p ^ 3 from by ring]
    have hadd : (p - 1) * p ^ 2 + p ^ 2 = p ^ 3 := by
      calc (p - 1) * p ^ 2 + p ^ 2 = ((p - 1) + 1) * p ^ 2 := by ring
        _ = p * p ^ 2 := by congr 1; omega
        _ = p ^ 3 := by ring
    omega
  · have ht : t.1 % p = k.1 := Classical.not_not.mp hne
    have hpow := oddCharCycleEquiv_add_apply hp k 1 t ht
    rw [pow_one] at hpow
    rw [hpow, oddCharCycleEquiv_symm_val, oddCharCycleEquiv_fst_val]
    have hge2 : p ^ 3 - p ≤ t.1 := by omega
    have hr_eq : t.1 / p ^ 2 = p - 1 := by
      have hge1 : (p - 1) * p ^ 2 ≤ t.1 := by
        have : p ^ 3 - p ^ 2 = (p - 1) * p ^ 2 := by
          rw [Nat.sub_mul, one_mul, show p * p ^ 2 = p ^ 3 from by ring]
        have : p ≤ p ^ 2 := by nlinarith
        omega
      have hle : p - 1 ≤ t.1 / p ^ 2 := (Nat.le_div_iff_mul_le hp2).mpr hge1
      have hlt : t.1 / p ^ 2 < p := Nat.div_lt_of_lt_mul (by
        calc t.1 < p ^ 3 := t.isLt
          _ = p ^ 2 * p := by ring)
      omega
    have hs_eq : (t.1 / p) % p = p - 1 := by
      have hdiv_ge : p ^ 2 - 1 ≤ t.1 / p := by
        refine (Nat.le_div_iff_mul_le hp_pos).mpr ?_
        have hmul : (p ^ 2 - 1) * p = p ^ 3 - p := by
          rw [Nat.sub_mul, one_mul, show p ^ 2 * p = p ^ 3 from by ring]
        omega
      have hdiv_lt : t.1 / p < p ^ 2 := Nat.div_lt_of_lt_mul (by
        calc t.1 < p ^ 3 := t.isLt
          _ = p ^ 2 * p := by ring
          _ = p * p ^ 2 := by ring)
      have hdiv_eq : t.1 / p = p ^ 2 - 1 := by omega
      rw [hdiv_eq]
      have hdecomp : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
        have : p ^ 2 = (p - 1) * p + p := by
          calc p ^ 2 = p * p := sq p
            _ = (p - 1 + 1) * p := by congr 1; omega
            _ = (p - 1) * p + p := by ring
        omega
      rw [hdecomp, Nat.add_comm ((p - 1) * p), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    rw [hr_eq, hs_eq]
    have hsum : (p - 1) * p + (p - 1) + 1 = p ^ 2 := by
      have : p ^ 2 = (p - 1) * p + p := by
        calc p ^ 2 = p * p := sq p
          _ = (p - 1 + 1) * p := by congr 1; omega
          _ = (p - 1) * p + p := by ring
      omega
    have hfin_j :
        (⟨((p - 1) * p + (p - 1) + 1) % p ^ 2, Nat.mod_lt _ hp2⟩ : Fin (p ^ 2)).1 = 0 := by
      dsimp only
      rw [hsum, Nat.mod_self]
    rw [hfin_j, Nat.zero_mod, Nat.zero_div, zero_mul, zero_add]
    have hback := decomp_p3_of_nat (p := p) t.1
    rw [hr_eq, hs_eq, ht] at hback
    have h3 : (p - 1) * p ^ 2 + (p - 1) * p + p = p ^ 3 := by
      have hp2_sum : (p - 1) * p + p = p ^ 2 := by
        calc (p - 1) * p + p = (p - 1 + 1) * p := by ring
          _ = p * p := by congr 1; omega
          _ = p ^ 2 := (sq p).symm
      calc (p - 1) * p ^ 2 + (p - 1) * p + p
          = (p - 1) * p ^ 2 + ((p - 1) * p + p) := by ring
        _ = (p - 1) * p ^ 2 + p ^ 2 := by rw [hp2_sum]
        _ = ((p - 1) + 1) * p ^ 2 := by ring
        _ = p * p ^ 2 := by congr 1; omega
        _ = p ^ 3 := by ring
    omega

/-- Distinct residue-class cycles `oddCharBkFin p k₁` and `oddCharBkFin p k₂` are disjoint. -/
lemma oddCharBkFin_disjoint (hp : p.Prime) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂) :
    Equiv.Perm.Disjoint (oddCharBkFin p k₁) (oddCharBkFin p k₂) := by
  intro t
  by_cases h : t.1 % p = k₁.1
  · right
    refine oddCharBkFin_apply_of_ne hp k₂ t ?_
    intro h2
    exact hk (Fin.ext (h.symm.trans h2))
  · left
    exact oddCharBkFin_apply_of_ne hp k₁ t h

/-- Any two cycles `oddCharBkFin p k₁` and `oddCharBkFin p k₂` commute. -/
lemma oddCharBkFin_commute (hp : p.Prime) (k₁ k₂ : Fin p) :
    Commute (oddCharBkFin p k₁) (oddCharBkFin p k₂) := by
  by_cases hk : k₁ = k₂
  · subst hk; rfl
  · exact (oddCharBkFin_disjoint hp hk).commute

/-- The order of `oddCharBkFin p k` is `p ^ 2`. -/
lemma orderOf_oddCharBkFin (hp : p.Prime) (k : Fin p) : orderOf (oddCharBkFin p k) = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime_pow (n := 1) ?_ ?_
  · rw [pow_one]
    intro h
    let t₀ : Fin (p ^ 3) := ⟨k.1, lt_of_lt_of_le k.isLt (by
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_left p (pow_two_pos_of_prime hp)
        _ = p ^ 3 := by ring)⟩
    have ht₀ : t₀.1 % p = k.1 := Nat.mod_eq_of_lt k.isLt
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) => (σ t₀).1) h
    rw [Equiv.Perm.one_apply, oddCharCycleEquiv_add_apply hp k p t₀ ht₀,
      oddCharCycleEquiv_symm_val, oddCharCycleEquiv_fst_val] at h0
    have hk1 : t₀.1 / p ^ 2 = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le k.isLt (by
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp.pos
        _ = p ^ 2 := (sq p).symm))
    have hk2 : t₀.1 / p = 0 := Nat.div_eq_of_lt k.isLt
    have hp2 : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt
    have hfin : (⟨((t₀.1 / p) % p * p + t₀.1 / p ^ 2 + p) % p ^ 2,
        Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩ : Fin (p ^ 2)).1 = p := by
      dsimp only
      rw [hk1, hk2, Nat.zero_mod, zero_mul, zero_add, zero_add, Nat.mod_eq_of_lt hp2]
    rw [hfin, Nat.mod_self, Nat.div_self hp.pos, zero_mul, zero_add, one_mul] at h0
    have ht0_eq : t₀.1 = k.1 := rfl
    omega
  · rw [show 1 + 1 = 2 by rfl]
    ext t
    rw [Equiv.Perm.one_apply]
    by_cases ht : t.1 % p = k.1
    · rw [oddCharCycleEquiv_add_apply hp k (p ^ 2) t ht]
      have hpair : (⟨⟨((oddCharCycleEquiv hp t).1.1 + p ^ 2) % p ^ 2,
          Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩, k⟩ : Fin (p ^ 2) × Fin p) =
          oddCharCycleEquiv hp t := by
        ext
        · dsimp only
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (oddCharCycleEquiv hp t).1.isLt]
        · exact congrArg Fin.val (Fin.ext ht.symm)
      rw [hpair, Equiv.symm_apply_apply]
    · rw [oddCharBkFin_pow_apply_of_ne hp k (p ^ 2) t ht]

/-! ### The permutation `b` (`oddCharBFin`) -/

/-- For a prime `p`, the permutation `∏ k : Fin p, oddCharBkFin p k ^ (1 + k * p)` on
`Fin (p ^ 3)` formed from the pairwise commuting `p ^ 2`-cycles `oddCharBkFin p k`. Defaults to
`1` when `¬ p.Prime`. -/
def oddCharBFin (p : ℕ) : Equiv.Perm (Fin (p ^ 3)) :=
  if hp : p.Prime then
    Finset.univ.noncommProd (fun k : Fin p => oddCharBkFin p k ^ (1 + k.1 * p))
      (fun k₁ _ k₂ _ _ => (oddCharBkFin_commute hp k₁ k₂).pow_pow _ _)
  else 1

private lemma noncommProd_perm_apply (hp : p.Prime)
    (e : Fin p → ℕ) (s : Finset (Fin p)) (t : Fin (p ^ 3)) :
    (s.noncommProd (fun k => oddCharBkFin p k ^ e k)
      (fun k₁ _ k₂ _ _ => (oddCharBkFin_commute hp k₁ k₂).pow_pow _ _)) t =
      if ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ∈ s then
        (oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^ e ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩) t
      else t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [ite_eq_right (Finset.notMem_empty _)]
    have hempty : (∅ : Finset (Fin p)).noncommProd (fun k => oddCharBkFin p k ^ e k)
        (fun k₁ _ k₂ _ _ => (oddCharBkFin_commute hp k₁ k₂).pow_pow _ _) = 1 :=
      Finset.noncommProd_empty _ _
    rw [hempty, Equiv.Perm.one_apply]
  | @insert j s hj ih =>
    have hcomm : Set.Pairwise (↑(insert j s) : Set (Fin p))
        (Function.onFun Commute fun k => oddCharBkFin p k ^ e k) :=
      fun k₁ _ k₂ _ _ => (oddCharBkFin_commute hp k₁ k₂).pow_pow _ _
    have hprod : (insert j s).noncommProd (fun k => oddCharBkFin p k ^ e k) hcomm =
        (oddCharBkFin p j ^ e j) *
          s.noncommProd (fun k => oddCharBkFin p k ^ e k)
            (hcomm.mono fun _ => Finset.mem_insert_of_mem) :=
      Finset.noncommProd_insert_of_notMem s j _ hcomm hj
    rw [hprod, Equiv.Perm.mul_apply, ih]
    let k₀ : Fin p := ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩
    by_cases hk₀ : k₀ ∈ s
    · have hmem : k₀ ∈ insert j s := Finset.mem_insert_of_mem hk₀
      rw [ite_eq_left hk₀, ite_eq_left hmem]
      have hne : j ≠ k₀ := fun h => hj (h ▸ hk₀)
      have hmod : ((oddCharBkFin p k₀ ^ e k₀) t).1 % p = k₀.1 := oddCharBkFin_pow_mod_p hp _ _ t
      refine oddCharBkFin_pow_apply_of_ne hp j (e j) _ ?_
      intro h
      exact hne (Fin.ext (hmod.symm.trans h).symm)
    · rw [ite_eq_right hk₀]
      by_cases hjk : j = k₀
      · have hmem : k₀ ∈ insert j s := hjk ▸ Finset.mem_insert_self j s
        rw [ite_eq_left hmem, hjk]
      · have hnot : k₀ ∉ insert j s := by
          simp [Finset.mem_insert, Ne.symm hjk, hk₀]
        rw [ite_eq_right hnot]
        exact oddCharBkFin_pow_apply_of_ne hp j (e j) t (fun h => hjk (Fin.ext h.symm))

lemma oddCharBFin_apply (hp : p.Prime) (t : Fin (p ^ 3)) :
    oddCharBFin p t =
      (oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^ (1 + (t.1 % p) * p)) t := by
  have hdef : oddCharBFin p = Finset.univ.noncommProd
      (fun k : Fin p => oddCharBkFin p k ^ (1 + k.1 * p))
      (fun k₁ _ k₂ _ _ => (oddCharBkFin_commute hp k₁ k₂).pow_pow _ _) :=
    dite_eq_left hp
  rw [hdef, noncommProd_perm_apply hp _ Finset.univ t, ite_eq_left (Finset.mem_univ _)]

lemma oddCharBFin_pow_apply (hp : p.Prime) (m : ℕ) (t : Fin (p ^ 3)) :
    (oddCharBFin p ^ m) t =
      (oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^ (m * (1 + (t.1 % p) * p))) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (oddCharBFin p) m, Equiv.Perm.mul_apply, ih, oddCharBFin_apply hp]
    have hmod : ((oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^
        (m * (1 + (t.1 % p) * p))) t).1 % p = t.1 % p := oddCharBkFin_pow_mod_p hp _ _ t
    have hfin : (⟨((oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^
        (m * (1 + (t.1 % p) * p))) t).1 % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
        ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ := Fin.ext hmod
    rw [hfin, hmod, ← Equiv.Perm.mul_apply, ← pow_add]
    congr 2
    ring

/-- `oddCharBFin p` preserves residue class modulo `p`. -/
lemma oddCharBFin_mod_p (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharBFin p t).1 % p = t.1 % p := by
  rw [oddCharBFin_apply hp t]
  exact oddCharBkFin_pow_mod_p hp _ _ t

/-- Iterates of `oddCharBFin p` preserve residue class modulo `p`. -/
lemma oddCharBFin_pow_mod_p (hp : p.Prime) (m : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharBFin p ^ m) t).1 % p = t.1 % p := by
  rw [oddCharBFin_pow_apply hp m t]
  exact oddCharBkFin_pow_mod_p hp _ _ t

/-- The order of `oddCharBFin p` is `p ^ 2`. -/
lemma orderOf_oddCharBFin (hp : p.Prime) : orderOf (oddCharBFin p) = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime_pow (n := 1) ?_ ?_
  · rw [pow_one]
    intro h
    let t₀ : Fin (p ^ 3) := ⟨0, pow_three_pos_of_prime hp⟩
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) => (σ t₀).1) h
    rw [oddCharBFin_pow_apply hp, Equiv.Perm.one_apply] at h0
    have ht₀ : t₀.1 % p = 0 := by simp [t₀]
    have hk : (⟨t₀.1 % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨0, hp.pos⟩ := Fin.ext ht₀
    rw [hk, ht₀, zero_mul, add_zero, mul_one] at h0
    have hcyc := oddCharCycleEquiv_add_apply hp ⟨0, hp.pos⟩ p t₀ ht₀
    have hcyc_val := congrArg Fin.val hcyc
    have hp2 : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt
    have hfin : (⟨((oddCharCycleEquiv hp t₀).1.1 + p) % p ^ 2,
        Nat.mod_lt _ (pow_two_pos_of_prime hp)⟩ : Fin (p ^ 2)).1 = p := by
      dsimp only [t₀]
      rw [oddCharCycleEquiv_fst_val]
      have hz : (⟨0, pow_three_pos_of_prime hp⟩ : Fin (p ^ 3)).1 = 0 := rfl
      rw [hz, Nat.zero_div, Nat.zero_mod, zero_mul, zero_add, Nat.zero_div, zero_add,
        Nat.mod_eq_of_lt hp2]
    rw [oddCharCycleEquiv_symm_val, hfin, Nat.mod_self, Nat.div_self hp.pos,
      zero_mul, zero_add, one_mul] at hcyc_val
    have ht0_val : t₀.1 = 0 := rfl
    omega
  · rw [show 1 + 1 = 2 by rfl]
    ext t
    rw [oddCharBFin_pow_apply hp, Equiv.Perm.one_apply]
    have hord : oddCharBkFin p ⟨t.1 % p, Nat.mod_lt _ hp.pos⟩ ^ p ^ 2 = 1 := by
      rw [← orderOf_oddCharBkFin hp]
      exact pow_orderOf_eq_one _
    rw [pow_mul, hord, one_pow, Equiv.Perm.one_apply]

/-! ### Commutation relation (Lemma `RR1`) and $p$-th power relation (Lemma `RR2`) -/

private lemma oddCharBFin_pow_cycleEquiv_val (hp : p.Prime) (m : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharBFin p ^ m) t).1 =
      (((oddCharCycleEquiv hp t).1.1 + m * (1 + (t.1 % p) * p)) % p ^ 2 % p) * p ^ 2 +
        (((oddCharCycleEquiv hp t).1.1 + m * (1 + (t.1 % p) * p)) % p ^ 2 / p) * p + t.1 % p := by
  rw [oddCharBFin_pow_apply hp m t, oddCharCycleEquiv_add_apply hp _ _ t rfl,
    oddCharCycleEquiv_symm_val]

private lemma decomp_mod_p2_of_digits (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    (a * p + b) % p ^ 2 = (a % p) * p + b := by
  have hp_pos := hp.pos
  have hdiv : a = (a / p) * p + a % p := by simpa [Nat.mul_comm] using (Nat.div_add_mod' a p).symm
  have h1 : a * p + b = (a / p) * p ^ 2 + ((a % p) * p + b) := by
    conv_lhs => rw [hdiv]
    ring
  have h2 : (a % p) * p + b < p ^ 2 := by
    have ha : a % p + 1 ≤ p := Nat.mod_lt a hp_pos
    calc (a % p) * p + b < (a % p) * p + p := Nat.add_lt_add_left hb _
      _ = (a % p + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p ha
      _ = p ^ 2 := (sq p).symm
  rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]

private lemma oddCharBFin_pow_triple (hp : p.Prime) (m : ℕ) (t : Fin (p ^ 3)) :
    ((oddCharBFin p ^ m) t).1 =
      ((t.1 / p ^ 2 + m) % p) * p ^ 2 +
        (((t.1 / p) % p + m * (t.1 % p) + (t.1 / p ^ 2 + m) / p) % p) * p +
        t.1 % p := by
  rw [oddCharBFin_pow_cycleEquiv_val hp m t]
  set r := t.1 / p ^ 2
  set s := (t.1 / p) % p
  set k := t.1 % p
  have hp_pos := hp.pos
  have hcyc : (oddCharCycleEquiv hp t).1.1 = s * p + r := rfl
  rw [hcyc]
  set q := (r + m) / p
  set r' := (r + m) % p
  have hr_eq : r + m = q * p + r' := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod' (r + m) p).symm
  have hsum : s * p + r + m * (1 + k * p) = (s + m * k + q) * p + r' := by
    calc s * p + r + m * (1 + k * p) = s * p + (m * k) * p + (r + m) := by ring
      _ = s * p + (m * k) * p + (q * p + r') := by rw [hr_eq]
      _ = (s + m * k + q) * p + r' := by ring
  have hr' : r' < p := Nat.mod_lt _ hp_pos
  rw [hsum, decomp_mod_p2_of_digits hp (s + m * k + q) r' hr']
  have hmod_p : (((s + m * k + q) % p) * p + r') % p = r' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
  have hdiv_p : (((s + m * k + q) % p) * p + r') / p = (s + m * k + q) % p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hr', zero_add]
  rw [hmod_p, hdiv_p]

private lemma oddCharAFin_triple (hp : p.Prime) (t : Fin (p ^ 3)) :
    (oddCharAFin p t).1 =
      (t.1 / p ^ 2) * p ^ 2 +
        (((t.1 / p) % p + (t.1 % p + 1) / p) % p) * p +
        (t.1 % p + 1) % p := by
  rw [oddCharAFin_apply_block hp t]
  have hp_pos := hp.pos
  have hdiv_t : t.1 % p ^ 2 = ((t.1 / p) % p) * p + t.1 % p := by
    have h1 := decomp_p3_of_nat (p := p) t.1
    have h2 := div_p2_mul_p2_add_mod p t.1
    omega
  rw [hdiv_t]
  set s := (t.1 / p) % p
  set k := t.1 % p
  set c := (k + 1) / p
  set k' := (k + 1) % p
  have hk_eq : k + 1 = c * p + k' := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod' (k + 1) p).symm
  have hsum : s * p + k + 1 = (s + c) * p + k' := by
    rw [add_assoc, hk_eq]
    ring
  rw [hsum, decomp_mod_p2_of_digits hp (s + c) k' (Nat.mod_lt _ hp_pos)]
  ring

private lemma triple_extract (hp : p.Prime) (r s k : ℕ) (hs : s < p) (hk : k < p) :
    (r * p ^ 2 + s * p + k) / p ^ 2 = r ∧
      ((r * p ^ 2 + s * p + k) / p) % p = s ∧
      (r * p ^ 2 + s * p + k) % p = k := by
  have hp_pos := hp.pos
  have hp2 := pow_two_pos_of_prime hp
  have hsk : s * p + k < p ^ 2 := by
    calc s * p + k < s * p + p := Nat.add_lt_add_left hk _
      _ = (s + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p hs
      _ = p ^ 2 := (sq p).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc, Nat.add_comm (r * p ^ 2), Nat.add_mul_div_right _ _ hp2,
      Nat.div_eq_of_lt hsk, zero_add]
  · have hdiv1 : (r * p ^ 2 + s * p + k) / p = r * p + s := by
      have h : r * p ^ 2 + s * p + k = (r * p + s) * p + k := by ring
      rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hk, zero_add]
    rw [hdiv1, Nat.add_comm (r * p), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  · have h : r * p ^ 2 + s * p + k = (r * p + s) * p + k := by ring
    rw [h, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Commutation relation `a * b ^ (p + 1) = b * a` on `Fin (p ^ 3)` for any prime `p`, where
`a = oddCharAFin p` and `b = oddCharBFin p`. -/
theorem oddCharAFin_mul_bFin_pow_succ (hp : p.Prime) :
    oddCharAFin p * oddCharBFin p ^ (p + 1) = oddCharBFin p * oddCharAFin p := by
  ext t
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hp_pos := hp.pos
  rw [oddCharAFin_triple hp, oddCharBFin_pow_triple hp (p + 1) t]
  have hs1 : (((t.1 / p) % p + (p + 1) * (t.1 % p) +
      (t.1 / p ^ 2 + (p + 1)) / p) % p) < p := Nat.mod_lt _ hp_pos
  have hk1 : t.1 % p < p := Nat.mod_lt _ hp_pos
  rcases triple_extract hp _ _ _ hs1 hk1 with ⟨hL_r, hL_s, hL_k⟩
  rw [hL_r, hL_s, hL_k]
  conv_rhs => rw [← pow_one (oddCharBFin p), oddCharBFin_pow_triple hp 1, oddCharAFin_triple hp]
  have hs2 : ((t.1 / p) % p + (t.1 % p + 1) / p) % p < p := Nat.mod_lt _ hp_pos
  have hk2 : (t.1 % p + 1) % p < p := Nat.mod_lt _ hp_pos
  rcases triple_extract hp _ _ _ hs2 hk2 with ⟨hR_r, hR_s, hR_k⟩
  rw [hR_r, hR_s, hR_k]
  have hmod_r : (t.1 / p ^ 2 + (p + 1)) % p = (t.1 / p ^ 2 + 1) % p := by
    rw [show t.1 / p ^ 2 + (p + 1) = (t.1 / p ^ 2 + 1) + p from by ring, Nat.add_mod_right]
  have hdiv_r : (t.1 / p ^ 2 + (p + 1)) / p = (t.1 / p ^ 2 + 1) / p + 1 := by
    rw [show t.1 / p ^ 2 + (p + 1) = (t.1 / p ^ 2 + 1) + p from by ring, Nat.add_div_right _ hp_pos]
  rw [hmod_r, hdiv_r]
  have hmid : (((t.1 / p) % p + (p + 1) * (t.1 % p) + ((t.1 / p ^ 2 + 1) / p + 1)) % p +
      (t.1 % p + 1) / p) % p =
      (((t.1 / p) % p + (t.1 % p + 1) / p) % p + 1 * ((t.1 % p + 1) % p) +
        (t.1 / p ^ 2 + 1) / p) % p := by
    have hdiv_mod : (t.1 % p + 1) / p * p + (t.1 % p + 1) % p = t.1 % p + 1 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod' (t.1 % p + 1) p
    have h1 : (((t.1 / p) % p + (p + 1) * (t.1 % p) + ((t.1 / p ^ 2 + 1) / p + 1)) % p +
        (t.1 % p + 1) / p) % p =
        (((t.1 / p) % p + (p + 1) * (t.1 % p) + ((t.1 / p ^ 2 + 1) / p + 1)) +
          (t.1 % p + 1) / p) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (((t.1 / p) % p + (t.1 % p + 1) / p) % p + 1 * ((t.1 % p + 1) % p) +
        (t.1 / p ^ 2 + 1) / p) % p =
        ((t.1 / p) % p + (t.1 % p + 1) / p + (t.1 % p + 1) % p + (t.1 / p ^ 2 + 1) / p) % p := by
      simp only [one_mul, Nat.add_mod, Nat.mod_mod]
    rw [h1, h2]
    have hL : (t.1 / p) % p + (p + 1) * (t.1 % p) + ((t.1 / p ^ 2 + 1) / p + 1) +
        (t.1 % p + 1) / p =
        ((t.1 % p) + (t.1 % p + 1) / p) * p +
          ((t.1 / p) % p + (t.1 % p + 1) / p + (t.1 % p + 1) % p +
            (t.1 / p ^ 2 + 1) / p) := by
      have hsub : (t.1 % p + 1) % p + (t.1 % p + 1) / p * p = t.1 % p + 1 := by omega
      linarith
    rw [hL, Nat.mul_add_mod_self_right]
  rw [hmid]

private lemma oddCharAFin_inv_mul_bFin_mul_aFin (hp : p.Prime) :
    (oddCharAFin p)⁻¹ * oddCharBFin p * oddCharAFin p = oddCharBFin p ^ (p + 1) := by
  have h := oddCharAFin_mul_bFin_pow_succ hp
  calc (oddCharAFin p)⁻¹ * oddCharBFin p * oddCharAFin p
      = (oddCharAFin p)⁻¹ * (oddCharBFin p * oddCharAFin p) := by rw [mul_assoc]
    _ = (oddCharAFin p)⁻¹ * (oddCharAFin p * oddCharBFin p ^ (p + 1)) := by rw [← h]
    _ = ((oddCharAFin p)⁻¹ * oddCharAFin p) * oddCharBFin p ^ (p + 1) := by rw [mul_assoc]
    _ = oddCharBFin p ^ (p + 1) := by rw [inv_mul_cancel, one_mul]

private lemma oddCharAFin_inv_mul_bFin_pow_mul_aFin (hp : p.Prime) (m : ℕ) :
    (oddCharAFin p)⁻¹ * oddCharBFin p ^ m * oddCharAFin p = oddCharBFin p ^ (m * (p + 1)) := by
  have h := oddCharAFin_inv_mul_bFin_mul_aFin hp
  calc (oddCharAFin p)⁻¹ * oddCharBFin p ^ m * oddCharAFin p
      = ((oddCharAFin p)⁻¹ * oddCharBFin p * oddCharAFin p) ^ m := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ (oddCharBFin p) m, pow_succ _ m, ← ih]
            group
    _ = (oddCharBFin p ^ (p + 1)) ^ m := by rw [h]
    _ = oddCharBFin p ^ (m * (p + 1)) := by rw [← pow_mul, mul_comm]

/-- Commutation relation `a * b = b ^ (p ^ 2 - p + 1) * a` on `Fin (p ^ 3)` for any prime `p`,
where `a = oddCharAFin p` and `b = oddCharBFin p`. -/
theorem oddCharAFin_mul_bFin (hp : p.Prime) :
    oddCharAFin p * oddCharBFin p = oddCharBFin p ^ (p ^ 2 - p + 1) * oddCharAFin p := by
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
  have hord : oddCharBFin p ^ p ^ 2 = 1 := by
    rw [← orderOf_oddCharBFin hp]
    exact pow_orderOf_eq_one _
  have hconj := oddCharAFin_inv_mul_bFin_pow_mul_aFin hp (p ^ 2 - p + 1)
  have hpow : oddCharBFin p ^ ((p ^ 2 - p + 1) * (p + 1)) = oddCharBFin p := by
    have hdeg : (p ^ 2 - p + 1) * (p + 1) = p ^ 2 * p + 1 := by
      zify [hp2_ge]
      ring
    rw [hdeg, pow_add, pow_mul, hord, one_pow, one_mul, pow_one]
  rw [hpow] at hconj
  calc oddCharAFin p * oddCharBFin p
      = oddCharAFin p *
          ((oddCharAFin p)⁻¹ * oddCharBFin p ^ (p ^ 2 - p + 1) * oddCharAFin p) := by
          rw [hconj]
    _ = (oddCharAFin p * (oddCharAFin p)⁻¹) *
          (oddCharBFin p ^ (p ^ 2 - p + 1) * oddCharAFin p) := by
          simp only [mul_assoc]
    _ = oddCharBFin p ^ (p ^ 2 - p + 1) * oddCharAFin p := by
          rw [mul_inv_cancel, one_mul]

/-- Power-overlap relation `oddCharAFin p ^ p = oddCharBFin p ^ p` on `Fin (p ^ 3)` for any
prime `p`. -/
theorem oddCharAFin_pow_eq_bFin_pow (hp : p.Prime) :
    oddCharAFin p ^ p = oddCharBFin p ^ p := by
  ext t
  rw [oddCharAFin_pow_apply hp, oddCharBFin_pow_triple hp]
  have hp_pos := hp.pos
  have hp2 := pow_two_pos_of_prime hp
  have hdiv : (t.1 / p ^ 2 + p) % p = t.1 / p ^ 2 := by
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      calc t.1 < p ^ 3 := t.isLt
        _ = p ^ 2 * p := by ring))
  have hdiv2 : (t.1 / p ^ 2 + p) / p = 1 := by
    rw [Nat.add_div_right _ hp_pos, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by
      calc t.1 < p ^ 3 := t.isLt
        _ = p ^ 2 * p := by ring)), zero_add]
  rw [hdiv, hdiv2]
  have hmod_t : (t.1 % p ^ 2 + p) % p ^ 2 =
      ((((t.1 / p) % p + 1) % p) * p + t.1 % p) := by
    have hdecomp : t.1 % p ^ 2 = ((t.1 / p) % p) * p + t.1 % p := by
      have h1 := decomp_p3_of_nat (p := p) t.1
      have h2 := div_p2_mul_p2_add_mod p t.1
      omega
    rw [hdecomp, show (t.1 / p % p) * p + t.1 % p + p = ((t.1 / p) % p + 1) * p + t.1 % p from by
      ring]
    exact decomp_mod_p2_of_digits hp _ _ (Nat.mod_lt _ hp_pos)
  rw [hmod_t]
  have hs_eq : ((t.1 / p) % p + p * (t.1 % p) + 1) % p = ((t.1 / p) % p + 1) % p := by
    rw [show (t.1 / p) % p + p * (t.1 % p) + 1 = p * (t.1 % p) + ((t.1 / p) % p + 1) from by ring,
      Nat.mul_add_mod_self_left]
  rw [hs_eq]
  ring

/-! ### The subgroup `G = ⟨a, b⟩` on `Fin (p ^ 3)` (Theorem `T31`) -/

/-- The subgroup `Subgroup.closure {oddCharAFin p, oddCharBFin p}` of `Equiv.Perm (Fin (p ^ 3))`
generated by `oddCharAFin p` and `oddCharBFin p` (trivial when `¬ p.Prime`). -/
def oddCharGroupFin (p : ℕ) : Subgroup (Equiv.Perm (Fin (p ^ 3))) :=
  Subgroup.closure {oddCharAFin p, oddCharBFin p}

/-- Membership of `oddCharAFin p` in `oddCharGroupFin p`. -/
lemma oddCharAFin_mem_oddCharGroupFin : oddCharAFin p ∈ oddCharGroupFin p :=
  Subgroup.subset_closure (by simp)

/-- Membership of `oddCharBFin p` in `oddCharGroupFin p`. -/
lemma oddCharBFin_mem_oddCharGroupFin : oddCharBFin p ∈ oddCharGroupFin p :=
  Subgroup.subset_closure (by simp)

private lemma oddCharAFin_inv_mem_normalForm (hp : p.Prime) :
    (oddCharAFin p)⁻¹ = oddCharAFin p ^ (p ^ 2 - 1) := by
  have hp2 := pow_two_pos_of_prime hp
  have hord : oddCharAFin p ^ p ^ 2 = 1 := by
    rw [← orderOf_oddCharAFin hp]
    exact pow_orderOf_eq_one _
  have hpow : oddCharAFin p * oddCharAFin p ^ (p ^ 2 - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp2, hord]
  exact inv_eq_of_mul_eq_one_right hpow

private lemma oddCharBFin_inv_mem_normalForm (hp : p.Prime) :
    (oddCharBFin p)⁻¹ = oddCharBFin p ^ (p ^ 2 - 1) := by
  have hp2 := pow_two_pos_of_prime hp
  have hord : oddCharBFin p ^ p ^ 2 = 1 := by
    rw [← orderOf_oddCharBFin hp]
    exact pow_orderOf_eq_one _
  have hpow : oddCharBFin p * oddCharBFin p ^ (p ^ 2 - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp2, hord]
  exact inv_eq_of_mul_eq_one_right hpow

private lemma oddCharBFin_pow_mul_aFin (hp : p.Prime) (m : ℕ) :
    oddCharAFin p * oddCharBFin p ^ m =
      oddCharBFin p ^ (m * (p ^ 2 - p + 1)) * oddCharAFin p := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc oddCharAFin p * oddCharBFin p ^ (m + 1)
        = (oddCharAFin p * (oddCharBFin p ^ m * oddCharBFin p)) := by
            rw [pow_succ (oddCharBFin p) m]
      _ = (oddCharAFin p * oddCharBFin p ^ m) * oddCharBFin p := by rw [mul_assoc]
      _ = (oddCharBFin p ^ (m * (p ^ 2 - p + 1)) * oddCharAFin p) * oddCharBFin p := by rw [ih]
      _ = oddCharBFin p ^ (m * (p ^ 2 - p + 1)) * (oddCharAFin p * oddCharBFin p) := by
            rw [mul_assoc]
      _ = oddCharBFin p ^ (m * (p ^ 2 - p + 1)) *
            (oddCharBFin p ^ (p ^ 2 - p + 1) * oddCharAFin p) := by
            rw [oddCharAFin_mul_bFin hp]
      _ = oddCharBFin p ^ ((m + 1) * (p ^ 2 - p + 1)) * oddCharAFin p := by
            rw [← mul_assoc, ← pow_add, add_mul, one_mul]

private lemma oddCharAFin_pow_mul_bFin_pow (hp : p.Prime) (i j : ℕ) :
    ∃ j' : ℕ, oddCharAFin p ^ i * oddCharBFin p ^ j = oddCharBFin p ^ j' * oddCharAFin p ^ i := by
  induction i generalizing j with
  | zero => exact ⟨j, by simp⟩
  | succ i ih =>
    obtain ⟨j₁, hj₁⟩ := ih j
    have hcomm : ∃ j₂ : ℕ,
        oddCharAFin p * oddCharBFin p ^ j₁ = oddCharBFin p ^ j₂ * oddCharAFin p :=
      ⟨j₁ * (p ^ 2 - p + 1), oddCharBFin_pow_mul_aFin hp j₁⟩
    obtain ⟨j₂, hj₂⟩ := hcomm
    refine ⟨j₂, ?_⟩
    calc oddCharAFin p ^ (i + 1) * oddCharBFin p ^ j
        = (oddCharAFin p * oddCharAFin p ^ i) * oddCharBFin p ^ j := by
            rw [pow_succ' (oddCharAFin p) i]
      _ = oddCharAFin p * (oddCharAFin p ^ i * oddCharBFin p ^ j) := by rw [mul_assoc]
      _ = oddCharAFin p * (oddCharBFin p ^ j₁ * oddCharAFin p ^ i) := by rw [hj₁]
      _ = (oddCharAFin p * oddCharBFin p ^ j₁) * oddCharAFin p ^ i := by rw [← mul_assoc]
      _ = (oddCharBFin p ^ j₂ * oddCharAFin p) * oddCharAFin p ^ i := by rw [hj₂]
      _ = oddCharBFin p ^ j₂ * (oddCharAFin p * oddCharAFin p ^ i) := by rw [mul_assoc]
      _ = oddCharBFin p ^ j₂ * oddCharAFin p ^ (i + 1) := by
            rw [← pow_succ' (oddCharAFin p) i]

private lemma exists_b_pow_mul_a_pow_of_mem (hp : p.Prime)
    {g : Equiv.Perm (Fin (p ^ 3))} (hg : g ∈ oddCharGroupFin p) :
    ∃ (u : ℕ) (v : ℕ), u < p ^ 2 ∧ v < p ∧ g = oddCharBFin p ^ u * oddCharAFin p ^ v := by
  have hraw : ∃ m n : ℕ, g = oddCharBFin p ^ m * oddCharAFin p ^ n := by
    refine Subgroup.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hg
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨0, 1, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨1, 0, by simp⟩
    · rintro x y _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
      obtain ⟨j', hj'⟩ := oddCharAFin_pow_mul_bFin_pow hp n₁ m₂
      refine ⟨m₁ + j', n₁ + n₂, ?_⟩
      calc (oddCharBFin p ^ m₁ * oddCharAFin p ^ n₁) * (oddCharBFin p ^ m₂ * oddCharAFin p ^ n₂)
          = oddCharBFin p ^ m₁ * ((oddCharAFin p ^ n₁ * oddCharBFin p ^ m₂) *
              oddCharAFin p ^ n₂) := by simp only [mul_assoc]
        _ = oddCharBFin p ^ m₁ * ((oddCharBFin p ^ j' * oddCharAFin p ^ n₁) *
              oddCharAFin p ^ n₂) := by rw [hj']
        _ = (oddCharBFin p ^ m₁ * oddCharBFin p ^ j') *
              (oddCharAFin p ^ n₁ * oddCharAFin p ^ n₂) := by simp only [mul_assoc]
        _ = oddCharBFin p ^ (m₁ + j') * oddCharAFin p ^ (n₁ + n₂) := by rw [← pow_add, ← pow_add]
    · rintro x _ ⟨m, n, rfl⟩
      have ha_inv : (oddCharAFin p ^ n)⁻¹ = oddCharAFin p ^ (n * (p ^ 2 - 1)) := by
        rw [← inv_pow, oddCharAFin_inv_mem_normalForm hp, ← pow_mul, mul_comm]
      have hb_inv : (oddCharBFin p ^ m)⁻¹ = oddCharBFin p ^ (m * (p ^ 2 - 1)) := by
        rw [← inv_pow, oddCharBFin_inv_mem_normalForm hp, ← pow_mul, mul_comm]
      rw [mul_inv_rev, ha_inv, hb_inv]
      obtain ⟨j', hj'⟩ := oddCharAFin_pow_mul_bFin_pow hp (n * (p ^ 2 - 1)) (m * (p ^ 2 - 1))
      exact ⟨j', n * (p ^ 2 - 1), hj'⟩
  rcases hraw with ⟨m, n, rfl⟩
  have hordB : oddCharBFin p ^ p ^ 2 = 1 := by
    rw [← orderOf_oddCharBFin hp]; exact pow_orderOf_eq_one _
  have hpowAB := oddCharAFin_pow_eq_bFin_pow hp
  have ha_mod : oddCharAFin p ^ n = oddCharBFin p ^ ((n / p) * p) * oddCharAFin p ^ (n % p) := by
    have hn : n = (n / p) * p + n % p := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod' n p).symm
    conv_lhs => rw [hn, pow_add]
    rw [mul_comm (n / p) p, pow_mul, hpowAB, ← pow_mul, mul_comm p (n / p)]
  rw [ha_mod, ← mul_assoc, ← pow_add]
  have hb_mod : oddCharBFin p ^ (m + (n / p) * p) =
      oddCharBFin p ^ ((m + (n / p) * p) % p ^ 2) := by
    have hdiv : m + (n / p) * p = ((m + (n / p) * p) / p ^ 2) * p ^ 2 +
        (m + (n / p) * p) % p ^ 2 := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod' (m + (n / p) * p) (p ^ 2)).symm
    conv_lhs => rw [hdiv, pow_add, mul_comm _ (p ^ 2), pow_mul, hordB, one_pow, one_mul]
  rw [hb_mod]
  exact ⟨(m + (n / p) * p) % p ^ 2, n % p, Nat.mod_lt _ (pow_two_pos_of_prime hp),
    Nat.mod_lt _ hp.pos, rfl⟩

/-- Normal-form characterization of `oddCharGroupFin p`: every element is uniquely of the form
`b ^ u * a ^ v` with `0 ≤ u < p ^ 2` and `0 ≤ v < p`. -/
theorem mem_oddCharGroupFin_iff (hp : p.Prime) {g : Equiv.Perm (Fin (p ^ 3))} :
    g ∈ oddCharGroupFin p ↔
      ∃ (u : Fin (p ^ 2)) (v : Fin p), g = oddCharBFin p ^ u.1 * oddCharAFin p ^ v.1 := by
  constructor
  · intro hg
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_b_pow_mul_a_pow_of_mem hp hg
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ oddCharBFin_mem_oddCharGroupFin u.1)
      (Subgroup.pow_mem _ oddCharAFin_mem_oddCharGroupFin v.1)

private lemma oddCharBFin_pow_mul_aFin_pow_apply_zero (hp : p.Prime) (u : ℕ) (v : ℕ)
    (hv : v < p) :
    ((oddCharBFin p ^ u * oddCharAFin p ^ v) ⟨0, pow_three_pos_of_prime hp⟩).1 =
      (u % p) * p ^ 2 + ((u / p + u * v) % p) * p + v := by
  have hp_pos := hp.pos
  rw [Equiv.Perm.mul_apply]
  have ha0 : ((oddCharAFin p ^ v) ⟨0, pow_three_pos_of_prime hp⟩).1 = v := by
    rw [oddCharAFin_pow_apply hp]
    simp only [Nat.zero_div, zero_mul, Nat.zero_mod, zero_add]
    have hv2 : v < p ^ 2 := lt_of_lt_of_le hv (by
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp_pos
        _ = p ^ 2 := (sq p).symm)
    exact Nat.mod_eq_of_lt hv2
  rw [oddCharBFin_pow_triple hp]
  have ha_div_p2 : ((oddCharAFin p ^ v) ⟨0, pow_three_pos_of_prime hp⟩).1 / p ^ 2 = 0 := by
    rw [ha0]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hv (by
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp_pos
        _ = p ^ 2 := (sq p).symm))
  have ha_div_p : ((oddCharAFin p ^ v) ⟨0, pow_three_pos_of_prime hp⟩).1 / p = 0 := by
    rw [ha0]
    exact Nat.div_eq_of_lt hv
  have ha_mod_p : ((oddCharAFin p ^ v) ⟨0, pow_three_pos_of_prime hp⟩).1 % p = v := by
    rw [ha0]
    exact Nat.mod_eq_of_lt hv
  rw [ha_div_p2, ha_div_p, ha_mod_p, Nat.zero_mod, zero_add, zero_add, add_comm (u * v)]

private lemma oddCharBFin_pow_mul_aFin_pow_inj (hp : p.Prime) :
    Function.Injective (fun uv : Fin (p ^ 2) × Fin p =>
      oddCharBFin p ^ uv.1.1 * oddCharAFin p ^ uv.2.1) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ 3)) =>
    (σ ⟨0, pow_three_pos_of_prime hp⟩).1) h
  rw [oddCharBFin_pow_mul_aFin_pow_apply_zero hp u₁.1 v₁.1 v₁.isLt,
    oddCharBFin_pow_mul_aFin_pow_apply_zero hp u₂.1 v₂.1 v₂.isLt] at h0
  rcases triple_extract hp (u₁.1 % p) ((u₁.1 / p + u₁.1 * v₁.1) % p) v₁.1
    (Nat.mod_lt _ hp.pos) v₁.isLt with ⟨h1r, h1s, h1k⟩
  rcases triple_extract hp (u₂.1 % p) ((u₂.1 / p + u₂.1 * v₂.1) % p) v₂.1
    (Nat.mod_lt _ hp.pos) v₂.isLt with ⟨h2r, h2s, h2k⟩
  have hr_eq : u₁.1 % p = u₂.1 % p := by rw [← h1r, ← h2r, h0]
  have hs_eq : (u₁.1 / p + u₁.1 * v₁.1) % p = (u₂.1 / p + u₂.1 * v₂.1) % p := by
    rw [← h1s, ← h2s, h0]
  have hv_eq : v₁.1 = v₂.1 := by rw [← h1k, ← h2k, h0]
  have hmul_mod : (u₁.1 * v₁.1) % p = (u₂.1 * v₂.1) % p := by
    rw [Nat.mul_mod, hr_eq, hv_eq, ← Nat.mul_mod]
  have hdiv_mod : (u₁.1 / p) % p = (u₂.1 / p) % p := by
    have hmeq : u₁.1 / p + u₁.1 * v₁.1 ≡ u₂.1 / p + u₂.1 * v₂.1 [MOD p] := hs_eq
    have hmul_eq : u₁.1 * v₁.1 ≡ u₂.1 * v₂.1 [MOD p] := hmul_mod
    exact Nat.ModEq.add_right_cancel hmul_eq hmeq
  have hu1 : u₁.1 / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using u₁.isLt)
  have hu2 : u₂.1 / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using u₂.isLt)
  have hdiv_eq : u₁.1 / p = u₂.1 / p := by
    rwa [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at hdiv_mod
  have hu_eq : u₁.1 = u₂.1 := by
    have h1 := Nat.div_add_mod' u₁.1 p
    have h2 := Nat.div_add_mod' u₂.1 p
    rw [hdiv_eq, hr_eq] at h1
    exact h1.symm.trans h2
  exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)

/-- For any prime `p`, the subgroup `oddCharGroupFin p` has cardinality `p ^ 3`. -/
theorem card_oddCharGroupFin (hp : p.Prime) : Nat.card (oddCharGroupFin p) = p ^ 3 := by
  let f : Fin (p ^ 2) × Fin p → oddCharGroupFin p := fun uv =>
    ⟨oddCharBFin p ^ uv.1.1 * oddCharAFin p ^ uv.2.1,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ oddCharBFin_mem_oddCharGroupFin uv.1.1)
        (Subgroup.pow_mem _ oddCharAFin_mem_oddCharGroupFin uv.2.1)⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact oddCharBFin_pow_mul_aFin_pow_inj hp (congrArg Subtype.val hxy)
    · rintro ⟨g, hg⟩
      obtain ⟨u, v, huv⟩ := (mem_oddCharGroupFin_iff hp).mp hg
      exact ⟨(u, v), Subtype.ext huv.symm⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- For any prime `p`, every non-identity element of `oddCharGroupFin p` acts without fixed
points on `Fin (p ^ 3)`. -/
theorem oddCharGroupFin_fixedPointFree (hp : p.Prime)
    {g : Equiv.Perm (Fin (p ^ 3))} (hg : g ∈ oddCharGroupFin p) (hg1 : g ≠ 1)
    (t : Fin (p ^ 3)) : g t ≠ t := by
  obtain ⟨u, v, rfl⟩ := (mem_oddCharGroupFin_iff hp).mp hg
  intro hfix
  have ht_val := congrArg Fin.val hfix
  have hB : ∀ t' : Fin (p ^ 3), (oddCharBFin p ^ u.1) t' = t' → u.1 = 0 := by
    intro t' ht'
    have hcyc := oddCharBFin_pow_apply hp u.1 t'
    rw [ht'] at hcyc
    have hadd := oddCharCycleEquiv_add_apply hp ⟨t'.1 % p, Nat.mod_lt _ hp.pos⟩
      (u.1 * (1 + (t'.1 % p) * p)) t' rfl
    rw [← hcyc] at hadd
    have hpair := congrArg (oddCharCycleEquiv hp) hadd
    rw [Equiv.apply_symm_apply] at hpair
    have h1 := congrArg (fun x => x.1.1) hpair
    dsimp only at h1
    have hmod_lt : (oddCharCycleEquiv hp t').1.1 < p ^ 2 := (oddCharCycleEquiv hp t').1.isLt
    have hdvd : p ^ 2 ∣ u.1 * (1 + (t'.1 % p) * p) := by
      have hsub : (oddCharCycleEquiv hp t').1.1 + u.1 * (1 + (t'.1 % p) * p) ≡
          (oddCharCycleEquiv hp t').1.1 [MOD p ^ 2] := by
        change ((oddCharCycleEquiv hp t').1.1 + u.1 * (1 + (t'.1 % p) * p)) % p ^ 2 =
          (oddCharCycleEquiv hp t').1.1 % p ^ 2
        rw [← h1, Nat.mod_eq_of_lt hmod_lt]
      have hmod0 : (u.1 * (1 + (t'.1 % p) * p)) % p ^ 2 = 0 := by
        have h := Nat.ModEq.add_left_cancel' (oddCharCycleEquiv hp t').1.1
          (by simpa [add_zero] using hsub :
            (oddCharCycleEquiv hp t').1.1 + u.1 * (1 + (t'.1 % p) * p) ≡
              (oddCharCycleEquiv hp t').1.1 + 0 [MOD p ^ 2])
        simpa [Nat.ModEq] using h
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hcop : Nat.Coprime (p ^ 2) (1 + (t'.1 % p) * p) := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < 2)]
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hdvd_p
      have h1' : 1 % p = 0 := by
        have h0 := Nat.mod_eq_zero_of_dvd hdvd_p
        rw [Nat.add_comm, Nat.mul_add_mod_self_right] at h0
        exact h0
      rw [Nat.mod_eq_of_lt hp.one_lt] at h1'
      exact one_ne_zero h1'
    have hdvd_u : p ^ 2 ∣ u.1 := hcop.dvd_of_dvd_mul_right hdvd
    exact Nat.eq_zero_of_dvd_of_lt hdvd_u u.isLt
  have hmod_t : ((oddCharBFin p ^ u.1 * oddCharAFin p ^ v.1) t).1 % p = t.1 % p := by
    rw [ht_val]
  rw [Equiv.Perm.mul_apply, oddCharBFin_pow_mod_p hp, oddCharAFin_pow_apply hp] at hmod_t
  have hdiv_t : ((t.1 / p ^ 2) * p ^ 2 + (t.1 % p ^ 2 + v.1) % p ^ 2) % p =
      ((t.1 % p ^ 2 + v.1) % p ^ 2) % p := by
    rw [show (t.1 / p ^ 2) * p ^ 2 = (t.1 / p ^ 2 * p) * p from by ring,
      Nat.mul_add_mod_self_right]
  have hmod_p2_p : ∀ x : ℕ, (x % p ^ 2) % p = x % p := fun x =>
    Nat.mod_mod_of_dvd x ⟨p, sq p⟩
  rw [hdiv_t, hmod_p2_p] at hmod_t
  have hv_mod : (t.1 % p + v.1) % p = t.1 % p := by
    have hx : (t.1 % p ^ 2 + v.1) % p = (t.1 + v.1) % p := by
      rw [Nat.add_mod, hmod_p2_p, ← Nat.add_mod]
    rw [hx, Nat.add_mod] at hmod_t
    simpa [Nat.add_mod] using hmod_t
  have hv_eq0 : v.1 = 0 := by
    have hmeq : t.1 % p + v.1 ≡ t.1 % p + 0 [MOD p] := by simpa [Nat.ModEq] using hv_mod
    have h0 : v.1 ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' (t.1 % p) hmeq
    exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h0) v.isLt
  have hu_eq0 : u.1 = 0 := by
    rw [hv_eq0, pow_zero, mul_one] at hfix
    exact hB t hfix
  apply hg1
  rw [hu_eq0, hv_eq0, pow_zero, pow_zero, mul_one]

/-- `oddCharGroupFin p` is non-abelian for every prime `p`. -/
theorem not_isMulCommutative_oddCharGroupFin (hp : p.Prime) :
    ¬ Std.Commutative (fun x y : oddCharGroupFin p => x * y) := by
  intro hcomm
  have hba : (⟨oddCharAFin p, oddCharAFin_mem_oddCharGroupFin⟩ : oddCharGroupFin p) *
      ⟨oddCharBFin p, oddCharBFin_mem_oddCharGroupFin⟩ =
      ⟨oddCharBFin p, oddCharBFin_mem_oddCharGroupFin⟩ *
        ⟨oddCharAFin p, oddCharAFin_mem_oddCharGroupFin⟩ :=
    hcomm.comm _ _
  have hab : oddCharAFin p * oddCharBFin p = oddCharBFin p * oddCharAFin p :=
    congrArg Subtype.val hba
  rw [oddCharAFin_mul_bFin hp] at hab
  have hcancel : oddCharBFin p ^ (p ^ 2 - p + 1) = oddCharBFin p :=
    mul_right_cancel hab
  have hpow1 : oddCharBFin p ^ (p ^ 2 - p) = 1 := by
    have hmul : oddCharBFin p ^ (p ^ 2 - p) * oddCharBFin p = 1 * oddCharBFin p := by
      rw [← pow_succ, hcancel, one_mul]
    exact mul_right_cancel hmul
  have hdvd : p ^ 2 ∣ p ^ 2 - p := by
    have hpow2 : oddCharBFin p ^ (p ^ 2 - p) = 1 := hpow1
    rw [← orderOf_oddCharBFin hp] at hpow2 ⊢
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hsub_pos : 0 < p ^ 2 - p := by
    have hplt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt
    exact Nat.sub_pos_of_lt hplt
  have hle : p ^ 2 ≤ p ^ 2 - p := Nat.le_of_dvd hsub_pos hdvd
  have hp_pos := hp.pos
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
  omega

end FinConstruction

section FieldConstruction

variable {F : Type*}

/-- Conjugation equivalence `S_{p^3} ≃* S_F` induced by any bijection `e : F ≃ Fin (p ^ 3)`. -/
def permCongrFinEquiv {p : ℕ} (e : F ≃ Fin (p ^ 3)) :
    Equiv.Perm (Fin (p ^ 3)) ≃* Equiv.Perm F :=
  Equiv.permCongrHom e.symm

lemma permCongrFinEquiv_apply {p : ℕ} (e : F ≃ Fin (p ^ 3))
    (σ : Equiv.Perm (Fin (p ^ 3))) (x : F) :
    permCongrFinEquiv e σ x = e.symm (σ (e x)) := rfl

/-- The generator `a` in `Equiv.Perm F` transported via `e : F ≃ Fin (p ^ 3)`. -/
def oddCharA {p : ℕ} (e : F ≃ Fin (p ^ 3)) : Equiv.Perm F :=
  permCongrFinEquiv e (oddCharAFin p)

/-- The `p ^ 2`-cycle `b_k` in `Equiv.Perm F` transported via `e : F ≃ Fin (p ^ 3)`. -/
def oddCharBk {p : ℕ} (e : F ≃ Fin (p ^ 3)) (k : Fin p) : Equiv.Perm F :=
  permCongrFinEquiv e (oddCharBkFin p k)

/-- The generator `b` in `Equiv.Perm F` transported via `e : F ≃ Fin (p ^ 3)`. -/
def oddCharB {p : ℕ} (e : F ≃ Fin (p ^ 3)) : Equiv.Perm F :=
  permCongrFinEquiv e (oddCharBFin p)

/-- The subgroup `G = ⟨a, b⟩ ≤ Equiv.Perm F` transported via `e : F ≃ Fin (p ^ 3)`. -/
def oddCharGroup {p : ℕ} (e : F ≃ Fin (p ^ 3)) : Subgroup (Equiv.Perm F) :=
  (oddCharGroupFin p).map (permCongrFinEquiv e).toMonoidHom

/-- `oddCharGroup e` is generated as a subgroup of `Equiv.Perm F` by `oddCharA e` and
`oddCharB e`. -/
theorem oddCharGroup_eq_closure {p : ℕ} (e : F ≃ Fin (p ^ 3)) :
    oddCharGroup e = Subgroup.closure {oddCharA e, oddCharB e} := by
  simp only [oddCharGroup, oddCharGroupFin, MonoidHom.map_closure, Set.image_insert_eq,
    Set.image_singleton, MulEquiv.coe_toMonoidHom]
  rfl

/-- The transported generator `oddCharA e` belongs to `oddCharGroup e`. -/
theorem oddCharA_mem_oddCharGroup {p : ℕ} (e : F ≃ Fin (p ^ 3)) :
    oddCharA e ∈ oddCharGroup e :=
  ⟨oddCharAFin p, oddCharAFin_mem_oddCharGroupFin, rfl⟩

/-- The transported generator `oddCharB e` belongs to `oddCharGroup e`. -/
theorem oddCharB_mem_oddCharGroup {p : ℕ} (e : F ≃ Fin (p ^ 3)) :
    oddCharB e ∈ oddCharGroup e :=
  ⟨oddCharBFin p, oddCharBFin_mem_oddCharGroupFin, rfl⟩

/-- Conjugation relation `a * b = b ^ (p ^ 2 - p + 1) * a` transported to `Equiv.Perm F`. -/
theorem oddCharA_mul_oddCharB {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    oddCharA e * oddCharB e = oddCharB e ^ (p ^ 2 - p + 1) * oddCharA e := by
  simp only [oddCharA, oddCharB, ← map_mul, ← map_pow]
  exact congrArg (permCongrFinEquiv e) (oddCharAFin_mul_bFin hp)

/-- $p$-th power relation `a ^ p = b ^ p` transported to `Equiv.Perm F`. -/
theorem oddCharA_pow_eq_oddCharB_pow {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    oddCharA e ^ p = oddCharB e ^ p := by
  simp only [oddCharA, oddCharB, ← map_pow]
  exact congrArg (permCongrFinEquiv e) (oddCharAFin_pow_eq_bFin_pow hp)

/-- Order of `oddCharA e`: `orderOf (oddCharA e) = p ^ 2`. -/
theorem orderOf_oddCharA {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    orderOf (oddCharA e) = p ^ 2 := by
  rw [oddCharA, (permCongrFinEquiv e).orderOf_eq, orderOf_oddCharAFin hp]

/-- Order of `oddCharB e`: `orderOf (oddCharB e) = p ^ 2`. -/
theorem orderOf_oddCharB {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    orderOf (oddCharB e) = p ^ 2 := by
  rw [oddCharB, (permCongrFinEquiv e).orderOf_eq, orderOf_oddCharBFin hp]

/-- Order of `oddCharBk e k`: `orderOf (oddCharBk e k) = p ^ 2`. -/
theorem orderOf_oddCharBk {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) (k : Fin p) :
    orderOf (oddCharBk e k) = p ^ 2 := by
  rw [oddCharBk, (permCongrFinEquiv e).orderOf_eq, orderOf_oddCharBkFin hp k]

/-- Order of the transported group `oddCharGroup e`: `Nat.card (oddCharGroup e) = p ^ 3`. -/
theorem card_oddCharGroup {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    Nat.card (oddCharGroup e) = p ^ 3 := by
  have hmap : oddCharGroupFin p ≃* oddCharGroup e :=
    (permCongrFinEquiv e).subgroupMap (oddCharGroupFin p)
  rw [← Nat.card_congr hmap.toEquiv]
  exact card_oddCharGroupFin hp

/-- Fixed-point-freeness of `oddCharGroup e`: every non-identity `g ∈ oddCharGroup e` acts
without fixed points on `F`. -/
theorem oddCharGroup_fixedPointFree {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3))
    {g : Equiv.Perm F} (hg : g ∈ oddCharGroup e) (hg1 : g ≠ 1) (x : F) : g x ≠ x := by
  rcases hg with ⟨g₀, hg₀, rfl⟩
  have hg₀1 : g₀ ≠ 1 := by
    intro h
    apply hg1
    simp [h]
  intro hfix
  apply oddCharGroupFin_fixedPointFree hp hg₀ hg₀1 (e x)
  apply e.symm.injective
  simpa [permCongrFinEquiv_apply] using hfix

/-- Non-commutativity of `oddCharGroup e` for every prime `p`. -/
theorem not_isMulCommutative_oddCharGroup {p : ℕ} (hp : p.Prime) (e : F ≃ Fin (p ^ 3)) :
    ¬ Std.Commutative (fun x y : oddCharGroup e => x * y) := by
  intro hcomm
  apply not_isMulCommutative_oddCharGroupFin hp
  refine ⟨fun x y => ?_⟩
  let φ : oddCharGroupFin p ≃* oddCharGroup e :=
    (permCongrFinEquiv e).subgroupMap (oddCharGroupFin p)
  apply φ.injective
  rw [map_mul, map_mul]
  exact hcomm.comm (φ x) (φ y)

/-- For any prime `p ≠ 2` and `n : ℕ`, `p ^ 3 ≠ 2 ^ n`. In particular, no finite field of
characteristic `2` (cardinality `2 ^ n`) has cardinality `p ^ 3`. -/
theorem prime_cube_ne_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    p ^ 3 ≠ 2 ^ n := by
  intro h
  have hdvd : p ∣ 2 ^ n := by
    rw [← h]
    exact dvd_pow_self p (by omega : 3 ≠ 0)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd) |>.resolve_left hp.ne_one)

end FieldConstruction

end Papers.arxiv_2608_28118
