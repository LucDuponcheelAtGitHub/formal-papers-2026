module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Cyclic Shift Action on the Zero-Sum Binary Hyperplane

This module sets up the cyclic shift group actions underlying the automorphism group
$C_2 \times (C_2^{2n+2} \rtimes C_{2n+3})$ in Section 4 of Viktor A. Byzov
and Igor A. Pushkarev, *On an infinite sequence of strongly regular digraphs with parameters
$(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`:

1. `byzovPushkarevCycleFin` and `byzovPushkarevOfCycleFin`: canonical bijection between
   `Multiplicative (ZMod (2 * n + 3))` and `Fin (2 * n + 3)`.
2. `byzovPushkarevExtend`: extension of `w : Fin (2 * n + 2) → Multiplicative (ZMod 2)` by its
   coordinate product into the zero-product hyperplane of `Fin (2 * n + 3) → Multiplicative
   (ZMod 2)`.
3. `byzovPushkarevCycleAction`, `injective_byzovPushkarevCycleAction`, and
   `byzovPushkarevCycleAction_ne_one`: faithful nontrivial cyclic shift action of
   $C_{2n+3}$ on $C_2^{2n+2}$.
4. `byzovPushkarevShiftAction` and `byzovPushkarevSemiDirectSplitEquiv`: splitting isomorphism
   $(C_2^{2n+3} \rtimes C_{2n+3}) \simeq^* C_2 \times (C_2^{2n+2} \rtimes C_{2n+3})$ using the odd
   dimension $2n + 3$.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevCycleFin`,
  `Papers.arxiv_2603_07707.byzovPushkarevOfCycleFin`
- `Papers.arxiv_2603_07707.byzovPushkarevExtend`,
  `Papers.arxiv_2603_07707.byzovPushkarevCycleAction`,
  `Papers.arxiv_2603_07707.injective_byzovPushkarevCycleAction`,
  `Papers.arxiv_2603_07707.byzovPushkarevCycleAction_ne_one`
- `Papers.arxiv_2603_07707.byzovPushkarevShiftAction`,
  `Papers.arxiv_2603_07707.byzovPushkarevSemiDirectSplitEquiv`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`, Conjecture at
  `lines 394–396`): group action and semidirect splitting for $C_2 \times (C_2^{2n+2} \rtimes
  C_{2n+3})$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_07707

section GroupActions

/-- Canonical `Fin (2 * n + 3)` index associated with `s : Multiplicative (ZMod (2 * n + 3))`. -/
def byzovPushkarevCycleFin (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3))) :
    Fin (2 * n + 3) :=
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  (ZMod.finEquiv (2 * n + 3)).symm (Multiplicative.toAdd s)

/-- Definitional unfolding of `byzovPushkarevCycleFin`. -/
theorem byzovPushkarevCycleFin_def (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3))) :
    byzovPushkarevCycleFin n s =
      (have : NeZero (2 * n + 3) := ⟨by omega⟩
      (ZMod.finEquiv (2 * n + 3)).symm (Multiplicative.toAdd s)) := by
  rfl

@[simp]
theorem byzovPushkarevCycleFin_one (n : ℕ) : byzovPushkarevCycleFin n 1 = 0 := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  simp [byzovPushkarevCycleFin_def]

@[simp]
theorem byzovPushkarevCycleFin_mul (n : ℕ) (s₁ s₂ : Multiplicative (ZMod (2 * n + 3))) :
    byzovPushkarevCycleFin n (s₁ * s₂) =
      byzovPushkarevCycleFin n s₁ + byzovPushkarevCycleFin n s₂ := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  simp [byzovPushkarevCycleFin_def]

@[simp]
theorem byzovPushkarevCycleFin_inv (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3))) :
    byzovPushkarevCycleFin n s⁻¹ = -byzovPushkarevCycleFin n s := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  simp [byzovPushkarevCycleFin_def]

/-- Inverse of `byzovPushkarevCycleFin n`, sending `i : Fin (2 * n + 3)` to
`Multiplicative (ZMod (2 * n + 3))`. -/
def byzovPushkarevOfCycleFin (n : ℕ) (i : Fin (2 * n + 3)) :
    Multiplicative (ZMod (2 * n + 3)) :=
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  Multiplicative.ofAdd (ZMod.finEquiv (2 * n + 3) i)

/-- Definitional unfolding of `byzovPushkarevOfCycleFin`. -/
theorem byzovPushkarevOfCycleFin_def (n : ℕ) (i : Fin (2 * n + 3)) :
    byzovPushkarevOfCycleFin n i =
      (have : NeZero (2 * n + 3) := ⟨by omega⟩
      Multiplicative.ofAdd (ZMod.finEquiv (2 * n + 3) i)) := by
  rfl

@[simp]
theorem byzovPushkarevCycleFin_ofCycleFin (n : ℕ) (i : Fin (2 * n + 3)) :
    byzovPushkarevCycleFin n (byzovPushkarevOfCycleFin n i) = i := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  simp [byzovPushkarevCycleFin_def, byzovPushkarevOfCycleFin_def]

@[simp]
theorem byzovPushkarevOfCycleFin_cycleFin (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3))) :
    byzovPushkarevOfCycleFin n (byzovPushkarevCycleFin n s) = s := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  simp [byzovPushkarevCycleFin_def, byzovPushkarevOfCycleFin_def]

private lemma mult_zmod_two_mul_self (a : Multiplicative (ZMod 2)) : a * a = 1 := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  apply Multiplicative.toAdd.injective
  simpa [toAdd_mul, toAdd_one] using h (Multiplicative.toAdd a)

private lemma mult_zmod_two_sq (a : Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  rw [sq, mult_zmod_two_mul_self]

private lemma mult_zmod_two_pow_even (a : Multiplicative (ZMod 2)) (k : ℕ) : a ^ (2 * k) = 1 := by
  rw [pow_mul, mult_zmod_two_sq, one_pow]

private lemma mult_zmod_two_pow_odd (a : Multiplicative (ZMod 2)) (k : ℕ) :
    a ^ (2 * k + 1) = a := by
  rw [pow_succ, mult_zmod_two_pow_even, one_mul]

private lemma mult_zmod_two_mul_eq_one_iff (a b : Multiplicative (ZMod 2)) :
    a * b = 1 ↔ a = b :=
  ⟨fun h ↦ by
    have h' := congrArg (· * b) h
    rwa [mul_assoc, mult_zmod_two_mul_self, mul_one, one_mul] at h',
   fun h ↦ h ▸ mult_zmod_two_mul_self b⟩

/-- Extension of a length-`(2 * n + 2)` vector over `Multiplicative (ZMod 2)` to
`Fin (2 * n + 3)` by appending the coordinate product in the last slot. -/
def byzovPushkarevExtend (n : ℕ) (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) :
    Fin (2 * n + 3) → Multiplicative (ZMod 2) :=
  Fin.snoc w (∏ i : Fin (2 * n + 2), w i)

/-- Definitional unfolding of `byzovPushkarevExtend`. -/
theorem byzovPushkarevExtend_def (n : ℕ) (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) :
    byzovPushkarevExtend n w = Fin.snoc w (∏ i : Fin (2 * n + 2), w i) := by
  rfl

@[simp]
theorem byzovPushkarevExtend_castSucc (n : ℕ) (w : Fin (2 * n + 2) → Multiplicative (ZMod 2))
    (i : Fin (2 * n + 2)) :
    byzovPushkarevExtend n w i.castSucc = w i := by
  rw [byzovPushkarevExtend_def, Fin.snoc_castSucc]

@[simp]
theorem byzovPushkarevExtend_last (n : ℕ) (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) :
    byzovPushkarevExtend n w (Fin.last (2 * n + 2)) = ∏ i : Fin (2 * n + 2), w i := by
  rw [byzovPushkarevExtend_def, Fin.snoc_last]

@[simp]
theorem prod_byzovPushkarevExtend (n : ℕ) (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) :
    ∏ j : Fin (2 * n + 3), byzovPushkarevExtend n w j = 1 := by
  rw [byzovPushkarevExtend_def, Fin.prod_snoc, mult_zmod_two_mul_self]

@[simp]
theorem byzovPushkarevExtend_one (n : ℕ) :
    byzovPushkarevExtend n (1 : Fin (2 * n + 2) → Multiplicative (ZMod 2)) = 1 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

@[simp]
theorem byzovPushkarevExtend_mul (n : ℕ) (w₁ w₂ : Fin (2 * n + 2) → Multiplicative (ZMod 2)) :
    byzovPushkarevExtend n (w₁ * w₂) =
      byzovPushkarevExtend n w₁ * byzovPushkarevExtend n w₂ := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [Finset.prod_mul_distrib]
  | cast i => simp

private lemma byzovPushkarevExtend_shift (n : ℕ)
    (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) (a : Fin (2 * n + 3)) :
    byzovPushkarevExtend n (fun k ↦ byzovPushkarevExtend n w (k.castSucc - a)) =
      fun j ↦ byzovPushkarevExtend n w (j - a) := by
  funext j
  induction j using Fin.lastCases with
  | cast i => simp
  | last =>
    rw [byzovPushkarevExtend_last]
    have hsum :
        (∏ k : Fin (2 * n + 2), byzovPushkarevExtend n w (k.castSucc - a)) *
          byzovPushkarevExtend n w (Fin.last (2 * n + 2) - a) = 1 := by
      have h1 : (∏ m : Fin (2 * n + 3), byzovPushkarevExtend n w (m - a)) =
          ∏ m : Fin (2 * n + 3), byzovPushkarevExtend n w m :=
        Fintype.prod_equiv (Equiv.subRight a) _ _ fun _ ↦ rfl
      rw [← Fin.prod_univ_castSucc (fun m ↦ byzovPushkarevExtend n w (m - a)), h1,
        prod_byzovPushkarevExtend]
    exact (mult_zmod_two_mul_eq_one_iff _ _).mp hsum

/-- Cyclic shift action of `Multiplicative (ZMod (2 * n + 3))` on the `(2 * n + 2)`-dimensional
binary group `Fin (2 * n + 2) → Multiplicative (ZMod 2)` via the zero-sum hyperplane embedding
`byzovPushkarevExtend`. -/
def byzovPushkarevCycleAction (n : ℕ) :
    Multiplicative (ZMod (2 * n + 3)) →*
      MulAut (Fin (2 * n + 2) → Multiplicative (ZMod 2)) where
  toFun s :=
    { toFun := fun w i ↦ byzovPushkarevExtend n w (i.castSucc - byzovPushkarevCycleFin n s)
      invFun := fun w i ↦ byzovPushkarevExtend n w (i.castSucc + byzovPushkarevCycleFin n s)
      left_inv := fun w ↦ by
        funext i; dsimp only; rw [byzovPushkarevExtend_shift]; simp
      right_inv := fun w ↦ by
        funext i; dsimp only; simp_rw [← sub_neg_eq_add]; rw [byzovPushkarevExtend_shift]; simp
      map_mul' := fun w₁ w₂ ↦ by funext i; simp }
  map_one' := MulEquiv.ext fun w ↦ funext fun i ↦ by simp [byzovPushkarevCycleFin_one]
  map_mul' s₁ s₂ := MulEquiv.ext fun w ↦ funext fun i ↦ by
    change byzovPushkarevExtend n w (i.castSucc - byzovPushkarevCycleFin n (s₁ * s₂)) =
      byzovPushkarevExtend n
        (fun k ↦ byzovPushkarevExtend n w (k.castSucc - byzovPushkarevCycleFin n s₂))
        (i.castSucc - byzovPushkarevCycleFin n s₁)
    rw [byzovPushkarevExtend_shift, byzovPushkarevCycleFin_mul]
    dsimp only
    congr 1
    abel

/-- Definitional evaluation of `byzovPushkarevCycleAction`. -/
theorem byzovPushkarevCycleAction_def (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) (i : Fin (2 * n + 2)) :
    byzovPushkarevCycleAction n s w i =
      byzovPushkarevExtend n w (i.castSucc - byzovPushkarevCycleFin n s) := by
  rfl

@[simp]
theorem byzovPushkarevCycleAction_apply (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) (i : Fin (2 * n + 2)) :
    byzovPushkarevCycleAction n s w i =
      byzovPushkarevExtend n w (i.castSucc - byzovPushkarevCycleFin n s) := by
  rfl

@[simp]
theorem byzovPushkarevCycleAction_symm_apply (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (w : Fin (2 * n + 2) → Multiplicative (ZMod 2)) (i : Fin (2 * n + 2)) :
    (byzovPushkarevCycleAction n s).symm w i =
      byzovPushkarevExtend n w (i.castSucc + byzovPushkarevCycleFin n s) := by
  rfl

/-- The cyclic shift action `byzovPushkarevCycleAction n` is faithful for every `n : ℕ`. -/
theorem injective_byzovPushkarevCycleAction (n : ℕ) :
    Function.Injective (byzovPushkarevCycleAction n) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [injective_iff_map_eq_one]
  intro s hs
  set a : Fin (2 * n + 3) := byzovPushkarevCycleFin n s
  have h1ne : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by decide
  let i0 : Fin (2 * n + 2) := ⟨0, by omega⟩
  let i1 : Fin (2 * n + 2) := ⟨1, by omega⟩
  let w0 : Fin (2 * n + 2) → Multiplicative (ZMod 2) :=
    Pi.mulSingle i0 (Multiplicative.ofAdd (1 : ZMod 2))
  have h0_eq := congrFun (congrArg (fun φ ↦ φ w0) hs) i0
  simp only [byzovPushkarevCycleAction_apply, MulAut.one_apply] at h0_eq
  change byzovPushkarevExtend n w0 (i0.castSucc - a) = w0 i0 at h0_eq
  have hw0_eval : byzovPushkarevExtend n w0 (i0.castSucc - a) =
      Multiplicative.ofAdd (1 : ZMod 2) := by rw [h0_eq]; simp [w0]
  have ha01 : byzovPushkarevCycleFin n s = 0 ∨ byzovPushkarevCycleFin n s = 1 := by
    induction hja : i0.castSucc - a using Fin.lastCases with
    | last =>
      have hi0 : i0.castSucc = 0 := Fin.ext rfl
      rw [hi0, zero_sub] at hja
      have ha_neg : a = -Fin.last (2 * n + 2) := neg_eq_iff_eq_neg.mp hja
      right
      change a = 1
      rw [ha_neg]
      ext
      simp
    | cast k =>
      have hk : k = i0 := by
        by_contra hne
        have h1 : byzovPushkarevExtend n w0 k.castSucc = 1 := by
          rw [byzovPushkarevExtend_castSucc]; simp [w0, hne]
        exact h1ne (hw0_eval.symm.trans (hja ▸ h1))
      subst hk; exact Or.inl (sub_eq_self.mp hja)
  rcases ha01 with ha0 | ha1
  · rw [← byzovPushkarevOfCycleFin_cycleFin n s, ha0, ← byzovPushkarevCycleFin_one n,
      byzovPushkarevOfCycleFin_cycleFin]
  · let w1 : Fin (2 * n + 2) → Multiplicative (ZMod 2) :=
      Pi.mulSingle i1 (Multiplicative.ofAdd (1 : ZMod 2))
    have h1_eq := congrFun (congrArg (fun φ ↦ φ w1) hs) i1
    simp only [byzovPushkarevCycleAction_apply, MulAut.one_apply] at h1_eq
    change byzovPushkarevExtend n w1 (i1.castSucc - a) = w1 i1 at h1_eq
    have hi1a : i1.castSucc - a = (0 : Fin (2 * n + 2)).castSucc := by
      change i1.castSucc - byzovPushkarevCycleFin n s = _; rw [ha1]; ext; simp [i1]
    rw [hi1a, byzovPushkarevExtend_castSucc] at h1_eq
    have h01 : (0 : Fin (2 * n + 2)) ≠ i1 := fun h ↦ by
      have hv := congrArg Fin.val h; simp [i1] at hv
    dsimp only [w1] at h1_eq
    rw [Pi.mulSingle_eq_of_ne h01, Pi.mulSingle_eq_same] at h1_eq
    exact absurd h1_eq.symm h1ne

/-- For every `n : ℕ`, `byzovPushkarevCycleAction n` is nontrivial (not the trivial homomorphism),
so the semidirect factor `C_2^{2n+2} ⋊ C_{2n+3}` is genuinely non-abelian. -/
theorem byzovPushkarevCycleAction_ne_one (n : ℕ) : byzovPushkarevCycleAction n ≠ 1 := by
  intro h
  have hs : byzovPushkarevOfCycleFin n 1 = (1 : Multiplicative (ZMod (2 * n + 3))) :=
    injective_byzovPushkarevCycleAction n (by simp [h])
  have hv := congrArg (fun x ↦ (byzovPushkarevCycleFin n x : ℕ)) hs
  rw [byzovPushkarevCycleFin_ofCycleFin, byzovPushkarevCycleFin_one] at hv
  simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)] at hv

/-- Coordinate-shift action of `Multiplicative (ZMod (2 * n + 3))` on the `(2 * n + 3)`-fold
binary product `Fin (2 * n + 3) → Multiplicative (ZMod 2)`. -/
def byzovPushkarevShiftAction (n : ℕ) :
    Multiplicative (ZMod (2 * n + 3)) →*
      MulAut (Fin (2 * n + 3) → Multiplicative (ZMod 2)) where
  toFun s :=
    { toFun := fun f j ↦ f (j - byzovPushkarevCycleFin n s)
      invFun := fun f j ↦ f (j + byzovPushkarevCycleFin n s)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun f ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun f ↦ funext fun j ↦ by simp
  map_mul' s₁ s₂ := MulEquiv.ext fun f ↦ funext fun j ↦ by simp [sub_sub]

@[simp]
theorem byzovPushkarevShiftAction_apply (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) (j : Fin (2 * n + 3)) :
    byzovPushkarevShiftAction n s f j = f (j - byzovPushkarevCycleFin n s) := by
  rfl

private def splitBinaryHyperplaneEquiv (n : ℕ) :
    (Fin (2 * n + 3) → Multiplicative (ZMod 2)) ≃*
      Multiplicative (ZMod 2) × (Fin (2 * n + 2) → Multiplicative (ZMod 2)) where
  toFun f := (∏ j : Fin (2 * n + 3), f j, fun i ↦ f i.castSucc * ∏ j : Fin (2 * n + 3), f j)
  invFun cw j := cw.1 * byzovPushkarevExtend n cw.2 j
  left_inv f := by
    funext j
    induction j using Fin.lastCases with
    | cast i =>
      dsimp only
      rw [byzovPushkarevExtend_castSucc, mul_left_comm, mult_zmod_two_mul_self, mul_one]
    | last =>
      dsimp only
      rw [byzovPushkarevExtend_last]
      have hprod :
          (∏ i : Fin (2 * n + 2), f i.castSucc * ∏ k : Fin (2 * n + 3), f k) =
            (∏ i : Fin (2 * n + 2), f i.castSucc) *
              (∏ k : Fin (2 * n + 3), f k) ^ (2 * (n + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl
      rw [hprod, mult_zmod_two_pow_even _ (n + 1), mul_one, Fin.prod_univ_castSucc f,
        mul_right_comm, mult_zmod_two_mul_self, one_mul]
  right_inv cw := by
    rcases cw with ⟨c, w⟩
    have hc : (∏ j : Fin (2 * n + 3), c * byzovPushkarevExtend n w j) = c := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_byzovPushkarevExtend, mul_one, show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
        mult_zmod_two_pow_odd]
    refine Prod.ext hc (funext fun i ↦ ?_)
    dsimp only
    rw [hc, byzovPushkarevExtend_castSucc, mul_assoc, mul_comm (w i) c, ← mul_assoc,
      mult_zmod_two_mul_self, one_mul]
  map_mul' f₁ f₂ := by
    refine Prod.ext (by simp [Finset.prod_mul_distrib]) (funext fun i ↦ ?_)
    simp only [Prod.snd_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    ac_rfl

private lemma splitBinaryHyperplaneEquiv_apply (n : ℕ)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) :
    splitBinaryHyperplaneEquiv n f =
      (∏ j : Fin (2 * n + 3), f j, fun i ↦ f i.castSucc * ∏ j : Fin (2 * n + 3), f j) :=
  rfl

private lemma splitBinaryHyperplaneEquiv_symm_apply (n : ℕ)
    (cw : Multiplicative (ZMod 2) × (Fin (2 * n + 2) → Multiplicative (ZMod 2)))
    (j : Fin (2 * n + 3)) :
    (splitBinaryHyperplaneEquiv n).symm cw j = cw.1 * byzovPushkarevExtend n cw.2 j :=
  rfl

/-- Splitting isomorphism `(C_2^{2n+3} ⋊ C_{2n+3}) ≃* C_2 × (C_2^{2n+2} ⋊ C_{2n+3})` over
`ℤ / 2ℤ` using odd cardinality `2n + 3`. -/
def byzovPushkarevSemiDirectSplitEquiv (n : ℕ) :
    ((Fin (2 * n + 3) → Multiplicative (ZMod 2)) ⋊[byzovPushkarevShiftAction n]
        Multiplicative (ZMod (2 * n + 3))) ≃*
      Multiplicative (ZMod 2) ×
        ((Fin (2 * n + 2) → Multiplicative (ZMod 2)) ⋊[byzovPushkarevCycleAction n]
          Multiplicative (ZMod (2 * n + 3))) where
  toFun x := ((splitBinaryHyperplaneEquiv n x.left).1,
    ⟨(splitBinaryHyperplaneEquiv n x.left).2, x.right⟩)
  invFun y := ⟨(splitBinaryHyperplaneEquiv n).symm (y.1, y.2.left), y.2.right⟩
  left_inv x := SemidirectProduct.ext (by simp) rfl
  right_inv y := by
    rcases y with ⟨c, ⟨w, s⟩⟩
    exact Prod.ext (by simp) (SemidirectProduct.ext (by simp) rfl)
  map_mul' x₁ x₂ := by
    rcases x₁ with ⟨f₁, s₁⟩
    rcases x₂ with ⟨f₂, s₂⟩
    have hshift_prod : ∀ (s : Multiplicative (ZMod (2 * n + 3)))
        (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)),
        ∏ j : Fin (2 * n + 3), byzovPushkarevShiftAction n s f j =
          ∏ j : Fin (2 * n + 3), f j := fun s f ↦
      Fintype.prod_equiv (Equiv.subRight (byzovPushkarevCycleFin n s)) _ _ fun _ ↦ rfl
    have hact : ∀ i : Fin (2 * n + 2),
        (byzovPushkarevShiftAction n s₁ f₂) i.castSucc *
            (∏ j : Fin (2 * n + 3), byzovPushkarevShiftAction n s₁ f₂ j) =
          byzovPushkarevCycleAction n s₁ (splitBinaryHyperplaneEquiv n f₂).2 i := fun i ↦ by
      rw [hshift_prod]
      have hf2 : f₂ = (splitBinaryHyperplaneEquiv n).symm (splitBinaryHyperplaneEquiv n f₂) :=
        ((splitBinaryHyperplaneEquiv n).symm_apply_apply f₂).symm
      conv_lhs => arg 1; rw [hf2]
      rw [byzovPushkarevShiftAction_apply, splitBinaryHyperplaneEquiv_symm_apply,
        splitBinaryHyperplaneEquiv_apply]
      dsimp only
      rw [mul_assoc, mul_comm (byzovPushkarevExtend n _ _), ← mul_assoc,
        mult_zmod_two_mul_self, one_mul, ← byzovPushkarevCycleAction_apply]
    refine Prod.ext ?_ (SemidirectProduct.ext (funext fun i ↦ ?_) rfl)
    · simp only [Prod.fst_mul, SemidirectProduct.mul_left, Pi.mul_apply,
        splitBinaryHyperplaneEquiv_apply, Finset.prod_mul_distrib]
      rw [hshift_prod]
    · simp only [Prod.snd_mul, SemidirectProduct.mul_left, splitBinaryHyperplaneEquiv_apply,
        Pi.mul_apply, Finset.prod_mul_distrib]
      have hact_i := hact i
      rw [splitBinaryHyperplaneEquiv_apply] at hact_i
      dsimp only at hact_i
      rw [← hact_i, hshift_prod]
      ac_rfl

end GroupActions

end Papers.arxiv_2603_07707
