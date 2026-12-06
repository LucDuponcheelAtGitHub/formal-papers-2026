module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Batteries.Tactic.Lint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Streaming Sparse Recovery

This module proves **Fact 2.1** (`fact:sp-rec`) from Section 2.2 (`sec:tools`) of
Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`), completely
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_15260.streamVec`: net integer vector produced by a stream of coordinate
  updates `(i, Δ) : Fin N × ℤ`.
* `Papers.arxiv_2607_15260.syndrome`: vector of `2 * k` Vandermonde power sums modulo a prime `p`.
* `Papers.arxiv_2607_15260.pronyDecode`: exact algebraic Prony / Hankel decoder from `2 * k`
  power-sum syndromes.
* `Papers.arxiv_2607_15260.sparseRecoveryAlg`: deterministic single-pass streaming algorithm
  (`Cslib.Streaming.Algorithm`) maintaining `2 * k` syndromes modulo `p`.

## Main results

* `Papers.arxiv_2607_15260.pronyDecode_syndrome`: exact recovery of any `k`-sparse integer vector
  in `[-M, M]^N` from its `2 * k` power sums modulo `p > max N (2 * M + 1)`.
* `Papers.arxiv_2607_15260.sparseRecovery_fact`: **Fact 2.1** (`fact:sp-rec`), proving
  deterministic `O(k * log (N + M))`-bit single-pass streaming recovery of every `k`-sparse vector
  `x ∈ [-M, M]^N`.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open scoped Matrix
open Cslib Cslib.Streaming

section SparseRecovery

/-- Net vector produced by a stream of coordinate updates `(i, Δ) : Fin N × ℤ`. -/
def streamVec {N : ℕ} (s : List (Fin N × ℤ)) : Fin N → ℤ :=
  s.foldl (fun x u => Function.update x u.1 (x u.1 + u.2)) 0

/-- Support of an integer vector `x : Fin N → ℤ`. -/
def vecSupport {N : ℕ} (x : Fin N → ℤ) : Finset (Fin N) :=
  univ.filter fun i => x i ≠ 0

theorem mem_vecSupport_iff {N : ℕ} {x : Fin N → ℤ} {i : Fin N} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  simp [vecSupport]

/-- Vandermonde power-sum syndrome of order `2 * k` modulo `p` for `x : Fin N → ℤ`. -/
def syndrome (p k : ℕ) {N : ℕ} (x : Fin N → ℤ) (j : Fin (2 * k)) : ZMod p :=
  ∑ i : Fin N, (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1

theorem syndrome_apply (p k : ℕ) {N : ℕ} (x : Fin N → ℤ) (j : Fin (2 * k)) :
    syndrome p k x j = ∑ i : Fin N, (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 := by rfl

/-- Lift an element of `ZMod p` to the symmetric interval `[-M, M]` when `2 * M + 1 < p`. -/
def liftSymmetric (p M : ℕ) (z : ZMod p) : ℤ :=
  if z.val ≤ M then (z.val : ℤ) else (z.val : ℤ) - (p : ℤ)

private theorem liftSymmetric_intCast {p M : ℕ} [NeZero p] (hMp : 2 * M + 1 < p)
    {a : ℤ} (ha : |a| ≤ M) :
    liftSymmetric p M (a : ZMod p) = a := by
  have hp : 0 < p := NeZero.pos p
  have h1 : -(M : ℤ) ≤ a ∧ a ≤ (M : ℤ) := abs_le.mp ha
  by_cases ha0 : 0 ≤ a
  · have hnat : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha0).symm
    have hlt : a.toNat < p := by omega
    have hval : ((a : ZMod p)).val = a.toNat := by
      conv_lhs => rw [hnat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    simp only [liftSymmetric, hval]
    have hle : a.toNat ≤ M := by omega
    simp [hle, ← hnat]
  · push Not at ha0
    let b : ℕ := (-a).toNat
    have hb_eq : a = -(b : ℤ) := by dsimp [b]; omega
    have hb_pos : 0 < b := by dsimp [b]; omega
    have hb_le : b ≤ M := by dsimp [b]; omega
    have hpb_lt : p - b < p := by omega
    have hcast : (a : ZMod p) = ((p - b : ℕ) : ZMod p) := by
      rw [hb_eq, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self,
        zero_sub]
    have hval : ((a : ZMod p)).val = p - b := by
      rw [hcast, ZMod.val_natCast_of_lt hpb_lt]
    simp only [liftSymmetric, hval]
    have hnotle : ¬ p - b ≤ M := by omega
    simp only [hnotle, ↓reduceIte]
    omega

/-- The `r × r` Hankel matrix `H_{a, b} = S_{a + b}` built from the first `2 * k` syndromes
(for `r ≤ k`). -/
def hankelMatrix {p k : ℕ} (S : Fin (2 * k) → ZMod p) {r : ℕ} (hr : r ≤ k) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.of fun a b => S ⟨a.1 + b.1, by omega⟩

/-- Largest `r ≤ k` whose `r × r` Hankel matrix over `ZMod p` has nonzero determinant. -/
noncomputable def hankelRank {p k : ℕ} (S : Fin (2 * k) → ZMod p) : {r : ℕ // r ≤ k} :=
  let rec go : (r : ℕ) → r ≤ k → {r' : ℕ // r' ≤ k}
    | 0, h => ⟨0, h⟩
    | r + 1, h =>
      let _ := Classical.decEq (ZMod p)
      if (hankelMatrix S h).det ≠ 0 then ⟨r + 1, h⟩ else go r (by omega)
  go k le_rfl

/-- Recover the vector entries on a candidate support `T : Finset (Fin N)` of size `r` from the
first `r` syndromes via Vandermonde inversion. -/
private noncomputable def pronyDecodeOnSupport (N M p k : ℕ) [Fact p.Prime]
    (S : Fin (2 * k) → ZMod p) (r : ℕ) (hr : r ≤ k) (T : Finset (Fin N)) : Fin N → ℤ := by
  classical
  exact if hT : T.card = r then
    let e := T.orderIsoOfFin hT
    let α : Fin r → ZMod p := fun a => ((e a).1.1 + 1 : ℕ)
    let V := Matrix.vandermonde α
    let svec : Fin r → ZMod p := fun j => S ⟨j.1, by omega⟩
    let vals : Fin r → ZMod p := (Vᵀ)⁻¹.mulVec svec
    fun i =>
      if hi : i ∈ T then
        liftSymmetric p M (vals (e.symm ⟨i, hi⟩))
      else 0
  else 0

/-- Given a Hankel rank `rSub = ⟨r, hr⟩`, solve the `r × r` Hankel system for the locator
polynomial and decode on its zero set. -/
private noncomputable def pronyDecodeAt (N M p k : ℕ) [Fact p.Prime]
    (S : Fin (2 * k) → ZMod p) (rSub : {r : ℕ // r ≤ k}) : Fin N → ℤ := by
  classical
  let r := rSub.1
  let hr := rSub.2
  let H := hankelMatrix S hr
  let rhs : Fin r → ZMod p := fun a => S ⟨a.1 + r, by omega⟩
  let c : Fin r → ZMod p := -(H⁻¹.mulVec rhs)
  let Λ : Polynomial (ZMod p) :=
    Polynomial.X ^ r + ∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ j.1
  let T : Finset (Fin N) := univ.filter fun i => Λ.eval ((i.1 + 1 : ℕ) : ZMod p) = 0
  exact pronyDecodeOnSupport N M p k S r hr T

/-- Explicit algebraic Prony / Peterson–Gorenstein–Zierler decoder recovering `x ∈ [-M, M]^N`
from its `2 * k` power-sum syndromes modulo a prime `p > max N (2 * M + 1)`. -/
noncomputable def pronyDecode (N M p k : ℕ) [Fact p.Prime]
    (S : Fin (2 * k) → ZMod p) : Fin N → ℤ :=
  pronyDecodeAt N M p k S (hankelRank S)

private theorem syndrome_eq_sum_support (p k : ℕ) {N : ℕ} (x : Fin N → ℤ)
    (j : Fin (2 * k)) :
    syndrome p k x j =
      ∑ i ∈ vecSupport x, (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 := by
  rw [syndrome, ← sum_filter_add_sum_filter_not univ (fun i : Fin N => x i ≠ 0)]
  have hzero :
      ∑ i ∈ univ.filter (fun i : Fin N => ¬ x i ≠ 0),
        (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hzero, add_zero]
  rfl

private theorem zmod_cast_succ_inj {p N : ℕ} (hNp : N < p) :
    Function.Injective (fun i : Fin N => ((i.1 + 1 : ℕ) : ZMod p)) := by
  intro i j hij
  have h1 : i.1 + 1 < p := by omega
  have h2 : j.1 + 1 < p := by omega
  have hv := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  exact Fin.ext (by omega)

private theorem zmod_intCast_ne_zero_of_abs_le {p M : ℕ} [NeZero p] (hMp : 2 * M + 1 < p)
    {a : ℤ} (ha : |a| ≤ M) (hne : a ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h0
  have hl := liftSymmetric_intCast hMp ha
  rw [h0] at hl
  simp only [liftSymmetric, ZMod.val_zero, Nat.zero_le, ↓reduceIte, Nat.cast_zero] at hl
  exact hne hl.symm

private theorem hankelRank_go_eq {p k : ℕ} (S : Fin (2 * k) → ZMod p) {r₀ : ℕ} (hr₀ : r₀ ≤ k)
    (hdet0 : (hankelMatrix S hr₀).det ≠ 0)
    (hdetgt : ∀ (r : ℕ) (hr : r ≤ k), r₀ < r → (hankelMatrix S hr).det = 0) :
    ∀ (r : ℕ) (hr : r ≤ k), r₀ ≤ r → (hankelRank.go S r hr).1 = r₀
  | 0, hr, hle => by
    have : r₀ = 0 := by omega
    subst this
    rfl
  | r + 1, hr, hle => by
    simp only [hankelRank.go]
    by_cases heq : r₀ = r + 1
    · subst heq
      simp [hdet0]
    · have hlt : r₀ < r + 1 := by omega
      have h0 : (hankelMatrix S hr).det = 0 := hdetgt (r + 1) hr hlt
      simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hankelRank_go_eq S hr₀ hdet0 hdetgt r (by omega) (by omega)

/-- Exactness of `pronyDecode`: for any prime `p > max N (2 * M + 1)` and any `k`-sparse integer
vector `x ∈ [-M, M]^N`, `pronyDecode` recovers `x` identically from `syndrome p k x`. -/
theorem pronyDecode_syndrome {N M p k : ℕ} [hp : Fact p.Prime]
    (hNp : N < p) (hMp : 2 * M + 1 < p)
    {x : Fin N → ℤ} (hbound : ∀ i, |x i| ≤ M) (hsparse : (vecSupport x).card ≤ k) :
    pronyDecode N M p k (syndrome p k x) = x := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let S := syndrome p k x
  let T₀ := vecSupport x
  let r₀ := T₀.card
  have hr₀ : r₀ ≤ k := hsparse
  let e₀ : Fin r₀ ≃o T₀ := T₀.orderIsoOfFin rfl
  let α₀ : Fin r₀ → ZMod p := fun a => (((e₀ a).1.1 + 1 : ℕ) : ZMod p)
  let x₀ : Fin r₀ → ZMod p := fun a => (x (e₀ a).1 : ZMod p)
  have hα₀_inj : Function.Injective α₀ := fun a b hab => by
    have h1 := zmod_cast_succ_inj hNp hab
    exact e₀.injective (Subtype.ext h1)
  have hx₀_ne : ∀ a : Fin r₀, x₀ a ≠ 0 := fun a => by
    have hmem : (e₀ a).1 ∈ vecSupport x := (e₀ a).2
    have hne : x (e₀ a).1 ≠ 0 := by simpa [vecSupport] using hmem
    exact zmod_intCast_ne_zero_of_abs_le hMp (hbound _) hne
  have hS_eq : ∀ j : Fin (2 * k), S j = ∑ a : Fin r₀, x₀ a * (α₀ a) ^ j.1 := by
    intro j
    dsimp only [S]
    rw [syndrome_eq_sum_support p k x j]
    refine sum_bij (fun i hi => e₀.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      exact congrArg Subtype.val (e₀.symm.injective h)
    · intro a _
      exact ⟨(e₀ a).1, (e₀ a).2, by simp⟩
    · intro i hi
      simp [x₀, α₀]
  -- Step 1: `hankelMatrix S hr₀ = Vᵀ * diagonal x₀ * V` is nonsingular.
  let V₀ := Matrix.vandermonde α₀
  have hH₀_fac : hankelMatrix S hr₀ = V₀ᵀ * Matrix.diagonal x₀ * V₀ := by
    ext u v
    simp only [hankelMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, V₀,
      Matrix.vandermonde_apply, Matrix.diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, hS_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_add]
    ring
  have hdetV₀ : V₀.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα₀_inj
  have hdetH₀ : (hankelMatrix S hr₀).det ≠ 0 := by
    rw [hH₀_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hprod : ∏ a : Fin r₀, x₀ a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hx₀_ne a
    exact mul_ne_zero (mul_ne_zero hdetV₀ hprod) hdetV₀
  -- Step 2: locator polynomial `Λ₀ = ∏ (X - α₀ a)` annihilates every larger Hankel matrix.
  let Λ₀ : Polynomial (ZMod p) := ∏ a : Fin r₀, (Polynomial.X - Polynomial.C (α₀ a))
  have hΛ₀_monic : Λ₀.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ =>
    Polynomial.monic_X_sub_C (α₀ a)
  have hΛ₀_deg : Λ₀.natDegree = r₀ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (α₀ a)]
    simp
  have hΛ₀_lead : Λ₀.coeff r₀ = 1 := by
    rw [← hΛ₀_deg]
    exact hΛ₀_monic.leadingCoeff
  have hΛ₀_eval : ∀ a : Fin r₀, Λ₀.eval (α₀ a) = 0 := by
    intro a
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ a) (by simp)
  have hΛ₀_expand : ∀ z : ZMod p,
      Λ₀.eval z = z ^ r₀ + ∑ j : Fin r₀, Λ₀.coeff j.1 * z ^ j.1 := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (show Λ₀.natDegree < r₀ + 1 by omega), sum_range_succ,
      hΛ₀_lead, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]
  have hdetgt : ∀ (r : ℕ) (hr : r ≤ k), r₀ < r → (hankelMatrix S hr).det = 0 := by
    intro r hr hlt
    let v : Fin r → ZMod p := fun b => if b.1 ≤ r₀ then Λ₀.coeff b.1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun h0 ⟨r₀, hlt⟩
      simp [v, hΛ₀_lead] at h1
    have hker : (hankelMatrix S hr).mulVec v = 0 := by
      funext u
      simp only [Matrix.mulVec, dotProduct, hankelMatrix, Matrix.of_apply, Pi.zero_apply, hS_eq]
      calc ∑ b : Fin r, (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + b.1)) * v b
          = ∑ b : Fin r, ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * (v b * α₀ a ^ b.1) := by
            refine sum_congr rfl fun b _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [pow_add]; ring
        _ = ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * ∑ b : Fin r, v b * α₀ a ^ b.1 := by
            rw [sum_comm]
            refine sum_congr rfl fun a _ => (mul_sum _ _ _).symm
        _ = ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * Λ₀.eval (α₀ a) := by
            refine sum_congr rfl fun a _ => ?_
            congr 1
            rw [Polynomial.eval_eq_sum_range' (show Λ₀.natDegree < r₀ + 1 by omega)]
            have hsum_v : ∑ b : Fin r, v b * α₀ a ^ b.1 =
                ∑ b ∈ range r, (if b ≤ r₀ then Λ₀.coeff b else 0) * α₀ a ^ b := by
              rw [← Fin.sum_univ_eq_sum_range]
            rw [hsum_v]
            have hsub : range (r₀ + 1) ⊆ range r := range_mono (by omega)
            rw [← sum_subset hsub]
            · refine sum_congr rfl fun b hb => ?_
              have hle : b ≤ r₀ := Nat.lt_succ_iff.mp (mem_range.mp hb)
              simp [hle]
            · intro b _ hb
              have hgt : ¬ b ≤ r₀ := fun h => hb (mem_range.mpr (Nat.lt_succ_of_le h))
              simp [hgt]
        _ = 0 := by simp [hΛ₀_eval]
    by_contra hdet_ne
    have hmul := congrArg (fun w => (hankelMatrix S hr)⁻¹.mulVec w) hker
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hv_ne hmul
  -- Step 3: `hankelRank S` equals `r₀`, and the recovered polynomial `Λ` equals `Λ₀`.
  have hrank : (hankelRank S).1 = r₀ := hankelRank_go_eq S hr₀ hdetH₀ hdetgt k le_rfl hr₀
  have hc₀_sol : (hankelMatrix S hr₀).mulVec (fun b : Fin r₀ => Λ₀.coeff b.1) =
      -(fun u : Fin r₀ => S ⟨u.1 + r₀, by omega⟩) := by
    funext u
    simp only [Matrix.mulVec, dotProduct, hankelMatrix, Matrix.of_apply, Pi.neg_apply, hS_eq]
    have hsum0 : ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * Λ₀.eval (α₀ a) = 0 := by simp [hΛ₀_eval]
    have hexp : ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * Λ₀.eval (α₀ a) =
        (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + r₀)) +
          ∑ b : Fin r₀, (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + b.1)) * Λ₀.coeff b.1 := by
      calc ∑ a : Fin r₀, x₀ a * α₀ a ^ u.1 * Λ₀.eval (α₀ a)
          = ∑ a : Fin r₀, (x₀ a * α₀ a ^ (u.1 + r₀) +
              ∑ b : Fin r₀, x₀ a * α₀ a ^ (u.1 + b.1) * Λ₀.coeff b.1) := by
            refine sum_congr rfl fun a _ => ?_
            rw [hΛ₀_expand, mul_add, mul_sum]
            congr 1
            · rw [pow_add]; ring
            · refine sum_congr rfl fun b _ => ?_
              rw [pow_add]; ring
        _ = (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + r₀)) +
              ∑ a : Fin r₀, ∑ b : Fin r₀, x₀ a * α₀ a ^ (u.1 + b.1) * Λ₀.coeff b.1 :=
            sum_add_distrib
        _ = (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + r₀)) +
              ∑ b : Fin r₀, (∑ a : Fin r₀, x₀ a * α₀ a ^ (u.1 + b.1)) * Λ₀.coeff b.1 := by
            congr 1
            rw [sum_comm]
            refine sum_congr rfl fun b _ => (sum_mul _ _ _).symm
    rw [hexp] at hsum0
    exact eq_neg_of_add_eq_zero_right hsum0
  have hc_eq : -((hankelMatrix S hr₀)⁻¹.mulVec (fun u : Fin r₀ => S ⟨u.1 + r₀, by omega⟩)) =
      fun b : Fin r₀ => Λ₀.coeff b.1 := by
    have hmul := congrArg (fun w => (hankelMatrix S hr₀)⁻¹.mulVec w) hc₀_sol
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetH₀),
      Matrix.one_mulVec, Matrix.mulVec_neg] at hmul
    exact hmul.symm
  -- Step 4: unfold `pronyDecode`, substitute `hankelRank S`, and finish via Vandermonde.
  have hrank_sub : hankelRank S = ⟨r₀, hr₀⟩ := Subtype.ext hrank
  have hΛ_eq :
      Polynomial.X ^ r₀ +
        ∑ j : Fin r₀,
          Polynomial.C ((-((hankelMatrix S hr₀)⁻¹.mulVec
              fun a : Fin r₀ => S ⟨a.1 + r₀, by omega⟩)) j) *
            Polynomial.X ^ j.1 = Λ₀ := by
    rw [hc_eq]
    ext d
    have hcoeff_sum : ∀ (s : Finset (Fin r₀)) (f : Fin r₀ → Polynomial (ZMod p)),
        (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [sum_insert ha]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < r₀
    · have hne : d ≠ r₀ := by omega
      simp only [hne, ↓reduceIte, zero_add]
      rw [sum_eq_single ⟨d, hd⟩]
      · simp
      · intro j _ hj
        have : d ≠ j.1 := fun h => hj (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · by_cases hdeq : d = r₀
      · subst hdeq
        simp only [↓reduceIte, hΛ₀_lead]
        have h0 : ∑ j : Fin r₀, (if r₀ = j.1 then Λ₀.coeff j.1 else 0) = 0 :=
          sum_eq_zero fun j _ => by simp [show r₀ ≠ j.1 by omega]
        rw [h0, add_zero]
      · have hgt : Λ₀.natDegree < d := by omega
        simp only [hdeq, ↓reduceIte, zero_add, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        exact sum_eq_zero fun j _ => by simp [show d ≠ j.1 by omega]
  have hT_eq :
      (univ.filter fun j : Fin N =>
        (Polynomial.X ^ r₀ +
          ∑ m : Fin r₀,
            Polynomial.C ((-((hankelMatrix S hr₀)⁻¹.mulVec fun a : Fin r₀ =>
              S ⟨a.1 + r₀, by omega⟩)) m) * Polynomial.X ^ m.1).eval
          ((j.1 + 1 : ℕ) : ZMod p) = 0) = T₀ := by
    rw [hΛ_eq]
    ext j
    simp only [mem_filter, mem_univ, true_and, Λ₀, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      have hje : j = (e₀ a).1 := zmod_cast_succ_inj hNp ha
      rw [hje]
      exact (e₀ a).2
    · intro hj
      refine ⟨e₀.symm ⟨j, hj⟩, ?_⟩
      simp [α₀]
  have hvals : (V₀ᵀ)⁻¹.mulVec (fun j : Fin r₀ => S ⟨j.1, by omega⟩) = x₀ := by
    have hV_mul : V₀ᵀ.mulVec x₀ = fun j : Fin r₀ => S ⟨j.1, by omega⟩ := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V₀, Matrix.vandermonde_apply,
        hS_eq]
      exact sum_congr rfl fun a _ => mul_comm _ _
    have hdetVt : V₀ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdetV₀
    rw [← hV_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetVt),
      Matrix.one_mulVec]
  change pronyDecode N M p k S = x
  rw [pronyDecode, hrank_sub]
  simp only [pronyDecodeAt, hT_eq]
  funext i
  simp only [pronyDecodeOnSupport]
  have hcard : T₀.card = r₀ := rfl
  simp only [hcard, ↓reduceDIte]
  by_cases hi : i ∈ T₀
  · simp only [hi, ↓reduceDIte]
    change liftSymmetric p M (((V₀ᵀ)⁻¹.mulVec fun j : Fin r₀ => S ⟨j.1, by omega⟩)
      (e₀.symm ⟨i, hi⟩)) = x i
    rw [hvals]
    simp only [x₀, OrderIso.apply_symm_apply]
    exact liftSymmetric_intCast hMp (hbound i)
  · simp only [hi, ↓reduceDIte]
    have : x i = 0 := by
      by_contra hne
      exact hi (by simp [T₀, vecSupport, hne])
    exact this.symm

/-- Deterministic single-pass streaming algorithm for **Fact 2.1** (`fact:sp-rec`) using `2 * k`
Vandermonde power-sum syndromes modulo a prime `p`. -/
noncomputable def sparseRecoveryAlg (N M p k : ℕ) [Fact p.Prime] :
    Streaming.Algorithm (Fin (2 * k) → ZMod p) (Fin N × ℤ) (Fin N → ℤ) where
  init := 0
  update q u j := q j + (u.2 : ZMod p) * ((u.1.1 + 1 : ℕ) : ZMod p) ^ j.1
  output := pronyDecode N M p k

theorem sparseRecoveryAlg_state (N M p k : ℕ) [Fact p.Prime] (s : List (Fin N × ℤ)) :
    (sparseRecoveryAlg N M p k).state s = syndrome p k (streamVec s) := by
  have haux : ∀ (s : List (Fin N × ℤ)) (x : Fin N → ℤ),
      (sparseRecoveryAlg N M p k).stateFrom (syndrome p k x) s =
        syndrome p k (s.foldl (fun y u => Function.update y u.1 (y u.1 + u.2)) x) := by
    intro s
    induction s with
    | nil => intro x; rfl
    | cons u rest ih =>
      intro x
      simp only [Algorithm.stateFrom_cons, List.foldl_cons]
      have hstep : (sparseRecoveryAlg N M p k).update (syndrome p k x) u =
          syndrome p k (Function.update x u.1 (x u.1 + u.2)) := by
        funext j
        simp only [sparseRecoveryAlg, syndrome]
        rw [← add_sum_erase _ _ (mem_univ u.1), ← add_sum_erase _ _ (mem_univ u.1)]
        have hrest :
            ∑ i ∈ univ.erase u.1,
              ((Function.update x u.1 (x u.1 + u.2) i : ℤ) : ZMod p) *
                ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 =
            ∑ i ∈ univ.erase u.1, (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 := by
          refine sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (mem_erase.mp hi).1]
        rw [hrest, Function.update_self]
        push_cast
        ring
      rw [hstep]
      exact ih _
  have h0 : (sparseRecoveryAlg N M p k).init = syndrome p k (0 : Fin N → ℤ) := by
    funext j; simp [sparseRecoveryAlg, syndrome]
  rw [Algorithm.state, h0, haux, streamVec]

/-- **Fact 2.1** (`fact:sp-rec`, Sparse Recovery): for all `N, M, k`, there exists a deterministic
single-pass streaming algorithm using at most
`2 * k * (Nat.log 2 (2 * (max N (2 * M + 1) + 1)) + 1)` bits (`O(k * log (N + M))` bits,
independent of stream length) that recovers `streamVec s` exactly whenever
`streamVec s ∈ [-M, M]^N` has at most `k` nonzero entries. -/
theorem sparseRecovery_fact (N M k : ℕ) :
    ∃ (σ : Type) (A : Streaming.Algorithm σ (Fin N × ℤ) (Fin N → ℤ)),
      (∀ m : ℕ, A.SpaceLE m (2 * k * (Nat.log 2 (2 * (max N (2 * M + 1) + 1)) + 1))) ∧
      ∀ s : List (Fin N × ℤ),
        (∀ i, |streamVec s i| ≤ M) → (vecSupport (streamVec s)).card ≤ k →
          A.run s = streamVec s := by
  let Q := max N (2 * M + 1) + 1
  have hQ0 : Q ≠ 0 := by omega
  obtain ⟨p, hp, hQp, hp2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q hQ0
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨Fin (2 * k) → ZMod p, sparseRecoveryAlg N M p k, ?_, ?_⟩
  · intro m
    refine Algorithm.spaceLE_of_card_le ?_
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hp_le : p ≤ 2 ^ (Nat.log 2 (2 * Q) + 1) :=
      hp2Q.trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (2 * Q)))
    calc p ^ (2 * k)
        ≤ (2 ^ (Nat.log 2 (2 * Q) + 1)) ^ (2 * k) := Nat.pow_le_pow_left hp_le _
      _ = 2 ^ (2 * k * (Nat.log 2 (2 * Q) + 1)) := by rw [← pow_mul, mul_comm]
  · intro s hbound hsparse
    rw [Algorithm.run, sparseRecoveryAlg_state]
    exact pronyDecode_syndrome (by omega) (by omega) hbound hsparse

end SparseRecovery

attribute [nolint defsWithUnderscore] hankelMatrix hankelRank liftSymmetric pronyDecode
  sparseRecoveryAlg streamVec syndrome vecSupport

end Papers.arxiv_2607_15260
