/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Ferrante, "On the Lyapunov equation
   with the state matrix in companion form", arXiv:2606.16492 (v1),
   https://arxiv.org/abs/2606.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cauchy-Like Elementary Symmetric Matrices and Companion Lyapunov Equations

This module develops integer-indexed elementary symmetric polynomials on finite tuples and
omission subsets, Ferrante's positive semidefiniteness theorem for Cauchy-like elementary
symmetric matrices, invertibility, Gramian representation, and smooth dependence of the
transpose continuous Lyapunov operator at Hurwitz-stable matrices, and the canonical open-conjecture
predicate for entrywise nonnegativity of companion Lyapunov solutions:

1. **Integer-indexed elementary symmetric polynomials (`IntEsymm`)**:
   `Matrix.intEsymm`, `Matrix.esymmTuple`, and `Matrix.esymmOmit` extending `Multiset.esymm` by
   `0` at negative integers, with boundary evaluations, the Pascal recurrence
   `Matrix.intEsymm_cons`, tuple-omission identities (`Matrix.esymmTuple_eq_esymmOmit_add_mul`,
   `Matrix.esymmOmit_castSucc`, `Matrix.esymmOmit_last`), support vanishing, and strict positivity
   for positive tuples (`Matrix.esymmTuple_pos_of_pos`, `Matrix.esymmOmit_pos_of_pos`).
2. **Ferrante's Cauchy-like positive semidefiniteness theorem (`EsymmCauchyLike`)**:
   symmetry and positive semidefiniteness of `Matrix.esymmCauchyLikeNum` for all `a, b : ℤ` and
   positive injective tuples `lam : Fin n → ℝ` (`Matrix.posSemidef_esymmCauchyLikeNum`), proved by
   Schur-complement induction and a four-term Cauchy-like polynomial identity, together with the
   ratio-normalized corollary `Matrix.posSemidef_esymmCauchyLike`.
3. **Transpose Lyapunov operator, smoothness, and Gramian formula (`TransposeLyapunov`)**:
   `Matrix.lyapunovTransposeMap` (`X ↦ Aᵀ * X + X * A = sylvesterMap Aᵀ (-A)`), the algebraic
   solver `Matrix.lyapunovTransposeSolve`, unit invertibility and unique solvability for
   Hurwitz-stable matrices (`Matrix.IsHurwitzStable.isUnit_lyapunovTransposeMap`,
   `Matrix.IsHurwitzStable.mul_lyapunovTransposeSolve_add`,
   `Matrix.IsHurwitzStable.lyapunovTransposeSolve_eq_of_eq`), the controllability Gramian
   representation `Matrix.IsHurwitzStable.lyapunovTransposeSolve_neg_mul_transpose_eq_gramian`,
   and `C^∞` smoothness (`Matrix.contDiffAt_lyapunovTransposeSolve_of_hurwitz`).
4. **Canonical open conjecture (`FortunaCompanionLyapunov`)**:
   `Matrix.FortunaCompanionLyapunovConjecture` (Fortuna and Ferrante, `arXiv:2606.16492v1`)
   together with `Matrix.fortunaCompanionLyapunovConjecture_def`,
   `Matrix.fortunaCompanionLyapunovConjecture_iff`, and Hurwitz stability of companion matrices
   with left-half-plane roots.
5. **Concrete `Fin 2` witnesses (`CompanionLyapunovWitnesses`)**:
   explicit `2 × 2` positive semidefinite Cauchy-like matrices and companion Lyapunov solutions.

## Main declarations

- `Matrix.intEsymm`, `Matrix.intEsymm_def`, `Matrix.intEsymm_zero`, `Matrix.intEsymm_of_neg`,
  `Matrix.intEsymm_natCast`, `Matrix.intEsymm_of_card_lt`, `Matrix.intEsymm_cons`.
- `Matrix.esymmTuple`, `Matrix.esymmTuple_def`, `Matrix.esymmOmit`, `Matrix.esymmOmit_def`,
  `Matrix.esymmTuple_zero`, `Matrix.esymmOmit_zero`, `Matrix.esymmTuple_of_neg`,
  `Matrix.esymmOmit_eq_zero_of_lt`, `Matrix.esymmOmit_eq_zero_of_ge`,
  `Matrix.esymmTuple_eq_esymmOmit_add_mul`, `Matrix.esymmOmit_last`, `Matrix.esymmOmit_castSucc`,
  `Matrix.esymmTuple_pos_of_pos`, `Matrix.esymmOmit_pos_of_pos`.
- `Matrix.esymmCauchyLikeNum`, `Matrix.esymmCauchyLikeNum_def`, `Matrix.esymmCauchyLikeNum_apply`,
  `Matrix.isSymm_esymmCauchyLikeNum`, `Matrix.posSemidef_esymmCauchyLikeNum`,
  `Matrix.esymmCauchyLike`, `Matrix.esymmCauchyLike_def`, `Matrix.esymmCauchyLike_apply`,
  `Matrix.isSymm_esymmCauchyLike`, `Matrix.posSemidef_esymmCauchyLike`.
- `Matrix.lyapunovTransposeMap`, `Matrix.lyapunovTransposeMap_def`,
  `Matrix.lyapunovTransposeMap_apply`, `Matrix.lyapunovTransposeMap_eq_add`,
  `Matrix.lyapunovTransposeSolve`, `Matrix.lyapunovTransposeSolve_def`,
  `Matrix.IsHurwitzStable.isUnit_lyapunovTransposeMap`,
  `Matrix.IsHurwitzStable.mul_lyapunovTransposeSolve_add`,
  `Matrix.IsHurwitzStable.lyapunovTransposeSolve_eq_of_eq`,
  `Matrix.IsHurwitzStable.lyapunovTransposeSolve_neg_mul_transpose_eq_gramian`,
  `Matrix.contDiffAt_lyapunovTransposeSolve_of_isUnit`,
  `Matrix.contDiffAt_lyapunovTransposeSolve_of_hurwitz`,
  `Matrix.continuousAt_lyapunovTransposeSolve_of_hurwitz`.
- `Matrix.FortunaCompanionLyapunovConjecture`, `Matrix.fortunaCompanionLyapunovConjecture_def`,
  `Matrix.fortunaCompanionLyapunovConjecture_iff`,
  `Matrix.isHurwitzStable_companion_of_forall_re_neg`.
- `Matrix.posSemidef_esymmCauchyLikeNum_finTwo_witness`,
  `Matrix.posSemidef_esymmCauchyLike_finTwo_witness`,
  `Matrix.companion_finTwo_lyapunovTransposeSolve_witness`.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
noncomputable section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Integer-Indexed Elementary Symmetric Polynomials on Tuples -/

section IntEsymm

/-- Integer-indexed elementary symmetric polynomial of a multiset `s`, extending `Multiset.esymm`
by `0` at negative integers `m < 0`. -/
def intEsymm {R : Type*} [CommSemiring R] (s : Multiset R) (m : ℤ) : R :=
  if 0 ≤ m then s.esymm m.toNat else 0

/-- Definitional expansion of `Matrix.intEsymm`. -/
theorem intEsymm_def {R : Type*} [CommSemiring R] (s : Multiset R) (m : ℤ) :
    intEsymm s m = if 0 ≤ m then s.esymm m.toNat else 0 := rfl

/-- At degree `m = 0`, `Matrix.intEsymm s 0` equals `1`. -/
@[simp, grind =]
theorem intEsymm_zero {R : Type*} [CommSemiring R] (s : Multiset R) :
    intEsymm s 0 = 1 := by
  simp [intEsymm_def]

/-- At any negative integer degree `m < 0`, `Matrix.intEsymm s m` vanishes. -/
@[simp, grind =]
theorem intEsymm_of_neg {R : Type*} [CommSemiring R] (s : Multiset R) {m : ℤ} (hm : m < 0) :
    intEsymm s m = 0 := by
  rw [intEsymm_def, ite_eq_right (not_le.mpr hm)]

/-- At a nonnegative integer degree `(k : ℕ)`, `Matrix.intEsymm s k` reduces to `s.esymm k`. -/
@[simp]
theorem intEsymm_natCast {R : Type*} [CommSemiring R] (s : Multiset R) (k : ℕ) :
    intEsymm s k = s.esymm k := by
  simp [intEsymm_def]

/-- When `(s.card : ℤ) < m`, `Matrix.intEsymm s m` vanishes. -/
theorem intEsymm_of_card_lt {R : Type*} [CommSemiring R] {s : Multiset R} {m : ℤ}
    (h : (s.card : ℤ) < m) :
    intEsymm s m = 0 := by
  rw [intEsymm_def]
  split_ifs with hm
  · exact Multiset.esymm_of_card_lt (by omega)
  · rfl

private lemma multiset_esymm_cons {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.esymm, Multiset.esymm]
  congr 1
  rw [Multiset.map_map]
  have hcomp : Multiset.prod ∘ Multiset.cons x = fun t : Multiset R ↦ x * t.prod := by
    ext t
    exact Multiset.prod_cons x t
  rw [hcomp, Multiset.sum_map_mul_left]

/-- **Pascal recurrence for `Matrix.intEsymm`**: for every `x : R`, `s : Multiset R`, and `m : ℤ`,
`intEsymm (x ::ₘ s) m = intEsymm s m + x * intEsymm s (m - 1)`. -/
theorem intEsymm_cons {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (m : ℤ) :
    intEsymm (x ::ₘ s) m = intEsymm s m + x * intEsymm s (m - 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm1 : m - 1 < 0 := sub_lt_zero.mpr (hm.trans zero_lt_one)
    rw [intEsymm_of_neg _ hm, intEsymm_of_neg _ hm, intEsymm_of_neg _ hm1, mul_zero, add_zero]
  · have hm1 : (0 : ℤ) - 1 < 0 := by norm_num
    rw [intEsymm_zero, intEsymm_zero, intEsymm_of_neg _ hm1, mul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [intEsymm_natCast, intEsymm_natCast, hk1, intEsymm_natCast]
    exact multiset_esymm_cons x s k

/-- The integer-indexed elementary symmetric polynomial of degree `m : ℤ` evaluated on a finite
tuple `lam : Fin n → R`. -/
def esymmTuple {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) (m : ℤ) : R :=
  intEsymm (Finset.univ.val.map lam) m

/-- Definitional expansion of `Matrix.esymmTuple`. -/
theorem esymmTuple_def {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) (m : ℤ) :
    esymmTuple lam m = intEsymm (Finset.univ.val.map lam) m := rfl

/-- The integer-indexed elementary symmetric polynomial of degree `m : ℤ` evaluated on the
tuple `lam : Fin n → R` with its `i`-th entry omitted. -/
def esymmOmit {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) (i : Fin n) (m : ℤ) : R :=
  intEsymm ((Finset.univ.erase i).val.map lam) m

/-- Definitional expansion of `Matrix.esymmOmit`. -/
theorem esymmOmit_def {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) (i : Fin n)
    (m : ℤ) :
    esymmOmit lam i m = intEsymm ((Finset.univ.erase i).val.map lam) m := rfl

/-- At degree `m = 0`, `Matrix.esymmTuple lam 0` equals `1`. -/
@[simp, grind =]
theorem esymmTuple_zero {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) :
    esymmTuple lam 0 = 1 :=
  intEsymm_zero _

/-- At degree `m = 0`, `Matrix.esymmOmit lam i 0` equals `1`. -/
@[simp, grind =]
theorem esymmOmit_zero {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) (i : Fin n) :
    esymmOmit lam i 0 = 1 :=
  intEsymm_zero _

/-- At any negative integer degree `m < 0`, `Matrix.esymmTuple lam m` vanishes. -/
@[simp, grind =]
theorem esymmTuple_of_neg {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R) {m : ℤ}
    (hm : m < 0) :
    esymmTuple lam m = 0 :=
  intEsymm_of_neg _ hm

/-- At any negative integer degree `m < 0`, `Matrix.esymmOmit lam i m` vanishes. -/
@[simp, grind =]
theorem esymmOmit_eq_zero_of_lt {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (i : Fin n) {m : ℤ} (hm : m < 0) :
    esymmOmit lam i m = 0 :=
  intEsymm_of_neg _ hm

/-- When `(n : ℤ) ≤ m`, `Matrix.esymmOmit lam i m` vanishes because only `n - 1` entries remain. -/
theorem esymmOmit_eq_zero_of_ge {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (i : Fin n) {m : ℤ} (hm : (n : ℤ) ≤ m) :
    esymmOmit lam i m = 0 := by
  apply intEsymm_of_card_lt
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have hn : 0 < n := i.pos
  omega

/-- Splitting `Matrix.esymmTuple lam m` by isolating entry `i : Fin n`:
`esymmTuple lam m = esymmOmit lam i m + lam i * esymmOmit lam i (m - 1)`. -/
theorem esymmTuple_eq_esymmOmit_add_mul {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (i : Fin n) (m : ℤ) :
    esymmTuple lam m = esymmOmit lam i m + lam i * esymmOmit lam i (m - 1) := by
  rw [esymmTuple_def, esymmOmit_def, esymmOmit_def]
  have hval : (Finset.univ : Finset (Fin n)).val =
      i ::ₘ (Finset.univ.erase i).val := by
    rw [Finset.erase_val]
    exact (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ i))).symm
  rw [hval, Multiset.map_cons, intEsymm_cons]

/-- Omitting the last coordinate `Fin.last n` from `lam : Fin (n + 1) → R` recovers
`esymmTuple (lam ∘ Fin.castSucc) m`. -/
theorem esymmOmit_last {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin (n + 1) → R) (m : ℤ) :
    esymmOmit lam (Fin.last n) m = esymmTuple (lam ∘ Fin.castSucc) m := by
  rw [esymmOmit_def, esymmTuple_def]
  congr 1
  have herase : (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) =
      (Finset.univ : Finset (Fin n)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [(Fin.castSucc_lt_last _).ne]
    · simp [(Fin.castSucc_lt_last j).ne]
  rw [herase, Finset.map_val, Multiset.map_map]
  rfl

/-- Pascal expansion of `esymmOmit lam i.castSucc m` for `lam : Fin (n + 1) → R` and `i : Fin n`
by isolating the final coordinate `lam (Fin.last n)`. -/
theorem esymmOmit_castSucc {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin (n + 1) → R)
    (i : Fin n) (m : ℤ) :
    esymmOmit lam i.castSucc m =
      esymmOmit (lam ∘ Fin.castSucc) i m +
        lam (Fin.last n) * esymmOmit (lam ∘ Fin.castSucc) i (m - 1) := by
  rw [esymmOmit_def, esymmOmit_def, esymmOmit_def]
  have hmem : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne', Finset.mem_univ _⟩
  have herase2 : ((Finset.univ : Finset (Fin (n + 1))).erase i.castSucc).erase (Fin.last n) =
      ((Finset.univ : Finset (Fin n)).erase i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [(Fin.castSucc_lt_last _).ne]
    · simp [(Fin.castSucc_lt_last j).ne]
  have hval : ((Finset.univ : Finset (Fin (n + 1))).erase i.castSucc).val =
      Fin.last n ::ₘ (((Finset.univ : Finset (Fin n)).erase i).val.map Fin.castSucc) := by
    have hc := (Multiset.cons_erase (Finset.mem_val.mpr hmem)).symm
    rwa [← Finset.erase_val, herase2, Finset.map_val] at hc
  have hmap : Multiset.map lam ((Finset.univ : Finset (Fin (n + 1))).erase i.castSucc).val =
      lam (Fin.last n) ::ₘ Multiset.map (lam ∘ Fin.castSucc) ((Finset.univ.erase i).val) := by
    rw [hval, Multiset.map_cons, Multiset.map_map]
  rw [hmap, intEsymm_cons]

private lemma multiset_esymm_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Multiset R} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    0 ≤ s.esymm k := by
  rw [Multiset.esymm]
  refine Multiset.sum_nonneg fun y hy ↦ ?_
  rw [Multiset.mem_map] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact Multiset.prod_nonneg fun x hx ↦
    hs x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hx)

private lemma multiset_esymm_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Multiset R} (hs : ∀ x ∈ s, 0 < x) {k : ℕ}
    (hk : k ≤ s.card) :
    0 < s.esymm k := by
  induction s using Multiset.induction generalizing k with
  | empty =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    cases k with
    | zero => simp
    | succ k =>
      rw [multiset_esymm_cons]
      rw [Multiset.card_cons] at hk
      exact add_pos_of_nonneg_of_pos
        (multiset_esymm_nonneg (fun x hx ↦ (ht x hx).le) (k + 1))
        (mul_pos ha (ih ht (Nat.le_of_succ_le_succ hk)))

/-- Over a strictly ordered commutative ring, if every entry of `lam : Fin n → R` is strictly
positive and `0 ≤ m ≤ n`, then `esymmTuple lam m > 0`. -/
theorem esymmTuple_pos_of_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {lam : Fin n → R} (hpos : ∀ i, 0 < lam i)
    {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ n) :
    0 < esymmTuple lam m := by
  rw [esymmTuple_def, intEsymm_def, ite_eq_left hm0]
  refine multiset_esymm_pos ?_ ?_
  · intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hpos i
  · rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    omega

/-- Over a strictly ordered commutative ring, if every entry of `lam : Fin n → R` is strictly
positive and `0 ≤ m < n`, then `esymmOmit lam i m > 0`. -/
theorem esymmOmit_pos_of_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {lam : Fin n → R} (hpos : ∀ i, 0 < lam i)
    (i : Fin n) {m : ℤ} (hm0 : 0 ≤ m) (hmn : m < n) :
    0 < esymmOmit lam i m := by
  rw [esymmOmit_def, intEsymm_def, ite_eq_left hm0]
  refine multiset_esymm_pos ?_ ?_
  · intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact hpos j
  · rw [Multiset.card_map, ← Finset.card_def, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have hn : 0 < n := i.pos
    omega

end IntEsymm

/-! ### 2. Ferrante's Cauchy-Like Positive Semidefiniteness Theorem -/

section EsymmCauchyLike

/-- Numerator-form elementary symmetric Cauchy-like matrix associated to `lam : Fin n → ℝ` and
integer degrees `a, b : ℤ`, with `(i, j)`-entry
`(esymmOmit lam i a * esymmOmit lam j b + esymmOmit lam j a * esymmOmit lam i b) / (lam i + lam j)`.
-/
def esymmCauchyLikeNum {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (esymmOmit lam i a * esymmOmit lam j b + esymmOmit lam j a * esymmOmit lam i b) /
      (lam i + lam j)

/-- Definitional expansion of `Matrix.esymmCauchyLikeNum`. -/
theorem esymmCauchyLikeNum_def {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) :
    esymmCauchyLikeNum lam a b =
      Matrix.of fun i j ↦
        (esymmOmit lam i a * esymmOmit lam j b + esymmOmit lam j a * esymmOmit lam i b) /
          (lam i + lam j) := rfl

/-- Entrywise evaluation of `Matrix.esymmCauchyLikeNum`. -/
@[simp, grind =]
theorem esymmCauchyLikeNum_apply {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) (i j : Fin n) :
    esymmCauchyLikeNum lam a b i j =
      (esymmOmit lam i a * esymmOmit lam j b + esymmOmit lam j a * esymmOmit lam i b) /
        (lam i + lam j) := rfl

/-- `Matrix.esymmCauchyLikeNum lam a b` is symmetric for every `lam : Fin n → ℝ` and `a, b : ℤ`. -/
theorem isSymm_esymmCauchyLikeNum {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) :
    (esymmCauchyLikeNum lam a b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, esymmCauchyLikeNum_apply]
  rw [add_comm (esymmOmit lam j a * esymmOmit lam i b), add_comm (lam j)]

private lemma dotProduct_mulVec_castSucc_eq_schur {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hM : M.IsSymm)
    (hd : M (Fin.last n) (Fin.last n) ≠ 0) (x : Fin (n + 1) → ℝ) :
    let u : Fin n → ℝ := fun i ↦ x i.castSucc
    let t : ℝ := x (Fin.last n)
    let d : ℝ := M (Fin.last n) (Fin.last n)
    let b : Fin n → ℝ := fun i ↦ M i.castSucc (Fin.last n)
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ M i.castSucc j.castSucc - b i * b j / d
    x ⬝ᵥ (M *ᵥ x) = u ⬝ᵥ (S *ᵥ u) + d * (t + (∑ i : Fin n, b i * u i) / d) ^ 2 := by
  intro u t d b S
  have h1 : x ⬝ᵥ (M *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, u i * (M i.castSucc j.castSucc * u j)) +
        2 * t * (∑ i : Fin n, b i * u i) + d * t ^ 2 := by
    change (∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1), M i j * x j) = _
    rw [Fin.sum_univ_castSucc]
    have hrow : ∑ i : Fin n, x i.castSucc * (∑ j : Fin (n + 1), M i.castSucc j * x j) =
        (∑ i : Fin n, ∑ j : Fin n, u i * (M i.castSucc j.castSucc * u j)) +
          t * (∑ i : Fin n, b i * u i) := by
      have hterm : ∀ i : Fin n, x i.castSucc * (∑ j : Fin (n + 1), M i.castSucc j * x j) =
          (∑ j : Fin n, u i * (M i.castSucc j.castSucc * u j)) + t * (b i * u i) := fun i ↦ by
        rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        congr 1
        dsimp only [u, t, b]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlast : x (Fin.last n) * (∑ j : Fin (n + 1), M (Fin.last n) j * x j) =
        t * (∑ i : Fin n, b i * u i) + d * t ^ 2 := by
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      have hsum : (∑ j : Fin n, x (Fin.last n) * (M (Fin.last n) j.castSucc * x j.castSucc)) =
          t * (∑ i : Fin n, b i * u i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : M (Fin.last n) j.castSucc = b j :=
          congrFun (congrFun hM j.castSucc) (Fin.last n)
        rw [hsym]
      rw [hsum]
      dsimp only [t, d]
      ring
    rw [hrow, hlast]
    ring
  have h2 : u ⬝ᵥ (S *ᵥ u) =
      (∑ i : Fin n, ∑ j : Fin n, u i * (M i.castSucc j.castSucc * u j)) -
        (∑ i : Fin n, b i * u i) ^ 2 / d := by
    change (∑ i : Fin n, u i * ∑ j : Fin n, (M i.castSucc j.castSucc - b i * b j / d) * u j) = _
    have hsplit : ∀ i : Fin n,
        u i * (∑ j : Fin n, (M i.castSucc j.castSucc - b i * b j / d) * u j) =
          (∑ j : Fin n, u i * (M i.castSucc j.castSucc * u j)) -
            (b i * u i) * (∑ j : Fin n, b j * u j) / d := fun i ↦ by
      rw [Finset.mul_sum]
      have hinner : (∑ j : Fin n, u i * ((M i.castSucc j.castSucc - b i * b j / d) * u j)) =
          ∑ j : Fin n,
            (u i * (M i.castSucc j.castSucc * u j) - (b i * u i * (b j * u j)) / d) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum (a := b i * u i)]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul, sq]
  have hsq : d * (t + (∑ i : Fin n, b i * u i) / d) ^ 2 =
      d * t ^ 2 + 2 * t * (∑ i : Fin n, b i * u i) + (∑ i : Fin n, b i * u i) ^ 2 / d := by
    have h1' : (t + (∑ i : Fin n, b i * u i) / d) ^ 2 =
        t ^ 2 + 2 * t * ((∑ i : Fin n, b i * u i) / d) +
          ((∑ i : Fin n, b i * u i) / d) ^ 2 := by ring
    have h2' : d * (2 * t * ((∑ i : Fin n, b i * u i) / d)) =
        2 * t * (∑ i : Fin n, b i * u i) := by
      rw [← mul_assoc, mul_comm d (2 * t), mul_assoc, mul_div_cancel₀ _ hd]
    rw [h1', mul_add, mul_add, h2', div_pow, sq d, ← mul_div_assoc, mul_div_mul_left _ _ hd]
  rw [h1, h2, hsq]
  ring

private lemma esymmCauchyLikeNum_schur_entry {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hpos : ∀ k, 0 < lam k) (hinj : Function.Injective lam) {a b : ℤ}
    (ha0 : 0 ≤ a) (han : a ≤ n) (hb0 : 0 ≤ b) (hbn : b ≤ n) (i j : Fin n) :
    let lam' : Fin n → ℝ := lam ∘ Fin.castSucc
    let z : ℝ := lam (Fin.last n)
    let Sa : ℝ := esymmTuple lam' a
    let Sb : ℝ := esymmTuple lam' b
    let M := esymmCauchyLikeNum lam a b
    let d : ℝ := M (Fin.last n) (Fin.last n)
    let b_i : ℝ := M i.castSucc (Fin.last n)
    let b_j : ℝ := M j.castSucc (Fin.last n)
    let S_ij : ℝ := M i.castSucc j.castSucc - b_i * b_j / d
    ((lam' i + z) * (lam' j + z)) / ((z - lam' i) * (z - lam' j)) * S_ij =
      esymmCauchyLikeNum lam' a b i j +
        z * (Sa / Sb) * esymmCauchyLikeNum lam' b (b - 1) i j +
        z * (Sb / Sa) * esymmCauchyLikeNum lam' a (a - 1) i j +
        z ^ 2 * esymmCauchyLikeNum lam' (a - 1) (b - 1) i j := by
  intro lam' z Sa Sb M d b_i b_j S_ij
  have hz_pos : 0 < z := hpos (Fin.last n)
  have hxi_pos : 0 < lam' i := hpos i.castSucc
  have hxj_pos : 0 < lam' j := hpos j.castSucc
  have hSa_pos : 0 < Sa := esymmTuple_pos_of_pos (fun k ↦ hpos k.castSucc) ha0 han
  have hSb_pos : 0 < Sb := esymmTuple_pos_of_pos (fun k ↦ hpos k.castSucc) hb0 hbn
  have hz_ne_i : z - lam' i ≠ 0 := by
    intro h
    have heq : lam (Fin.last n) = lam i.castSucc := sub_eq_zero.mp h
    exact (Fin.castSucc_lt_last i).ne (hinj heq).symm
  have hz_ne_j : z - lam' j ≠ 0 := by
    intro h
    have heq : lam (Fin.last n) = lam j.castSucc := sub_eq_zero.mp h
    exact (Fin.castSucc_lt_last j).ne (hinj heq).symm
  have hxij_pos : 0 < lam' i + lam' j := add_pos hxi_pos hxj_pos
  have hxiz_pos : 0 < lam' i + z := add_pos hxi_pos hz_pos
  have hxjz_pos : 0 < lam' j + z := add_pos hxj_pos hz_pos
  have hd_eq : d = Sa * Sb / z := by
    dsimp only [d, M]
    rw [esymmCauchyLikeNum_apply, esymmOmit_last, esymmOmit_last]
    change (Sa * Sb + Sa * Sb) / (z + z) = Sa * Sb / z
    field_simp [hz_pos.ne']
  set a0 : ℝ := esymmOmit lam' i a
  set a1 : ℝ := esymmOmit lam' i (a - 1)
  set b0 : ℝ := esymmOmit lam' i b
  set b1 : ℝ := esymmOmit lam' i (b - 1)
  set ta0 : ℝ := esymmOmit lam' j a
  set ta1 : ℝ := esymmOmit lam' j (a - 1)
  set tb0 : ℝ := esymmOmit lam' j b
  set tb1 : ℝ := esymmOmit lam' j (b - 1)
  have ha0_eq : a0 = Sa - lam' i * a1 :=
    eq_sub_of_add_eq (esymmTuple_eq_esymmOmit_add_mul lam' i a).symm
  have hb0_eq : b0 = Sb - lam' i * b1 :=
    eq_sub_of_add_eq (esymmTuple_eq_esymmOmit_add_mul lam' i b).symm
  have hta0_eq : ta0 = Sa - lam' j * ta1 :=
    eq_sub_of_add_eq (esymmTuple_eq_esymmOmit_add_mul lam' j a).symm
  have htb0_eq : tb0 = Sb - lam' j * tb1 :=
    eq_sub_of_add_eq (esymmTuple_eq_esymmOmit_add_mul lam' j b).symm
  have hMij : M i.castSucc j.castSucc =
      ((a0 + z * a1) * (tb0 + z * tb1) + (ta0 + z * ta1) * (b0 + z * b1)) /
        (lam' i + lam' j) := by
    dsimp only [M]
    rw [esymmCauchyLikeNum_apply, esymmOmit_castSucc, esymmOmit_castSucc,
      esymmOmit_castSucc, esymmOmit_castSucc]
    rfl
  have hbi : b_i = ((a0 + z * a1) * Sb + Sa * (b0 + z * b1)) / (lam' i + z) := by
    dsimp only [b_i, M]
    rw [esymmCauchyLikeNum_apply, esymmOmit_castSucc, esymmOmit_castSucc,
      esymmOmit_last, esymmOmit_last]
    rfl
  have hbj : b_j = ((ta0 + z * ta1) * Sb + Sa * (tb0 + z * tb1)) / (lam' j + z) := by
    dsimp only [b_j, M]
    rw [esymmCauchyLikeNum_apply, esymmOmit_castSucc, esymmOmit_castSucc,
      esymmOmit_last, esymmOmit_last]
    rfl
  have hSij : S_ij = M i.castSucc j.castSucc - b_i * b_j / d := rfl
  rw [hSij, hMij, hbi, hbj, hd_eq]
  simp only [esymmCauchyLikeNum_apply]
  change ((lam' i + z) * (lam' j + z)) / ((z - lam' i) * (z - lam' j)) *
      (((a0 + z * a1) * (tb0 + z * tb1) + (ta0 + z * ta1) * (b0 + z * b1)) /
          (lam' i + lam' j) -
        (((a0 + z * a1) * Sb + Sa * (b0 + z * b1)) / (lam' i + z)) *
          (((ta0 + z * ta1) * Sb + Sa * (tb0 + z * tb1)) / (lam' j + z)) /
          (Sa * Sb / z)) =
    (a0 * tb0 + ta0 * b0) / (lam' i + lam' j) +
      z * (Sa / Sb) * ((b0 * tb1 + tb0 * b1) / (lam' i + lam' j)) +
      z * (Sb / Sa) * ((a0 * ta1 + ta0 * a1) / (lam' i + lam' j)) +
      z ^ 2 * ((a1 * tb1 + ta1 * b1) / (lam' i + lam' j))
  field_simp [hxij_pos.ne', hxiz_pos.ne', hxjz_pos.ne', hz_ne_i, hz_ne_j,
    hSa_pos.ne', hSb_pos.ne', hz_pos.ne']
  rw [ha0_eq, hb0_eq, hta0_eq, htb0_eq]
  ring

/-- **Ferrante's Cauchy-like positive semidefiniteness theorem (numerator form)**: for any
strictly positive injective tuple `lam : Fin n → ℝ` and all integers `a, b : ℤ`, the matrix
`esymmCauchyLikeNum lam a b` is positive semidefinite. -/
theorem posSemidef_esymmCauchyLikeNum {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) (a b : ℤ) :
    (esymmCauchyLikeNum lam a b).PosSemidef := by
  induction n generalizing a b with
  | zero =>
    have hzero : esymmCauchyLikeNum lam a b = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hzero]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    by_cases hrange : a < 0 ∨ b < 0 ∨ (n + 1 : ℤ) ≤ a ∨ (n + 1 : ℤ) ≤ b
    · have hzero : esymmCauchyLikeNum lam a b = 0 := by
        ext i j
        rw [esymmCauchyLikeNum_apply, Matrix.zero_apply]
        rcases hrange with ha | hb | ha | hb
        · rw [esymmOmit_eq_zero_of_lt lam i ha, esymmOmit_eq_zero_of_lt lam j ha]
          ring
        · rw [esymmOmit_eq_zero_of_lt lam j hb, esymmOmit_eq_zero_of_lt lam i hb]
          ring
        · rw [esymmOmit_eq_zero_of_ge lam i ha, esymmOmit_eq_zero_of_ge lam j ha]
          ring
        · rw [esymmOmit_eq_zero_of_ge lam j hb, esymmOmit_eq_zero_of_ge lam i hb]
          ring
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · push Not at hrange
      obtain ⟨ha0, hb0, han, hbn⟩ := hrange
      have han' : a ≤ (n : ℤ) := by omega
      have hbn' : b ≤ (n : ℤ) := by omega
      let lam' : Fin n → ℝ := lam ∘ Fin.castSucc
      have hpos' : ∀ i : Fin n, 0 < lam' i := fun i ↦ hpos i.castSucc
      have hinj' : Function.Injective lam' := fun i j hij ↦
        Fin.castSucc_inj.mp (hinj hij)
      let z : ℝ := lam (Fin.last n)
      have hz_pos : 0 < z := hpos (Fin.last n)
      let Sa : ℝ := esymmTuple lam' a
      let Sb : ℝ := esymmTuple lam' b
      have hSa_pos : 0 < Sa := esymmTuple_pos_of_pos hpos' ha0 han'
      have hSb_pos : 0 < Sb := esymmTuple_pos_of_pos hpos' hb0 hbn'
      let M := esymmCauchyLikeNum lam a b
      let d : ℝ := M (Fin.last n) (Fin.last n)
      have hd_eq : d = Sa * Sb / z := by
        dsimp only [d, M]
        rw [esymmCauchyLikeNum_apply, esymmOmit_last, esymmOmit_last]
        change (Sa * Sb + Sa * Sb) / (z + z) = Sa * Sb / z
        field_simp [hz_pos.ne']
      have hd_pos : 0 < d := by
        rw [hd_eq]
        positivity
      have hM_symm : M.IsSymm := isSymm_esymmCauchyLikeNum lam a b
      have hM_herm : M.IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM_symm.eq
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
      rw [star_trivial]
      let u : Fin n → ℝ := fun i ↦ x i.castSucc
      let t : ℝ := x (Fin.last n)
      let b_vec : Fin n → ℝ := fun i ↦ M i.castSucc (Fin.last n)
      let S : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ M i.castSucc j.castSucc - b_vec i * b_vec j / d
      have hschur := dotProduct_mulVec_castSucc_eq_schur M hM_symm hd_pos.ne' x
      change x ⬝ᵥ (M *ᵥ x) = u ⬝ᵥ (S *ᵥ u) + d * (t + (∑ i : Fin n, b_vec i * u i) / d) ^ 2
        at hschur
      rw [hschur]
      let v : Fin n → ℝ := fun i ↦ ((z - lam' i) / (z + lam' i)) * u i
      have hu_eq : ∀ i : Fin n, u i = ((lam' i + z) / (z - lam' i)) * v i := fun i ↦ by
        have hz_ne_i : z - lam' i ≠ 0 := by
          intro h
          exact (Fin.castSucc_lt_last i).ne (hinj (sub_eq_zero.mp h)).symm
        have hxiz_pos : 0 < z + lam' i := add_pos hz_pos (hpos' i)
        dsimp only [v]
        field_simp [hz_ne_i, hxiz_pos.ne']
        ring
      let M₀ := esymmCauchyLikeNum lam' a b
      let M₁ := esymmCauchyLikeNum lam' b (b - 1)
      let M₂ := esymmCauchyLikeNum lam' a (a - 1)
      let M₃ := esymmCauchyLikeNum lam' (a - 1) (b - 1)
      have hquad : u ⬝ᵥ (S *ᵥ u) =
          v ⬝ᵥ (M₀ *ᵥ v) + z * (Sa / Sb) * (v ⬝ᵥ (M₁ *ᵥ v)) +
            z * (Sb / Sa) * (v ⬝ᵥ (M₂ *ᵥ v)) + z ^ 2 * (v ⬝ᵥ (M₃ *ᵥ v)) := by
        simp only [dotProduct, mulVec, S, Matrix.of_apply, Finset.mul_sum]
        have hterm : ∀ i j : Fin n,
            u i * ((M i.castSucc j.castSucc - b_vec i * b_vec j / d) * u j) =
              v i * (M₀ i j * v j) + z * (Sa / Sb) * (v i * (M₁ i j * v j)) +
                z * (Sb / Sa) * (v i * (M₂ i j * v j)) + z ^ 2 * (v i * (M₃ i j * v j)) := by
          intro i j
          have hid := esymmCauchyLikeNum_schur_entry hpos hinj ha0 han' hb0 hbn' i j
          change ((lam' i + z) * (lam' j + z)) / ((z - lam' i) * (z - lam' j)) *
              (M i.castSucc j.castSucc - b_vec i * b_vec j / d) =
            M₀ i j + z * (Sa / Sb) * M₁ i j + z * (Sb / Sa) * M₂ i j + z ^ 2 * M₃ i j at hid
          rw [hu_eq i, hu_eq j]
          have hrearr :
              ((lam' i + z) / (z - lam' i) * v i) *
                  ((M i.castSucc j.castSucc - b_vec i * b_vec j / d) *
                    ((lam' j + z) / (z - lam' j) * v j)) =
                v i * v j *
                  (((lam' i + z) * (lam' j + z)) / ((z - lam' i) * (z - lam' j)) *
                    (M i.castSucc j.castSucc - b_vec i * b_vec j / d)) := by
            rw [← div_mul_div_comm]
            ring
          rw [hrearr, hid]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
      rw [hquad]
      have hq₀ : 0 ≤ v ⬝ᵥ (M₀ *ᵥ v) := by
        simpa [star_trivial] using (ih hpos' hinj' a b).dotProduct_mulVec_nonneg v
      have hq₁ : 0 ≤ v ⬝ᵥ (M₁ *ᵥ v) := by
        simpa [star_trivial] using (ih hpos' hinj' b (b - 1)).dotProduct_mulVec_nonneg v
      have hq₂ : 0 ≤ v ⬝ᵥ (M₂ *ᵥ v) := by
        simpa [star_trivial] using (ih hpos' hinj' a (a - 1)).dotProduct_mulVec_nonneg v
      have hq₃ : 0 ≤ v ⬝ᵥ (M₃ *ᵥ v) := by
        simpa [star_trivial] using (ih hpos' hinj' (a - 1) (b - 1)).dotProduct_mulVec_nonneg v
      have hsq : 0 ≤ d * (t + (∑ i : Fin n, b_vec i * u i) / d) ^ 2 :=
        mul_nonneg hd_pos.le (sq_nonneg _)
      have hc₁ : 0 ≤ z * (Sa / Sb) := by positivity
      have hc₂ : 0 ≤ z * (Sb / Sa) := by positivity
      have hc₃ : 0 ≤ z ^ 2 := sq_nonneg z
      linarith [mul_nonneg hc₁ hq₁, mul_nonneg hc₂ hq₂, mul_nonneg hc₃ hq₃]

/-- Ratio-normalized elementary symmetric Cauchy-like matrix associated to `lam : Fin n → ℝ`
and integer degrees `a, b : ℤ`, with `(i, j)`-entry
`(esymmOmit lam i a / esymmOmit lam i b + esymmOmit lam j a / esymmOmit lam j b) / (lam i + lam j)`.
-/
def esymmCauchyLike {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (esymmOmit lam i a / esymmOmit lam i b + esymmOmit lam j a / esymmOmit lam j b) /
      (lam i + lam j)

/-- Definitional expansion of `Matrix.esymmCauchyLike`. -/
theorem esymmCauchyLike_def {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) :
    esymmCauchyLike lam a b =
      Matrix.of fun i j ↦
        (esymmOmit lam i a / esymmOmit lam i b + esymmOmit lam j a / esymmOmit lam j b) /
          (lam i + lam j) := rfl

/-- Entrywise evaluation of `Matrix.esymmCauchyLike`. -/
@[simp, grind =]
theorem esymmCauchyLike_apply {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) (i j : Fin n) :
    esymmCauchyLike lam a b i j =
      (esymmOmit lam i a / esymmOmit lam i b + esymmOmit lam j a / esymmOmit lam j b) /
        (lam i + lam j) := rfl

/-- `Matrix.esymmCauchyLike lam a b` is symmetric for every `lam : Fin n → ℝ` and `a, b : ℤ`. -/
theorem isSymm_esymmCauchyLike {n : ℕ} (lam : Fin n → ℝ) (a b : ℤ) :
    (esymmCauchyLike lam a b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, esymmCauchyLike_apply]
  rw [add_comm (esymmOmit lam j a / esymmOmit lam j b), add_comm (lam j)]

/-- **Ferrante's Cauchy-like positive semidefiniteness theorem (ratio form)**: for any strictly
positive injective tuple `lam : Fin n → ℝ` and integers `a : ℤ`, `0 ≤ b < n`, the matrix
`esymmCauchyLike lam a b` is positive semidefinite. -/
theorem posSemidef_esymmCauchyLike {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) {a b : ℤ} (hb0 : 0 ≤ b) (hbn : b < n) :
    (esymmCauchyLike lam a b).PosSemidef := by
  have hsymm : (esymmCauchyLike lam a b).IsSymm := isSymm_esymmCauchyLike lam a b
  have hherm : (esymmCauchyLike lam a b).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm.eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u ↦ ?_
  rw [star_trivial]
  let v : Fin n → ℝ := fun i ↦ u i / esymmOmit lam i b
  have hquad : u ⬝ᵥ (esymmCauchyLike lam a b *ᵥ u) =
      v ⬝ᵥ (esymmCauchyLikeNum lam a b *ᵥ v) := by
    simp only [dotProduct, mulVec, esymmCauchyLike_apply, esymmCauchyLikeNum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hbi : 0 < esymmOmit lam i b := esymmOmit_pos_of_pos hpos i hb0 hbn
    have hbj : 0 < esymmOmit lam j b := esymmOmit_pos_of_pos hpos j hb0 hbn
    have hlij : 0 < lam i + lam j := add_pos (hpos i) (hpos j)
    dsimp only [v]
    field_simp [hbi.ne', hbj.ne', hlij.ne']
  rw [hquad]
  simpa [star_trivial] using
    (posSemidef_esymmCauchyLikeNum hpos hinj a b).dotProduct_mulVec_nonneg v

end EsymmCauchyLike

/-! ### 3. Transpose Lyapunov Operator, Smoothness, and Gramian Formula -/

section TransposeLyapunovAlgebra

variable {R m : Type*} [CommRing R] [Fintype m]

/-- The transpose continuous Lyapunov linear operator `X ↦ Aᵀ * X + X * A = sylvesterMap Aᵀ (-A)`
on `Matrix m m R` over a commutative ring `R`. -/
def lyapunovTransposeMap (A : Matrix m m R) : Matrix m m R →ₗ[R] Matrix m m R :=
  sylvesterMap Aᵀ (-A)

/-- Definitional expansion of `Matrix.lyapunovTransposeMap`. -/
theorem lyapunovTransposeMap_def (A : Matrix m m R) :
    lyapunovTransposeMap A = sylvesterMap Aᵀ (-A) := rfl

/-- Applying `Matrix.lyapunovTransposeMap A` to `X` yields `Aᵀ * X + X * A`. -/
@[simp, grind =]
theorem lyapunovTransposeMap_apply (A X : Matrix m m R) :
    lyapunovTransposeMap A X = Aᵀ * X + X * A := by
  simp [lyapunovTransposeMap_def]

/-- Commuted sum form `lyapunovTransposeMap A X = X * A + Aᵀ * X`. -/
theorem lyapunovTransposeMap_eq_add (A X : Matrix m m R) :
    lyapunovTransposeMap A X = X * A + Aᵀ * X := by
  rw [lyapunovTransposeMap_apply, add_comm]

/-- `Matrix.lyapunovTransposeMap` is additive in `A`. -/
theorem lyapunovTransposeMap_add (A₁ A₂ : Matrix m m R) :
    lyapunovTransposeMap (A₁ + A₂) = lyapunovTransposeMap A₁ + lyapunovTransposeMap A₂ := by
  ext X i j
  simp only [lyapunovTransposeMap_apply, LinearMap.add_apply, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
  ring

/-- `Matrix.lyapunovTransposeMap` is `R`-homogeneous in `A`. -/
theorem lyapunovTransposeMap_smul (c : R) (A : Matrix m m R) :
    lyapunovTransposeMap (c • A) = c • lyapunovTransposeMap A := by
  ext X i j
  simp only [lyapunovTransposeMap_apply, LinearMap.smul_apply, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add]

variable (R m) in
/-- The bilinear map `A ↦ lyapunovTransposeMap A` bundled as an `R`-linear map
`Matrix m m R →ₗ[R] (Matrix m m R →ₗ[R] Matrix m m R)`. -/
def lyapunovTransposeOpLin :
    Matrix m m R →ₗ[R] (Matrix m m R →ₗ[R] Matrix m m R) where
  toFun := lyapunovTransposeMap
  map_add' := lyapunovTransposeMap_add
  map_smul' := lyapunovTransposeMap_smul

variable (R m) in
/-- Definitional expansion of `Matrix.lyapunovTransposeOpLin`. -/
theorem lyapunovTransposeOpLin_def :
    lyapunovTransposeOpLin R m =
      { toFun := lyapunovTransposeMap,
        map_add' := lyapunovTransposeMap_add,
        map_smul' := lyapunovTransposeMap_smul } := rfl

variable (R m) in
/-- Evaluating `Matrix.lyapunovTransposeOpLin R m` at `A` returns `Matrix.lyapunovTransposeMap A`.
-/
@[simp, grind =]
theorem lyapunovTransposeOpLin_apply (A : Matrix m m R) :
    lyapunovTransposeOpLin R m A = lyapunovTransposeMap A := rfl

end TransposeLyapunovAlgebra

section TransposeLyapunovReal

variable {m : Type*} [Fintype m]

/-- Algebraic solver for the transpose continuous Lyapunov equation `X * A + Aᵀ * X = C`,
defined via `Ring.inverse` in `Module.End ℝ (Matrix m m ℝ)`. Whenever `lyapunovTransposeMap A`
is a unit (in particular whenever `A.IsHurwitzStable`), `lyapunovTransposeSolve A C` is the
unique solution; otherwise `Ring.inverse` returns `0`. -/
def lyapunovTransposeSolve (A C : Matrix m m ℝ) : Matrix m m ℝ :=
  Ring.inverse (lyapunovTransposeMap A) C

/-- Definitional expansion of `Matrix.lyapunovTransposeSolve`. -/
theorem lyapunovTransposeSolve_def (A C : Matrix m m ℝ) :
    lyapunovTransposeSolve A C = Ring.inverse (lyapunovTransposeMap A) C := rfl

/-- Solving the homogeneous transpose Lyapunov equation yields `0`. -/
@[simp, grind =]
theorem lyapunovTransposeSolve_zero_right (A : Matrix m m ℝ) :
    lyapunovTransposeSolve A 0 = 0 := by
  simp [lyapunovTransposeSolve_def]

/-- `Matrix.lyapunovTransposeSolve A` is additive in the right-hand side `C`. -/
theorem lyapunovTransposeSolve_add_right (A C₁ C₂ : Matrix m m ℝ) :
    lyapunovTransposeSolve A (C₁ + C₂) =
      lyapunovTransposeSolve A C₁ + lyapunovTransposeSolve A C₂ := by
  simp [lyapunovTransposeSolve_def]

/-- `Matrix.lyapunovTransposeSolve A` is `ℝ`-homogeneous in the right-hand side `C`. -/
theorem lyapunovTransposeSolve_smul_right (A : Matrix m m ℝ) (c : ℝ) (C : Matrix m m ℝ) :
    lyapunovTransposeSolve A (c • C) = c • lyapunovTransposeSolve A C := by
  simp [lyapunovTransposeSolve_def]

/-- `Matrix.lyapunovTransposeSolve A` commutes with negation in the right-hand side `C`. -/
theorem lyapunovTransposeSolve_neg_right (A C : Matrix m m ℝ) :
    lyapunovTransposeSolve A (-C) = -lyapunovTransposeSolve A C := by
  simp [lyapunovTransposeSolve_def]

/-- When `lyapunovTransposeMap A` is a unit in `Module.End ℝ (Matrix m m ℝ)`,
`lyapunovTransposeSolve A C` solves `lyapunovTransposeMap A X = C`. -/
theorem lyapunovTransposeMap_lyapunovTransposeSolve_of_isUnit {A : Matrix m m ℝ}
    (hA : IsUnit (lyapunovTransposeMap A)) (C : Matrix m m ℝ) :
    lyapunovTransposeMap A (lyapunovTransposeSolve A C) = C := by
  have h := LinearMap.congr_fun (Ring.mul_inverse_cancel (lyapunovTransposeMap A) hA) C
  simpa [lyapunovTransposeSolve_def, mul_apply_eq_comp] using h

/-- Left-inverse property of `Matrix.lyapunovTransposeSolve` when `lyapunovTransposeMap A` is a
unit. -/
theorem lyapunovTransposeSolve_lyapunovTransposeMap_of_isUnit {A : Matrix m m ℝ}
    (hA : IsUnit (lyapunovTransposeMap A)) (X : Matrix m m ℝ) :
    lyapunovTransposeSolve A (lyapunovTransposeMap A X) = X := by
  have h := LinearMap.congr_fun (Ring.inverse_mul_cancel (lyapunovTransposeMap A) hA) X
  simpa [lyapunovTransposeSolve_def, mul_apply_eq_comp] using h

/-- Uniqueness characterization of `Matrix.lyapunovTransposeSolve` when `lyapunovTransposeMap A`
is a unit. -/
theorem lyapunovTransposeSolve_eq_of_eq_of_isUnit {A X C : Matrix m m ℝ}
    (hA : IsUnit (lyapunovTransposeMap A)) (h : X * A + Aᵀ * X = C) :
    lyapunovTransposeSolve A C = X := by
  rw [← h, ← lyapunovTransposeMap_eq_add]
  exact lyapunovTransposeSolve_lyapunovTransposeMap_of_isUnit hA X

variable [DecidableEq m]

/-- **Hurwitz invertibility of the transpose Lyapunov operator**: if `A` is Hurwitz stable, then
`lyapunovTransposeMap A` (`X ↦ Aᵀ * X + X * A`) is a unit in `Module.End ℝ (Matrix m m ℝ)`. -/
theorem IsHurwitzStable.isUnit_lyapunovTransposeMap {A : Matrix m m ℝ} (hA : A.IsHurwitzStable) :
    IsUnit (lyapunovTransposeMap A) := by
  have hinj : Function.Injective (lyapunovTransposeMap A) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    rw [lyapunovTransposeMap_apply] at hX
    exact hA.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero (by simpa using hX)
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact hinj

/-- For Hurwitz-stable `A`, `lyapunovTransposeSolve A C` satisfies
`lyapunovTransposeSolve A C * A + Aᵀ * lyapunovTransposeSolve A C = C`. -/
theorem IsHurwitzStable.mul_lyapunovTransposeSolve_add {A : Matrix m m ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix m m ℝ) :
    lyapunovTransposeSolve A C * A + Aᵀ * lyapunovTransposeSolve A C = C := by
  rw [← lyapunovTransposeMap_eq_add]
  exact lyapunovTransposeMap_lyapunovTransposeSolve_of_isUnit hA.isUnit_lyapunovTransposeMap C

/-- **Uniqueness of solutions to the transpose continuous Lyapunov equation**: if `A` is Hurwitz
stable and `X * A + Aᵀ * X = C`, then `lyapunovTransposeSolve A C = X`. -/
theorem IsHurwitzStable.lyapunovTransposeSolve_eq_of_eq {A X C : Matrix m m ℝ}
    (hA : A.IsHurwitzStable) (h : X * A + Aᵀ * X = C) :
    lyapunovTransposeSolve A C = X :=
  lyapunovTransposeSolve_eq_of_eq_of_isUnit hA.isUnit_lyapunovTransposeMap h

/-- **Controllability Gramian representation of the transpose Lyapunov solver**: for Hurwitz-stable
`A : Matrix m m ℝ` and any `B : Matrix m m' ℝ`,
`lyapunovTransposeSolve A (-(B * Bᵀ)) = infiniteControllabilityGramian Aᵀ B`. -/
theorem IsHurwitzStable.lyapunovTransposeSolve_neg_mul_transpose_eq_gramian {m' : Type*}
    [Fintype m'] {A : Matrix m m ℝ} (hA : A.IsHurwitzStable) (B : Matrix m m' ℝ) :
    lyapunovTransposeSolve A (-(B * Bᵀ)) = infiniteControllabilityGramian Aᵀ B := by
  refine hA.lyapunovTransposeSolve_eq_of_eq ?_
  have hgram := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [Matrix.transpose_transpose, add_comm] at hgram
  exact hgram

end TransposeLyapunovReal

section TransposeLyapunovSmooth

open scoped ContDiff Matrix.Norms.L2Operator Topology

variable {m : Type*} [Fintype m]

variable (m) in
/-- The bilinear transpose Lyapunov operator `A ↦ (X ↦ Aᵀ * X + X * A)` bundled as a continuous
linear map `Matrix m m ℝ →L[ℝ] (Matrix m m ℝ →L[ℝ] Matrix m m ℝ)` under `Matrix.Norms.L2Operator`.
-/
def lyapunovTransposeOpCLM :
    Matrix m m ℝ →L[ℝ] (Matrix m m ℝ →L[ℝ] Matrix m m ℝ) :=
  ((LinearMap.toContinuousLinearMap :
      (Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ) ≃ₗ[ℝ]
        (Matrix m m ℝ →L[ℝ] Matrix m m ℝ)).toLinearMap.comp
    (lyapunovTransposeOpLin ℝ m)).toContinuousLinearMap

variable (m) in
/-- Definitional expansion of `Matrix.lyapunovTransposeOpCLM`. -/
theorem lyapunovTransposeOpCLM_def :
    lyapunovTransposeOpCLM m =
      ((LinearMap.toContinuousLinearMap :
          (Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ) ≃ₗ[ℝ]
            (Matrix m m ℝ →L[ℝ] Matrix m m ℝ)).toLinearMap.comp
        (lyapunovTransposeOpLin ℝ m)).toContinuousLinearMap := rfl

/-- Evaluating `Matrix.lyapunovTransposeOpCLM m A` at `X` yields `Aᵀ * X + X * A`. -/
@[simp, grind =]
theorem lyapunovTransposeOpCLM_apply (A X : Matrix m m ℝ) :
    lyapunovTransposeOpCLM m A X = Aᵀ * X + X * A := by
  simp [lyapunovTransposeOpCLM_def]

/-- `lyapunovTransposeOpCLM m A` is a unit in `Matrix m m ℝ →L[ℝ] Matrix m m ℝ` if and only if
`lyapunovTransposeMap A` is a unit in `Module.End ℝ (Matrix m m ℝ)`. -/
theorem isUnit_lyapunovTransposeOpCLM_iff {A : Matrix m m ℝ} :
    IsUnit (lyapunovTransposeOpCLM m A) ↔ IsUnit (lyapunovTransposeMap A) := by
  classical
  have hEq : lyapunovTransposeOpCLM m A =
      Module.End.toContinuousLinearMap (Matrix m m ℝ) (lyapunovTransposeMap A) := by
    ext X
    rfl
  rw [hEq]
  constructor
  · intro h
    simpa using
      h.map (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Matrix m m ℝ)).symm.toRingHom
  · intro h
    exact h.map (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Matrix m m ℝ)).toRingHom

/-- The transpose Lyapunov solver coincides everywhere with
`Ring.inverse (lyapunovTransposeOpCLM m A)` in `Matrix m m ℝ →L[ℝ] Matrix m m ℝ`. -/
theorem lyapunovTransposeSolve_eq_ringInverse_lyapunovTransposeOpCLM (A C : Matrix m m ℝ) :
    lyapunovTransposeSolve A C = Ring.inverse (lyapunovTransposeOpCLM m A) C := by
  classical
  let e : (Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ) ≃+* (Matrix m m ℝ →L[ℝ] Matrix m m ℝ) :=
    (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Matrix m m ℝ)).toRingEquiv
  have hinv :
      e (Ring.inverse (lyapunovTransposeMap A)) = Ring.inverse (e (lyapunovTransposeMap A)) := by
    by_cases h : IsUnit (lyapunovTransposeMap A)
    · rcases h with ⟨u, hu⟩
      rw [← hu, Ring.inverse_unit]
      have hu' : e (u : Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ) =
          (Units.map e.toMonoidHom u : Matrix m m ℝ →L[ℝ] Matrix m m ℝ) := rfl
      rw [hu', Ring.inverse_unit]
      rfl
    · have h' : ¬ IsUnit (e (lyapunovTransposeMap A)) := by
        intro hu
        exact h (by simpa using hu.map e.symm.toRingHom)
      rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]
  have hEq : lyapunovTransposeOpCLM m A = e (lyapunovTransposeMap A) := by
    ext X
    rfl
  rw [hEq]
  exact DFunLike.congr_fun hinv C

variable [DecidableEq m]

/-- **Analytic and smooth dependence of `lyapunovTransposeSolve` at any invertible point**:
for any `n : ℕ∞ω` and any `(A₀, C₀)` with `IsUnit (lyapunovTransposeMap A₀)`,
`(A, C) ↦ lyapunovTransposeSolve A C` is `ContDiffAt ℝ n` at `(A₀, C₀)`. -/
theorem contDiffAt_lyapunovTransposeSolve_of_isUnit {n : ℕ∞ω} {A₀ C₀ : Matrix m m ℝ}
    (hA₀ : IsUnit (lyapunovTransposeMap A₀)) :
    ContDiffAt ℝ n
      (fun p : Matrix m m ℝ × Matrix m m ℝ ↦ lyapunovTransposeSolve p.1 p.2) (A₀, C₀) := by
  obtain ⟨u, hu⟩ := isUnit_lyapunovTransposeOpCLM_iff.mpr hA₀
  have hinv :
      ContDiffAt ℝ n (fun A : Matrix m m ℝ ↦ Ring.inverse (lyapunovTransposeOpCLM m A)) A₀ := by
    have hring : ContDiffAt ℝ n (Ring.inverse :
        (Matrix m m ℝ →L[ℝ] Matrix m m ℝ) → (Matrix m m ℝ →L[ℝ] Matrix m m ℝ))
        (lyapunovTransposeOpCLM m A₀) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hring.comp A₀ (lyapunovTransposeOpCLM m).contDiff.contDiffAt
  have hpair : ContDiffAt ℝ n
      (fun p : Matrix m m ℝ × Matrix m m ℝ ↦ Ring.inverse (lyapunovTransposeOpCLM m p.1) p.2)
      (A₀, C₀) :=
    (hinv.comp (A₀, C₀) contDiffAt_fst).clm_apply contDiffAt_snd
  exact hpair.congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun p ↦
      lyapunovTransposeSolve_eq_ringInverse_lyapunovTransposeOpCLM p.1 p.2

/-- **Smooth dependence of `lyapunovTransposeSolve` at Hurwitz-stable matrices**: whenever `A₀`
is Hurwitz stable, `(A, C) ↦ lyapunovTransposeSolve A C` is `C^∞` (`ContDiffAt ℝ ∞`) at
`(A₀, C₀)`. -/
theorem contDiffAt_lyapunovTransposeSolve_of_hurwitz {A₀ C₀ : Matrix m m ℝ}
    (hA₀ : A₀.IsHurwitzStable) :
    ContDiffAt ℝ ∞
      (fun p : Matrix m m ℝ × Matrix m m ℝ ↦ lyapunovTransposeSolve p.1 p.2) (A₀, C₀) :=
  contDiffAt_lyapunovTransposeSolve_of_isUnit hA₀.isUnit_lyapunovTransposeMap

/-- **Continuity of `lyapunovTransposeSolve` at Hurwitz-stable matrices**: whenever `A₀` is
Hurwitz stable, `(A, C) ↦ lyapunovTransposeSolve A C` is continuous at `(A₀, C₀)`. -/
theorem continuousAt_lyapunovTransposeSolve_of_hurwitz {A₀ C₀ : Matrix m m ℝ}
    (hA₀ : A₀.IsHurwitzStable) :
    ContinuousAt
      (fun p : Matrix m m ℝ × Matrix m m ℝ ↦ lyapunovTransposeSolve p.1 p.2) (A₀, C₀) :=
  (contDiffAt_lyapunovTransposeSolve_of_hurwitz hA₀).continuousAt

end TransposeLyapunovSmooth

/-! ### 4. Canonical Open Conjecture: Fortuna–Ferrante Companion Lyapunov Nonnegativity -/

section FortunaCompanionLyapunov

/-- **Fortuna–Ferrante companion Lyapunov entrywise nonnegativity conjecture**
(Fortuna and Ferrante, `arXiv:2606.16492v1`): for every monic real polynomial `p` of degree `n`
whose complex roots all have strictly negative real part, and every positive semidefinite matrix
`Q : Matrix (Fin n) (Fin n) ℝ`, any solution `X` of the companion continuous Lyapunov equation
`X * (Matrix.companion n p)ᵀ + Matrix.companion n p * X = -Q` has nonnegative entries
`0 ≤ X i j` for all `i, j : Fin n`. -/
def FortunaCompanionLyapunovConjecture : Prop :=
  ∀ (n : ℕ) (p : ℝ[X]), p.Monic → p.natDegree = n →
    (∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) →
    ∀ (Q X : Matrix (Fin n) (Fin n) ℝ), Q.PosSemidef →
      X * (Matrix.companion n p)ᵀ + Matrix.companion n p * X = -Q →
      ∀ i j : Fin n, 0 ≤ X i j

/-- Definitional expansion of `Matrix.FortunaCompanionLyapunovConjecture`. -/
theorem fortunaCompanionLyapunovConjecture_def :
    FortunaCompanionLyapunovConjecture =
      (∀ (n : ℕ) (p : ℝ[X]), p.Monic → p.natDegree = n →
        (∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) →
        ∀ (Q X : Matrix (Fin n) (Fin n) ℝ), Q.PosSemidef →
          X * (Matrix.companion n p)ᵀ + Matrix.companion n p * X = -Q →
          ∀ i j : Fin n, 0 ≤ X i j) := by rfl

/-- Characterization of `Matrix.FortunaCompanionLyapunovConjecture`. -/
theorem fortunaCompanionLyapunovConjecture_iff :
    FortunaCompanionLyapunovConjecture ↔
      ∀ (n : ℕ) (p : ℝ[X]), p.Monic → p.natDegree = n →
        (∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) →
        ∀ (Q X : Matrix (Fin n) (Fin n) ℝ), Q.PosSemidef →
          X * (Matrix.companion n p)ᵀ + Matrix.companion n p * X = -Q →
          ∀ i j : Fin n, 0 ≤ X i j := by rfl

/-- If `p : ℝ[X]` is monic of degree `n` and all complex roots of `p` have strictly negative real
part, then `Matrix.companion n p` is Hurwitz stable. -/
theorem isHurwitzStable_companion_of_forall_re_neg {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hroots : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) :
    (Matrix.companion n p).IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  intro z hz
  have hdeg' : p.degree = (n : ℕ) := by
    rw [← hdeg, Polynomial.degree_eq_natDegree hp.ne_zero]
  rw [Matrix.charpoly_companion hp hdeg'] at hz
  exact hroots z hz

end FortunaCompanionLyapunov

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witnesses -/

section CompanionLyapunovWitnesses

private lemma esymmOmit_finTwo_zero (lam : Fin 2 → ℝ) :
    esymmOmit lam 0 1 = lam 1 := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [esymmOmit_def, intEsymm_def, herase]
  simp [Multiset.esymm, Multiset.powersetCard_one]

private lemma esymmOmit_finTwo_one (lam : Fin 2 → ℝ) :
    esymmOmit lam 1 1 = lam 0 := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [esymmOmit_def, intEsymm_def, herase]
  simp [Multiset.esymm, Multiset.powersetCard_one]

/-- Concrete `Fin 2` witness for `Matrix.posSemidef_esymmCauchyLikeNum`: for `lam = ![1, 2]` and
degrees `(a, b) = (1, 1)`, `esymmCauchyLikeNum lam 1 1` is positive semidefinite with explicit
entries `[[4, 4 / 3], [4 / 3, 1 / 2]]`. -/
theorem posSemidef_esymmCauchyLikeNum_finTwo_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 4 | 0, 1 => 4 / 3 | 1, 0 => 4 / 3 | 1, 1 => 1 / 2
    Nontrivial (Fin 2) ∧ (∀ i, 0 < lam i) ∧ Function.Injective lam ∧
      esymmCauchyLikeNum lam 1 1 = M ∧ (esymmCauchyLikeNum lam 1 1).PosSemidef := by
  intro lam M
  have hpos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have heq : esymmCauchyLikeNum lam 1 1 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [esymmCauchyLikeNum_apply, esymmOmit_finTwo_zero, esymmOmit_finTwo_one, lam, M] <;>
      norm_num
  exact ⟨inferInstance, hpos, hinj, heq, posSemidef_esymmCauchyLikeNum hpos hinj 1 1⟩

/-- Concrete `Fin 2` witness for `Matrix.posSemidef_esymmCauchyLike`: for `lam = ![1, 2]` and
degrees `(a, b) = (1, 1)`, `esymmCauchyLike lam 1 1` is positive semidefinite with explicit
entries `[[1, 2 / 3], [2 / 3, 1 / 2]]`. -/
theorem posSemidef_esymmCauchyLike_finTwo_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 / 3 | 1, 0 => 2 / 3 | 1, 1 => 1 / 2
    Nontrivial (Fin 2) ∧ (∀ i, 0 < lam i) ∧ Function.Injective lam ∧
      esymmCauchyLike lam 1 1 = M ∧ (esymmCauchyLike lam 1 1).PosSemidef := by
  intro lam M
  have hpos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have heq : esymmCauchyLike lam 1 1 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [esymmCauchyLike_apply, esymmOmit_finTwo_zero, esymmOmit_finTwo_one, lam, M] <;>
      norm_num
  exact ⟨inferInstance, hpos, hinj, heq,
    posSemidef_esymmCauchyLike hpos hinj zero_le_one (by norm_num)⟩

/-- Concrete `Fin 2` companion Lyapunov witness: for `p = X ^ 2 + C 3 * X + C 2` and
`C_mat = Matrix.companion 2 p`, `C_mat` and `C_matᵀ` are Hurwitz stable,
`lyapunovTransposeSolve C_matᵀ (-1) = [[5 / 4, 1 / 4], [1 / 4, 1 / 4]]` is entrywise strictly
positive, whereas `lyapunovTransposeSolve C_mat (-1) = [[1, -1 / 2], [-1 / 2, 1 / 2]]` has
negative off-diagonal entry `-1 / 2`, illustrating why the transpose on `C_matᵀ` is essential for
entrywise nonnegativity. -/
theorem companion_finTwo_lyapunovTransposeSolve_witness :
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2
    let C_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.companion 2 p
    let X_pos : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 5 / 4 | 0, 1 => 1 / 4 | 1, 0 => 1 / 4 | 1, 1 => 1 / 4
    let X_neg : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 / 2 | 1, 0 => -1 / 2 | 1, 1 => 1 / 2
    Nontrivial (Fin 2) ∧ C_mat.IsHurwitzStable ∧ C_matᵀ.IsHurwitzStable ∧
      lyapunovTransposeSolve C_matᵀ (-1) = X_pos ∧
      (∀ i j : Fin 2, 0 < X_pos i j) ∧
      lyapunovTransposeSolve C_mat (-1) = X_neg ∧
      X_neg 0 1 < 0 := by
  intro p C_mat X_pos X_neg
  have hC_entries : C_mat =
      Matrix.of fun | 0, 0 => 0 | 0, 1 => -2 | 1, 0 => 1 | 1, 1 => -3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C_mat, p, Matrix.companion_apply, Polynomial.coeff_C, Polynomial.coeff_X_pow]
  have hHurwitz : C_mat.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, hC_entries]
    constructor
    · simp [Matrix.trace, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
  have hHurwitzT : C_matᵀ.IsHurwitzStable := hHurwitz.transpose
  have heq_pos : X_pos * C_matᵀ + C_matᵀᵀ * X_pos = -1 := by
    rw [Matrix.transpose_transpose, hC_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_pos, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
      norm_num
  have heq_neg : X_neg * C_mat + C_matᵀ * X_neg = -1 := by
    rw [hC_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_neg, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
      norm_num
  have hXpos_gt : ∀ i j : Fin 2, 0 < X_pos i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X_pos]
  have hXneg_lt : X_neg 0 1 < 0 := by
    simp [X_neg]
    norm_num
  exact ⟨inferInstance, hHurwitz, hHurwitzT,
    hHurwitzT.lyapunovTransposeSolve_eq_of_eq heq_pos, hXpos_gt,
    hHurwitz.lyapunovTransposeSolve_eq_of_eq heq_neg, hXneg_lt⟩

end CompanionLyapunovWitnesses

end Matrix
