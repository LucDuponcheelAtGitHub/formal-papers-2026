module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22922.Defs

import Mathlib.Data.Finset.Card
import Papers.arxiv_2606_22922.LinearPresentation

/-!
# Edge Reduction Algorithm and Sharp Combinatorial Characterization

This module formalizes the bitwise Edge Reduction Algorithm (`alg:reduction`) from
*Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra*
(`arXiv:2606.22922v1`), both in its literal pseudocode form (`algReductionLiteral`) and in its
repaired form (`algReductionRepaired`), together with:

1. **Bitwise generator algebra**: `bitLcm`, `bitGcd`, `bitM`, `isLevelOneBitVec`, and exact
   correspondence with `Finset (Fin n)` operations and level-`1` adjacency
   (`isLevelOneBitVec_finsetToBitVec`).
2. **Literal and repaired BFS edge reduction**: `algReductionNeighbors`, `algReductionBFS`,
   `algReductionLiteral`, and `algReductionRepaired`.
3. **Counterexample to literal line 104 (`d = 3, n = 5`)**: `algReductionCounterexampleS` with
   `v = {0, 1, 2}` and `v' = {0, 3, 4}` where `algReductionLiteral` returns `false`,
   `algReductionRepaired` returns `true`, `(v.1.1 \ v'.1.1).card = 2`, and
   `IsReducibleEdge ℚ algReductionCounterexampleS v v'` holds via the explicit linear-edge
   syzygy combination.
4. **Sharp correctness theorem for the repaired algorithm**: `algReductionRepaired_eq_true_iff_walk`
   and `thm_algReductionRepaired` over any nontrivial commutative ring `R`.

## Main declarations

* `Papers.arxiv_2606_22922.bitLcm`, `Papers.arxiv_2606_22922.bitGcd`,
  `Papers.arxiv_2606_22922.bitM`, `Papers.arxiv_2606_22922.isLevelOneBitVec`,
  `Papers.arxiv_2606_22922.isLevelOneBitVec_finsetToBitVec`.
* `Papers.arxiv_2606_22922.algReductionNeighbors`, `Papers.arxiv_2606_22922.algReductionBFS`,
  `Papers.arxiv_2606_22922.algReductionLiteral`,
  `Papers.arxiv_2606_22922.algReductionRepaired`.
* `Papers.arxiv_2606_22922.algReductionCounterexampleS`,
  `Papers.arxiv_2606_22922.algReductionCounterexampleSrc`,
  `Papers.arxiv_2606_22922.algReductionCounterexampleTgt`,
  `Papers.arxiv_2606_22922.algReductionLiteral_counterexample_false`,
  `Papers.arxiv_2606_22922.algReductionRepaired_counterexample_true`,
  `Papers.arxiv_2606_22922.isReducibleEdge_counterexample_true`.
* `Papers.arxiv_2606_22922.algReductionRepaired_eq_true_iff_walk`,
  `Papers.arxiv_2606_22922.thm_algReductionRepaired`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`, `src/appendices/linear_ideals.tex`:
- Line 91 and `\label{eq:binaryMap}` (lines 154–158): `bitLcm`, `bitGcd`, `bitM`,
  `isLevelOneBitVec`.
- Algorithm 1 (`\label{alg:reduction}`, lines 81–117): `algReductionNeighbors`,
  `algReductionBFS`, `algReductionLiteral`, `algReductionRepaired`.
- Theorem on edge reduction (lines 165–178): `algReductionRepaired_eq_true_iff_walk`,
  `thm_algReductionRepaired`.

## Formalization notes

Line 104 of Algorithm 1 in `src/appendices/linear_ideals.tex` (`arXiv:2606.22922v1`) writes the
filter condition as `m | m_{vw'} = m`, whereas the proof (line 167) and mathematical soundness
require `m | m_{ww'} = m`. On `algReductionCounterexampleS` (`d = 3, n = 5`) with `v = {0, 1, 2}`
and `v' = {0, 3, 4}`, the literal algorithm returns `false`
(`algReductionLiteral_counterexample_false`), whereas `(v, v')` is a reducible level-`2` edge
(`isReducibleEdge_counterexample_true`) and the repaired algorithm returns `true`
(`algReductionRepaired_counterexample_true`). See `## Formalization Notes` in
`Papers/arxiv_2606_22922/README.md`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_22922

/-! ### 1. Bitwise Generator Algebra -/

section BitwiseAlgebra

/-- Bitwise `lcm` (`a ||| b`) of two binary generator encodings. -/
def bitLcm {n : ℕ} (a b : BitVec n) : BitVec n := a ||| b

/-- Definitional formula for `bitLcm`. -/
theorem bitLcm_def {n : ℕ} (a b : BitVec n) : bitLcm a b = (a ||| b) := (rfl)

/-- Bitwise `gcd` (`a &&& b`) of two binary generator encodings. -/
def bitGcd {n : ℕ} (a b : BitVec n) : BitVec n := a &&& b

/-- Definitional formula for `bitGcd`. -/
theorem bitGcd_def {n : ℕ} (a b : BitVec n) : bitGcd a b = (a &&& b) := (rfl)

/-- Bitwise quotient exponent `m_{ww'} := w' &&& ~~~w` (`linear_ideals.tex:91`). -/
def bitM {n : ℕ} (w w' : BitVec n) : BitVec n := w' &&& ~~~w

/-- Definitional formula for `bitM`. -/
theorem bitM_def {n : ℕ} (w w' : BitVec n) : bitM w w' = (w' &&& ~~~w) := (rfl)

/-- Round-trip: `bitVecToFinset (finsetToBitVec s) = s`. -/
@[simp, grind =]
theorem bitVecToFinset_finsetToBitVec {n : ℕ} (s : Finset (Fin n)) :
    bitVecToFinset (finsetToBitVec s) = s := by
  rw [← finsetBitVecEquiv_apply, ← finsetBitVecEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Round-trip: `finsetToBitVec (bitVecToFinset b) = b`. -/
@[simp, grind =]
theorem finsetToBitVec_bitVecToFinset {n : ℕ} (b : BitVec n) :
    finsetToBitVec (bitVecToFinset b) = b := by
  rw [← finsetBitVecEquiv_symm_apply, ← finsetBitVecEquiv_apply, Equiv.apply_symm_apply]

/-- `bitLcm` on `finsetToBitVec` computes union. -/
@[simp, grind =]
theorem bitLcm_finsetToBitVec {n : ℕ} (s t : Finset (Fin n)) :
    bitLcm (finsetToBitVec s) (finsetToBitVec t) = finsetToBitVec (s ∪ t) := by
  rw [bitLcm_def, finsetToBitVec_union]

/-- `bitVecToFinset` turns `bitLcm` into union. -/
@[simp, grind =]
theorem bitVecToFinset_bitLcm {n : ℕ} (a b : BitVec n) :
    bitVecToFinset (bitLcm a b) = bitVecToFinset a ∪ bitVecToFinset b := by
  conv_lhs => rw [← finsetToBitVec_bitVecToFinset a, ← finsetToBitVec_bitVecToFinset b]
  rw [bitLcm_finsetToBitVec, bitVecToFinset_finsetToBitVec]

/-- `bitGcd` on `finsetToBitVec` computes intersection. -/
@[simp, grind =]
theorem bitGcd_finsetToBitVec {n : ℕ} (s t : Finset (Fin n)) :
    bitGcd (finsetToBitVec s) (finsetToBitVec t) = finsetToBitVec (s ∩ t) := by
  rw [bitGcd_def, finsetToBitVec_inter]

/-- `bitVecToFinset` turns `bitGcd` into intersection. -/
@[simp, grind =]
theorem bitVecToFinset_bitGcd {n : ℕ} (a b : BitVec n) :
    bitVecToFinset (bitGcd a b) = bitVecToFinset a ∩ bitVecToFinset b := by
  conv_lhs => rw [← finsetToBitVec_bitVecToFinset a, ← finsetToBitVec_bitVecToFinset b]
  rw [bitGcd_finsetToBitVec, bitVecToFinset_finsetToBitVec]

/-- `bitM w w'` on `finsetToBitVec` computes `t \ s`. -/
@[simp, grind =]
theorem bitM_finsetToBitVec {n : ℕ} (s t : Finset (Fin n)) :
    bitM (finsetToBitVec s) (finsetToBitVec t) = finsetToBitVec (t \ s) := by
  rw [bitM_def, finsetToBitVec_sdiff]

/-- `bitVecToFinset` turns `bitM w w'` into `bitVecToFinset w' \ bitVecToFinset w`. -/
@[simp, grind =]
theorem bitVecToFinset_bitM {n : ℕ} (w w' : BitVec n) :
    bitVecToFinset (bitM w w') = bitVecToFinset w' \ bitVecToFinset w := by
  conv_lhs => rw [← finsetToBitVec_bitVecToFinset w, ← finsetToBitVec_bitVecToFinset w']
  rw [bitM_finsetToBitVec, bitVecToFinset_finsetToBitVec]

/-- Bitwise check that `bitM w w'` has Hamming weight `1` (`w'` differs from `w` by adding one
variable when `w` and `w'` have equal degree). -/
def isLevelOneBitVec {n : ℕ} (w w' : BitVec n) : Bool :=
  let m := bitM w w'
  m != 0 && (m &&& (m - 1)) == 0

/-- Definitional formula for `isLevelOneBitVec`. -/
theorem isLevelOneBitVec_def {n : ℕ} (w w' : BitVec n) :
    isLevelOneBitVec w w' =
      (bitM w w' != 0 && (bitM w w' &&& (bitM w w' - 1)) == 0) := (rfl)

private lemma bitVec_eq_zero_iff_bitVecToFinset {n : ℕ} (x : BitVec n) :
    x = 0 ↔ bitVecToFinset x = ∅ := by
  rw [← finsetToBitVec_bitVecToFinset x, ← finsetToBitVec_empty (n := n), finsetToBitVec_inj,
    bitVecToFinset_finsetToBitVec]

private lemma toNat_sub_one_of_ne_zero {n : ℕ} {x : BitVec n} (hx : x ≠ 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hx0 : 0 < x.toNat := by
    by_contra! hle
    have hx0' : x.toNat = 0 := by omega
    exact hx (BitVec.eq_of_toNat_eq hx0')
  have hn : 0 < n := by
    by_contra! hle
    have hn0 : n = 0 := by omega
    subst hn0
    have hlt := x.isLt
    omega
  have h1le : (1 : BitVec n).toNat ≤ x.toNat := by
    have h1 : (1 : BitVec n).toNat = 1 % 2 ^ n := rfl
    have hpow : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    rw [h1, Nat.mod_eq_of_lt hpow]
    omega
  have hsub := BitVec.toNat_sub_of_le h1le
  have h1 : (1 : BitVec n).toNat = 1 % 2 ^ n := rfl
  have hpow : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  rwa [h1, Nat.mod_eq_of_lt hpow] at hsub

private lemma div_pow_two_add_lt {a k q r : ℕ} (hr : r < 2 ^ a) :
    (2 ^ a * q + r) / 2 ^ (a + k) = q / 2 ^ k := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm (2 ^ a * q) r,
    Nat.add_mul_div_left r q (Nat.two_pow_pos a), Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma isPowerOfTwoBitVec_iff_card_eq_one {n : ℕ} (x : BitVec n) :
    (x != 0 && (x &&& (x - 1)) == 0) = true ↔ (bitVecToFinset x).card = 1 := by
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨hx0, hand⟩
    have hne : (bitVecToFinset x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hx0 ((bitVec_eq_zero_iff_bitVecToFinset x).mpr hempty)
    let a := (bitVecToFinset x).min' hne
    have ha_mem : a ∈ bitVecToFinset x := Finset.min'_mem _ hne
    by_contra hcard
    have herase_ne : ((bitVecToFinset x).erase a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h1 : (bitVecToFinset x).card = 1 := by
        have h := Finset.card_erase_add_one ha_mem
        rw [hempty, Finset.card_empty] at h
        omega
      exact hcard h1
    obtain ⟨b, hb⟩ := herase_ne
    have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_mem : b ∈ bitVecToFinset x := (Finset.mem_erase.mp hb).2
    have hab_le : a ≤ b := Finset.min'_le _ b hb_mem
    have hab_lt : a.1 < b.1 := lt_of_le_of_ne hab_le (fun h ↦ hb_ne (Fin.ext h).symm)
    let Srest := ∑ c ∈ (bitVecToFinset x).erase a, 2 ^ c.1
    have hdvd : 2 ^ (a.1 + 1) ∣ Srest := by
      refine Finset.dvd_sum fun c hc ↦ ?_
      have hc_ne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hc_mem : c ∈ bitVecToFinset x := (Finset.mem_erase.mp hc).2
      have hac_le : a ≤ c := Finset.min'_le _ c hc_mem
      have hac_lt : a.1 < c.1 := lt_of_le_of_ne hac_le (fun h ↦ hc_ne (Fin.ext h).symm)
      exact Nat.pow_dvd_pow 2 hac_lt
    obtain ⟨q, hq⟩ := hdvd
    have hx_toNat : x.toNat = 2 ^ (a.1 + 1) * q + 2 ^ a.1 := by
      have h1 : x.toNat = binaryEncodeFinset (bitVecToFinset x) := by
        rw [← toNat_finsetToBitVec, finsetToBitVec_bitVecToFinset]
      rw [h1, binaryEncodeFinset_def, ← Finset.add_sum_erase _ _ ha_mem]
      change 2 ^ a.1 + Srest = 2 ^ (a.1 + 1) * q + 2 ^ a.1
      rw [hq, Nat.add_comm]
    have hx_sub_toNat : (x - 1).toNat = 2 ^ (a.1 + 1) * q + (2 ^ a.1 - 1) := by
      rw [toNat_sub_one_of_ne_zero hx0, hx_toNat]
      have hpow_pos : 1 ≤ 2 ^ a.1 := Nat.one_le_two_pow
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab_lt
    have hk' : b.1 = a.1 + 1 + k := by omega
    have hdiv_eq : (x - 1).toNat / 2 ^ b.1 = x.toNat / 2 ^ b.1 := by
      have hpow_eq : 2 ^ (a.1 + 1) * q = 2 ^ a.1 * (2 * q) := by
        rw [pow_succ, mul_assoc]
      have hlhs : (x - 1).toNat / 2 ^ b.1 = (2 * q) / 2 ^ (1 + k) := by
        rw [hx_sub_toNat, hk', hpow_eq, Nat.add_assoc a.1 1 k,
          div_pow_two_add_lt (Nat.sub_lt (Nat.two_pow_pos a.1) Nat.one_pos)]
      have hrhs : x.toNat / 2 ^ b.1 = q / 2 ^ k := by
        rw [hx_toNat, hk',
          div_pow_two_add_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self a.1))]
      rw [hlhs, hrhs, Nat.add_comm 1 k, pow_succ', Nat.mul_div_mul_left q (2 ^ k) Nat.two_pos]
    have hbit_x : x.getLsbD b.1 = true := (mem_bitVecToFinset x b).mp hb_mem
    have hbit_sub : (x - 1).getLsbD b.1 = true := by
      change (x - 1).toNat.testBit b.1 = true
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq]
      exact hbit_x
    have hbit_and : (x &&& (x - 1)).getLsbD b.1 = true := by
      rw [BitVec.getLsbD_and, hbit_x, hbit_sub, Bool.and_self]
    rw [hand] at hbit_and
    simp at hbit_and
  · intro hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hx_eq : x = finsetToBitVec {a} := by
      rw [← finsetToBitVec_bitVecToFinset x, ha]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, ← finsetToBitVec_empty (n := n), finsetToBitVec_inj] at hx_eq
      exact Finset.singleton_ne_empty a hx_eq.symm
    refine ⟨hx0, BitVec.eq_of_getLsbD_eq fun j hj ↦ ?_⟩
    rw [BitVec.getLsbD_and]
    by_cases hja : j = a.1
    · subst hja
      have hx_toNat : x.toNat = 2 ^ a.1 := by
        rw [hx_eq, toNat_finsetToBitVec, binaryEncodeFinset_def, Finset.sum_singleton]
      have hsub_toNat : (x - 1).toNat = 2 ^ a.1 - 1 := by
        rw [toNat_sub_one_of_ne_zero hx0, hx_toNat]
      have hsub_bit : (x - 1).getLsbD a.1 = false := by
        change (x - 1).toNat.testBit a.1 = false
        rw [Nat.testBit_eq_decide_div_mod_eq, hsub_toNat,
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos a.1) Nat.one_pos)]
        simp
      rw [hsub_bit, Bool.and_false]
      simp
    · have hx_bit : x.getLsbD j = false := by
        rw [hx_eq, getLsbD_finsetToBitVec]
        simp only [hj, exists_true_left, Finset.mem_singleton, decide_eq_false_iff_not]
        intro hfin
        exact hja (congrArg Fin.val hfin)
      rw [hx_bit, Bool.false_and]
      simp

/-- `isLevelOneBitVec w w' = true` iff `(bitVecToFinset w' \ bitVecToFinset w).card = 1`. -/
theorem isLevelOneBitVec_eq_true_iff {n : ℕ} (w w' : BitVec n) :
    isLevelOneBitVec w w' = true ↔ (bitVecToFinset w' \ bitVecToFinset w).card = 1 := by
  rw [isLevelOneBitVec_def, isPowerOfTwoBitVec_iff_card_eq_one, bitVecToFinset_bitM]

/-- For equal-cardinality `d`-subsets `u, v`, `isLevelOneBitVec` holds iff
`(u.1 ∩ v.1).card + 1 = d`. -/
theorem isLevelOneBitVec_finsetToBitVec {n d : ℕ}
    (u v : {s : Finset (Fin n) // s.card = d}) :
    isLevelOneBitVec (finsetToBitVec u.1) (finsetToBitVec v.1) = true ↔
      (u.1 ∩ v.1).card + 1 = d := by
  rw [isLevelOneBitVec_eq_true_iff, bitVecToFinset_finsetToBitVec, bitVecToFinset_finsetToBitVec]
  have h := Finset.card_sdiff_add_card_inter v.1 u.1
  rw [v.2, Finset.inter_comm] at h
  omega

end BitwiseAlgebra

/-! ### 2. Edge Reduction BFS Algorithm (Literal and Repaired) -/

section EdgeReductionBFS

/-- Single-vertex neighbor scan for Algorithm 1 (`alg:reduction`). Returns `none` immediately if a
level-`1` unvisited neighbor `w'` passes the reduction filter and equals `v'`; otherwise returns
`some pushList` collecting the new queue states `(w', (m &&& ~~~bitM w w') ||| bitM w' w)`. -/
def algReductionNeighbors (repaired : Bool) {n : ℕ} (v v' w m : BitVec n)
    (visited : List (BitVec n)) : List (BitVec n) → Option (List (BitVec n × BitVec n))
  | [] => some []
  | w' :: ws =>
    if isLevelOneBitVec w w' && !visited.contains w' then
      let cond := if repaired then (m ||| bitM w w' == m) else (m ||| bitM v w' == m)
      if cond then
        if w' == v' then none
        else
          match algReductionNeighbors repaired v v' w m visited ws with
          | none => none
          | some q => some ((w', (m &&& ~~~bitM w w') ||| bitM w' w) :: q)
      else algReductionNeighbors repaired v v' w m visited ws
    else algReductionNeighbors repaired v v' w m visited ws

/-- Empty-list simplification for `algReductionNeighbors`. -/
@[simp]
theorem algReductionNeighbors_nil (repaired : Bool) {n : ℕ} (v v' w m : BitVec n)
    (visited : List (BitVec n)) :
    algReductionNeighbors repaired v v' w m visited [] = some [] := (rfl)

/-- Cons-step formula for `algReductionNeighbors`. -/
theorem algReductionNeighbors_cons (repaired : Bool) {n : ℕ} (v v' w m : BitVec n)
    (visited : List (BitVec n)) (w' : BitVec n) (ws : List (BitVec n)) :
    algReductionNeighbors repaired v v' w m visited (w' :: ws) =
      if isLevelOneBitVec w w' && !visited.contains w' then
        let cond := if repaired then (m ||| bitM w w' == m) else (m ||| bitM v w' == m)
        if cond then
          if w' == v' then none
          else
            match algReductionNeighbors repaired v v' w m visited ws with
            | none => none
            | some q => some ((w', (m &&& ~~~bitM w w') ||| bitM w' w) :: q)
        else algReductionNeighbors repaired v v' w m visited ws
      else algReductionNeighbors repaired v v' w m visited ws := (rfl)

/-- BFS loop for Algorithm 1 (`alg:reduction`, `linear_ideals.tex:97-115`), parameterized by
`repaired : Bool` (`false` for literal line 104 `m | m_{vw'} == m`, `true` for repaired
`m | m_{ww'} == m`). -/
def algReductionBFS (repaired : Bool) {n : ℕ} (verts : List (BitVec n))
    (v v' : BitVec n) : List (BitVec n × BitVec n) → List (BitVec n) → Bool
  | [], _ => false
  | (w, m) :: rest, visited =>
    if verts.contains w ∧ !visited.contains w then
      match algReductionNeighbors repaired v v' w m visited verts with
      | none => true
      | some pushList =>
        algReductionBFS repaired verts v v' (rest ++ pushList) (w :: visited)
    else
      algReductionBFS repaired verts v v' rest visited
termination_by queue visited => ((verts.toFinset \ visited.toFinset).card, queue.length)
decreasing_by
  · rename_i h
    simp only [Prod.lex_def]
    left
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩)
    · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl
        (by rw [List.toFinset_cons]; exact Finset.subset_insert w visited.toFinset)
    · have hw1 : w ∈ verts := List.contains_iff_mem.mp h.1
      have hw2 : w ∉ visited := by
        simpa [List.contains_iff_mem] using h.2
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw1, by simpa using hw2⟩
    · simp
  · simp only [Prod.lex_def]
    right
    simp

/-- Empty-queue base case for `algReductionBFS`. -/
@[simp]
theorem algReductionBFS_nil (repaired : Bool) {n : ℕ} (verts : List (BitVec n))
    (v v' : BitVec n) (visited : List (BitVec n)) :
    algReductionBFS repaired verts v v' [] visited = false := by
  rw [algReductionBFS]

/-- Cons-step formula for `algReductionBFS`. -/
theorem algReductionBFS_cons (repaired : Bool) {n : ℕ} (verts : List (BitVec n))
    (v v' w m : BitVec n) (rest : List (BitVec n × BitVec n)) (visited : List (BitVec n)) :
    algReductionBFS repaired verts v v' ((w, m) :: rest) visited =
      if verts.contains w ∧ !visited.contains w then
        match algReductionNeighbors repaired v v' w m visited verts with
        | none => true
        | some pushList =>
          algReductionBFS repaired verts v v' (rest ++ pushList) (w :: visited)
      else
        algReductionBFS repaired verts v v' rest visited := by
  conv_lhs => rw [algReductionBFS]
  split_ifs <;> rfl

/-- Step unfolding lemma for `algReductionBFS` with explicit membership. -/
theorem algReductionBFS_cons_pos (repaired : Bool) {n : ℕ} (verts : List (BitVec n))
    (v v' w m : BitVec n) (rest : List (BitVec n × BitVec n)) (visited : List (BitVec n))
    (hw : verts.contains w ∧ !visited.contains w) :
    algReductionBFS repaired verts v v' ((w, m) :: rest) visited =
      match algReductionNeighbors repaired v v' w m visited verts with
      | none => true
      | some pushList =>
        algReductionBFS repaired verts v v' (rest ++ pushList) (w :: visited) := by
  rw [algReductionBFS_cons, ite_eq_left_iff]
  intro hnot
  exact absurd hw hnot

/-- Step unfolding lemma for `algReductionBFS` when already visited or outside `verts`. -/
theorem algReductionBFS_cons_neg (repaired : Bool) {n : ℕ} (verts : List (BitVec n))
    (v v' w m : BitVec n) (rest : List (BitVec n × BitVec n)) (visited : List (BitVec n))
    (hw : ¬ (verts.contains w ∧ !visited.contains w)) :
    algReductionBFS repaired verts v v' ((w, m) :: rest) visited =
      algReductionBFS repaired verts v v' rest visited := by
  rw [algReductionBFS_cons, ite_eq_right_iff]
  intro h
  exact absurd h hw

/-- Literal Algorithm 1 (`linear_ideals.tex:81-117`, line 104 `m | m_{vw'} == m`). -/
def algReductionLiteral {n : ℕ} (verts : List (BitVec n)) (v v' : BitVec n) : Bool :=
  algReductionBFS false verts v v' (if verts.contains v then [(v, bitM v v')] else []) []

/-- Definitional formula for `algReductionLiteral`. -/
theorem algReductionLiteral_def {n : ℕ} (verts : List (BitVec n)) (v v' : BitVec n) :
    algReductionLiteral verts v v' =
      algReductionBFS false verts v v' (if verts.contains v then [(v, bitM v v')] else []) [] :=
  (rfl)

/-- Repaired Algorithm 1 (`m | m_{ww'} == m`, matching `linear_ideals.tex:167`). -/
def algReductionRepaired {n : ℕ} (verts : List (BitVec n)) (v v' : BitVec n) : Bool :=
  algReductionBFS true verts v v' (if verts.contains v then [(v, bitM v v')] else []) []

/-- Definitional formula for `algReductionRepaired`. -/
theorem algReductionRepaired_def {n : ℕ} (verts : List (BitVec n)) (v v' : BitVec n) :
    algReductionRepaired verts v v' =
      algReductionBFS true verts v v' (if verts.contains v then [(v, bitM v v')] else []) [] :=
  (rfl)

end EdgeReductionBFS

/-! ### 3. Counterexample to Literal Line 104 (`d = 3, n = 5`) -/

section Counterexample

/-- Four `3`-element subsets of `Fin 5` forming a `P₄` path in `generatorGraph`:
`{0, 1, 2} — {1, 2, 3} — {2, 3, 4} — {0, 3, 4}`. -/
def algReductionCounterexampleS : Finset {s : Finset (Fin 5) // s.card = 3} :=
  {⟨{0, 1, 2}, by decide⟩, ⟨{1, 2, 3}, by decide⟩, ⟨{2, 3, 4}, by decide⟩, ⟨{0, 3, 4}, by decide⟩}

/-- Definitional formula for `algReductionCounterexampleS`. -/
theorem algReductionCounterexampleS_def :
    algReductionCounterexampleS = {⟨{0, 1, 2}, by decide⟩, ⟨{1, 2, 3}, by decide⟩,
      ⟨{2, 3, 4}, by decide⟩, ⟨{0, 3, 4}, by decide⟩} := (rfl)

/-- Explicit `BitVec 5` vertex list for `algReductionCounterexampleS`. -/
def algReductionCounterexampleVerts : List (BitVec 5) :=
  [{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}].map finsetToBitVec

/-- Definitional formula for `algReductionCounterexampleVerts`. -/
theorem algReductionCounterexampleVerts_def :
    algReductionCounterexampleVerts =
      [{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}].map finsetToBitVec := (rfl)

/-- `algReductionCounterexampleVerts` represents `algReductionCounterexampleS` under
`finsetToBitVec`. -/
theorem mem_algReductionCounterexampleVerts_iff (b : BitVec 5) :
    b ∈ algReductionCounterexampleVerts ↔
      ∃ s ∈ algReductionCounterexampleS, finsetToBitVec s.1 = b := by
  rw [algReductionCounterexampleVerts_def, algReductionCounterexampleS_def]
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨s, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨⟨{0, 1, 2}, by decide⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨{1, 2, 3}, by decide⟩, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨⟨{2, 3, 4}, by decide⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨⟨{0, 3, 4}, by decide⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  · rintro ⟨s, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨{0, 1, 2}, Or.inl rfl, rfl⟩
    · exact ⟨{1, 2, 3}, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨{2, 3, 4}, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨{0, 3, 4}, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- Source vertex `v = {0, 1, 2}` in `algReductionCounterexampleS`. -/
def algReductionCounterexampleSrc : algReductionCounterexampleS :=
    ⟨⟨{0, 1, 2}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩

/-- Definitional formula for `algReductionCounterexampleSrc`. -/
theorem algReductionCounterexampleSrc_def : algReductionCounterexampleSrc =
    ⟨⟨{0, 1, 2}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩ := (rfl)

/-- Target vertex `v' = {0, 3, 4}` in `algReductionCounterexampleS`. -/
def algReductionCounterexampleTgt : algReductionCounterexampleS :=
    ⟨⟨{0, 3, 4}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩

/-- Definitional formula for `algReductionCounterexampleTgt`. -/
theorem algReductionCounterexampleTgt_def : algReductionCounterexampleTgt =
    ⟨⟨{0, 3, 4}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩ := (rfl)

private lemma algReductionCounterexampleVerts_eq_bitvec :
    algReductionCounterexampleVerts =
      [BitVec.ofNat 5 7, BitVec.ofNat 5 14, BitVec.ofNat 5 28, BitVec.ofNat 5 25] := by
  rw [algReductionCounterexampleVerts_def]
  simp only [List.map_cons, List.map_nil, finsetToBitVec_def, binaryEncodeFinset_def]
  decide

private lemma algReductionCounterexampleSrc_bitvec_eq :
    finsetToBitVec algReductionCounterexampleSrc.1.1 = BitVec.ofNat 5 7 := by
  rw [algReductionCounterexampleSrc_def, finsetToBitVec_def, binaryEncodeFinset_def]; decide

private lemma algReductionCounterexampleTgt_bitvec_eq :
    finsetToBitVec algReductionCounterexampleTgt.1.1 = BitVec.ofNat 5 25 := by
  rw [algReductionCounterexampleTgt_def, finsetToBitVec_def, binaryEncodeFinset_def]; decide

private lemma algReduction_counterexample_helper :
    let v₀ : BitVec 5 := 7#5
    let a : BitVec 5 := 14#5
    let b : BitVec 5 := 28#5
    let v₁ : BitVec 5 := 25#5
    let verts := [v₀, a, b, v₁]
    verts.contains v₀ = true ∧ verts.contains a = true ∧ verts.contains b = true ∧
    ([ ] : List (BitVec 5)).contains v₀ = false ∧
    [v₀].contains a = false ∧
    [a, v₀].contains b = false ∧
    algReductionNeighbors false v₀ v₁ v₀ (bitM v₀ v₁) [] verts = some [(a, 17#5)] ∧
    algReductionNeighbors false v₀ v₁ a (17#5) [v₀] verts = some [] ∧
    algReductionNeighbors true v₀ v₁ v₀ (bitM v₀ v₁) [] verts = some [(a, 17#5)] ∧
    algReductionNeighbors true v₀ v₁ a (17#5) [v₀] verts = some [(b, 3#5)] ∧
    algReductionNeighbors true v₀ v₁ b (3#5) [a, v₀] verts = none := by
  decide

/-- On `algReductionCounterexampleVerts` (`d = 3, n = 5`), literal Algorithm 1 (line 104) outputs
`false` on `(algReductionCounterexampleSrc, algReductionCounterexampleTgt)`. -/
theorem algReductionLiteral_counterexample_false :
    algReductionLiteral algReductionCounterexampleVerts
      (finsetToBitVec algReductionCounterexampleSrc.1.1)
        (finsetToBitVec algReductionCounterexampleTgt.1.1) = false := by
  rw [algReductionLiteral_def, algReductionCounterexampleVerts_eq_bitvec,
    algReductionCounterexampleSrc_bitvec_eq, algReductionCounterexampleTgt_bitvec_eq]
  have hnb := algReduction_counterexample_helper
  dsimp only at hnb
  have hw0 : ([7#5, 14#5, 28#5, 25#5].contains 7#5 ∧ !(([ ] : List (BitVec 5)).contains 7#5)) :=
    ⟨hnb.1, by rw [hnb.2.2.2.1]; rfl⟩
  have hwa : ([7#5, 14#5, 28#5, 25#5].contains 14#5 ∧ !([7#5].contains 14#5)) :=
    ⟨hnb.2.1, by rw [hnb.2.2.2.2.1]; rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnb.1 h)]
  rw [algReductionBFS_cons_pos _ _ _ _ _ _ _ _ hw0, hnb.2.2.2.2.2.2.1]
  dsimp only
  rw [List.nil_append, algReductionBFS_cons_pos _ _ _ _ _ _ _ _ hwa, hnb.2.2.2.2.2.2.2.1]
  dsimp only
  rw [List.nil_append, algReductionBFS_nil]

/-- On `algReductionCounterexampleVerts` (`d = 3, n = 5`), the repaired Algorithm 1 outputs `true`
on `(algReductionCounterexampleSrc, algReductionCounterexampleTgt)`. -/
theorem algReductionRepaired_counterexample_true :
    algReductionRepaired algReductionCounterexampleVerts
      (finsetToBitVec algReductionCounterexampleSrc.1.1)
        (finsetToBitVec algReductionCounterexampleTgt.1.1) = true := by
  rw [algReductionRepaired_def, algReductionCounterexampleVerts_eq_bitvec,
    algReductionCounterexampleSrc_bitvec_eq, algReductionCounterexampleTgt_bitvec_eq]
  have hnb := algReduction_counterexample_helper
  dsimp only at hnb
  have hw0 : ([7#5, 14#5, 28#5, 25#5].contains 7#5 ∧ !(([ ] : List (BitVec 5)).contains 7#5)) :=
    ⟨hnb.1, by rw [hnb.2.2.2.1]; rfl⟩
  have hwa : ([7#5, 14#5, 28#5, 25#5].contains 14#5 ∧ !([7#5].contains 14#5)) :=
    ⟨hnb.2.1, by rw [hnb.2.2.2.2.1]; rfl⟩
  have hwb : ([7#5, 14#5, 28#5, 25#5].contains 28#5 ∧ !([14#5, 7#5].contains 28#5)) :=
    ⟨hnb.2.2.1, by rw [hnb.2.2.2.2.2.1]; rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnb.1 h)]
  rw [algReductionBFS_cons_pos _ _ _ _ _ _ _ _ hw0, hnb.2.2.2.2.2.2.2.2.1]
  dsimp only
  rw [List.nil_append, algReductionBFS_cons_pos _ _ _ _ _ _ _ _ hwa, hnb.2.2.2.2.2.2.2.2.2.1]
  dsimp only
  rw [List.nil_append, algReductionBFS_cons_pos _ _ _ _ _ _ _ _ hwb, hnb.2.2.2.2.2.2.2.2.2.2]

/-- `(algReductionCounterexampleSrc, algReductionCounterexampleTgt)` is a reducible level-`2` edge
over `ℚ` with explicit witness `S_{vv'} = X 4 • S_{va} + X 0 • S_{ab} + X 1 • S_{bv'}`. -/
theorem isReducibleEdge_counterexample_true :
    IsReducibleEdge ℚ algReductionCounterexampleS
      algReductionCounterexampleSrc algReductionCounterexampleTgt ∧
      (algReductionCounterexampleSrc.1.1 \ algReductionCounterexampleTgt.1.1).card = 2 := by
  refine ⟨?_, by decide⟩
  let a : algReductionCounterexampleS :=
    ⟨⟨{1, 2, 3}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩
  let b : algReductionCounterexampleS :=
    ⟨⟨{2, 3, 4}, by decide⟩, by simp [algReductionCounterexampleS_def]⟩
  have hva : (algReductionCounterexampleSrc, a) ∈ levelEdges algReductionCounterexampleS 1 := by
    rw [mem_levelEdges_iff]; decide
  have hab : (a, b) ∈ levelEdges algReductionCounterexampleS 1 := by
    rw [mem_levelEdges_iff]; decide
  have hbv : (b, algReductionCounterexampleTgt) ∈ levelEdges algReductionCounterexampleS 1 := by
    rw [mem_levelEdges_iff]; decide
  have hmem :
      (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℚ) •
          syzygyGen ℚ algReductionCounterexampleS algReductionCounterexampleSrc a +
        (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℚ) •
          syzygyGen ℚ algReductionCounterexampleS a b +
        (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℚ) •
          syzygyGen ℚ algReductionCounterexampleS b algReductionCounterexampleTgt ∈
      Submodule.span (MvPolynomial (Fin 5) ℚ)
        ((fun e : algReductionCounterexampleS × algReductionCounterexampleS ↦
            syzygyGen ℚ algReductionCounterexampleS e.1 e.2) ''
          (levelEdges algReductionCounterexampleS 1 :
            Set (algReductionCounterexampleS × algReductionCounterexampleS))) := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(algReductionCounterexampleSrc, a), hva,
      rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), hab, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, algReductionCounterexampleTgt), hbv,
      rfl⟩)
  have heq :
      syzygyGen ℚ algReductionCounterexampleS
          algReductionCounterexampleSrc algReductionCounterexampleTgt =
        (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℚ) •
            syzygyGen ℚ algReductionCounterexampleS algReductionCounterexampleSrc a +
          (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℚ) •
            syzygyGen ℚ algReductionCounterexampleS a b +
          (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℚ) •
            syzygyGen ℚ algReductionCounterexampleS b algReductionCounterexampleTgt := by
    have hsa : algReductionCounterexampleSrc.1.1 \ a.1.1 = {0} := by decide
    have has : a.1.1 \ algReductionCounterexampleSrc.1.1 = {3} := by decide
    have hab1 : a.1.1 \ b.1.1 = {1} := by decide
    have hba1 : b.1.1 \ a.1.1 = {4} := by decide
    have hbv1 : b.1.1 \ algReductionCounterexampleTgt.1.1 = {2} := by decide
    have hvb1 : algReductionCounterexampleTgt.1.1 \ b.1.1 = {0} := by decide
    have hvv1 : algReductionCounterexampleSrc.1.1 \ algReductionCounterexampleTgt.1.1 = {1, 2} := by
      decide
    have hv'v1 : algReductionCounterexampleTgt.1.1 \ algReductionCounterexampleSrc.1.1 =
      {3, 4} := by decide
    have hp1 : MvPolynomial.squarefreeMonomial ℚ ({1, 2} : Finset (Fin 5)) =
        MvPolynomial.X 1 * MvPolynomial.X 2 := by
      rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair (by decide)]
    have hp2 : MvPolynomial.squarefreeMonomial ℚ ({3, 4} : Finset (Fin 5)) =
        MvPolynomial.X 3 * MvPolynomial.X 4 := by
      rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair (by decide)]
    have hne01 : algReductionCounterexampleSrc ≠ a := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (0 : Fin 5) ∈ x.1.1) h)
        (by decide)
    have hne02 : algReductionCounterexampleSrc ≠ b := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (0 : Fin 5) ∈ x.1.1) h)
        (by decide)
    have hne03 : algReductionCounterexampleSrc ≠ algReductionCounterexampleTgt := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (1 : Fin 5) ∈ x.1.1) h)
        (by decide)
    have hne12 : a ≠ b := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (1 : Fin 5) ∈ x.1.1) h)
        (by decide)
    have hne13 : a ≠ algReductionCounterexampleTgt := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (1 : Fin 5) ∈ x.1.1) h)
        (by decide)
    have hne23 : b ≠ algReductionCounterexampleTgt := by
      intro h; exact absurd (congrArg (fun x : algReductionCounterexampleS ↦ (2 : Fin 5) ∈ x.1.1) h)
        (by decide)
    ext w : 1
    have hw : w = algReductionCounterexampleSrc ∨ w = a ∨ w = b ∨
      w = algReductionCounterexampleTgt := by
      have hm : w.1 ∈ ({⟨{0, 1, 2}, by decide⟩, ⟨{1, 2, 3}, by decide⟩,
          ⟨{2, 3, 4}, by decide⟩, ⟨{0, 3, 4}, by decide⟩} :
          Finset {s : Finset (Fin 5) // s.card = 3}) := w.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, syzygyGen_apply,
      hsa, has, hab1, hba1, hbv1, hvb1, hvv1, hv'v1, MvPolynomial.squarefreeMonomial_singleton,
      hp1, hp2]
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp only [hne01, hne01.symm, hne02, hne02.symm, hne03, hne03.symm,
        hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm,
        ↓reduceIte, zero_sub, sub_zero, mul_zero, add_zero, zero_add] <;>
      ring
  rw [isReducibleEdge_def, heq]
  exact hmem

end Counterexample

/-! ### 4. Sharp Correctness Theorem for Repaired Algorithm 1 -/

section RepairedCorrectness

private lemma mask_step_eq {n : ℕ} (W x y : Finset (Fin n)) (hx : x ⊆ W) :
    ((finsetToBitVec (W \ x) &&& ~~~bitM (finsetToBitVec x) (finsetToBitVec y)) |||
      bitM (finsetToBitVec y) (finsetToBitVec x)) = finsetToBitVec (W \ y) := by
  rw [bitM_finsetToBitVec, bitM_finsetToBitVec, ← finsetToBitVec_sdiff,
    ← finsetToBitVec_union, finsetToBitVec_inj]
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨haW, hax⟩, hay⟩ | ⟨hax, hay⟩)
    · exact ⟨haW, fun hay' ↦ hay ⟨hay', hax⟩⟩
    · exact ⟨hx hax, hay⟩
  · rintro ⟨haW, hay⟩
    by_cases hax : a ∈ x
    · exact Or.inr ⟨hax, hay⟩
    · exact Or.inl ⟨⟨haW, hax⟩, fun h ↦ hay h.1⟩

private lemma mask_or_eq_iff_subset {n : ℕ} (W x y : Finset (Fin n)) (hx : x ⊆ W) :
    ((finsetToBitVec (W \ x) ||| bitM (finsetToBitVec x) (finsetToBitVec y)) ==
      finsetToBitVec (W \ x)) = true ↔ y ⊆ W := by
  rw [beq_iff_eq, bitM_finsetToBitVec, ← subset_iff_bitVec_or_eq]
  constructor
  · intro hsub a ha
    by_cases hax : a ∈ x
    · exact hx hax
    · exact (Finset.mem_sdiff.mp (hsub (Finset.mem_sdiff.mpr ⟨ha, hax⟩))).1
  · intro hyW a ha
    rw [Finset.mem_sdiff] at ha ⊢
    exact ⟨hyW ha.1, ha.2⟩

private lemma algReductionNeighbors_eq_none_iff {n : ℕ} (v₀ v₁ w m : BitVec n)
    (visited : List (BitVec n)) :
    ∀ ws : List (BitVec n),
      algReductionNeighbors true v₀ v₁ w m visited ws = none ↔
        ∃ w' ∈ ws, isLevelOneBitVec w w' = true ∧ w' ∉ visited ∧
          (m ||| bitM w w' == m) = true ∧ w' = v₁
  | [] => by simp
  | w' :: ws => by
    rw [algReductionNeighbors_cons]
    dsimp only
    simp only [↓reduceIte, List.mem_cons]
    by_cases h1 : isLevelOneBitVec w w' = true ∧ w' ∉ visited
    · have hcond1 : (isLevelOneBitVec w w' && !visited.contains w') = true := by
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        exact ⟨h1.1, fun hc ↦ h1.2 (List.contains_iff_mem.mp hc)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond1 h)]
      by_cases h2 : (m ||| bitM w w' == m) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        by_cases h3 : w' = v₁
        · have h3b : (w' == v₁) = true := beq_iff_eq.mpr h3
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3b h)]
          exact iff_of_true rfl ⟨w', Or.inl rfl, h1.1, h1.2, h2, h3⟩
        · have h3b : (w' == v₁) ≠ true := fun hb ↦ h3 (beq_iff_eq.mp hb)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3b)]
          cases hrec : algReductionNeighbors true v₀ v₁ w m visited ws with
          | none =>
            obtain ⟨z, hz, hrest⟩ :=
              (algReductionNeighbors_eq_none_iff v₀ v₁ w m visited ws).mp hrec
            exact iff_of_true rfl ⟨z, Or.inr hz, hrest⟩
          | some q =>
            constructor
            · intro h; cases h
            · rintro ⟨z, rfl | hz, hzl, hzv, hzm, hzeq⟩
              · exact absurd hzeq h3
              · have ih := (algReductionNeighbors_eq_none_iff v₀ v₁ w m visited ws).mpr
                  ⟨z, hz, hzl, hzv, hzm, hzeq⟩
                rw [hrec] at ih
                cases ih
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          algReductionNeighbors_eq_none_iff v₀ v₁ w m visited ws]
        constructor
        · rintro ⟨z, hz, hrest⟩; exact ⟨z, Or.inr hz, hrest⟩
        · rintro ⟨z, rfl | hz, hzl, hzv, hzm, hzeq⟩
          · exact absurd hzm h2
          · exact ⟨z, hz, hzl, hzv, hzm, hzeq⟩
    · have hcond1 : (isLevelOneBitVec w w' && !visited.contains w') ≠ true := by
        intro hc
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hc
        exact h1 ⟨hc.1, fun hm ↦ hc.2 (List.contains_iff_mem.mpr hm)⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond1),
        algReductionNeighbors_eq_none_iff v₀ v₁ w m visited ws]
      constructor
      · rintro ⟨z, hz, hrest⟩; exact ⟨z, Or.inr hz, hrest⟩
      · rintro ⟨z, rfl | hz, hzl, hzv, hzm, hzeq⟩
        · exact absurd ⟨hzl, hzv⟩ h1
        · exact ⟨z, hz, hzl, hzv, hzm, hzeq⟩

private lemma mem_algReductionNeighbors_of_eq_some {n : ℕ} (v₀ v₁ w m : BitVec n)
    (visited : List (BitVec n)) :
    ∀ (ws : List (BitVec n)) (pushList : List (BitVec n × BitVec n)),
      algReductionNeighbors true v₀ v₁ w m visited ws = some pushList →
      ∀ p : BitVec n × BitVec n,
        p ∈ pushList ↔
          p.1 ∈ ws ∧ isLevelOneBitVec w p.1 = true ∧ p.1 ∉ visited ∧
            (m ||| bitM w p.1 == m) = true ∧ p.1 ≠ v₁ ∧
            p.2 = (m &&& ~~~bitM w p.1) ||| bitM p.1 w
  | [], pushList, hsome, p => by
    simp only [algReductionNeighbors_nil, Option.some.injEq] at hsome
    subst hsome
    simp
  | w' :: ws, pushList, hsome, p => by
    rw [algReductionNeighbors_cons] at hsome
    dsimp only at hsome
    simp only [↓reduceIte] at hsome
    by_cases h1 : isLevelOneBitVec w w' = true ∧ w' ∉ visited
    · have hcond1 : (isLevelOneBitVec w w' && !visited.contains w') = true := by
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        exact ⟨h1.1, fun hc ↦ h1.2 (List.contains_iff_mem.mp hc)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond1 h)] at hsome
      by_cases h2 : (m ||| bitM w w' == m) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hsome
        by_cases h3 : w' = v₁
        · have h3b : (w' == v₁) = true := beq_iff_eq.mpr h3
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3b h)] at hsome
          cases hsome
        · have h3b : (w' == v₁) ≠ true := fun hb ↦ h3 (beq_iff_eq.mp hb)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3b)] at hsome
          cases hrec : algReductionNeighbors true v₀ v₁ w m visited ws with
          | none =>
            rw [hrec] at hsome
            cases hsome
          | some q =>
            rw [hrec, Option.some.injEq] at hsome
            subst hsome
            have ih := mem_algReductionNeighbors_of_eq_some v₀ v₁ w m visited ws q hrec p
            simp only [List.mem_cons, ih]
            constructor
            · rintro (rfl | ⟨hp1, hpl, hpv, hpm, hpne, hp2⟩)
              · exact ⟨Or.inl rfl, h1.1, h1.2, h2, h3, rfl⟩
              · exact ⟨Or.inr hp1, hpl, hpv, hpm, hpne, hp2⟩
            · rintro ⟨rfl | hp1, hpl, hpv, hpm, hpne, hp2⟩
              · exact Or.inl (Prod.ext rfl hp2)
              · exact Or.inr ⟨hp1, hpl, hpv, hpm, hpne, hp2⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hsome
        have ih := mem_algReductionNeighbors_of_eq_some v₀ v₁ w m visited ws pushList hsome p
        rw [ih]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hp1, hrest⟩; exact ⟨Or.inr hp1, hrest⟩
        · rintro ⟨rfl | hp1, hpl, hpv, hpm, hpne, hp2⟩
          · exact absurd hpm h2
          · exact ⟨hp1, hpl, hpv, hpm, hpne, hp2⟩
    · have hcond1 : (isLevelOneBitVec w w' && !visited.contains w') ≠ true := by
        intro hc
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hc
        exact h1 ⟨hc.1, fun hm ↦ hc.2 (List.contains_iff_mem.mpr hm)⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond1)] at hsome
      have ih := mem_algReductionNeighbors_of_eq_some v₀ v₁ w m visited ws pushList hsome p
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hp1, hrest⟩; exact ⟨Or.inr hp1, hrest⟩
      · rintro ⟨rfl | hp1, hpl, hpv, hpm, hpne, hp2⟩
        · exact absurd ⟨hpl, hpv⟩ h1
        · exact ⟨hp1, hpl, hpv, hpm, hpne, hp2⟩

private lemma algReductionBFS_sound_aux {n d : ℕ}
    (S : Finset {s : Finset (Fin n) // s.card = d}) (verts : List (BitVec n))
    (hverts : ∀ b : BitVec n, b ∈ verts ↔ ∃ s ∈ S, finsetToBitVec s.1 = b)
    (u v : S) :
    ∀ (st : ℕ × ℕ) (queue : List (BitVec n × BitVec n)) (visited : List (BitVec n)),
      st = ((verts.toFinset \ visited.toFinset).card, queue.length) →
      (∀ p ∈ queue, ∃ (x : S) (hxW : x.1.1 ⊆ u.1.1 ∪ v.1.1),
        ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1}).Reachable
          ⟨u, Finset.subset_union_left⟩ ⟨x, hxW⟩ ∧
        p.1 = finsetToBitVec x.1.1 ∧ p.2 = finsetToBitVec ((u.1.1 ∪ v.1.1) \ x.1.1)) →
      algReductionBFS true verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
        queue visited = true →
      u ≠ v ∧ ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1}).Reachable
        ⟨u, Finset.subset_union_left⟩ ⟨v, Finset.subset_union_right⟩ := by
  intro st
  induction st using WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf with
  | h st ih =>
    intro queue visited hst hinv hres
    cases queue with
    | nil =>
      rw [algReductionBFS_nil] at hres
      cases hres
    | cons wm rest =>
      obtain ⟨w, m⟩ := wm
      rw [algReductionBFS_cons] at hres
      split_ifs at hres with hw
      · obtain ⟨x, hxW, hreach, hw_eq, hm_eq⟩ := hinv (w, m) (List.mem_cons_self ..)
        dsimp only at hw_eq hm_eq
        cases hnb : algReductionNeighbors true (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
            w m visited verts with
        | none =>
          obtain ⟨w', _, hlvl, _, _, rfl⟩ :=
            (algReductionNeighbors_eq_none_iff _ _ _ _ _ verts).mp hnb
          rw [hw_eq, isLevelOneBitVec_finsetToBitVec] at hlvl
          have hadj : (SimpleGraph.generatorGraph S).Adj x v := by
            rw [SimpleGraph.generatorGraph_adj]
            exact hlvl
          have huv : u ≠ v := by
            rintro rfl
            have hxu : x.1.1 = u.1.1 :=
              Finset.eq_of_subset_of_card_le
                (hxW.trans (Finset.union_self u.1.1).le) (by rw [x.1.2, u.1.2])
            exact hadj.ne (Subtype.ext (Subtype.ext hxu))
          exact ⟨huv, hreach.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj))⟩
        | some pushList =>
          rw [hnb] at hres
          have hw1 : w ∈ verts := List.contains_iff_mem.mp hw.1
          have hw2 : w ∉ visited := by simpa [List.contains_iff_mem] using hw.2
          have hlt : Prod.Lex (· < ·) (· < ·)
              ((verts.toFinset \ (w :: visited).toFinset).card, (rest ++ pushList).length) st := by
            rw [hst]
            refine Prod.Lex.left _ _
              (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩))
            · rw [List.toFinset_cons]
              exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert w _)
            · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw1, by simpa using hw2⟩
            · simp
          refine ih _ hlt (rest ++ pushList) (w :: visited) rfl ?_ hres
          intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · exact hinv p (List.mem_cons_of_mem _ hp)
          · obtain ⟨hp1, hlvl, _, hcond, _, hp2⟩ :=
              (mem_algReductionNeighbors_of_eq_some _ _ _ _ _ verts pushList hnb p).mp hp
            obtain ⟨y, hyS, hy_eq⟩ := (hverts p.1).mp hp1
            let yS : S := ⟨y, hyS⟩
            have hy_eq' : p.1 = finsetToBitVec yS.1.1 := hy_eq.symm
            have hadj : (SimpleGraph.generatorGraph S).Adj x yS := by
              rw [SimpleGraph.generatorGraph_adj, ← isLevelOneBitVec_finsetToBitVec,
                ← hw_eq, ← hy_eq']
              exact hlvl
            have hyW : yS.1.1 ⊆ u.1.1 ∪ v.1.1 := by
              rw [← mask_or_eq_iff_subset (u.1.1 ∪ v.1.1) x.1.1 yS.1.1 hxW,
                ← hm_eq, ← hw_eq, ← hy_eq']
              exact hcond
            refine ⟨yS, hyW,
              hreach.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj)),
              hy_eq', ?_⟩
            rw [hp2, hm_eq, hw_eq, hy_eq',
              mask_step_eq (u.1.1 ∪ v.1.1) x.1.1 yS.1.1 hxW]
      · have hlt : Prod.Lex (· < ·) (· < ·)
            ((verts.toFinset \ visited.toFinset).card, rest.length) st := by
          rw [hst]
          exact Prod.Lex.right _ (Nat.lt_succ_self _)
        exact ih _ hlt rest visited rfl
          (fun p hp ↦ hinv p (List.mem_cons_of_mem _ hp)) hres

private lemma reachable_mem_visited_of_closed {V : Type*} {G : SimpleGraph V}
    (P : V → Prop) (hclosed : ∀ a b, P a → G.Adj a b → P b) :
    ∀ {a b : V}, G.Reachable a b → P a → P b
  | _, _, ⟨w⟩, ha => by
    induction w with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)

private lemma algReductionBFS_complete_aux {n d : ℕ}
    (S : Finset {s : Finset (Fin n) // s.card = d}) (verts : List (BitVec n))
    (hverts : ∀ b : BitVec n, b ∈ verts ↔ ∃ s ∈ S, finsetToBitVec s.1 = b)
    (u v : S) :
    ∀ (st : ℕ × ℕ) (queue : List (BitVec n × BitVec n)) (visited : List (BitVec n)),
      st = ((verts.toFinset \ visited.toFinset).card, queue.length) →
      (∀ p ∈ queue, ∃ (x : S) (_ : x.1.1 ⊆ u.1.1 ∪ v.1.1),
        p.1 = finsetToBitVec x.1.1 ∧ p.2 = finsetToBitVec ((u.1.1 ∪ v.1.1) \ x.1.1)) →
      (∀ p ∈ queue, p.1 ≠ finsetToBitVec v.1.1) →
      (finsetToBitVec u.1.1 ∈ visited ∨
        (finsetToBitVec u.1.1, finsetToBitVec ((u.1.1 ∪ v.1.1) \ u.1.1)) ∈ queue) →
      (∀ (x : S) (hxW : x.1.1 ⊆ u.1.1 ∪ v.1.1), finsetToBitVec x.1.1 ∈ visited →
        x ≠ v ∧ ∀ (y : S) (hyW : y.1.1 ⊆ u.1.1 ∪ v.1.1),
          ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1}).Adj
            ⟨x, hxW⟩ ⟨y, hyW⟩ →
          finsetToBitVec y.1.1 ∈ visited ∨
            (finsetToBitVec y.1.1, finsetToBitVec ((u.1.1 ∪ v.1.1) \ y.1.1)) ∈ queue) →
      algReductionBFS true verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
        queue visited = false →
      ¬ ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1}).Reachable
        ⟨u, Finset.subset_union_left⟩ ⟨v, Finset.subset_union_right⟩ := by
  intro st
  induction st using WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf with
  | h st ih =>
    intro queue visited hst hinv hne_target hstart hcut hres hreach
    cases queue with
    | nil =>
      have hu_vis : finsetToBitVec u.1.1 ∈ visited := by
        rcases hstart with h | h
        · exact h
        · cases h
      have hv_vis : finsetToBitVec v.1.1 ∈ visited :=
        reachable_mem_visited_of_closed
          (fun a : {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1} ↦ finsetToBitVec a.1.1.1 ∈ visited)
          (fun a b ha hadj ↦ by
            rcases (hcut a.1 a.2 ha).2 b.1 b.2 hadj with hb | hb
            · exact hb
            · cases hb)
          hreach hu_vis
      exact (hcut v Finset.subset_union_right hv_vis).1 rfl
    | cons wm rest =>
      obtain ⟨w, m⟩ := wm
      rw [algReductionBFS_cons] at hres
      obtain ⟨x, hxW, hw_eq, hm_eq⟩ := hinv (w, m) (List.mem_cons_self ..)
      dsimp only at hw_eq hm_eq
      have hxv : x ≠ v := by
        intro hxeq
        apply hne_target (w, m) (List.mem_cons_self ..)
        rw [hw_eq, hxeq]
      have hw_verts : w ∈ verts := (hverts w).mpr ⟨x.1, x.2, hw_eq.symm⟩
      split_ifs at hres with hw
      · cases hnb : algReductionNeighbors true (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
            w m visited verts with
        | none =>
          rw [hnb] at hres
          cases hres
        | some pushList =>
          rw [hnb] at hres
          have hw1 : w ∈ verts := List.contains_iff_mem.mp hw.1
          have hw2 : w ∉ visited := by simpa [List.contains_iff_mem] using hw.2
          have hlt : Prod.Lex (· < ·) (· < ·)
              ((verts.toFinset \ (w :: visited).toFinset).card, (rest ++ pushList).length) st := by
            rw [hst]
            refine Prod.Lex.left _ _
              (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩))
            · rw [List.toFinset_cons]
              exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert w _)
            · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw1, by simpa using hw2⟩
            · simp
          refine ih _ hlt (rest ++ pushList) (w :: visited) rfl ?_ ?_ ?_ ?_ hres hreach
          · intro p hp
            rw [List.mem_append] at hp
            rcases hp with hp | hp
            · exact hinv p (List.mem_cons_of_mem _ hp)
            · obtain ⟨hp1, _, _, hcond, _, hp2⟩ :=
                (mem_algReductionNeighbors_of_eq_some _ _ _ _ _ verts pushList hnb p).mp hp
              obtain ⟨y, hyS, hy_eq⟩ := (hverts p.1).mp hp1
              let yS : S := ⟨y, hyS⟩
              have hy_eq' : p.1 = finsetToBitVec yS.1.1 := hy_eq.symm
              have hyW : yS.1.1 ⊆ u.1.1 ∪ v.1.1 := by
                rw [← mask_or_eq_iff_subset (u.1.1 ∪ v.1.1) x.1.1 yS.1.1 hxW,
                  ← hm_eq, ← hw_eq, ← hy_eq']
                exact hcond
              refine ⟨yS, hyW, hy_eq', ?_⟩
              rw [hp2, hm_eq, hw_eq, hy_eq',
                mask_step_eq (u.1.1 ∪ v.1.1) x.1.1 yS.1.1 hxW]
          · intro p hp
            rw [List.mem_append] at hp
            rcases hp with hp | hp
            · exact hne_target p (List.mem_cons_of_mem _ hp)
            · exact (mem_algReductionNeighbors_of_eq_some _ _ _ _ _ verts pushList hnb p).mp hp
                |>.2.2.2.2.1
          · rcases hstart with h | h
            · exact Or.inl (List.mem_cons_of_mem w h)
            · rw [List.mem_cons] at h
              rcases h with h | h
              · have hw_u : finsetToBitVec u.1.1 = w := (Prod.mk.inj h).1
                exact Or.inl (hw_u ▸ List.mem_cons_self ..)
              · exact Or.inr (List.mem_append_left pushList h)
          · intro z hzW hz_vis
            rw [List.mem_cons] at hz_vis
            rcases hz_vis with hz_eq | hz_vis
            · have hzx : z = x := by
                apply Subtype.ext; apply Subtype.ext
                exact finsetToBitVec_inj.mp (hz_eq.trans hw_eq)
              subst hzx
              refine ⟨hxv, fun y hyW hadj ↦ ?_⟩
              let w' := finsetToBitVec y.1.1
              have hw'_verts : w' ∈ verts := (hverts w').mpr ⟨y.1, y.2, rfl⟩
              have hlvl : isLevelOneBitVec w w' = true := by
                rw [hw_eq, isLevelOneBitVec_finsetToBitVec]
                have hadj' := SimpleGraph.induce_adj.mp hadj
                rw [SimpleGraph.generatorGraph_adj] at hadj'
                exact hadj'
              have hcond : (m ||| bitM w w' == m) = true := by
                rw [hm_eq, hw_eq, mask_or_eq_iff_subset (u.1.1 ∪ v.1.1) z.1.1 y.1.1 hzW]
                exact hyW
              have hw'_ne : w' ≠ finsetToBitVec v.1.1 := by
                intro hweq
                have hv_nvis : finsetToBitVec v.1.1 ∉ visited := fun hv_in ↦
                  (hcut v Finset.subset_union_right hv_in).1 rfl
                have hnone :=
                  (algReductionNeighbors_eq_none_iff (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
                    w m visited verts).mpr
                    ⟨w', hw'_verts, hlvl, hweq ▸ hv_nvis, hcond, hweq⟩
                rw [hnb] at hnone
                cases hnone
              by_cases hw'_vis : w' ∈ visited
              · exact Or.inl (List.mem_cons_of_mem w hw'_vis)
              · right
                apply List.mem_append_right
                rw [mem_algReductionNeighbors_of_eq_some _ _ _ _ _ verts pushList hnb]
                refine ⟨hw'_verts, hlvl, hw'_vis, hcond, hw'_ne, ?_⟩
                dsimp only
                rw [hm_eq, hw_eq, mask_step_eq (u.1.1 ∪ v.1.1) z.1.1 y.1.1 hzW]
            · obtain ⟨hzv, hnbr⟩ := hcut z hzW hz_vis
              refine ⟨hzv, fun y hyW hadj ↦ ?_⟩
              rcases hnbr y hyW hadj with hy_vis | hy_q
              · exact Or.inl (List.mem_cons_of_mem w hy_vis)
              · rw [List.mem_cons] at hy_q
                rcases hy_q with hy_wm | hy_rest
                · have hy_w : finsetToBitVec y.1.1 = w := (Prod.mk.inj hy_wm).1
                  exact Or.inl (hy_w ▸ List.mem_cons_self ..)
                · exact Or.inr (List.mem_append_left pushList hy_rest)
      · have hw_vis : w ∈ visited := by
          by_contra hnw
          apply hw
          refine ⟨List.contains_iff_mem.mpr hw_verts, ?_⟩
          simpa [Bool.not_eq_true', Bool.eq_false_iff, Ne, List.contains_iff_mem] using hnw
        have hlt : Prod.Lex (· < ·) (· < ·)
            ((verts.toFinset \ visited.toFinset).card, rest.length) st := by
          rw [hst]
          exact Prod.Lex.right _ (Nat.lt_succ_self _)
        refine ih _ hlt rest visited rfl
          (fun p hp ↦ hinv p (List.mem_cons_of_mem _ hp))
          (fun p hp ↦ hne_target p (List.mem_cons_of_mem _ hp))
          ?_ ?_ hres hreach
        · rcases hstart with h | h
          · exact Or.inl h
          · rw [List.mem_cons] at h
            rcases h with h | h
            · exact Or.inl ((Prod.mk.inj h).1 ▸ hw_vis)
            · exact Or.inr h
        · intro z hzW hz_vis
          obtain ⟨hzv, hnbr⟩ := hcut z hzW hz_vis
          refine ⟨hzv, fun y hyW hadj ↦ ?_⟩
          rcases hnbr y hyW hadj with hy_vis | hy_q
          · exact Or.inl hy_vis
          · rw [List.mem_cons] at hy_q
            rcases hy_q with hy_wm | hy_rest
            · exact Or.inl ((Prod.mk.inj hy_wm).1 ▸ hw_vis)
            · exact Or.inr hy_rest

private def liftWalkInduceUnion {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (W : Finset V) :
    ∀ {a b : S} (w : (SimpleGraph.generatorGraph S).Walk a b)
      (ha : a.1.1 ⊆ W) (hb : b.1.1 ⊆ W),
      (∀ z ∈ w.support, z.1.1 ⊆ W) →
      ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ W}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) hadj q, _, hb, hw =>
    have hc : c.1.1 ⊆ W := hw c (by simp)
    .cons (v := ⟨c, hc⟩) (SimpleGraph.induce_adj.mpr hadj)
      (liftWalkInduceUnion W q hc hb fun z hz ↦ hw z (by simp [hz]))

/-- Sharp correctness characterization for the repaired Edge Reduction Algorithm (`alg:reduction`,
`linear_ideals.tex:165-178`): on any vertex list `verts` representing `S`,
`algReductionRepaired verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1) = true` iff `u ≠ v` and
`u, v` are connected by a walk in `generatorGraph S` whose vertices are subsets of `u ∪ v`. -/
theorem algReductionRepaired_eq_true_iff_walk {n d : ℕ}
    (S : Finset {s : Finset (Fin n) // s.card = d}) (verts : List (BitVec n))
    (hverts : ∀ b : BitVec n, b ∈ verts ↔ ∃ s ∈ S, finsetToBitVec s.1 = b)
    (u v : S) :
    algReductionRepaired verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1) = true ↔
      u ≠ v ∧ ∃ w : (SimpleGraph.generatorGraph S).Walk u v,
        ∀ z ∈ w.support, z.1.1 ⊆ u.1.1 ∪ v.1.1 := by
  have hu_verts : (verts.contains (finsetToBitVec u.1.1)) = true :=
    List.contains_iff_mem.mpr ((hverts _).mpr ⟨u.1, u.2, rfl⟩)
  have hmask_init : bitM (finsetToBitVec u.1.1) (finsetToBitVec v.1.1) =
      finsetToBitVec ((u.1.1 ∪ v.1.1) \ u.1.1) := by
    rw [bitM_finsetToBitVec, Finset.union_sdiff_left]
  rw [algReductionRepaired_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu_verts h)]
  constructor
  · intro htrue
    obtain ⟨huv, ⟨w₀⟩⟩ := algReductionBFS_sound_aux S verts hverts u v
      ((verts.toFinset \ ([] : List (BitVec n)).toFinset).card, 1)
      [(finsetToBitVec u.1.1, bitM (finsetToBitVec u.1.1) (finsetToBitVec v.1.1))] [] rfl
      (by
        intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨u, Finset.subset_union_left, SimpleGraph.Reachable.refl _, rfl, hmask_init⟩)
      htrue
    refine ⟨huv, w₀.map ⟨Subtype.val, fun h ↦ SimpleGraph.induce_adj.mp h⟩, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact y.2
  · rintro ⟨huv, w, hw⟩
    by_contra hnot
    have hfalse : algReductionBFS true verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1)
        [(finsetToBitVec u.1.1, bitM (finsetToBitVec u.1.1) (finsetToBitVec v.1.1))] [] = false :=
      Bool.eq_false_iff.mpr hnot
    have hreach : ((SimpleGraph.generatorGraph S).induce {z : S | z.1.1 ⊆ u.1.1 ∪ v.1.1}).Reachable
        ⟨u, Finset.subset_union_left⟩ ⟨v, Finset.subset_union_right⟩ :=
      ⟨liftWalkInduceUnion (u.1.1 ∪ v.1.1) w Finset.subset_union_left Finset.subset_union_right hw⟩
    exact algReductionBFS_complete_aux S verts hverts u v
      ((verts.toFinset \ ([] : List (BitVec n)).toFinset).card, 1)
      [(finsetToBitVec u.1.1, bitM (finsetToBitVec u.1.1) (finsetToBitVec v.1.1))] [] rfl
      (by
        intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨u, Finset.subset_union_left, rfl, hmask_init⟩)
      (by
        intro p hp heq
        rw [List.mem_singleton] at hp
        subst hp
        exact huv (Subtype.ext (Subtype.ext (finsetToBitVec_inj.mp heq))))
      (Or.inr (hmask_init ▸ List.mem_singleton_self _))
      (fun _ _ hmem ↦ (List.not_mem_nil hmem).elim)
      hfalse hreach

/-- Repaired Algorithm 1 (`alg:reduction`, `linear_ideals.tex:165-178`) decides reducibility of
any edge `(u, v)` of level `l > 1` over any nontrivial commutative ring `R`. -/
theorem thm_algReductionRepaired {n d : ℕ} (R : Type*) [CommRing R] [Nontrivial R]
    (S : Finset {s : Finset (Fin n) // s.card = d}) (verts : List (BitVec n))
    (hverts : ∀ b : BitVec n, b ∈ verts ↔ ∃ s ∈ S, finsetToBitVec s.1 = b) {u v : S}
    (he : 1 < (u.1.1 \ v.1.1).card) :
    IsReducibleEdge R S u v ↔
      algReductionRepaired verts (finsetToBitVec u.1.1) (finsetToBitVec v.1.1) = true := by
  have huv : u ≠ v := by
    rintro rfl
    simp at he
  rw [isReducibleEdge_iff_walk_in_union, algReductionRepaired_eq_true_iff_walk S verts hverts u v]
  exact ⟨fun h ↦ ⟨huv, h⟩, fun h ↦ h.2⟩

end RepairedCorrectness

end Papers.arxiv_2606_22922
