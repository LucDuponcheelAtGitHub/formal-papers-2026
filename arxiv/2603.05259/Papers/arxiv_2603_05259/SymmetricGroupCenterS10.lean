/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garreth Kemp, Sanjaye Ramgoolam,
   "Gauge-string duality, monomial bases and graph determinants", arXiv:2603.05259 (v2),
   https://arxiv.org/abs/2603.05259v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05259.DeterminantAndMainTheorem
public import Papers.arxiv_2603_05259.SymmetricGroupCenter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Centre of the Symmetric Group Algebra `Z(ℚ[S_{10}])`: Monomial Basis and Projectors

Formalization of Section 8.1.2 (`n = 10`, 42 irreducible representations) of Garreth Kemp and
Sanjaye Ramgoolam, *Gauge-string duality, monomial bases and graph determinants*
(`arXiv:2603.05259v2`), working directly in `MonoidAlgebra ℚ (Equiv.Perm (Fin 10))` and
`Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 10)))`.

## Main declarations & source correspondence (`PaperV6.tex`, `arXiv:2603.05259v2`)

* Partition enumeration and degeneracy graph (lines 1196--1293): `s10Part`, `s10Part_bijective`,
  `s10Graph`, `s10Graph_thresholdSet_cards`, `mem_s10Graph_monomialExponents`,
  `s10Graph_monomialExponents`.
* Class-sum eigenvalues and spectral profile (lines 1382--1398): `s10EigC1`, `s10EigC2`,
  `s10EigC22`, `s10_transpositionSum_mul_spechtCentralIdempotent`,
  `s10_threeCycleSum_mul_spechtCentralIdempotent`,
  `s10_twoTwoCycleSum_mul_spechtCentralIdempotent`, `s10_eigPair_injective`, `s10_eigC1_spectrum`,
  `s10_sum_spechtCentralIdempotent`.
* Degeneracy-graph realization, change-of-basis invertibility, and 42-element monomial basis
  (lines 1126, 1196--1293): `s10LeafPerm`, `s10LeafPart`, `s10Layer0Eig`, `s10Layer1Eig`,
  `s10GraphEig`, `s10Layer0Eig_ancestor`, `s10Layer1Eig_sibling_ne`,
  `s10_isUnit_det_changeOfBasisMatrix`, `s10CenterMonomialBasis`,
  `s10CenterMonomialBasis_apply`, `s10CenterMonomialBasis_val`.
* Explicit rational polynomial projectors (lines 1295--1409): `evalBivarPoly`, `p622Coeffs`,
  `p3322Coeffs`, `poly622`, `poly3322`, `poly622_eq_spechtCentralIdempotent`,
  `poly3322_eq_spechtCentralIdempotent`, `s10_poly622_eigenvalues`, `s10_poly3322_eigenvalues`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05259

/-! ### Section 8.1.2: `n = 10` in `Z(ℚ[S_{10}])` -/

section Section812_S10

/-- The 42 partitions of `10` in the exact order of Section 8.1.2 (`PaperV6.tex`, lines 1386--1394).
In particular `s10Part 9 = (6, 2, 2)` and `s10Part 29 = (3, 3, 2, 2)`. -/
def s10Part (j : Fin 42) : Nat.Partition 10 :=
  let L : Fin 42 → List ℕ :=
    ![[10], [9, 1], [8, 2], [8, 1, 1], [7, 3], [7, 2, 1], [7, 1, 1, 1], [6, 4], [6, 3, 1],
      [6, 2, 2], [6, 2, 1, 1], [6, 1, 1, 1, 1], [5, 5], [5, 4, 1], [5, 3, 2], [5, 3, 1, 1],
      [5, 2, 2, 1], [5, 2, 1, 1, 1], [5, 1, 1, 1, 1, 1], [4, 4, 2], [4, 4, 1, 1], [4, 3, 3],
      [4, 3, 2, 1], [4, 3, 1, 1, 1], [4, 2, 2, 2], [4, 2, 2, 1, 1], [4, 2, 1, 1, 1, 1],
      [4, 1, 1, 1, 1, 1, 1], [3, 3, 3, 1], [3, 3, 2, 2], [3, 3, 2, 1, 1], [3, 3, 1, 1, 1, 1],
      [3, 2, 2, 2, 1], [3, 2, 2, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1],
      [2, 2, 2, 2, 2], [2, 2, 2, 2, 1, 1], [2, 2, 2, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1],
      [2, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
  ⟨Multiset.ofList (L j),
    fun {_} ha ↦ (by decide : ∀ k : Fin 42, ∀ a ∈ L k, 0 < a) j _ (Multiset.mem_coe.mp ha),
    by simpa using (by decide : ∀ k : Fin 42, (L k).sum = 10) j⟩

private def s10PartList (j : Fin 42) : List ℕ :=
  (![[10], [9, 1], [8, 2], [8, 1, 1], [7, 3], [7, 2, 1], [7, 1, 1, 1], [6, 4], [6, 3, 1],
    [6, 2, 2], [6, 2, 1, 1], [6, 1, 1, 1, 1], [5, 5], [5, 4, 1], [5, 3, 2], [5, 3, 1, 1],
    [5, 2, 2, 1], [5, 2, 1, 1, 1], [5, 1, 1, 1, 1, 1], [4, 4, 2], [4, 4, 1, 1], [4, 3, 3],
    [4, 3, 2, 1], [4, 3, 1, 1, 1], [4, 2, 2, 2], [4, 2, 2, 1, 1], [4, 2, 1, 1, 1, 1],
    [4, 1, 1, 1, 1, 1, 1], [3, 3, 3, 1], [3, 3, 2, 2], [3, 3, 2, 1, 1], [3, 3, 1, 1, 1, 1],
    [3, 2, 2, 2, 1], [3, 2, 2, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1],
    [2, 2, 2, 2, 2], [2, 2, 2, 2, 1, 1], [2, 2, 2, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1],
    [2, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] : Fin 42 → List ℕ) j

private lemma s10Part_parts (j : Fin 42) :
    (s10Part j).parts = Multiset.ofList (s10PartList j) := rfl

private lemma s10PartList_sorted : ∀ j : Fin 42, (s10PartList j).Pairwise (· ≥ ·) := by decide

/-- `s10Part` enumerates all 42 partitions of `10` bijectively. -/
theorem s10Part_bijective : Function.Bijective s10Part :=
  ⟨fun i j h ↦ (by decide : ∀ a b : Fin 42, s10PartList a = s10PartList b → a = b) i j <| by
      have hs := congrArg (fun s : Multiset ℕ ↦ s.sort (· ≥ ·)) (congrArg Nat.Partition.parts h)
      simpa [s10Part_parts, sort_ofList_of_pairwise (s10PartList_sorted i),
        sort_ofList_of_pairwise (s10PartList_sorted j)] using hs,
    fun μ ↦
      have ⟨j, hj⟩ := (by decide : ∀ l ∈ decPartitions 21 10 10, ∃ j : Fin 42, s10PartList j = l)
        _ (sort_parts_mem_decPartitions μ)
      ⟨j, Nat.Partition.ext (by rw [s10Part_parts, hj, Multiset.sort_eq])⟩⟩

/-- Degeneracy graph data `D = (2; 31, 42; p_1)` for `Z(ℚ[S_{10}])` (Section 8.1.2, lines
1198--1199), with `p_1 = (1^{24}, 2^3, 3^4)` arranged in weakly increasing order. -/
abbrev s10Graph : DegeneracyGraphData 1 where
  dim i := match i.val with | 0 => 31 | _ => 42
  dim_pos i := by fin_cases i <;> norm_num
  dim_strictMono i j h := by fin_cases i <;> fin_cases j <;> simp_all
  partSize i a := match i with | ⟨0, _⟩ => if a.val < 24 then 1 else if a.val < 27 then 2 else 3
  partSize_pos i a := by fin_cases i; dsimp; split_ifs <;> omega
  sum_partSize i := by fin_cases i; decide
  partSize_zero_mono _ a b hab := by
    change (if a.val < 24 then 1 else if a.val < 27 then 2 else 3) ≤
      if b.val < 24 then 1 else if b.val < 27 then 2 else 3
    have : a.val ≤ b.val := hab; split_ifs <;> omega

/-- Threshold-set cardinalities `|S^{(1)}_{[1]}| = 31`, `|S^{(1)}_{[2]}| = 7`, `|S^{(1)}_{[3]}| = 4`
and monomial-basis cardinality `|S(A_1 → A_2)| = 42` for `n = 10` (lines 1287--1291). -/
theorem s10Graph_thresholdSet_cards :
    (s10Graph.thresholdSet 0 ![1]).card = 31 ∧
      (s10Graph.thresholdSet 0 ![2]).card = 7 ∧
      (s10Graph.thresholdSet 0 ![3]).card = 4 ∧
      s10Graph.monomialExponents.card = 42 := by
  have hcard (k : ℕ) : (s10Graph.thresholdSet 0 ![k]).card =
      (Finset.univ.filter fun a : Fin 31 ↦
        k ≤ if a.val < 24 then 1 else if a.val < 27 then 2 else 3).card := by
    refine Finset.card_bij (fun a _ ↦ a)
      (fun a ha ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, (s10Graph.mem_thresholdSet_penultimate ![k] a).mp ha⟩)
      (fun _ _ _ _ h ↦ h)
      (fun a ha ↦ ⟨a, (s10Graph.mem_thresholdSet_penultimate ![k] a).mpr
        (Finset.mem_filter.mp ha).2, rfl⟩)
  exact ⟨by rw [hcard]; decide, by rw [hcard]; decide, by rw [hcard]; decide,
    s10Graph.toLayeredTree.card_monomialExponents⟩

/-- Membership characterization of the 42 monomial exponents of `s10Graph` (`PaperV6.tex`, line
1291): `(m₁, 0)` with `m₁ < 31`, `(m₁, 1)` with `m₁ < 7`, and `(m₁, 2)` with `m₁ < 4`. -/
theorem mem_s10Graph_monomialExponents (m : Fin 2 → ℕ) :
    m ∈ s10Graph.monomialExponents ↔
      (m 1 = 0 ∧ m 0 < 31) ∨ (m 1 = 1 ∧ m 0 < 7) ∨ (m 1 = 2 ∧ m 0 < 4) := by
  rw [DegeneracyGraphData.mem_monomialExponents]
  have hfun : (fun r : Fin 1 ↦ m r.succ + 1) = ![m 1 + 1] := funext fun r ↦ by fin_cases r; rfl
  rw [hfun]
  rcases s10Graph_thresholdSet_cards with ⟨h1, h2, h3, _⟩
  match h : m 1 with
  | 0 => simp [h1]
  | 1 => simp [h2]
  | 2 => simp [h3]
  | k + 3 =>
    have hemp : s10Graph.thresholdSet 0 ![k + 4] = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun a ha ↦ by
        have hle := (s10Graph.mem_thresholdSet_penultimate ![k + 4] a).mp ha
        change k + 4 ≤ (if a.val < 24 then 1 else if a.val < 27 then 2 else 3) at hle
        split_ifs at hle <;> omega
    simp [hemp]

/-- Explicit Finset union description of the 42 monomial exponents of `s10Graph` (`PaperV6.tex`,
line 1291): `{![k, 0] | k < 31} ∪ {![k, 1] | k < 7} ∪ {![k, 2] | k < 4}`. -/
theorem s10Graph_monomialExponents :
    s10Graph.monomialExponents =
      ((Finset.range 31).image fun k ↦ ![k, 0]) ∪
        ((Finset.range 7).image fun k ↦ ![k, 1]) ∪
        ((Finset.range 4).image fun k ↦ ![k, 2]) := by
  ext m
  rw [mem_s10Graph_monomialExponents]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩)
    · exact Or.inl (Or.inl ⟨m 0, h0, funext fun i ↦ by fin_cases i <;> simp [h1]⟩)
    · exact Or.inl (Or.inr ⟨m 0, h0, funext fun i ↦ by fin_cases i <;> simp [h1]⟩)
    · exact Or.inr ⟨m 0, h0, funext fun i ↦ by fin_cases i <;> simp [h1]⟩
  · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr (Or.inl ⟨rfl, hk⟩)
    · exact Or.inr (Or.inr ⟨rfl, hk⟩)

/-- Normalized transposition characters `χ̂_R(C_1)` for all 42 irreps of `S_{10}` (L1386--1388). -/
def s10EigC1 (j : Fin 42) : ℚ :=
  ((![45, 35, 27, 25, 21, 18, 15, 17, 13, 11, 9, 5, 15, 10, 7, 5, 3, 0, -5, 5, 3,
      3, 0, -3, -3, -5, -9, -15, -3, -5, -7, -11, -10, -13, -18, -25, -15, -17, -21, -27, -35,
      -45] : Fin 42 → ℤ) j : ℚ)

/-- Normalized 3-cycle characters `χ̂_R(C_2)` for all 42 irreps of `S_{10}` (L1389--1391). -/
def s10EigC2 (j : Fin 42) : ℚ :=
  ((![240, 160, 96, 100, 48, 51, 60, 16, 16, 16, 24, 40, 0, -5, -8, 0, 0, 15, 40, -20, -12,
      -24, -15, 0, -12, 0, 24, 60, -24, -20, -8, 16, -5, 16, 51, 100, 0, 16, 48, 96, 160, 240] :
    Fin 42 → ℤ) j : ℚ)

/-- Normalized `(2, 2)`-cycle characters `χ̂_R(C_{(2,2)})` for all 42 irreps of `S_{10}`
(L1392--1394). -/
def s10EigC22 (j : Fin 42) : ℚ :=
  ((![630, 350, 198, 140, 126, 63, 0, 98, 38, 14, -18, -70, 90, 35, 14, -10, -18, -45, -70, 20, 0,
      18, 0, -18, 0, -10, -18, 0, 18, 20, 14, 14, 35, 38, 63, 140, 90, 98, 126, 198, 350, 630] :
    Fin 42 → ℤ) j : ℚ)

private def s10EigC1Int : Fin 42 → ℤ :=
  ![45, 35, 27, 25, 21, 18, 15, 17, 13, 11, 9, 5, 15, 10, 7, 5, 3, 0, -5, 5, 3,
    3, 0, -3, -3, -5, -9, -15, -3, -5, -7, -11, -10, -13, -18, -25, -15, -17, -21, -27, -35, -45]

private def s10EigC2Int : Fin 42 → ℤ :=
  ![240, 160, 96, 100, 48, 51, 60, 16, 16, 16, 24, 40, 0, -5, -8, 0, 0, 15, 40, -20, -12,
    -24, -15, 0, -12, 0, 24, 60, -24, -20, -8, 16, -5, 16, 51, 100, 0, 16, 48, 96, 160, 240]

private def s10EigC22Int : Fin 42 → ℤ :=
  ![630, 350, 198, 140, 126, 63, 0, 98, 38, 14, -18, -70, 90, 35, 14, -10, -18, -45, -70, 20, 0,
    18, 0, -18, 0, -10, -18, 0, 18, 20, 14, 14, 35, 38, 63, 140, 90, 98, 126, 198, 350, 630]

private lemma s10EigC1_eq (j : Fin 42) : s10EigC1 j = (s10EigC1Int j : ℚ) := rfl
private lemma s10EigC2_eq (j : Fin 42) : s10EigC2 j = (s10EigC2Int j : ℚ) := rfl
private lemma s10EigC22_eq (j : Fin 42) : s10EigC22 j = (s10EigC22Int j : ℚ) := rfl

/-- Exact eigenvalue equations `C_1 * P_R = χ̂_R(C_1) • P_R` in `ℚ[S_{10}]` for all 42 irreps
(lines 1386--1388, 1398). -/
theorem s10_transpositionSum_mul_spechtCentralIdempotent (j : Fin 42) :
    Equiv.Perm.transpositionSum ℚ 10 * TauCeti.spechtCentralIdempotent ℚ (s10Part j) =
      s10EigC1 j • TauCeti.spechtCentralIdempotent ℚ (s10Part j) := by
  rw [transpositionSum_mul_spechtCentralIdempotent,
    contentSum_ofParts (s10Part_parts j) (s10PartList_sorted j), s10EigC1_eq,
    (by decide : ∀ k : Fin 42, listContentSum (s10PartList k) = s10EigC1Int k) j]

/-- Exact eigenvalue equations `C_2 * P_R = χ̂_R(C_2) • P_R` in `ℚ[S_{10}]` for all 42 irreps
(lines 1389--1391, 1398). -/
theorem s10_threeCycleSum_mul_spechtCentralIdempotent (j : Fin 42) :
    threeCycleSum ℚ 10 * TauCeti.spechtCentralIdempotent ℚ (s10Part j) =
      s10EigC2 j • TauCeti.spechtCentralIdempotent ℚ (s10Part j) := by
  rw [threeCycleSum_mul_spechtCentralIdempotent,
    sum_cellContent_sq_ofParts (s10Part_parts j) (s10PartList_sorted j), s10EigC2_eq,
    (by decide : ∀ k : Fin 42,
      listContentSqSum (s10PartList k) - ((10 : ℕ).choose 2 : ℤ) = s10EigC2Int k) j]

/-- Exact eigenvalue equations `C_{(2,2)} * P_R = χ̂_R(C_{(2,2)}) • P_R` in `ℚ[S_{10}]` for all
42 irreps (lines 1392--1394, 1398). -/
theorem s10_twoTwoCycleSum_mul_spechtCentralIdempotent (j : Fin 42) :
    twoTwoCycleSum ℚ 10 * TauCeti.spechtCentralIdempotent ℚ (s10Part j) =
      s10EigC22 j • TauCeti.spechtCentralIdempotent ℚ (s10Part j) := by
  rw [twoTwoCycleSum_mul_spechtCentralIdempotent,
    contentSum_ofParts (s10Part_parts j) (s10PartList_sorted j),
    sum_cellContent_sq_ofParts (s10Part_parts j) (s10PartList_sorted j), s10EigC22_eq,
    (by decide : ∀ k : Fin 42, listContentSum (s10PartList k) = s10EigC1Int k) j,
    (by decide : ∀ k : Fin 42,
      listContentSqSum (s10PartList k) - ((10 : ℕ).choose 2 : ℤ) = s10EigC2Int k) j]
  have hz := congrArg (Int.cast (R := ℚ)) ((by decide : ∀ k : Fin 42,
    (s10EigC1Int k) ^ 2 - ((10 : ℕ).choose 2 : ℤ) - 3 * s10EigC2Int k = 2 * s10EigC22Int k) j)
  push_cast at hz; congr 1; linarith

/-- The pair of eigenvalues `(χ̂_R(C_1), χ̂_R(C_2))` separates all 42 irreducible representations
of `S_{10}` (`{T_2, T_3}` generates `Z(ℚ[S_{10}])`). -/
theorem s10_eigPair_injective :
    Function.Injective fun j : Fin 42 ↦ (s10EigC1 j, s10EigC2 j) := fun _ _ h ↦
  (by decide : ∀ x y : Fin 42,
    s10EigC1Int x = s10EigC1Int y → s10EigC2Int x = s10EigC2Int y → x = y) _ _
    (Int.cast_injective (Prod.mk.inj h).1) (Int.cast_injective (Prod.mk.inj h).2)

/-- Spectral multiplicity profile of `C_1 = T_2` on `S_{10}` (line 1396): 31 distinct eigenvalues,
with `3, 5, -3, -5` of degeneracy 3, `0, 15, -15` of degeneracy 2, and the remaining 24 of
degeneracy 1. -/
theorem s10_eigC1_spectrum :
    (Finset.univ.image s10EigC1).card = 31 ∧
      (∀ v ∈ ({3, 5, -3, -5} : Finset ℚ), (Finset.univ.filter fun j ↦ s10EigC1 j = v).card = 3) ∧
      (∀ v ∈ ({0, 15, -15} : Finset ℚ), (Finset.univ.filter fun j ↦ s10EigC1 j = v).card = 2) ∧
      ((Finset.univ.image s10EigC1).filter fun v ↦
        (Finset.univ.filter fun j ↦ s10EigC1 j = v).card = 1).card = 24 := by
  let vals : Fin 31 → ℤ :=
    ![45, 35, 27, 25, 21, 18, 17, 13, 11, 10, 9, 7, -7, -9, -10, -11, -13, -17, -18, -21, -25,
      -27, -35, -45, 15, 0, -15, 5, 3, -3, -5]
  let wit : Fin 31 → Fin 42 :=
    ![0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 10, 14, 30, 26, 32, 31, 33, 37, 34, 38, 35, 39, 40, 41,
      6, 17, 27, 11, 16, 23, 18]
  let idx : Fin 42 → Fin 31 :=
    ![0, 1, 2, 3, 4, 5, 24, 6, 7, 8, 10, 27, 24, 9, 11, 27, 28, 25, 30, 27, 28, 28, 25, 29, 29,
      30, 13, 26, 29, 30, 12, 15, 14, 16, 18, 20, 26, 17, 19, 21, 22, 23]
  have hval_inj : Function.Injective fun i : Fin 31 ↦ (vals i : ℚ) :=
    Int.cast_injective.comp (by decide : ∀ a b : Fin 31, vals a = vals b → a = b)
  have h1 : ∀ j : Fin 42, s10EigC1Int j = vals (idx j) := by decide
  have h2w : ∀ i : Fin 31, s10EigC1Int (wit i) = vals i := by decide
  have himg : Finset.univ.image s10EigC1 = Finset.univ.image fun i : Fin 31 ↦ (vals i : ℚ) := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨idx j, by rw [← h1 j]; exact hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨wit i, by rw [s10EigC1_eq, h2w i]; exact hi⟩⟩
  have hfilt (m : ℤ) : (Finset.univ.filter fun j : Fin 42 ↦ s10EigC1 j = (m : ℚ)) =
      Finset.univ.filter fun j : Fin 42 ↦ s10EigC1Int j = m := by ext j; simp [s10EigC1_eq]
  have hcard (m : ℤ) (c : ℕ) (hc : (Finset.univ.filter fun j ↦ s10EigC1Int j = m).card = c) :
      (Finset.univ.filter fun j ↦ s10EigC1 j = (m : ℚ)).card = c := by rw [hfilt, hc]
  refine ⟨by rw [himg, Finset.card_image_of_injective _ hval_inj]; simp,
    fun v hv ↦ by rcases by simpa using hv with rfl | rfl | rfl | rfl <;>
      [exact hcard 3 3 (by decide); exact hcard 5 3 (by decide);
       exact hcard (-3) 3 (by decide); exact hcard (-5) 3 (by decide)],
    fun v hv ↦ by rcases by simpa using hv with rfl | rfl | rfl <;>
      [exact hcard 0 2 (by decide); exact hcard 15 2 (by decide); exact hcard (-15) 2 (by decide)],
    ?_⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ hval_inj,
    show (Finset.univ.filter fun i : Fin 31 ↦
        (Finset.univ.filter fun j : Fin 42 ↦ s10EigC1 j = (vals i : ℚ)).card = 1) =
      Finset.univ.filter fun i : Fin 31 ↦ i.val < 24 by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfilt]
    exact (by decide : ∀ k : Fin 31,
      (Finset.univ.filter fun j : Fin 42 ↦ s10EigC1Int j = vals k).card = 1 ↔ k.val < 24) i]
  decide

/-- Completeness of the 42 central Specht idempotents of `S_{10}` (line 1382):
`∑_{j : Fin 42} P_{s10Part j} = 1`. -/
theorem s10_sum_spechtCentralIdempotent :
    ∑ j : Fin 42, TauCeti.spechtCentralIdempotent ℚ (s10Part j) = 1 := by
  rw [← TauCeti.sum_spechtCentralIdempotent ℚ 10]
  exact Equiv.sum_comp (Equiv.ofBijective s10Part s10Part_bijective) _

/-! #### Degeneracy-Graph Realization and 42-Element Monomial Basis of `Z(ℚ[S_{10}])` -/

/-- Leaf permutation `Fin 42 ≃ Fin 42` reordering the 42 partitions of `10` into the contiguous
blocks of `s10Graph`: 24 singleton `T_2`-eigenspaces, followed by 3 blocks of size 2 (`15, 0, -15`)
and 4 blocks of size 3 (`5, 3, -3, -5`). -/
def s10LeafPerm : Fin 42 ≃ Fin 42 where
  toFun :=
    ![0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 10, 14, 30, 26, 32, 31, 33, 37, 34, 38, 35, 39, 40, 41,
      6, 12, 17, 22, 27, 36, 11, 15, 19, 16, 20, 21, 23, 24, 28, 18, 25, 29]
  invFun :=
    ![0, 1, 2, 3, 4, 5, 24, 6, 7, 8, 10, 30, 25, 9, 11, 31, 33, 26, 39, 32, 34, 35, 27, 36,
      37, 40, 13, 28, 38, 41, 12, 15, 14, 16, 18, 20, 29, 17, 19, 21, 22, 23]
  left_inv := by decide
  right_inv := by decide

/-- Bijection `Fin 42 ≃ Nat.Partition 10` aligning the leaves of `s10Graph` with `s10Part`. -/
noncomputable def s10LeafPart : Fin 42 ≃ Nat.Partition 10 :=
  s10LeafPerm.trans (Equiv.ofBijective s10Part s10Part_bijective)

private def s10Parent : Fin 42 → Fin 31 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30]

private def s10Layer0EigInt : Fin 31 → ℤ :=
  ![45, 35, 27, 25, 21, 18, 17, 13, 11, 10, 9, 7, -7, -9, -10, -11, -13, -17, -18, -21, -25,
    -27, -35, -45, 15, 0, -15, 5, 3, -3, -5]

/-- Layer-1 eigenvalues of `C_1 = T_2` on the 31 nodes of layer 1 of `s10Graph`. -/
def s10Layer0Eig (a : Fin 31) : ℚ :=
  ((![45, 35, 27, 25, 21, 18, 17, 13, 11, 10, 9, 7, -7, -9, -10, -11, -13, -17, -18, -21, -25,
    -27, -35, -45, 15, 0, -15, 5, 3, -3, -5] : Fin 31 → ℤ) a : ℚ)

private lemma s10Layer0Eig_eq (a : Fin 31) : s10Layer0Eig a = (s10Layer0EigInt a : ℚ) := rfl

/-- Layer-2 eigenvalues of `C_2 = T_3` on the 42 leaves of `s10Graph`. -/
def s10Layer1Eig (leaf : Fin 42) : ℚ := s10EigC2 (s10LeafPerm leaf)

/-- Combined two-layer eigenvalue assignment on `s10Graph` for `(C_1, C_2) = (T_2, T_3)`. -/
def s10GraphEig : (i : Fin 2) → Fin (s10Graph.dim i) → ℚ
  | ⟨0, _⟩ => s10Layer0Eig
  | ⟨1, _⟩ => s10Layer1Eig

private lemma s10Graph_ancestor_zero (leaf : Fin 42) :
    s10Graph.toLayeredTree.ancestor leaf 0 = s10Parent leaf := by
  have hp := Matrix.LayeredTree.parent_ancestor s10Graph.toLayeredTree leaf 0
  have h1 : s10Graph.toLayeredTree.ancestor leaf 1 = leaf :=
    Matrix.LayeredTree.ancestor_last s10Graph.toLayeredTree leaf
  change s10Graph.parentOf 0 (s10Graph.toLayeredTree.ancestor leaf 1) =
    s10Graph.toLayeredTree.ancestor leaf 0 at hp
  rw [h1] at hp
  exact hp.symm.trans ((s10Graph.mem_block_iff_parentOf_eq 0 (s10Parent leaf) leaf).mp
    ((by decide : ∀ l : Fin 42, l ∈ s10Graph.block 0 (s10Parent l)) leaf))

/-- The 31 layer-1 eigenvalues `s10Layer0Eig` are pairwise distinct. -/
theorem s10Layer0Eig_ne {p q : Fin 31} (hpq : p ≠ q) : s10Layer0Eig p ≠ s10Layer0Eig q := fun h ↦
  hpq ((by decide : ∀ a b : Fin 31, s10Layer0EigInt a = s10Layer0EigInt b → a = b) p q
    (Int.cast_injective h))

/-- Every leaf of `s10Graph` inherits its `T_2`-eigenvalue from its layer-1 ancestor. -/
theorem s10Layer0Eig_ancestor (leaf : Fin 42) :
    s10Layer0Eig (s10Graph.toLayeredTree.ancestor leaf 0) = s10EigC1 (s10LeafPerm leaf) := by
  rw [s10Graph_ancestor_zero, s10Layer0Eig_eq, s10EigC1_eq]
  exact congrArg Int.cast
    ((by decide : ∀ l : Fin 42, s10Layer0EigInt (s10Parent l) = s10EigC1Int (s10LeafPerm l)) leaf)

/-- Every leaf of `s10Graph` carries its `T_3`-eigenvalue `s10EigC2 (s10LeafPerm leaf)`. -/
theorem s10Layer1Eig_eq (leaf : Fin 42) :
    s10Layer1Eig leaf = s10EigC2 (s10LeafPerm leaf) := rfl

/-- The layer-2 eigenvalues `s10Layer1Eig` are pairwise distinct on every sibling block of
`s10Graph`. -/
theorem s10Layer1Eig_sibling_ne (a : Fin 31) {p q : Fin 42}
    (hp : p ∈ s10Graph.block 0 a) (hq : q ∈ s10Graph.block 0 a) (hpq : p ≠ q) :
    s10Layer1Eig p ≠ s10Layer1Eig q := fun h2 ↦ by
  have h1p : s10EigC1 (s10LeafPerm p) = s10Layer0Eig a := by
    rw [← s10Layer0Eig_ancestor p, s10Graph_ancestor_zero]
    have hpar := (s10Graph.mem_block_iff_parentOf_eq 0 a p).mp hp
    have hpar' := (s10Graph.mem_block_iff_parentOf_eq 0 (s10Parent p) p).mp
      ((by decide : ∀ l : Fin 42, l ∈ s10Graph.block 0 (s10Parent l)) p)
    rw [← hpar'.symm.trans hpar]
  have h1q : s10EigC1 (s10LeafPerm q) = s10Layer0Eig a := by
    rw [← s10Layer0Eig_ancestor q, s10Graph_ancestor_zero]
    have hpar := (s10Graph.mem_block_iff_parentOf_eq 0 a q).mp hq
    have hpar' := (s10Graph.mem_block_iff_parentOf_eq 0 (s10Parent q) q).mp
      ((by decide : ∀ l : Fin 42, l ∈ s10Graph.block 0 (s10Parent l)) q)
    rw [← hpar'.symm.trans hpar]
  exact hpq (s10LeafPerm.injective (s10_eigPair_injective (Prod.ext (h1p.trans h1q.symm) h2)))

/-- Nonsingularity of the `42 × 42` change-of-basis matrix of `s10Graph` on `(T_2, T_3)` over `ℚ`
(Section 8.1.2, lines 1126, 1196--1293). -/
theorem s10_isUnit_det_changeOfBasisMatrix (e : Fin 42 ≃ s10Graph.monomialExponents) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix s10Graph s10GraphEig)).det :=
  (isUnit_det_changeOfBasisMatrix_field s10Graph s10GraphEig e).mpr
    ⟨fun _ _ hne ↦ s10Layer0Eig_ne hne, fun i a _ hp _ hq hne ↦ by
      fin_cases i; exact s10Layer1Eig_sibling_ne a hp hq hne⟩

/-- The 42-element monomial basis `{T_2^{m₁} T_3^{m₂} | (m₁, m₂) ∈ s10Graph.monomialExponents}` of
`Z(ℚ[S_{10}])`, constructed directly via `monomialBasisOfSplit` (Section 8.1.2, lines
1196--1293). -/
noncomputable def s10CenterMonomialBasis :
    Module.Basis s10Graph.monomialExponents ℚ
      (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 10)))) :=
  monomialBasisOfSplit s10Graph
    (completeOrthogonalIdempotents_reindex (spechtCentralIdempotent_center_complete 10)
      s10LeafPart)
    ((spechtCentralIdempotent_center_basis 10).reindex s10LeafPart.symm)
    (fun _ ↦ by rw [Module.Basis.reindex_apply, Equiv.symm_symm])
    s10GraphEig
    (fun _ _ hne ↦ s10Layer0Eig_ne hne)
    (fun i a _ hp _ hq hne ↦ by fin_cases i; exact s10Layer1Eig_sibling_ne a hp hq hne)

private lemma val_sum_smul_center_s10 {ι : Type*} [Fintype ι] (c : ι → ℚ)
    (f : ι → Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 10)))) :
    ((∑ i : ι, c i • f i : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 10)))) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin 10))) =
      ∑ i : ι, c i • (f i : MonoidAlgebra ℚ (Equiv.Perm (Fin 10))) :=
  (map_sum (Subalgebra.val _) (fun i ↦ c i • f i) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ ↦ map_smul (Subalgebra.val _) (c i) (f i))

/-- Each basis vector of `s10CenterMonomialBasis` equals `genMonomial ![T_2, T_3] m.1` in
`Z(ℚ[S_{10}])`. -/
@[simp] theorem s10CenterMonomialBasis_apply (m : s10Graph.monomialExponents) :
    s10CenterMonomialBasis m =
      genMonomial ![⟨Equiv.Perm.transpositionSum ℚ 10, transpositionSum_mem_center 10⟩,
        ⟨threeCycleSum ℚ 10, threeCycleSum_mem_center ℚ 10⟩] m.1 := by
  refine monomialBasisOfSplit_apply_of_eq s10Graph
    (completeOrthogonalIdempotents_reindex (spechtCentralIdempotent_center_complete 10)
      s10LeafPart)
    ((spechtCentralIdempotent_center_basis 10).reindex s10LeafPart.symm)
    (fun _ ↦ by rw [Module.Basis.reindex_apply, Equiv.symm_symm])
    s10GraphEig _ _
    ![⟨Equiv.Perm.transpositionSum ℚ 10, transpositionSum_mem_center 10⟩,
      ⟨threeCycleSum ℚ 10, threeCycleSum_mem_center ℚ 10⟩] (fun k ↦ ?_) m
  fin_cases k
  · apply Subtype.ext
    rw [val_sum_smul_center_s10]
    trans (∑ leaf : Fin 42,
      s10Layer0Eig (s10Graph.toLayeredTree.ancestor leaf 0) •
        TauCeti.spechtCentralIdempotent ℚ (s10Part (s10LeafPerm leaf)))
    · change Equiv.Perm.transpositionSum ℚ 10 = _
      rw [eq_sum_smul_spechtCentralIdempotent (Equiv.Perm.transpositionSum ℚ 10)
          (fun μ ↦ s10EigC1 ((Equiv.ofBijective s10Part s10Part_bijective).symm μ)) fun μ ↦ by
            obtain ⟨j, rfl⟩ := s10Part_bijective.surjective μ
            simpa using s10_transpositionSum_mul_spechtCentralIdempotent j,
        ← Equiv.sum_comp s10LeafPart]
      refine Finset.sum_congr rfl fun leaf _ ↦ ?_
      have hsymm : (Equiv.ofBijective s10Part s10Part_bijective).symm (s10LeafPart leaf) =
          s10LeafPerm leaf := by simp [s10LeafPart]
      rw [hsymm, s10Layer0Eig_ancestor leaf]; rfl
    · refine Finset.sum_congr rfl fun leaf _ ↦ ?_
      rw [spechtCentralIdempotent_center_basis_apply]; rfl
  · apply Subtype.ext
    rw [val_sum_smul_center_s10]
    trans (∑ leaf : Fin 42,
      s10Layer1Eig (s10Graph.toLayeredTree.ancestor leaf 1) •
        TauCeti.spechtCentralIdempotent ℚ (s10Part (s10LeafPerm leaf)))
    · change threeCycleSum ℚ 10 = _
      rw [eq_sum_smul_spechtCentralIdempotent (threeCycleSum ℚ 10)
          (fun μ ↦ s10EigC2 ((Equiv.ofBijective s10Part s10Part_bijective).symm μ)) fun μ ↦ by
            obtain ⟨j, rfl⟩ := s10Part_bijective.surjective μ
            simpa using s10_threeCycleSum_mul_spechtCentralIdempotent j,
        ← Equiv.sum_comp s10LeafPart]
      refine Finset.sum_congr rfl fun leaf _ ↦ ?_
      have hsymm : (Equiv.ofBijective s10Part s10Part_bijective).symm (s10LeafPart leaf) =
          s10LeafPerm leaf := by simp [s10LeafPart]
      have h1 : s10Graph.toLayeredTree.ancestor leaf 1 = leaf :=
        Matrix.LayeredTree.ancestor_last s10Graph.toLayeredTree leaf
      rw [hsymm, h1]; rfl
    · refine Finset.sum_congr rfl fun leaf _ ↦ ?_
      rw [spechtCentralIdempotent_center_basis_apply]; rfl

/-- Underlying element of `s10CenterMonomialBasis m` in `ℚ[S_{10}]` is
`T_2^(m 0) * T_3^(m 1)`. -/
theorem s10CenterMonomialBasis_val (m : s10Graph.monomialExponents) :
    (s10CenterMonomialBasis m : MonoidAlgebra ℚ (Equiv.Perm (Fin 10))) =
      (Equiv.Perm.transpositionSum ℚ 10) ^ (m.1 0) * (threeCycleSum ℚ 10) ^ (m.1 1) := by
  rw [s10CenterMonomialBasis_apply, genMonomial_def, Fin.prod_univ_two]; rfl

/-! #### Explicit Rational Polynomial Realizations of `P_{(6,2,2)}` and `P_{(3,3,2,2)}` -/

/-- Evaluation of a rational bivariate polynomial given as a list of `(e₁, e₂, num, den)` terms
representing `∑ (num / den) • (x ^ e₁ * y ^ e₂)` in any `ℚ`-algebra `A`. -/
def evalBivarPoly {A : Type*} [Ring A] [Algebra ℚ A]
    (coeffs : List (ℕ × ℕ × ℤ × ℕ)) (x y : A) : A :=
  (coeffs.map fun t ↦ ((t.2.2.1 : ℚ) / (t.2.2.2 : ℚ)) • (x ^ t.1 * y ^ t.2.1)).sum

private lemma evalBivarPoly_mul_eigenvector {A : Type*} [Ring A] [Algebra ℚ A]
    (coeffs : List (ℕ × ℕ × ℤ × ℕ)) {x y p : A} {c₁ c₂ : ℚ}
    (hx : x * p = c₁ • p) (hy : y * p = c₂ • p) :
    evalBivarPoly coeffs x y * p = evalBivarPoly coeffs c₁ c₂ • p := by
  induction coeffs with
  | nil => simp [evalBivarPoly]
  | cons t ts ih =>
    simp only [evalBivarPoly, List.map_cons, List.sum_cons, add_mul, add_smul] at ih ⊢
    rw [ih, smul_mul_assoc, mul_assoc, pow_mul_eigenvector hy, mul_smul_comm,
      pow_mul_eigenvector hx, smul_smul, smul_smul, smul_eq_mul, mul_assoc,
      mul_comm (c₂ ^ t.2.1) (c₁ ^ t.1)]

private lemma evalBivarPoly_eq_of_int_cleared (coeffs : List (ℕ × ℕ × ℤ × ℕ)) (D : ℕ)
    (hD : 0 < D) (hdiv : ∀ t ∈ coeffs, t.2.2.2 ∣ D) (x y target : ℤ)
    (hsum : (coeffs.map fun t ↦ t.2.2.1 * ((D / t.2.2.2 : ℕ) : ℤ) * x ^ t.1 * y ^ t.2.1).sum =
      target * (D : ℤ)) :
    evalBivarPoly coeffs (x : ℚ) (y : ℚ) = (target : ℚ) := by
  have hlhs : evalBivarPoly coeffs (x : ℚ) (y : ℚ) * (D : ℚ) =
      (((coeffs.map fun t ↦ t.2.2.1 * ((D / t.2.2.2 : ℕ) : ℤ) * x ^ t.1 * y ^ t.2.1).sum : ℤ) :
        ℚ) := by
    clear hsum; induction coeffs with
    | nil => simp [evalBivarPoly]
    | cons t ts ih =>
      have ht : t.2.2.2 ∣ D := hdiv t (by simp)
      have ht0 : (t.2.2.2 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr fun h0 ↦ hD.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ ht))
      simp only [evalBivarPoly, List.map_cons, List.sum_cons, add_mul, Int.cast_add] at ih ⊢
      rw [ih fun u hu ↦ hdiv u (List.mem_cons_of_mem _ hu)]
      congr 1; simp only [smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        show ((D / t.2.2.2 : ℕ) : ℚ) = (D : ℚ) / (t.2.2.2 : ℚ) by
          rw [eq_div_iff ht0, ← Nat.cast_mul, Nat.div_mul_cancel ht]]; field_simp [ht0]
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hD.ne') (by rw [hlhs, hsum]; push_cast; rfl)

/-- Exact 30-term rational coefficient table for `P_{(6,2,2)}` in `PaperV6.tex` lines 1295--1338. -/
def p622Coeffs : List (ℕ × ℕ × ℤ × ℕ) :=
  [(30, 0, -1, 5522254426354051088989949421158400), (29, 0, -1, 502023129668550098999086311014400),
   (28, 0, 1579, 1380563606588512772247487355289600),
   (27, 0, 1579, 125505782417137524749771577753600),
   (26, 0, -2740559, 920375737725675181498324903526400),
   (25, 0, -2740559, 83670521611425016499847718502400),
   (24, 0, 5878925021, 1380563606588512772247487355289600),
   (23, 0, 5878925021, 125505782417137524749771577753600),
   (22, 0, -180094781021, 48019603707426531208608255836160),
   (21, 0, -180094781021, 4365418518856957382600750530560),
   (20, 0, 5387449482913, 2501021026428465167115013324800),
   (19, 0, 5387449482913, 227365547857133197010455756800),
   (18, 0, -154417204081099, 185834379672703294150960742400),
   (17, 0, -154417204081099, 16894034515700299468269158400),
   (16, 0, 413132738278397, 1896269180333707083173068800),
   (15, 0, 413132738278397, 172388107303064280288460800),
   (14, 0, -18142803896872086329, 468027326583104592676493721600),
   (13, 0, -18142803896872086329, 42547938780282235697863065600),
   (12, 0, 132908846628741353, 28806346631289236348731392),
   (11, 0, 132908846628741353, 2618758784662657849884672),
   (10, 0, -2351154314430344353675, 6587051263021472045076578304),
   (9, 0, -2351154314430344353675, 598822842092861095006961664),
   (8, 0, 47964038211297386431875, 2805595908323960315495579648),
   (7, 0, 47964038211297386431875, 255054173483996392317779968),
   (6, 0, -15271513417075733578125, 32718319630600120297324544),
   (5, 0, -15271513417075733578125, 2974392693690920027029504),
   (4, 0, 520566788125466015625, 83465101098469694636032),
   (3, 0, 520566788125466015625, 7587736463497244966912),
   (2, 0, -774196398193359375, 26976438622646960128),
   (1, 0, -774196398193359375, 2452403511149723648)]

/-- Exact 41-term rational coefficient table for `P_{(3,3,2,2)}` (`PaperV6.tex`, L1343--1376). -/
def p3322Coeffs : List (ℕ × ℕ × ℤ × ℕ) :=
  [(30, 0, -584161925369, 116000036232563518368057498009600000000000000),
   (29, 0, 162738322864283, 5213373056966354696941555553402880000000000000),
   (28, 0, 1458204377509648361, 45617014248455603598238611092275200000000000000),
   (27, 0, -1808374066902925993, 9123402849691120719647722218455040000000000000),
   (26, 0, -1529055968126424940753, 18246805699382241439295444436910080000000000000),
   (25, 0, 145927728789353295893, 280720087682803714450699145183232000000000000),
   (24, 0, 2967822301797334728181, 24538469203042282731704470732800000000000000),
   (23, 0, -526819064214386540849179, 701800219207009286126747862958080000000000000),
   (22, 0, -65783412141385967677058777, 610261060180008074892824228659200000000000000),
   (21, 0, 7428014303938786707475691, 11095655639636510452596804157440000000000000),
   (20, 0, 31136859629840187523420121, 495341769626629930919500185600000000000000),
   (19, 0, -2979787169441349841770638021, 7628263252250100936160302858240000000000000),
   (18, 0, -198448408671424153189976816759, 8029750791842211511747687219200000000000000),
   (17, 0, 188712042936430154615687495963, 1228079532869985290031999221760000000000000),
   (16, 0, 4073891259383876167486340516267, 614039766434992645015999610880000000000000),
   (15, 0, -5067610981455885815362017590251, 122807953286998529003199922176000000000000),
   (14, 0, -46115916608792769774331873034852917, 37958821925072272600989066854400000000000000),
   (13, 0, 6933195978780175713977264242252741, 917685804781967029914021396480000000000000),
   (12, 0, 1755894547812433824894454063234838279, 11735789618846309132554312089600000000000000),
   (11, 0, -286527161632496771228598810461798249, 308212656656569734794355671040000000000000),
   (10, 0, -1483392354700094092421079169201878701, 123285062662627893917742268416000000000000),
   (9, 0, 149938460197325026472362816238098457, 2009089910057639752733577707520000000000),
   (8, 0, 1541236690341222297542614164599693669, 2567170440629206350715127070720000000000),
   (7, 0, -5721004596927777411817644429894828911, 1540302264377523810429076242432000000000),
   (6, 0, -20989972375051968467019009137832214993, 1232241811502019048343260993945600000000),
   (5, 0, 7480202528492092030739772980078357617, 71196193553449989459832857427968000000),
   (4, 0, 189878432079024987353938557400197739, 809047654016477152952646107136000000),
   (3, 0, -13583679524069232687062445130593613, 9417485919768517124316515532800000),
   (2, 0, -33577691389045313943369938486543, 30378986837962958465537146880000),
   (1, 0, 1227550266059326111978047, 182119734641790413701120), (0, 2, -3, 12800),
   (1, 1, -9, 5120), (1, 2, 3, 64000), (2, 1, 53, 128000), (2, 2, 1, 38400), (3, 1, 61, 320000),
   (3, 2, -1, 192000), (4, 1, -137, 2880000), (5, 1, 1, 1920000), (6, 1, 1, 5760000),
   (0, 0, 27, 512)]

/-- Explicit polynomial `P_{(6,2,2)}(C_1, C_2)` evaluated in `ℚ[S_{10}]` (lines 1295--1338). -/
noncomputable def poly622 : MonoidAlgebra ℚ (Equiv.Perm (Fin 10)) :=
  evalBivarPoly p622Coeffs (Equiv.Perm.transpositionSum ℚ 10) (threeCycleSum ℚ 10)

/-- Explicit polynomial `P_{(3,3,2,2)}(C_1, C_2)` evaluated in `ℚ[S_{10}]` (lines 1343--1376). -/
noncomputable def poly3322 : MonoidAlgebra ℚ (Equiv.Perm (Fin 10)) :=
  evalBivarPoly p3322Coeffs (Equiv.Perm.transpositionSum ℚ 10) (threeCycleSum ℚ 10)

private lemma poly_eq_spechtCentralIdempotent_s10 (coeffs : List (ℕ × ℕ × ℤ × ℕ)) (D : ℕ)
    (hD : 0 < D) (hdiv : ∀ t ∈ coeffs, t.2.2.2 ∣ D) (target : Fin 42)
    (hcheck : ∀ j : Fin 42, (coeffs.map fun t ↦ t.2.2.1 * ((D / t.2.2.2 : ℕ) : ℤ) *
      (s10EigC1Int j) ^ t.1 * (s10EigC2Int j) ^ t.2.1).sum =
      (if j = target then (1 : ℤ) else 0) * (D : ℤ)) :
    evalBivarPoly coeffs (Equiv.Perm.transpositionSum ℚ 10) (threeCycleSum ℚ 10) =
      TauCeti.spechtCentralIdempotent ℚ (s10Part target) := by
  rw [eq_sum_smul_spechtCentralIdempotent
      (evalBivarPoly coeffs (Equiv.Perm.transpositionSum ℚ 10) (threeCycleSum ℚ 10))
      (fun μ ↦ if μ = s10Part target then (1 : ℚ) else 0) fun μ ↦ by
        obtain ⟨j, rfl⟩ := s10Part_bijective.surjective μ
        rw [evalBivarPoly_mul_eigenvector coeffs
            (s10_transpositionSum_mul_spechtCentralIdempotent j)
            (s10_threeCycleSum_mul_spechtCentralIdempotent j), s10EigC1_eq, s10EigC2_eq,
          evalBivarPoly_eq_of_int_cleared coeffs D hD hdiv _ _ _ (hcheck j)]
        congr 1; split_ifs with hj hne hne <;> simp_all [s10Part_bijective.injective.eq_iff],
    Finset.sum_eq_single (s10Part target) (fun _ _ hμ ↦ by simp [hμ])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl, one_smul]

/-- Exact realization of `P_{(6,2,2)}` in `ℚ[S_{10}]` by `poly622` (L1295--1338). -/
theorem poly622_eq_spechtCentralIdempotent :
    poly622 = TauCeti.spechtCentralIdempotent ℚ (s10Part 9) :=
  poly_eq_spechtCentralIdempotent_s10 p622Coeffs
    5522254426354051088989949421158400 (by decide) (by decide) 9 (by decide)

/-- Exact realization of `P_{(3,3,2,2)}` in `ℚ[S_{10}]` by `poly3322` (L1343--1376). -/
theorem poly3322_eq_spechtCentralIdempotent :
    poly3322 = TauCeti.spechtCentralIdempotent ℚ (s10Part 29) :=
  poly_eq_spechtCentralIdempotent_s10 p3322Coeffs
    182468056993822414392954444369100800000000000000 (by decide) (by decide) 29 (by decide)

private lemma s10_poly_eigenvalues_of_eq {P : MonoidAlgebra ℚ (Equiv.Perm (Fin 10))} {j : Fin 42}
    (hP : P = TauCeti.spechtCentralIdempotent ℚ (s10Part j)) {c₁ c₂ c₂₂ : ℤ}
    (h1 : s10EigC1Int j = c₁) (h2 : s10EigC2Int j = c₂) (h22 : s10EigC22Int j = c₂₂) :
    Equiv.Perm.transpositionSum ℚ 10 * P = (c₁ : ℚ) • P ∧
      threeCycleSum ℚ 10 * P = (c₂ : ℚ) • P ∧ twoTwoCycleSum ℚ 10 * P = (c₂₂ : ℚ) • P := by
  subst hP; rw [s10_transpositionSum_mul_spechtCentralIdempotent,
    s10_threeCycleSum_mul_spechtCentralIdempotent, s10_twoTwoCycleSum_mul_spechtCentralIdempotent,
    s10EigC1_eq, s10EigC2_eq, s10EigC22_eq, h1, h2, h22]; exact ⟨rfl, rfl, rfl⟩

/-- Eigenvalue checks for `P_{(6,2,2)}` in `ℚ[S_{10}]` (`PaperV6.tex`, lines 1402, 1407). -/
theorem s10_poly622_eigenvalues :
    Equiv.Perm.transpositionSum ℚ 10 * poly622 = (11 : ℚ) • poly622 ∧
      threeCycleSum ℚ 10 * poly622 = (16 : ℚ) • poly622 ∧
      twoTwoCycleSum ℚ 10 * poly622 = (14 : ℚ) • poly622 :=
  s10_poly_eigenvalues_of_eq poly622_eq_spechtCentralIdempotent (by decide) (by decide) (by decide)

/-- Eigenvalue checks for `P_{(3,3,2,2)}` in `ℚ[S_{10}]` (`PaperV6.tex`, lines 1403, 1408). -/
theorem s10_poly3322_eigenvalues :
    Equiv.Perm.transpositionSum ℚ 10 * poly3322 = (-5 : ℚ) • poly3322 ∧
      threeCycleSum ℚ 10 * poly3322 = (-20 : ℚ) • poly3322 ∧
      twoTwoCycleSum ℚ 10 * poly3322 = (20 : ℚ) • poly3322 :=
  s10_poly_eigenvalues_of_eq poly3322_eq_spechtCentralIdempotent (by decide) (by decide) (by decide)

end Section812_S10

end Papers.arxiv_2603_05259
