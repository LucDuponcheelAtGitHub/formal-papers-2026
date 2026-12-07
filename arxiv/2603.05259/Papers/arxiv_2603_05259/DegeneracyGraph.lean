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

public import PaperLib.LinearAlgebra.Determinant.LayeredTreeCombinatorics
public import PaperLib.LinearAlgebra.Determinant.LayeredVandermonde
public import PaperLib.RingTheory.Semisimple.MonomialBasis
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Degeneracy Graphs, Threshold Subsets, and Monomial Basis Change-of-Basis Data

This module formalizes the combinatorial degeneracy-graph data, contiguous block decompositions,
backward-recursive threshold subsets, monomial exponent sets, and change-of-basis algebra formulas
from Sections 2.1, 2.3, and 3 of Garreth Kemp and Sanjaye Ramgoolam,
*Gauge-string duality, monomial bases and graph determinants* (`arXiv:2603.05259v2`).

## Main declarations

* `Papers.arxiv_2603_05259.DegeneracyGraphData`: degeneracy graph data
  `(D₁ < ... < D_L; p₁, c₂, ..., c_{L-1})` with weakly increasing first partition `p₁` and positive
  compositions `c_i`, linked to Mathlib's `Nat.Partition` (`firstPartition`) and `Composition`
  (`layerComposition`).
* `Papers.arxiv_2603_05259.DegeneracyGraphData.partMultiplicity`,
  `Papers.arxiv_2603_05259.DegeneracyGraphData.block`,
  `Papers.arxiv_2603_05259.DegeneracyGraphData.toLayeredTree`: part multiplicities `m_j(p₁)` and
  `m_j(c_i)`, contiguous block partitions `B^{(i+1)}_a`, and canonical embedding into
  `Matrix.LayeredTree n`.
* `Papers.arxiv_2603_05259.DegeneracyGraphData.thresholdSet`,
  `Papers.arxiv_2603_05259.DegeneracyGraphData.monomialBlock`,
  `Papers.arxiv_2603_05259.DegeneracyGraphData.monomialExponents`: backward-recursive threshold
  subsets `S^{(i)}_{[d_{i+1}, ..., d_L]}`, monomial blocks `Monom(d₂, ..., d_L)`, and their
  disjoint union `S(A₁ → ... → A_L)`.
* `Papers.arxiv_2603_05259.genMonomial`, `Papers.arxiv_2603_05259.changeOfBasisMatrix`,
  `Papers.arxiv_2603_05259.genMonomial_mul_proj`,
  `Papers.arxiv_2603_05259.genMonomial_eq_sum_proj`,
  `Papers.arxiv_2603_05259.proj_eq_sum_inv_smul_genMonomial`,
  `Papers.arxiv_2603_05259.genMonomial_mul_eq_sum`,
  `Papers.arxiv_2603_05259.bilin_genMonomial_eq_sum`,
  `Papers.arxiv_2603_05259.one_eq_sum_inv_smul_genMonomial`: monomial-basis algebra
  relations and repaired trace-pairing and unit formulas from Section 2.3.

## Source correspondence

`PaperV6.tex` (`arXiv:2603.05259v2`):
* Section 2.1: `DegeneracyGraphData`, `firstPartition`,
  `layerComposition`, `partMultiplicity`, `block`, `toLayeredTree`.
* Section 2.3 (lines 488--533): `genMonomial`, `changeOfBasisMatrix`, `genMonomial_mul_proj` /
  `genMonomial_eq_sum_proj` / `proj_eq_sum_inv_smul_genMonomial`,
  `genMonomial_mul_eq_sum`, `bilin_genMonomial_eq_sum`, `one_eq_sum_inv_smul_genMonomial`.
* Section 3:
  `thresholdSet`, `monomialBlock`, `monomialExponents`.

## Formalization Notes

* Section 2.3 (lines 526--527 and line 531): the printed upper limit `D_2` in the trace-pairing
  formula is a typographical slip for `D_L`, and line 531 omits the outer summation over `m` in
  the unit expansion. Repaired formulas are proved in `bilin_genMonomial_eq_sum` and
  `one_eq_sum_inv_smul_genMonomial`, and formal counterexamples on a genuine 3-layer
  `CassGeneratorTower` are proved in `Papers.arxiv_2603_05259.DeterminantAndMainTheorem`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05259

/-! ### Section 2.1: Degeneracy Graph Data and Block Decompositions -/

/-- Degeneracy graph data `D = (D₁ < ... < D_L; p₁, c₂, ..., c_{L-1})` with `L = n + 1` layers,
strictly increasing positive layer dimensions, weakly increasing first partition `p₁`, and positive
compositions `c_i` specifying successive block sizes. -/
@[ext]
structure DegeneracyGraphData (n : ℕ) where
  /-- Number of nodes `D_{i+1}` in layer `i : Fin (n + 1)`. -/
  dim : Fin (n + 1) → ℕ
  /-- Every layer has at least one node. -/
  dim_pos : ∀ i, 0 < dim i
  /-- Layer dimensions strictly increase: `D₁ < D₂ < ... < D_L`. -/
  dim_strictMono : StrictMono dim
  /-- Block sizes from layer `i` to layer `i + 1` (`p₁` at `i = 0`, `c_{i+1}` at `i ≥ 1`). -/
  partSize : (i : Fin n) → Fin (dim i.castSucc) → ℕ
  /-- Every part of `p₁` and every `c_i` is a positive integer. -/
  partSize_pos : ∀ i a, 0 < partSize i a
  /-- Parts at step `i` sum to `D_{i+2}`. -/
  sum_partSize : ∀ i, ∑ a : Fin (dim i.castSucc), partSize i a = dim i.succ
  /-- When `L ≥ 2`, the parts of `p₁` are arranged in weakly increasing order. -/
  partSize_zero_mono : ∀ (hn : 0 < n), Monotone (partSize ⟨0, hn⟩)

namespace DegeneracyGraphData

section BasicCombinatorics

variable {n : ℕ} (G : DegeneracyGraphData n)

/-- The canonical `Nat.Partition` of `D₂` represented by `p₁` when `n > 0` (`L ≥ 2`). -/
def firstPartition (hn : 0 < n) : (G.dim (⟨0, hn⟩ : Fin n).succ).Partition where
  parts := Multiset.ofList
    ((List.finRange (G.dim (⟨0, hn⟩ : Fin n).castSucc)).map (G.partSize ⟨0, hn⟩))
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact G.partSize_pos ⟨0, hn⟩ a
  parts_sum := by
    rw [Multiset.sum_coe, ← Fin.sum_univ_def]
    exact G.sum_partSize ⟨0, hn⟩

/-- The canonical `Composition` of `D_{i+2}` into `D_{i+1}` parts at step `i : Fin n`. -/
def layerComposition (i : Fin n) : Composition (G.dim i.succ) where
  blocks := (List.finRange (G.dim i.castSucc)).map (G.partSize i)
  blocks_pos := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact G.partSize_pos i a
  blocks_sum := by
    rw [← Fin.sum_univ_def]
    exact G.sum_partSize i

/-- Number of parts in `G.layerComposition i` equals `G.dim i.castSucc`. -/
@[simp]
theorem length_layerComposition (i : Fin n) :
    (G.layerComposition i).length = G.dim i.castSucc := by
  simp [layerComposition, Composition.length]

/-- Multiplicity `m_j(p₁)` (at `i = 0`) or `m_j(c_{i+1})` (at `i ≥ 1`) of `j` among the parts at
step `i`. -/
def partMultiplicity (i : Fin n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin (G.dim i.castSucc) ↦ G.partSize i a = j).card

/-- Definitional equation for `DegeneracyGraphData.partMultiplicity`. -/
theorem partMultiplicity_def (i : Fin n) (j : ℕ) :
    G.partMultiplicity i j =
      (Finset.univ.filter fun a : Fin (G.dim i.castSucc) ↦ G.partSize i a = j).card := rfl

/-- Kronecker-delta sum formula for `partMultiplicity` (`eq:Multip1`, `eq:Multipi`). -/
theorem partMultiplicity_eq_sum_ite (i : Fin n) (j : ℕ) :
    G.partMultiplicity i j =
      ∑ a : Fin (G.dim i.castSucc), if G.partSize i a = j then 1 else 0 := by
  rw [partMultiplicity, Finset.card_filter]

/-- Prefix sum of block sizes strictly preceding `a : Fin (G.dim i.castSucc)`. -/
def prefixSum (i : Fin n) (a : Fin (G.dim i.castSucc)) : ℕ :=
  ∑ u ∈ Finset.univ.filter (· < a), G.partSize i u

/-- Prefix sum strictly before index `0` is `0`. -/
@[simp]
theorem prefixSum_zero (i : Fin n) :
    G.prefixSum i ⟨0, G.dim_pos i.castSucc⟩ = 0 := by
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hlt : u.val < 0 := (Finset.mem_filter.mp hu).2
  omega

private lemma prefixSum_succ_eq (i : Fin n) (a : Fin (G.dim i.castSucc))
    (ha : a.val + 1 < G.dim i.castSucc) :
    G.prefixSum i ⟨a.val + 1, ha⟩ = G.prefixSum i a + G.partSize i a := by
  unfold prefixSum
  have hfilt : (Finset.univ.filter fun u : Fin (G.dim i.castSucc) ↦
      u < ⟨a.val + 1, ha⟩) =
      insert a (Finset.univ.filter fun u : Fin (G.dim i.castSucc) ↦ u < a) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma prefixSum_add_partSize_le (i : Fin n) (a : Fin (G.dim i.castSucc)) :
    G.prefixSum i a + G.partSize i a ≤ G.dim i.succ := by
  rw [← G.sum_partSize i, prefixSum]
  have hsub : insert a (Finset.univ.filter fun u : Fin (G.dim i.castSucc) ↦ u < a) ⊆
      Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := G.partSize i) hsub
  rwa [Finset.sum_insert (by simp), add_comm] at hle

private lemma prefixSum_add_partSize_le_prefixSum (i : Fin n)
    {a₁ a₂ : Fin (G.dim i.castSucc)} (h : a₁ < a₂) :
    G.prefixSum i a₁ + G.partSize i a₁ ≤ G.prefixSum i a₂ := by
  unfold prefixSum
  have hsub : insert a₁ (Finset.univ.filter fun u : Fin (G.dim i.castSucc) ↦ u < a₁) ⊆
      Finset.univ.filter fun u : Fin (G.dim i.castSucc) ↦ u < a₂ := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with rfl | hlt
    · exact h
    · exact lt_trans hlt h
  have hle := Finset.sum_le_sum_of_subset (f := G.partSize i) hsub
  rwa [Finset.sum_insert (by simp), add_comm] at hle

/-- The successive contiguous block `B^{(i+2)}_a ⊆ Fin (G.dim i.succ)` of size `G.partSize i a`
(`BlockDecomp`). -/
def block (i : Fin n) (a : Fin (G.dim i.castSucc)) : Finset (Fin (G.dim i.succ)) :=
  Finset.univ.filter fun b ↦ G.prefixSum i a ≤ b.val ∧ b.val < G.prefixSum i a + G.partSize i a

/-- Membership characterization for `DegeneracyGraphData.block`. -/
@[simp, grind =]
theorem mem_block (i : Fin n) (a : Fin (G.dim i.castSucc)) (b : Fin (G.dim i.succ)) :
    b ∈ G.block i a ↔ G.prefixSum i a ≤ b.val ∧ b.val < G.prefixSum i a + G.partSize i a := by
  simp [block]

/-- Each block `B^{(i+2)}_a` has cardinality `G.partSize i a`. -/
@[simp]
theorem card_block (i : Fin n) (a : Fin (G.dim i.castSucc)) :
    (G.block i a).card = G.partSize i a := by
  have hle := G.prefixSum_add_partSize_le i a
  have hcard : (G.block i a).card = (Finset.univ : Finset (Fin (G.partSize i a))).card := by
    refine Finset.card_nbij'
      (fun b : Fin (G.dim i.succ) ↦
        if h : b.val - G.prefixSum i a < G.partSize i a then ⟨b.val - G.prefixSum i a, h⟩
        else ⟨0, G.partSize_pos i a⟩)
      (fun k : Fin (G.partSize i a) ↦ ⟨G.prefixSum i a + k.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by simp only [Finset.mem_coe, mem_block]; omega)
      (fun b hb ↦ by
        simp only [Finset.mem_coe, mem_block] at hb
        have hlt : b.val - G.prefixSum i a < G.partSize i a := by omega
        ext; simp only [dite_eq_left hlt]; omega)
      (fun k _ ↦ by
        have hlt : (G.prefixSum i a + k.val) - G.prefixSum i a < G.partSize i a := by omega
        ext; simp only [dite_eq_left hlt]; omega)
  simpa using hcard

/-- Distinct parents have disjoint contiguous blocks. -/
theorem disjoint_block (i : Fin n) {a₁ a₂ : Fin (G.dim i.castSucc)} (h : a₁ ≠ a₂) :
    Disjoint (G.block i a₁) (G.block i a₂) := by
  refine Finset.disjoint_left.mpr fun b h₁ h₂ ↦ ?_
  rw [mem_block] at h₁ h₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have := G.prefixSum_add_partSize_le_prefixSum i hlt; omega
  · have := G.prefixSum_add_partSize_le_prefixSum i hgt; omega

private lemma exists_mem_block (i : Fin n) (b : Fin (G.dim i.succ)) :
    ∃ a : Fin (G.dim i.castSucc), b ∈ G.block i a := by
  have hsum : ∑ a : Fin (G.dim i.castSucc), (G.block i a).card = G.dim i.succ := by
    simp_rw [G.card_block]; exact G.sum_partSize i
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (G.dim i.castSucc))) (G.block i) :=
    fun _ _ _ _ h ↦ G.disjoint_block i h
  have hcard : (Finset.univ.biUnion (G.block i)).card = Fintype.card (Fin (G.dim i.succ)) := by
    rw [Finset.card_biUnion hdisj, hsum, Fintype.card_fin]
  have huniv : Finset.univ.biUnion (G.block i) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hb : b ∈ Finset.univ.biUnion (G.block i) := by rw [huniv]; exact Finset.mem_univ b
  rcases Finset.mem_biUnion.mp hb with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Every node `b` in layer `i + 1` belongs to a unique parent block `B^{(i+2)}_a`. -/
theorem existsUnique_mem_block (i : Fin n) (b : Fin (G.dim i.succ)) :
    ∃! a : Fin (G.dim i.castSucc), b ∈ G.block i a := by
  obtain ⟨a, ha⟩ := G.exists_mem_block i b
  refine ⟨a, ha, fun a' ha' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (G.disjoint_block i hne) ha' ha

/-- The contiguous blocks `B^{(i+2)}_a` partition layer `i + 1` (`BlockDecomp`). -/
@[simp]
theorem biUnion_block (i : Fin n) :
    Finset.univ.biUnion (G.block i) = Finset.univ := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact G.exists_mem_block i b

/-- The unique parent in layer `i` of a node `b` in layer `i + 1`. -/
noncomputable def parentOf (i : Fin n) (b : Fin (G.dim i.succ)) : Fin (G.dim i.castSucc) :=
  Classical.choose (G.existsUnique_mem_block i b)

/-- A node `b` lies in `G.block i a` if and only if its parent is `a`. -/
@[grind =]
theorem mem_block_iff_parentOf_eq (i : Fin n) (a : Fin (G.dim i.castSucc))
    (b : Fin (G.dim i.succ)) : b ∈ G.block i a ↔ G.parentOf i b = a := by
  have hspec := Classical.choose_spec (G.existsUnique_mem_block i b)
  constructor
  · intro hb; exact (hspec.2 a hb).symm
  · intro h; rw [← h]; exact hspec.1

/-- The canonical rooted layered tree `Matrix.LayeredTree n` underlying `G`. -/
noncomputable def toLayeredTree : Matrix.LayeredTree n where
  width := G.dim
  width_pos := G.dim_pos
  parent := G.parentOf
  parent_surjective i a := by
    have hpos : 0 < (G.block i a).card := by rw [G.card_block]; exact G.partSize_pos i a
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b, (G.mem_block_iff_parentOf_eq i a b).mp hb⟩

/-- The child fiber in `G.toLayeredTree` coincides with the contiguous block `G.block i a`. -/
@[simp]
theorem toLayeredTree_children (i : Fin n) (a : Fin (G.dim i.castSucc)) :
    G.toLayeredTree.children i a = G.block i a := by
  ext b
  have h1 : b ∈ G.toLayeredTree.children i a ↔ G.toLayeredTree.parent i b = a :=
    Matrix.LayeredTree.mem_children (T := G.toLayeredTree) (i := i) (a := a) (b := b)
  exact h1.trans (G.mem_block_iff_parentOf_eq i a b).symm

/-- Maximum number of daughters `d_{i+2}^{\max}` of any node in layer `i`. -/
noncomputable def maxDaughters (i : Fin n) : ℕ :=
  G.toLayeredTree.maxBranching i

/-- `G.maxDaughters i` equals the supremum of `G.partSize i a` over layer `i`. -/
theorem maxDaughters_eq_sup (i : Fin n) :
    G.maxDaughters i = Finset.univ.sup (G.partSize i) := by
  rw [maxDaughters, Matrix.LayeredTree.maxBranching_def]
  refine Finset.sup_congr rfl fun a _ ↦ ?_
  have hch : G.toLayeredTree.children i a = G.block i a := G.toLayeredTree_children i a
  exact (congrArg Finset.card hch).trans (G.card_block i a)

/-- Every node in layer `i` has at most `G.maxDaughters i` daughters. -/
theorem partSize_le_maxDaughters (i : Fin n) (a : Fin (G.dim i.castSucc)) :
    G.partSize i a ≤ G.maxDaughters i := by
  rw [G.maxDaughters_eq_sup]
  exact Finset.le_sup (f := G.partSize i) (Finset.mem_univ a)

/-- `G.maxDaughters i` is strictly positive at every step `i`. -/
theorem maxDaughters_pos (i : Fin n) : 0 < G.maxDaughters i :=
  G.toLayeredTree.maxBranching_pos i

end BasicCombinatorics

/-! ### Section 3: Threshold Subsets and Monomial Basis Exponent Set -/

section ThresholdsAndMonomials

variable {n : ℕ} (G : DegeneracyGraphData n)

/-- Backward-recursive threshold subset `S^{(i+1)}_{[d_{i+2}, ..., d_L]} ⊆ Fin (G.dim i)`
(`eq:cSi`, `eq:DefSAL`). -/
noncomputable def thresholdSet (i : Fin (n + 1)) (d : Fin n → ℕ) : Finset (Fin (G.dim i)) :=
  G.toLayeredTree.thresholdSet i d

/-- At the final layer `Fin.last n`, `G.thresholdSet (Fin.last n) d` is the full layer. -/
@[simp]
theorem thresholdSet_last (d : Fin n → ℕ) :
    G.thresholdSet (Fin.last n) d = Finset.univ :=
  G.toLayeredTree.thresholdSet_last d

/-- Recursive membership criterion (`eq:cSi`): `a ∈ S^{(i+1)}_{[d_{i+2}, ..., d_L]}` iff
`|B^{(i+2)}_a ∩ S^{(i+2)}_{[d_{i+3}, ..., d_L]}| ≥ d_{i+2}`. -/
theorem mem_thresholdSet_castSucc (i : Fin n) (d : Fin n → ℕ) (a : Fin (G.dim i.castSucc)) :
    a ∈ G.thresholdSet i.castSucc d ↔
      d i ≤ (G.block i a ∩ G.thresholdSet i.succ d).card := by
  have h := G.toLayeredTree.mem_thresholdSet_castSucc i d a
  have hch : G.toLayeredTree.children i a = G.block i a := G.toLayeredTree_children i a
  change a ∈ G.toLayeredTree.thresholdSet i.castSucc d ↔
    d i ≤ (G.block i a ∩ G.toLayeredTree.thresholdSet i.succ d).card
  rw [← hch]
  exact h

/-- Base-case characterization at layer `L - 1` (Section 3.1, line 554):
`a ∈ S^{(L-1)}_{[d_L]}` iff `c_{L-1, a} ≥ d_L`. -/
theorem mem_thresholdSet_penultimate {m : ℕ} (G : DegeneracyGraphData (m + 1))
    (d : Fin (m + 1) → ℕ) (a : Fin (G.dim (Fin.last m).castSucc)) :
    a ∈ G.thresholdSet (Fin.last m).castSucc d ↔ d (Fin.last m) ≤ G.partSize (Fin.last m) a := by
  rw [G.mem_thresholdSet_castSucc]
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
  have hinter : (G.block (Fin.last m) a ∩ G.thresholdSet (Fin.last m).succ d).card =
      (G.block (Fin.last m) a).card := by
    have huniv : G.thresholdSet (Fin.last m).succ d = Finset.univ := by
      rw [hlast, G.thresholdSet_last]
    rw [huniv, Finset.inter_univ]
  rw [hinter, G.card_block]

/-- The conjectured monomial exponent set `S(A₁ → ... → A_L) ⊆ (Fin (n + 1) → ℕ)` (`mainconj`). -/
noncomputable def monomialExponents : Finset (Fin (n + 1) → ℕ) :=
  G.toLayeredTree.monomialExponents

/-- Membership characterization for `DegeneracyGraphData.monomialExponents`. -/
@[simp, grind =]
theorem mem_monomialExponents (m : Fin (n + 1) → ℕ) :
    m ∈ G.monomialExponents ↔ m 0 < (G.thresholdSet 0 (fun r ↦ m r.succ + 1)).card :=
  G.toLayeredTree.mem_monomialExponents

/-- The monomial exponent block `Monom(d₂, ..., d_L)` (`eq:MonoBasisforAL`) for a threshold tuple
`d : Fin n → ℕ`. -/
noncomputable def monomialBlock (d : Fin n → ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (Finset.range (G.thresholdSet 0 d).card).image fun k ↦ Fin.cons k (fun r : Fin n ↦ d r - 1)

/-- Cardinality of `G.monomialBlock d` equals `|S^{(1)}_{[d]}|` (Section 3.2, line 595). -/
@[simp]
theorem card_monomialBlock (d : Fin n → ℕ) :
    (G.monomialBlock d).card = (G.thresholdSet 0 d).card := by
  rw [monomialBlock, Finset.card_image_of_injective, Finset.card_range]
  intro k₁ k₂ h
  have h0 := congrFun h 0
  simpa using h0

/-- Distinct positive threshold tuples yield disjoint monomial blocks. -/
theorem disjoint_monomialBlock {d₁ d₂ : Fin n → ℕ}
    (hd₁ : ∀ r, 1 ≤ d₁ r) (hd₂ : ∀ r, 1 ≤ d₂ r) (hne : d₁ ≠ d₂) :
    Disjoint (G.monomialBlock d₁) (G.monomialBlock d₂) := by
  refine Finset.disjoint_left.mpr fun m h₁ h₂ ↦ hne ?_
  rw [monomialBlock, Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨k₁, _, rfl⟩
  rcases h₂ with ⟨k₂, _, heq⟩
  ext r
  have hr := congrFun heq r.succ
  simp only [Fin.cons_succ] at hr
  have h1 := hd₁ r; have h2 := hd₂ r
  omega

/-- The threshold box `∏ r, {1, ..., d_{r+2}^{\max}}`. -/
noncomputable def thresholdBox : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun r : Fin n ↦ Finset.Icc 1 (G.maxDaughters r)

/-- Disjoint union decomposition (`mainconj`, line 593): `G.monomialExponents` equals the disjoint
union of `G.monomialBlock d` over `d ∈ G.thresholdBox`. -/
theorem biUnion_monomialBlock_eq_monomialExponents :
    G.thresholdBox.biUnion G.monomialBlock = G.monomialExponents := by
  ext m
  simp only [Finset.mem_biUnion, thresholdBox, Fintype.mem_piFinset, Finset.mem_Icc,
    monomialBlock, Finset.mem_image, Finset.mem_range, mem_monomialExponents]
  constructor
  · rintro ⟨d, hd, k, hk, rfl⟩
    have hfun : (fun r : Fin n ↦ (Fin.cons k (fun s : Fin n ↦ d s - 1) : Fin (n + 1) → ℕ) r.succ +
        1) = d := by
      ext r; have h1 := (hd r).1; simp only [Fin.cons_succ]; omega
    rw [Fin.cons_zero, hfun]
    exact hk
  · intro hm
    refine ⟨fun r ↦ m r.succ + 1, fun r ↦ ⟨Nat.succ_pos _, ?_⟩, m 0, hm, ?_⟩
    · by_contra! hlt
      have hemp := G.toLayeredTree.thresholdSet_zero_eq_empty_of_maxBranching_lt
        (d := fun s ↦ m s.succ + 1) (fun _ ↦ Nat.succ_pos _) ⟨r, hlt⟩
      change G.thresholdSet 0 (fun s ↦ m s.succ + 1) = ∅ at hemp
      rw [hemp, Finset.card_empty] at hm
      omega
    · ext i
      exact Fin.cases (by simp) (fun r ↦ by simp) i

end ThresholdsAndMonomials

end DegeneracyGraphData

/-! ### Section 2.3: Monomial Products, Change-of-Basis Matrix, and Algebra Formulas -/

section MonomialAlgebraFormulas

/-- Monomial `C^m = ∏ k, C_k^{m_k}` in an ordered tuple of commuting generators (line 503). -/
def genMonomial {A : Type*} [CommMonoid A] {L : ℕ} (gen : Fin L → A) (m : Fin L → ℕ) : A :=
  ∏ k : Fin L, gen k ^ m k

/-- Definitional equation for `genMonomial`. -/
theorem genMonomial_def {A : Type*} [CommMonoid A] {L : ℕ} (gen : Fin L → A) (m : Fin L → ℕ) :
    genMonomial gen m = ∏ k : Fin L, gen k ^ m k := rfl

/-- Evaluating `genMonomial` at the zero exponent vector gives `1`. -/
@[simp]
theorem genMonomial_zero {A : Type*} [CommMonoid A] {L : ℕ} (gen : Fin L → A) :
    genMonomial gen 0 = 1 := by
  simp [genMonomial]

/-- The change-of-basis matrix `M_{a_L, m} = ∏ k, (x^{(k)}_{a_k})^{m_k}` (`MatCoeffs`, line 982)
attached to a degeneracy graph `G` and eigenvalue labels `x`. -/
noncomputable def changeOfBasisMatrix {n : ℕ} (G : DegeneracyGraphData n) {R : Type*} [CommRing R]
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R) :
    Matrix (Fin (G.dim (Fin.last n))) G.monomialExponents R :=
  G.toLayeredTree.monomialMatrix x

/-- Entrywise formula for `changeOfBasisMatrix` (`MatCoeffs`). -/
@[simp, grind =]
theorem changeOfBasisMatrix_apply {n : ℕ} (G : DegeneracyGraphData n) {R : Type*} [CommRing R]
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (leaf : Fin (G.dim (Fin.last n))) (m : G.monomialExponents) :
    changeOfBasisMatrix G x leaf m =
      ∏ k : Fin (n + 1), x k (G.toLayeredTree.ancestor leaf k) ^ (m : Fin (n + 1) → ℕ) k := rfl

/-- The square reindexed change-of-basis matrix agrees with `Algebra.monomialEvalMatrix`. -/
theorem reindex_changeOfBasisMatrix_eq_monomialEvalMatrix {n : ℕ} (G : DegeneracyGraphData n)
    {R : Type*} [CommRing R] (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents) :
    Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x) =
      Algebra.monomialEvalMatrix (fun k leaf ↦ x k (G.toLayeredTree.ancestor leaf k))
        (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e := by
  ext leaf₁ leaf₂
  rfl

variable {n : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Expansion of a generator monomial in the final-layer projector basis (`eq:EigenvalEqforMonos`,
line 509; `MonomEigs`, line 973). -/
theorem genMonomial_eq_sum_proj (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R) (m : G.monomialExponents) :
    genMonomial (fun k ↦ ∑ leaf : Fin (G.dim (Fin.last n)),
        x k (G.toLayeredTree.ancestor leaf k) • P leaf) m.1 =
      ∑ leaf : Fin (G.dim (Fin.last n)), changeOfBasisMatrix G x leaf m • P leaf := by
  rw [genMonomial, hP.prod_pow_sum_smul]
  rfl

/-- Eigenvalue equation for a generator monomial acting on a final-layer projector
(`eq:EigenvalEqforMonos`, line 508). -/
theorem genMonomial_mul_proj (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (m : G.monomialExponents) (leaf : Fin (G.dim (Fin.last n))) :
    genMonomial (fun k ↦ ∑ l : Fin (G.dim (Fin.last n)),
        x k (G.toLayeredTree.ancestor l k) • P l) m.1 * P leaf =
      changeOfBasisMatrix G x leaf m • P leaf := by
  rw [genMonomial_eq_sum_proj G hP x m, hP.mul_sum_smul]

/-- Inverse change-of-basis formula expressing each projector `P_I` in the monomial basis
(`eq:EigenvalEqforMonos`, line 510). -/
theorem proj_eq_sum_inv_smul_genMonomial (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents)
    (hdet : IsUnit (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)).det)
    (leaf : Fin (G.dim (Fin.last n))) :
    let M := Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)
    P leaf = ∑ m : G.monomialExponents, M⁻¹ (e.symm m) leaf •
      genMonomial (fun k ↦ ∑ l : Fin (G.dim (Fin.last n)),
        x k (G.toLayeredTree.ancestor l k) • P l) m.1 := by
  have hM := reindex_changeOfBasisMatrix_eq_monomialEvalMatrix G x e
  have hdet' : IsUnit (Algebra.monomialEvalMatrix (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
      (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e).det := hM ▸ hdet
  dsimp only [genMonomial]
  rw [hM]
  exact hP.idem_eq_sum_inv_smul_monomial (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
    (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e hdet' leaf

/-- Structure-constant expansion of the product of two monomials in the monomial basis
(Section 2.3, lines 519--522). -/
theorem genMonomial_mul_eq_sum (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents)
    (hdet : IsUnit (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)).det)
    (m₁ m₂ : G.monomialExponents) :
    let M := Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)
    let gen : Fin (n + 1) → A := fun k ↦
      ∑ l : Fin (G.dim (Fin.last n)), x k (G.toLayeredTree.ancestor l k) • P l
    genMonomial gen m₁.1 * genMonomial gen m₂.1 =
      ∑ leaf : Fin (G.dim (Fin.last n)), ∑ m₃ : G.monomialExponents,
        (changeOfBasisMatrix G x leaf m₁ * changeOfBasisMatrix G x leaf m₂ *
          M⁻¹ (e.symm m₃) leaf) • genMonomial gen m₃.1 := by
  have hM := reindex_changeOfBasisMatrix_eq_monomialEvalMatrix G x e
  have hdet' : IsUnit (Algebra.monomialEvalMatrix (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
      (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e).det := hM ▸ hdet
  dsimp only [genMonomial]
  rw [hM]
  have h := hP.monomial_mul_eq_sum (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
    (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e hdet' m₁ m₂
  simp only [Algebra.monomialEvalMatrix_apply, Equiv.apply_symm_apply] at h
  exact h

/-- Repaired trace-pairing formula in the monomial basis (Section 2.3, lines 526--527, summing over
all `D_L` final-layer projectors rather than the printed `D_2`). -/
theorem bilin_genMonomial_eq_sum (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (B : A →ₗ[R] A →ₗ[R] R)
    (hB : ∀ leaf₁ leaf₂, B (P leaf₁) (P leaf₂) = if leaf₁ = leaf₂ then 1 else 0)
    (m₁ m₂ : G.monomialExponents) :
    let gen : Fin (n + 1) → A := fun k ↦
      ∑ l : Fin (G.dim (Fin.last n)), x k (G.toLayeredTree.ancestor l k) • P l
    B (genMonomial gen m₁.1) (genMonomial gen m₂.1) =
      ∑ leaf : Fin (G.dim (Fin.last n)),
        changeOfBasisMatrix G x leaf m₁ * changeOfBasisMatrix G x leaf m₂ := by
  dsimp only [genMonomial]
  simpa only [changeOfBasisMatrix_apply] using
    hP.bilin_prod_pow_sum_smul (fun k l ↦ x k (G.toLayeredTree.ancestor l k)) m₁.1 m₂.1 B hB

/-- Repaired unit expansion in the monomial basis (Section 2.3, line 531, restoring the sum over
`m ∈ S(D)`). -/
theorem one_eq_sum_inv_smul_genMonomial (G : DegeneracyGraphData n)
    {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
    (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents)
    (hdet : IsUnit (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)).det) :
    let M := Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)
    let gen : Fin (n + 1) → A := fun k ↦
      ∑ l : Fin (G.dim (Fin.last n)), x k (G.toLayeredTree.ancestor l k) • P l
    (1 : A) = ∑ m : G.monomialExponents,
      (∑ leaf : Fin (G.dim (Fin.last n)), M⁻¹ (e.symm m) leaf) • genMonomial gen m.1 := by
  have hM := reindex_changeOfBasisMatrix_eq_monomialEvalMatrix G x e
  have hdet' : IsUnit (Algebra.monomialEvalMatrix (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
      (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e).det := hM ▸ hdet
  dsimp only [genMonomial]
  rw [hM]
  exact hP.one_eq_sum_inv_smul_monomial (fun k l ↦ x k (G.toLayeredTree.ancestor l k))
    (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e hdet'

end MonomialAlgebraFormulas

end Papers.arxiv_2603_05259
