module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "A 910-block
   explicit construction guaranteeing a triple intersection with every $6$-subset of $[60]$",
   arXiv:2602.04867v1, https://arxiv.org/abs/2602.04867v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.TTransversal
public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import PaperLib.Combinatorics.SimpleGraph.JohnsonCovering

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Explicit $910$-Block Triple-Intersection Construction: Definitions and Structure

Core definitions, canonical Johnson-graph covering bridges, and the explicit $910$-block
construction of Section 2 of Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- Ground set `[n] = {1, ..., n}` (`groundSet`), Johnson distance `Finset.johnsonDist` (with
  `johnsonDist_eq_sub_card_inter_of_card` and `johnsonDist_eq_johnsonGraph_dist`), and equivalence
  between `Finset.IsInterCovering`, covering radius in `SimpleGraph.johnsonGraph`, and
  `SimpleGraph.IsDistDominatingSet` / `SimpleGraph.distDomNum`.
- Ten disjoint $6$-element base blocks `baseBlock` ($G_1, \dots, G_{10}$), groups `groupOne`,
  `groupTwo`, induced bipartition `halfOne`, `halfTwo` ($U_1 = \{1..30\}$, $U_2 = \{31..60\}$).
- Internal pair partitions `pairOne`, `pairTwo` ($P_i, Q_i$), pair families `pairFamOne`,
  `pairFamTwo` ($\mathcal{P}_1, \mathcal{P}_2$), unique pair selectors `uniquePairOne`,
  `uniquePairTwo` ($\pi_1, \pi_2$), and recombined $6$-block families `blockFamOne`
  ($\mathcal{B}_1$), `blockFamTwo` ($\mathcal{B}_2$), and `blockFamily`
  ($\mathcal{B} = \mathcal{B}_1 \cup \mathcal{B}_2$).

## Main declarations

- `groundSet`, `groundSetEquivFin`, `johnsonGraphIsoGroundSet`,
  `johnsonDist_eq_sub_card_inter_of_card`, `johnsonDist_eq_johnsonGraph_dist`,
  `coveringVertices`, `isInterCovering_iff_isDistDominatingSet`,
  `distDomNum_johnsonGraph_eq_sInf_isInterCovering`.
- `baseBlock`, `groupOne`, `groupTwo`, `halfOne`, `halfTwo`, `pairOne`, `pairTwo`,
  `pairFamOne`, `pairFamTwo`, `uniquePairOne`, `uniquePairTwo`, `blockFamOne`, `blockFamTwo`,
  `blockFamily`, and full cardinality, disjointness, partition, and `pairTriples` API.

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 1 (`eq:triple`, `eq:johnson-distance`): `groundSet`, `Finset.johnsonDist`,
  `johnsonDist_eq_sub_card_inter_of_card`, `johnsonDist_eq_johnsonGraph_dist`,
  `isInterCovering_iff_isDistDominatingSet`.
- Section 2 (`sec:construction`, `eq:halves`, `eq:B1`, `eq:B2`, `eq:size`, `eq:B`): `baseBlock`,
  `groupOne`, `groupTwo`, `halfOne`, `halfTwo`, `pairOne`, `pairTwo`, `pairFamOne`, `pairFamTwo`,
  `blockFamOne`, `blockFamTwo`, `blockFamily`, `card_blockFamOne`, `card_blockFamTwo`,
  `card_blockFamily`.
- Section 3 / 7 (`pi_t(x)`): `uniquePairOne`, `uniquePairTwo`.

## Formalization notes

None in this module (Section 2 definitions are consistent).
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Ground Sets, Johnson Distance, and Covering-Domination Bridges -/

section GroundSetAndJohnson

/-- The canonical ground set `[n] = {1, 2, ..., n}` inside `ℕ`. -/
def groundSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

/-- Definitional unfolding of `groundSet`. -/
theorem groundSet_def (n : ℕ) : groundSet n = Finset.Icc 1 n := by rfl

@[simp, grind =]
theorem mem_groundSet_iff {n x : ℕ} : x ∈ groundSet n ↔ 1 ≤ x ∧ x ≤ n :=
  Finset.mem_Icc

@[simp]
theorem card_groundSet (n : ℕ) : #(groundSet n) = n := by
  rw [groundSet_def, Nat.card_Icc]
  omega

/-- Canonical equivalence between `↥(groundSet n)` and `Fin n` sending `x ↦ x - 1`. -/
def groundSetEquivFin (n : ℕ) : ↥(groundSet n) ≃ Fin n where
  toFun x := ⟨x.1 - 1, by have hx := mem_groundSet_iff.mp x.2; omega⟩
  invFun i := ⟨i.1 + 1, mem_groundSet_iff.mpr ⟨by omega, by omega⟩⟩
  left_inv x := Subtype.ext (by dsimp only; have hx := mem_groundSet_iff.mp x.2; omega)
  right_inv i := Fin.ext (by simp)

@[simp]
theorem groundSetEquivFin_apply_val (n : ℕ) (x : ↥(groundSet n)) :
    (groundSetEquivFin n x).1 = x.1 - 1 := by rfl

@[simp]
theorem groundSetEquivFin_symm_apply_val (n : ℕ) (i : Fin n) :
    ((groundSetEquivFin n).symm i).1 = i.1 + 1 := by rfl

/-- Canonical graph isomorphism `J(↥(groundSet n), k) ≃g J(Fin n, k)`. -/
def johnsonGraphIsoGroundSet (n k : ℕ) :
    SimpleGraph.johnsonGraph ↥(groundSet n) k ≃g SimpleGraph.johnsonGraph (Fin n) k :=
  SimpleGraph.johnsonGraphIso (groundSetEquivFin n) k

/-- Definitional unfolding of `johnsonGraphIsoGroundSet`. -/
theorem johnsonGraphIsoGroundSet_def (n k : ℕ) :
    johnsonGraphIsoGroundSet n k = SimpleGraph.johnsonGraphIso (groundSetEquivFin n) k := by rfl

/-- For any `k`-subset `S` and finset `B`, `Finset.johnsonDist S B = k - #(S ∩ B)`. -/
theorem johnsonDist_eq_sub_card_inter_of_card {α : Type*} [DecidableEq α] {k : ℕ}
    {S B : Finset α} (hS : #S = k) :
    Finset.johnsonDist S B = k - #(S ∩ B) := by
  rw [Finset.johnsonDist_eq_sub_card_inter, hS]

/-- For any `k`-subsets `S, B` on `α`, `Finset.johnsonDist S.1 B.1` equals the graph distance in
`SimpleGraph.johnsonGraph α k`. -/
theorem johnsonDist_eq_johnsonGraph_dist {α : Type*} [DecidableEq α] (k : ℕ)
    (S B : {A : Finset α // #A = k}) :
    Finset.johnsonDist S.1 B.1 = (SimpleGraph.johnsonGraph α k).dist S B := by
  rw [Finset.johnsonDist_eq_sub_card_inter, S.2, SimpleGraph.dist_johnsonGraph]

/-- Lifts a family `ℱ : Finset (Finset α)` to the vertex finset of `SimpleGraph.johnsonGraph ↥U k`.
-/
def coveringVertices {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (ℱ : Finset (Finset α)) : Finset {A : Finset ↥U // #A = k} :=
  Finset.univ.filter fun B ↦ B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℱ

/-- Definitional unfolding of `coveringVertices`. -/
theorem coveringVertices_def {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (ℱ : Finset (Finset α)) :
    coveringVertices U k ℱ =
      Finset.univ.filter fun B : {A : Finset ↥U // #A = k} ↦
        B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℱ := by rfl

@[simp, grind =]
theorem mem_coveringVertices_iff {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ}
    {ℱ : Finset (Finset α)} {B : {A : Finset ↥U // #A = k}} :
    B ∈ coveringVertices U k ℱ ↔ B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℱ := by
  simp [coveringVertices_def]

/-- When `ℱ ⊆ U.powersetCard k`, `coveringVertices U k ℱ` has the same cardinality as `ℱ`. -/
theorem card_coveringVertices {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ ⊆ U.powersetCard k) :
    #(coveringVertices U k ℱ) = #ℱ := by
  refine Finset.card_bij (fun B _ ↦ B.1.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro B hB
    exact (mem_coveringVertices_iff).mp hB
  · intro B₁ _ B₂ _ h
    exact Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h)
  · intro B₀ hB₀
    have hmem := Finset.mem_powersetCard.mp (hℱ hB₀)
    let B₁ : Finset ↥U := U.attach.filter fun u ↦ u.1 ∈ B₀
    have hmap : B₁.map ⟨Subtype.val, Subtype.val_injective⟩ = B₀ := by
      ext x
      simp only [B₁, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, _, hxB, heq⟩ ↦ heq ▸ hxB, fun hxB ↦ ⟨x, hmem.1 hxB, hxB, rfl⟩⟩
    have hcard : #B₁ = k := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, hmem.2]
    exact ⟨⟨B₁, hcard⟩, mem_coveringVertices_iff.mpr (hmap.symm ▸ hB₀), hmap⟩

/-- A `k`-uniform family `ℱ` on `U` is `(k, t)`-intersection-covering (for `t ≤ k`) if and only
if its lifted vertex set is `(k - t)`-distance-dominating in `SimpleGraph.johnsonGraph ↥U k`. -/
theorem isInterCovering_iff_isDistDominatingSet {α : Type*} [DecidableEq α] {U : Finset α}
    {k t : ℕ} (ht : t ≤ k) {ℱ : Finset (Finset α)} :
    Finset.IsInterCovering U k t ℱ ↔
      ℱ ⊆ U.powersetCard k ∧
        (SimpleGraph.johnsonGraph ↥U k).IsDistDominatingSet (k - t)
          (coveringVertices U k ℱ : Set {A : Finset ↥U // #A = k}) := by
  rw [Finset.isInterCovering_iff_johnsonGraph_dist ht]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ ?_
  refine exists_congr fun B ↦ ?_
  rw [Finset.mem_coe, mem_coveringVertices_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [SimpleGraph.edist_johnsonGraph, SimpleGraph.dist_johnsonGraph, Nat.cast_le]

/-- On any finite ground set `U`, the distance-`(k - t)` domination number of
`SimpleGraph.johnsonGraph ↥U k` equals the minimum cardinality of a `(k, t)`-intersection-covering
family on `U`. -/
theorem distDomNum_johnsonGraph_eq_sInf_isInterCovering {α : Type*} [DecidableEq α]
    (U : Finset α) {k t : ℕ} (ht : t ≤ k) :
    (SimpleGraph.johnsonGraph ↥U k).distDomNum (k - t) =
      sInf {m | ∃ ℱ : Finset (Finset α), Finset.IsInterCovering U k t ℱ ∧ #ℱ = m} := by
  let S₁ := {m | ∃ D : Finset {A : Finset ↥U // #A = k},
    (SimpleGraph.johnsonGraph ↥U k).IsDistDominatingSet (k - t)
      (D : Set {A : Finset ↥U // #A = k}) ∧ #D = m}
  let S₂ := {m | ∃ ℱ : Finset (Finset α), Finset.IsInterCovering U k t ℱ ∧ #ℱ = m}
  change (SimpleGraph.johnsonGraph ↥U k).distDomNum (k - t) = sInf S₂
  rw [SimpleGraph.distDomNum_def]
  change sInf S₁ = sInf S₂
  have hne₁ : S₁.Nonempty := by
    refine ⟨Fintype.card {A : Finset ↥U // #A = k}, Finset.univ, ?_, Finset.card_univ⟩
    simp
  have hne₂ : S₂.Nonempty := by
    refine ⟨#(U.powersetCard k), U.powersetCard k, ?_, rfl⟩
    rw [Finset.isInterCovering_iff]
    refine ⟨Subset.rfl, fun S hS ↦ ⟨S, hS, ?_⟩⟩
    rw [Finset.inter_self, (Finset.mem_powersetCard.mp hS).2]
    exact ht
  refine le_antisymm ?_ ?_
  · refine le_csInf hne₂ ?_
    rintro m ⟨ℱ, hℱ, rfl⟩
    have hcov := (isInterCovering_iff_isDistDominatingSet ht).mp hℱ
    exact Nat.sInf_le ⟨coveringVertices U k ℱ, hcov.2, card_coveringVertices hcov.1⟩
  · refine le_csInf hne₁ ?_
    rintro m ⟨D, hD, rfl⟩
    let ℱ : Finset (Finset α) := D.image fun B ↦ B.1.map ⟨Subtype.val, Subtype.val_injective⟩
    have hℱsub : ℱ ⊆ U.powersetCard k := by
      intro B₀ hB₀
      rcases Finset.mem_image.mp hB₀ with ⟨B, _, rfl⟩
      rw [Finset.mem_powersetCard, Finset.card_map]
      refine ⟨fun x hx ↦ ?_, B.2⟩
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
      exact u.2
    have hD_sub : (D : Set {A : Finset ↥U // #A = k}) ⊆
        (coveringVertices U k ℱ : Set {A : Finset ↥U // #A = k}) := by
      intro B hB
      rw [Finset.mem_coe, mem_coveringVertices_iff]
      exact Finset.mem_image_of_mem _ hB
    have hcov : Finset.IsInterCovering U k t ℱ :=
      (isInterCovering_iff_isDistDominatingSet ht).mpr ⟨hℱsub, hD.mono hD_sub⟩
    exact le_trans (Nat.sInf_le ⟨ℱ, hcov, rfl⟩) Finset.card_image_le

end GroundSetAndJohnson

/-! ### 2. Explicit 910-Block Construction (Section 2) -/

section Construction

/-- The `i`-th base block `G_{i+1} = {6*i + 1, ..., 6*i + 6}` (`i : Fin 10`), matching
`{6*(j-1) + 1, ..., 6*j}` for `1 ≤ j ≤ 10`. -/
def baseBlock (i : Fin 10) : Finset ℕ :=
  Finset.Icc (6 * i.1 + 1) (6 * i.1 + 6)

/-- Definitional unfolding of `baseBlock`. -/
theorem baseBlock_def (i : Fin 10) :
    baseBlock i = Finset.Icc (6 * i.1 + 1) (6 * i.1 + 6) := by rfl

@[simp, grind =]
theorem mem_baseBlock_iff {i : Fin 10} {x : ℕ} :
    x ∈ baseBlock i ↔ 6 * i.1 + 1 ≤ x ∧ x ≤ 6 * i.1 + 6 :=
  Finset.mem_Icc

@[simp]
theorem card_baseBlock (i : Fin 10) : #(baseBlock i) = 6 := by
  rw [baseBlock_def, Nat.card_Icc]
  omega

theorem baseBlock_subset_groundSet (i : Fin 10) : baseBlock i ⊆ groundSet 60 := by
  intro x hx
  rw [mem_baseBlock_iff] at hx
  rw [mem_groundSet_iff]
  omega

theorem disjoint_baseBlock {i j : Fin 10} (hij : i ≠ j) :
    Disjoint (baseBlock i) (baseBlock j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_baseBlock_iff] at hxi hxj
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  omega

theorem pairwiseDisjoint_baseBlock :
    ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint baseBlock := by
  intro i _ j _ hij
  exact disjoint_baseBlock hij

theorem baseBlock_injective : Function.Injective baseBlock := by
  intro i j hij
  by_contra hne
  have hd := disjoint_baseBlock hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hd
  have hc := card_baseBlock j
  rw [hd, Finset.card_empty] at hc
  omega

theorem biUnion_baseBlock_eq_groundSet :
    (Finset.univ : Finset (Fin 10)).biUnion baseBlock = groundSet 60 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_baseBlock_iff, mem_groundSet_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(x - 1) / 6, by omega⟩, ?_, ?_⟩ <;> (dsimp only; omega)

/-- First group of five base blocks `𝒢₁ = {G₁, ..., G₅}`. -/
def groupOne : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 10 ↦ i.1 < 5).image baseBlock

/-- Second group of five base blocks `𝒢₂ = {G₆, ..., G₁₀}`. -/
def groupTwo : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 10 ↦ 5 ≤ i.1).image baseBlock

theorem groupOne_def :
    groupOne = (Finset.univ.filter fun i : Fin 10 ↦ i.1 < 5).image baseBlock := by rfl

theorem groupTwo_def :
    groupTwo = (Finset.univ.filter fun i : Fin 10 ↦ 5 ≤ i.1).image baseBlock := by rfl

@[simp]
theorem mem_groupOne_iff {G : Finset ℕ} :
    G ∈ groupOne ↔ ∃ i : Fin 10, i.1 < 5 ∧ baseBlock i = G := by
  simp [groupOne_def]

@[simp]
theorem mem_groupTwo_iff {G : Finset ℕ} :
    G ∈ groupTwo ↔ ∃ i : Fin 10, 5 ≤ i.1 ∧ baseBlock i = G := by
  simp [groupTwo_def]

@[simp]
theorem card_groupOne : #groupOne = 5 := by
  rw [groupOne_def, Finset.card_image_of_injective _ baseBlock_injective]
  decide

@[simp]
theorem card_groupTwo : #groupTwo = 5 := by
  rw [groupTwo_def, Finset.card_image_of_injective _ baseBlock_injective]
  decide

/-- First half `U₁ = ⋃ G ∈ 𝒢₁, G = {1, ..., 30}`. -/
def halfOne : Finset ℕ :=
  groupOne.biUnion id

/-- Second half `U₂ = ⋃ G ∈ 𝒢₂, G = {31, ..., 60}`. -/
def halfTwo : Finset ℕ :=
  groupTwo.biUnion id

theorem halfOne_def : halfOne = groupOne.biUnion id := by rfl

theorem halfTwo_def : halfTwo = groupTwo.biUnion id := by rfl

theorem halfOne_eq_Icc : halfOne = Finset.Icc 1 30 := by
  ext x
  simp only [halfOne_def, Finset.mem_biUnion, id_eq, mem_groupOne_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨G, ⟨i, hi, rfl⟩, hx⟩
    rw [mem_baseBlock_iff] at hx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨baseBlock ⟨(x - 1) / 6, by omega⟩,
      ⟨⟨(x - 1) / 6, by omega⟩, by dsimp only; omega, rfl⟩, ?_⟩
    rw [mem_baseBlock_iff]
    dsimp only; omega

theorem halfTwo_eq_Icc : halfTwo = Finset.Icc 31 60 := by
  ext x
  simp only [halfTwo_def, Finset.mem_biUnion, id_eq, mem_groupTwo_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨G, ⟨i, hi, rfl⟩, hx⟩
    rw [mem_baseBlock_iff] at hx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨baseBlock ⟨(x - 1) / 6, by omega⟩,
      ⟨⟨(x - 1) / 6, by omega⟩, by dsimp only; omega, rfl⟩, ?_⟩
    rw [mem_baseBlock_iff]
    dsimp only; omega

@[simp, grind =]
theorem mem_halfOne_iff {x : ℕ} : x ∈ halfOne ↔ 1 ≤ x ∧ x ≤ 30 := by
  rw [halfOne_eq_Icc, Finset.mem_Icc]

@[simp, grind =]
theorem mem_halfTwo_iff {x : ℕ} : x ∈ halfTwo ↔ 31 ≤ x ∧ x ≤ 60 := by
  rw [halfTwo_eq_Icc, Finset.mem_Icc]

@[simp]
theorem card_halfOne : #halfOne = 30 := by
  rw [halfOne_eq_Icc, Nat.card_Icc]

@[simp]
theorem card_halfTwo : #halfTwo = 30 := by
  rw [halfTwo_eq_Icc, Nat.card_Icc]

theorem disjoint_halfOne_halfTwo : Disjoint halfOne halfTwo := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_halfOne_iff] at hx₁
  rw [mem_halfTwo_iff] at hx₂
  omega

theorem halfOne_union_halfTwo : halfOne ∪ halfTwo = groundSet 60 := by
  ext x
  simp only [Finset.mem_union, mem_halfOne_iff, mem_halfTwo_iff, mem_groundSet_iff]
  omega

/-- Pair `P_{i+1} = {2*i + 1, 2*i + 2} ⊂ U₁` for `i : Fin 15`. -/
def pairOne (i : Fin 15) : Finset ℕ :=
  {2 * i.1 + 1, 2 * i.1 + 2}

/-- Pair `Q_{i+1} = {30 + 2*i + 1, 30 + 2*i + 2} ⊂ U₂` for `i : Fin 15`. -/
def pairTwo (i : Fin 15) : Finset ℕ :=
  {30 + 2 * i.1 + 1, 30 + 2 * i.1 + 2}

theorem pairOne_def (i : Fin 15) : pairOne i = {2 * i.1 + 1, 2 * i.1 + 2} := by rfl

theorem pairTwo_def (i : Fin 15) : pairTwo i = {30 + 2 * i.1 + 1, 30 + 2 * i.1 + 2} := by rfl

@[simp, grind =]
theorem mem_pairOne_iff {i : Fin 15} {x : ℕ} :
    x ∈ pairOne i ↔ x = 2 * i.1 + 1 ∨ x = 2 * i.1 + 2 := by
  simp [pairOne_def]

@[simp, grind =]
theorem mem_pairTwo_iff {i : Fin 15} {x : ℕ} :
    x ∈ pairTwo i ↔ x = 30 + 2 * i.1 + 1 ∨ x = 30 + 2 * i.1 + 2 := by
  simp [pairTwo_def]

@[simp]
theorem card_pairOne (i : Fin 15) : #(pairOne i) = 2 := by
  rw [pairOne_def, Finset.card_pair (by omega)]

@[simp]
theorem card_pairTwo (i : Fin 15) : #(pairTwo i) = 2 := by
  rw [pairTwo_def, Finset.card_pair (by omega)]

theorem pairOne_subset_halfOne (i : Fin 15) : pairOne i ⊆ halfOne := by
  intro x hx
  rw [mem_pairOne_iff] at hx
  rw [mem_halfOne_iff]
  omega

theorem pairTwo_subset_halfTwo (i : Fin 15) : pairTwo i ⊆ halfTwo := by
  intro x hx
  rw [mem_pairTwo_iff] at hx
  rw [mem_halfTwo_iff]
  omega

theorem pairOne_injective : Function.Injective pairOne := by
  intro i j hij
  have hi : 2 * i.1 + 1 ∈ pairOne j := hij ▸ mem_pairOne_iff.mpr (Or.inl rfl)
  rw [mem_pairOne_iff] at hi
  ext; omega

theorem pairTwo_injective : Function.Injective pairTwo := by
  intro i j hij
  have hi : 30 + 2 * i.1 + 1 ∈ pairTwo j := hij ▸ mem_pairTwo_iff.mpr (Or.inl rfl)
  rw [mem_pairTwo_iff] at hi
  ext; omega

/-- Pair partition `𝒫₁ = {P₁, ..., P₁₅}` of `U₁`. -/
def pairFamOne : Finset (Finset ℕ) :=
  Finset.univ.image pairOne

/-- Pair partition `𝒫₂ = {Q₁, ..., Q₁₅}` of `U₂`. -/
def pairFamTwo : Finset (Finset ℕ) :=
  Finset.univ.image pairTwo

theorem pairFamOne_def : pairFamOne = Finset.univ.image pairOne := by rfl

theorem pairFamTwo_def : pairFamTwo = Finset.univ.image pairTwo := by rfl

@[simp, grind =]
theorem mem_pairFamOne_iff {P : Finset ℕ} :
    P ∈ pairFamOne ↔ ∃ i : Fin 15, pairOne i = P := by
  simp [pairFamOne_def]

@[simp, grind =]
theorem mem_pairFamTwo_iff {Q : Finset ℕ} :
    Q ∈ pairFamTwo ↔ ∃ i : Fin 15, pairTwo i = Q := by
  simp [pairFamTwo_def]

@[simp]
theorem card_pairFamOne : #pairFamOne = 15 := by
  rw [pairFamOne_def, Finset.card_image_of_injective _ pairOne_injective, Finset.card_univ,
    Fintype.card_fin]

@[simp]
theorem card_pairFamTwo : #pairFamTwo = 15 := by
  rw [pairFamTwo_def, Finset.card_image_of_injective _ pairTwo_injective, Finset.card_univ,
    Fintype.card_fin]

theorem card_eq_two_of_mem_pairFamOne {P : Finset ℕ} (hP : P ∈ pairFamOne) : #P = 2 := by
  rcases mem_pairFamOne_iff.mp hP with ⟨i, rfl⟩
  exact card_pairOne i

theorem card_eq_two_of_mem_pairFamTwo {Q : Finset ℕ} (hQ : Q ∈ pairFamTwo) : #Q = 2 := by
  rcases mem_pairFamTwo_iff.mp hQ with ⟨i, rfl⟩
  exact card_pairTwo i

theorem pairwiseDisjoint_pairFamOne :
    (pairFamOne : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro P hP Q hQ hPQ
  rcases mem_pairFamOne_iff.mp hP with ⟨i, rfl⟩
  rcases mem_pairFamOne_iff.mp hQ with ⟨j, rfl⟩
  have hne : i ≠ j := fun h ↦ hPQ (congrArg pairOne h)
  change Disjoint (pairOne i) (pairOne j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_pairOne_iff] at hxi hxj
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  omega

theorem pairwiseDisjoint_pairFamTwo :
    (pairFamTwo : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro P hP Q hQ hPQ
  rcases mem_pairFamTwo_iff.mp hP with ⟨i, rfl⟩
  rcases mem_pairFamTwo_iff.mp hQ with ⟨j, rfl⟩
  have hne : i ≠ j := fun h ↦ hPQ (congrArg pairTwo h)
  change Disjoint (pairTwo i) (pairTwo j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_pairTwo_iff] at hxi hxj
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  omega

theorem biUnion_pairFamOne_eq : pairFamOne.biUnion id = halfOne := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, mem_pairFamOne_iff, mem_halfOne_iff]
  constructor
  · rintro ⟨P, ⟨i, rfl⟩, hx⟩
    rw [mem_pairOne_iff] at hx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨pairOne ⟨(x - 1) / 2, by omega⟩, ⟨⟨(x - 1) / 2, by omega⟩, rfl⟩, ?_⟩
    rw [mem_pairOne_iff]
    dsimp only; omega

theorem biUnion_pairFamTwo_eq : pairFamTwo.biUnion id = halfTwo := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, mem_pairFamTwo_iff, mem_halfTwo_iff]
  constructor
  · rintro ⟨Q, ⟨i, rfl⟩, hx⟩
    rw [mem_pairTwo_iff] at hx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨pairTwo ⟨(x - 31) / 2, by omega⟩, ⟨⟨(x - 31) / 2, by omega⟩, rfl⟩, ?_⟩
    rw [mem_pairTwo_iff]
    dsimp only; omega

/-- Each base block `G_{i+1}` (`i < 5`) is the disjoint union of three pairs in `𝒫₁`, and each
`G_{i+1}` (`5 ≤ i`) is the disjoint union of three pairs in `𝒫₂`. -/
theorem baseBlock_eq_union_three_pairs (i : Fin 10) :
    if h : i.1 < 5 then
      baseBlock i =
        pairOne ⟨3 * i.1, by omega⟩ ∪ pairOne ⟨3 * i.1 + 1, by omega⟩ ∪
          pairOne ⟨3 * i.1 + 2, by omega⟩
    else
      baseBlock i =
        pairTwo ⟨3 * (i.1 - 5), by omega⟩ ∪ pairTwo ⟨3 * (i.1 - 5) + 1, by omega⟩ ∪
          pairTwo ⟨3 * (i.1 - 5) + 2, by omega⟩ := by
  split_ifs with hi <;>
  · ext x
    simp only [mem_baseBlock_iff, Finset.mem_union, mem_pairOne_iff, mem_pairTwo_iff]
    omega

/-- Uniqueness of the pair in `𝒫₁` containing `x ∈ U₁`. -/
theorem existsUnique_pairFamOne_of_mem {x : ℕ} (hx : x ∈ halfOne) :
    ∃! P, P ∈ pairFamOne ∧ x ∈ P := by
  rw [← biUnion_pairFamOne_eq, Finset.mem_biUnion] at hx
  rcases hx with ⟨P, hP, hxP⟩
  refine ⟨P, ⟨hP, hxP⟩, fun Q ⟨hQ, hxQ⟩ ↦ ?_⟩
  by_contra hQP
  exact Finset.disjoint_left.mp (pairwiseDisjoint_pairFamOne hQ hP hQP) hxQ hxP

/-- Uniqueness of the pair in `𝒫₂` containing `x ∈ U₂`. -/
theorem existsUnique_pairFamTwo_of_mem {x : ℕ} (hx : x ∈ halfTwo) :
    ∃! Q, Q ∈ pairFamTwo ∧ x ∈ Q := by
  rw [← biUnion_pairFamTwo_eq, Finset.mem_biUnion] at hx
  rcases hx with ⟨Q, hQ, hxQ⟩
  refine ⟨Q, ⟨hQ, hxQ⟩, fun R ⟨hR, hxR⟩ ↦ ?_⟩
  by_contra hRQ
  exact Finset.disjoint_left.mp (pairwiseDisjoint_pairFamTwo hR hQ hRQ) hxR hxQ

/-- The map `π₁(x)` returning the unique pair in `𝒫₁` containing `x ∈ U₁` (totalized to `∅`
outside `U₁`). -/
def uniquePairOne (x : ℕ) : Finset ℕ :=
  if h : 1 ≤ x ∧ x ≤ 30 then pairOne ⟨(x - 1) / 2, by omega⟩ else ∅

/-- The map `π₂(x)` returning the unique pair in `𝒫₂` containing `x ∈ U₂` (totalized to `∅`
outside `U₂`). -/
def uniquePairTwo (x : ℕ) : Finset ℕ :=
  if h : 31 ≤ x ∧ x ≤ 60 then pairTwo ⟨(x - 31) / 2, by omega⟩ else ∅

theorem uniquePairOne_eq_empty_of_notMem {x : ℕ} (hx : x ∉ halfOne) :
    uniquePairOne x = ∅ := by
  rw [mem_halfOne_iff] at hx
  simp [uniquePairOne, hx]

theorem uniquePairTwo_eq_empty_of_notMem {x : ℕ} (hx : x ∉ halfTwo) :
    uniquePairTwo x = ∅ := by
  rw [mem_halfTwo_iff] at hx
  simp [uniquePairTwo, hx]

theorem uniquePairOne_mem_and_mem {x : ℕ} (hx : x ∈ halfOne) :
    uniquePairOne x ∈ pairFamOne ∧ x ∈ uniquePairOne x := by
  rw [mem_halfOne_iff] at hx
  simp only [uniquePairOne, hx, and_self, ↓reduceDIte, mem_pairFamOne_iff, mem_pairOne_iff]
  exact ⟨⟨⟨(x - 1) / 2, by omega⟩, rfl⟩, by omega⟩

theorem uniquePairTwo_mem_and_mem {x : ℕ} (hx : x ∈ halfTwo) :
    uniquePairTwo x ∈ pairFamTwo ∧ x ∈ uniquePairTwo x := by
  rw [mem_halfTwo_iff] at hx
  simp only [uniquePairTwo, hx, and_self, ↓reduceDIte, mem_pairFamTwo_iff, mem_pairTwo_iff]
  exact ⟨⟨⟨(x - 31) / 2, by omega⟩, rfl⟩, by omega⟩

theorem uniquePairOne_eq_of_mem {x : ℕ} {P : Finset ℕ} (hP : P ∈ pairFamOne) (hxP : x ∈ P) :
    uniquePairOne x = P := by
  have hx : x ∈ halfOne := biUnion_pairFamOne_eq ▸ Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩
  have ⟨h1, h2⟩ := uniquePairOne_mem_and_mem hx
  exact (existsUnique_pairFamOne_of_mem hx).unique ⟨h1, h2⟩ ⟨hP, hxP⟩

theorem uniquePairTwo_eq_of_mem {x : ℕ} {Q : Finset ℕ} (hQ : Q ∈ pairFamTwo) (hxQ : x ∈ Q) :
    uniquePairTwo x = Q := by
  have hx : x ∈ halfTwo := biUnion_pairFamTwo_eq ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, hxQ⟩
  have ⟨h1, h2⟩ := uniquePairTwo_mem_and_mem hx
  exact (existsUnique_pairFamTwo_of_mem hx).unique ⟨h1, h2⟩ ⟨hQ, hxQ⟩

/-- The first block family `ℬ₁ = {P_i ∪ P_j ∪ P_k : 1 ≤ i < j < k ≤ 15}`. -/
def blockFamOne : Finset (Finset ℕ) :=
  Finset.pairTriples pairFamOne

/-- The second block family `ℬ₂ = {Q_i ∪ Q_j ∪ Q_k : 1 ≤ i < j < k ≤ 15}`. -/
def blockFamTwo : Finset (Finset ℕ) :=
  Finset.pairTriples pairFamTwo

/-- The explicit $910$-block family `ℬ = ℬ₁ ∪ ℬ₂`. -/
def blockFamily : Finset (Finset ℕ) :=
  blockFamOne ∪ blockFamTwo

theorem blockFamOne_eq_pairTriples : blockFamOne = Finset.pairTriples pairFamOne := by rfl

theorem blockFamTwo_eq_pairTriples : blockFamTwo = Finset.pairTriples pairFamTwo := by rfl

theorem blockFamily_def : blockFamily = blockFamOne ∪ blockFamTwo := by rfl

@[simp, grind =]
theorem mem_blockFamily_iff {B : Finset ℕ} :
    B ∈ blockFamily ↔ B ∈ blockFamOne ∨ B ∈ blockFamTwo := by
  simp [blockFamily_def]

private lemma mem_pairTriples_image_iff_exists_lt {n : ℕ} (f : Fin n → Finset ℕ)
    (hf : Function.Injective f) (B : Finset ℕ) :
    B ∈ Finset.pairTriples (Finset.univ.image f) ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ B = f i ∪ f j ∪ f k := by
  rw [Finset.mem_pairTriples]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rcases Finset.card_eq_three.mp hTcard with ⟨P₁, P₂, P₃, h12, h13, h23, hTeq⟩
    subst hTeq
    have hP₁ : P₁ ∈ Finset.univ.image f := hTsub (Finset.mem_insert_self _ _)
    have hP₂ : P₂ ∈ Finset.univ.image f :=
      hTsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hP₃ : P₃ ∈ Finset.univ.image f :=
      hTsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rcases Finset.mem_image.mp hP₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.mp hP₃ with ⟨i₃, _, rfl⟩
    have hij₁₂ : i₁ ≠ i₂ := fun h ↦ h12 (congrArg f h)
    have hij₁₃ : i₁ ≠ i₃ := fun h ↦ h13 (congrArg f h)
    have hij₂₃ : i₂ ≠ i₃ := fun h ↦ h23 (congrArg f h)
    have hbi : ({f i₁, f i₂, f i₃} : Finset (Finset ℕ)).biUnion id =
        f i₁ ∪ f i₂ ∪ f i₃ := by
      simp [Finset.union_assoc]
    rcases lt_trichotomy i₁ i₂ with h12' | h12' | h12'
    · rcases lt_trichotomy i₂ i₃ with h23' | h23' | h23'
      · exact ⟨i₁, i₂, i₃, h12', h23', hbi⟩
      · exact (hij₂₃ h23').elim
      · rcases lt_trichotomy i₁ i₃ with h13' | h13' | h13'
        · refine ⟨i₁, i₃, i₂, h13', h23', hbi.trans ?_⟩
          ext x; simp only [Finset.mem_union]; tauto
        · exact (hij₁₃ h13').elim
        · refine ⟨i₃, i₁, i₂, h13', h12', hbi.trans ?_⟩
          ext x; simp only [Finset.mem_union]; tauto
    · exact (hij₁₂ h12').elim
    · rcases lt_trichotomy i₁ i₃ with h13' | h13' | h13'
      · refine ⟨i₂, i₁, i₃, h12', h13', hbi.trans ?_⟩
        ext x; simp only [Finset.mem_union]; tauto
      · exact (hij₁₃ h13').elim
      · rcases lt_trichotomy i₂ i₃ with h23' | h23' | h23'
        · refine ⟨i₂, i₃, i₁, h23', h13', hbi.trans ?_⟩
          ext x; simp only [Finset.mem_union]; tauto
        · exact (hij₂₃ h23').elim
        · refine ⟨i₃, i₂, i₁, h23', h12', hbi.trans ?_⟩
          ext x; simp only [Finset.mem_union]; tauto
  · rintro ⟨i, j, k, hij, hjk, rfl⟩
    let T : Finset (Finset ℕ) := {f i, f j, f k}
    have h12 : f i ≠ f j := fun h ↦ hij.ne (hf h)
    have h13 : f i ≠ f k := fun h ↦ (hij.trans hjk).ne (hf h)
    have h23 : f j ≠ f k := fun h ↦ hjk.ne (hf h)
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_three.mpr
      ⟨f i, f j, f k, h12, h13, h23, rfl⟩⟩, ?_⟩
    · intro P hP
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      · exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      · exact Finset.mem_image_of_mem f (Finset.mem_univ k)
    · simp [T, Finset.union_assoc]

/-- Triple-index characterization of `ℬ₁`: unions `P_i ∪ P_j ∪ P_k` with `i < j < k`. -/
theorem mem_blockFamOne_iff_exists_lt {B : Finset ℕ} :
    B ∈ blockFamOne ↔
      ∃ i j k : Fin 15, i < j ∧ j < k ∧ B = pairOne i ∪ pairOne j ∪ pairOne k := by
  rw [blockFamOne_eq_pairTriples, pairFamOne_def]
  exact mem_pairTriples_image_iff_exists_lt pairOne pairOne_injective B

/-- Triple-index characterization of `ℬ₂`: unions `Q_i ∪ Q_j ∪ Q_k` with `i < j < k`. -/
theorem mem_blockFamTwo_iff_exists_lt {B : Finset ℕ} :
    B ∈ blockFamTwo ↔
      ∃ i j k : Fin 15, i < j ∧ j < k ∧ B = pairTwo i ∪ pairTwo j ∪ pairTwo k := by
  rw [blockFamTwo_eq_pairTriples, pairFamTwo_def]
  exact mem_pairTriples_image_iff_exists_lt pairTwo pairTwo_injective B

theorem blockFamOne_subset_powersetCard_halfOne :
    blockFamOne ⊆ halfOne.powersetCard 6 := by
  rw [blockFamOne_eq_pairTriples]
  refine Finset.pairTriples_subset_powersetCard (fun P hP ↦ ?_) pairwiseDisjoint_pairFamOne
  rcases mem_pairFamOne_iff.mp hP with ⟨i, rfl⟩
  exact ⟨pairOne_subset_halfOne i, card_pairOne i⟩

theorem blockFamTwo_subset_powersetCard_halfTwo :
    blockFamTwo ⊆ halfTwo.powersetCard 6 := by
  rw [blockFamTwo_eq_pairTriples]
  refine Finset.pairTriples_subset_powersetCard (fun Q hQ ↦ ?_) pairwiseDisjoint_pairFamTwo
  rcases mem_pairFamTwo_iff.mp hQ with ⟨i, rfl⟩
  exact ⟨pairTwo_subset_halfTwo i, card_pairTwo i⟩

theorem blockFamily_subset_powersetCard :
    blockFamily ⊆ (groundSet 60).powersetCard 6 := by
  have h1 : halfOne ⊆ groundSet 60 := halfOne_union_halfTwo ▸ Finset.subset_union_left
  have h2 : halfTwo ⊆ groundSet 60 := halfOne_union_halfTwo ▸ Finset.subset_union_right
  rw [blockFamily_def]
  exact Finset.union_subset
    (blockFamOne_subset_powersetCard_halfOne.trans (Finset.powersetCard_mono h1))
    (blockFamTwo_subset_powersetCard_halfTwo.trans (Finset.powersetCard_mono h2))

theorem disjoint_blockFamOne_blockFamTwo : Disjoint blockFamOne blockFamTwo := by
  rw [Finset.disjoint_left]
  intro B hB₁ hB₂
  have hsub₁ := (Finset.mem_powersetCard.mp (blockFamOne_subset_powersetCard_halfOne hB₁)).1
  have hsub₂ := (Finset.mem_powersetCard.mp (blockFamTwo_subset_powersetCard_halfTwo hB₂)).1
  have hcard := (Finset.mem_powersetCard.mp (blockFamOne_subset_powersetCard_halfOne hB₁)).2
  have hBemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
    (Finset.disjoint_left.mp disjoint_halfOne_halfTwo (hsub₁ hx) (hsub₂ hx)).elim
  rw [hBemp, Finset.card_empty] at hcard
  omega

@[simp]
theorem card_blockFamOne : #blockFamOne = 455 := by
  rw [blockFamOne_eq_pairTriples,
    Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFamOne h)
      pairwiseDisjoint_pairFamOne,
    card_pairFamOne]
  decide

@[simp]
theorem card_blockFamTwo : #blockFamTwo = 455 := by
  rw [blockFamTwo_eq_pairTriples,
    Finset.card_pairTriples_eq (fun _ h ↦ card_eq_two_of_mem_pairFamTwo h)
      pairwiseDisjoint_pairFamTwo,
    card_pairFamTwo]
  decide

@[simp]
theorem card_blockFamily : #blockFamily = 910 := by
  rw [blockFamily_def, Finset.card_union_of_disjoint disjoint_blockFamOne_blockFamTwo,
    card_blockFamOne, card_blockFamTwo]

end Construction

end Papers.arxiv_2602_04867
