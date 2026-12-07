module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ternary Level Hypergraphs and Typical Hypergraph Sets

This module formalizes Section 2.2 ("Level Hypergraphs") and Section 2.3 ("Typical Hypergraphs",
Definition 1) of Pham and Ta (arXiv:2605.09970v2) on `TauCeti.UniformHypergraph 3 (Fin (3 ^ L))`:

1. **Ternary block hierarchy**:
   `blockOf L ℓ : Fin (3 ^ L) → Fin (3 ^ ℓ)`, `blockSet L ℓ i : Finset (Fin (3 ^ L))`, exact
   block cardinality `3 ^ (L - ℓ)`, pairwise disjointness, full vertex coverage, and ternary
   child refinement `childBlocks ℓ i` from level `ℓ` to level `ℓ + 1`.
2. **Defective configurations and level-`ℓ` block hypergraphs**:
   `IsDefectiveBlock`, `IsDefectivePair`, `IsDefectiveTriple`, the level-`ℓ` block hypergraph
   `levelHypergraph H ℓ : UniformHypergraph 3 (Fin (3 ^ ℓ))` (reducing to `H` at the final
   singleton level `ℓ = L`), structural parameters `nu1`, `nu2`, `deg11Block`, `deg12Block`,
   `deg21Pair`, `deg11`, `deg12`, `deg21`, and the deterministic crossing-edge upper bound
   `#(levelHypergraph H ℓ).edges ≤ (3 ^ ℓ - 1).choose 2 * nu1 H ℓ + (3 ^ ℓ - 2) * nu2 H ℓ +`
   `#H.edges`.
3. **Typical set of hypergraphs (`Definition 1`)**:
   level range `minLevel mBar = ⌈log_3 (mBar ^ (1/3))⌉₊`, regime thresholds `eMax`, `nu1Max`,
   `nu2Max`, `d11Max`, `d12Max`, `d21Max`, `IsTypical θ mBar ε H`, `IsUpperTypical θ mBar ε H`,
   and explicit non-vacuity witnesses on `Fin (3 ^ 1)` and `Fin (3 ^ 2)`.

## Main declarations

- `Papers.«arxiv-2605.09970».blockOf`, `Papers.«arxiv-2605.09970».blockSet`,
  `Papers.«arxiv-2605.09970».card_blockSet`, `Papers.«arxiv-2605.09970».childBlocks`: ternary block
  hierarchy and refinement.
- `Papers.«arxiv-2605.09970».IsDefectiveBlock`, `Papers.«arxiv-2605.09970».IsDefectivePair`,
  `Papers.«arxiv-2605.09970».IsDefectiveTriple`, `Papers.«arxiv-2605.09970».levelHypergraph`,
  `Papers.«arxiv-2605.09970».levelHypergraph_self`, `Papers.«arxiv-2605.09970».nu1`,
  `Papers.«arxiv-2605.09970».nu2`, `Papers.«arxiv-2605.09970».deg11Block`,
  `Papers.«arxiv-2605.09970».deg12Block`, `Papers.«arxiv-2605.09970».deg21Pair`,
  `Papers.«arxiv-2605.09970».deg11`, `Papers.«arxiv-2605.09970».deg12`,
  `Papers.«arxiv-2605.09970».deg21`,
  `Papers.«arxiv-2605.09970».card_levelHypergraph_edges_le`: level-`ℓ` block hypergraphs,
  structural parameters, and deterministic crossing-edge upper bound.
- `Papers.«arxiv-2605.09970».minLevel`, `Papers.«arxiv-2605.09970».eMax`,
  `Papers.«arxiv-2605.09970».nu1Max`, `Papers.«arxiv-2605.09970».nu2Max`,
  `Papers.«arxiv-2605.09970».d11Max`, `Papers.«arxiv-2605.09970».d12Max`,
  `Papers.«arxiv-2605.09970».d21Max`, `Papers.«arxiv-2605.09970».IsTypical`,
  `Papers.«arxiv-2605.09970».IsUpperTypical`,
  `Papers.«arxiv-2605.09970».exists_nontrivial_isTypical_witness_gt_two_thirds`,
  `Papers.«arxiv-2605.09970».exists_nontrivial_isTypical_witness_le_two_thirds`: Definition 1
  typical hypergraph predicates and non-vacuity witnesses.

## Source correspondence

- `main_v1.tex`:
  - Section 2.2 (`\label{sec:level_hypergraphs}`): `blockOf`, `blockSet`, `IsDefectiveBlock`,
    `IsDefectivePair`, `IsDefectiveTriple`, `levelHypergraph`, `nu1`, `nu2`, `deg11Block`,
    `deg12Block`, `deg21Pair`, `deg11`, `deg12`, `deg21`.
  - Section 2.3 (`\label{sec:typical_graphs}`, Definition `\label{eq:definition-typical-set}`):
    `minLevel`, `eMax`, `nu1Max`, `nu2Max`, `d11Max`, `d12Max`, `d21Max`, `IsTypical`.
- `appendix.tex`:
  - Section B (`\label{sec:appendix_lemm_typical}`, crossing-edge bound):
    `card_levelHypergraph_edges_le`, `card_levelHypergraph_edges_le_real`.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2605_09970

/-! ### 1. Ternary block hierarchy on `Fin (3 ^ L)` -/

section TernaryBlocks

/-- The level-`ℓ` block index in `Fin (3 ^ ℓ)` containing vertex `v : Fin (3 ^ L)`. When `ℓ ≤ L`,
this equals `v.1 / 3 ^ (L - ℓ)`. -/
def blockOf (L ℓ : ℕ) (v : Fin (3 ^ L)) : Fin (3 ^ ℓ) :=
  ⟨(v.1 / 3 ^ (L - ℓ)) % 3 ^ ℓ, Nat.mod_lt _ (pow_pos (by decide) ℓ)⟩

/-- Definitional unfolding of `(blockOf L ℓ v).1`. -/
lemma blockOf_val (L ℓ : ℕ) (v : Fin (3 ^ L)) :
    (blockOf L ℓ v).1 = (v.1 / 3 ^ (L - ℓ)) % 3 ^ ℓ := rfl

/-- When `ℓ ≤ L`, `(blockOf L ℓ v).1 = v.1 / 3 ^ (L - ℓ)`. -/
lemma blockOf_val_of_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) (v : Fin (3 ^ L)) :
    (blockOf L ℓ v).1 = v.1 / 3 ^ (L - ℓ) := by
  rw [blockOf_val, Nat.mod_eq_of_lt]
  refine Nat.div_lt_of_lt_mul ?_
  rw [← Nat.pow_add, Nat.sub_add_cancel hℓL]
  exact v.2

/-- At the final singleton level `ℓ = L`, `blockOf L L` is the identity on `Fin (3 ^ L)`. -/
@[simp]
lemma blockOf_self (L : ℕ) (v : Fin (3 ^ L)) : blockOf L L v = v := by
  ext
  simp [blockOf_val_of_le le_rfl]

/-- The level-`ℓ` vertex block `ℋ_i^(ℓ) ⊆ Fin (3 ^ L)` indexed by `i : Fin (3 ^ ℓ)`. -/
def blockSet (L ℓ : ℕ) (i : Fin (3 ^ ℓ)) : Finset (Fin (3 ^ L)) :=
  Finset.univ.filter (fun v : Fin (3 ^ L) ↦ blockOf L ℓ v = i)

/-- Definitional unfolding of `blockSet L ℓ i`. -/
lemma blockSet_def (L ℓ : ℕ) (i : Fin (3 ^ ℓ)) :
    blockSet L ℓ i = Finset.univ.filter (fun v : Fin (3 ^ L) ↦ blockOf L ℓ v = i) := rfl

/-- Membership characterization for `blockSet L ℓ i`. -/
@[simp, grind =]
lemma mem_blockSet_iff {L ℓ : ℕ} {i : Fin (3 ^ ℓ)} {v : Fin (3 ^ L)} :
    v ∈ blockSet L ℓ i ↔ blockOf L ℓ v = i := by
  simp [blockSet_def]

/-- Every vertex belongs to its own level-`ℓ` block. -/
lemma mem_blockSet_self (L ℓ : ℕ) (v : Fin (3 ^ L)) :
    v ∈ blockSet L ℓ (blockOf L ℓ v) :=
  mem_blockSet_iff.mpr rfl

/-- Distinct level-`ℓ` blocks are pairwise disjoint. -/
lemma disjoint_blockSet (L ℓ : ℕ) {i j : Fin (3 ^ ℓ)} (hij : i ≠ j) :
    Disjoint (blockSet L ℓ i) (blockSet L ℓ j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((mem_blockSet_iff.mp hvi).symm.trans (mem_blockSet_iff.mp hvj))

/-- The level-`ℓ` blocks partition `Finset.univ : Finset (Fin (3 ^ L))`. -/
lemma biUnion_blockSet (L ℓ : ℕ) :
    (Finset.univ : Finset (Fin (3 ^ ℓ))).biUnion (blockSet L ℓ) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockSet_iff, iff_true]
  exact ⟨blockOf L ℓ v, rfl⟩

/-- When `ℓ ≤ L`, each level-`ℓ` block `blockSet L ℓ i` has exact cardinality `3 ^ (L - ℓ)`. -/
theorem card_blockSet {L ℓ : ℕ} (hℓL : ℓ ≤ L) (i : Fin (3 ^ ℓ)) :
    #(blockSet L ℓ i) = 3 ^ (L - ℓ) := by
  rw [← Fintype.card_fin (3 ^ (L - ℓ))]
  symm
  refine Finset.card_bij (fun (k : Fin (3 ^ (L - ℓ))) _ ↦
      ⟨i.1 * 3 ^ (L - ℓ) + k.1, by
        have hpow : 3 ^ ℓ * 3 ^ (L - ℓ) = 3 ^ L := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hℓL]
        have hi : i.1 + 1 ≤ 3 ^ ℓ := i.2
        calc i.1 * 3 ^ (L - ℓ) + k.1
            < i.1 * 3 ^ (L - ℓ) + 3 ^ (L - ℓ) := Nat.add_lt_add_left k.2 _
          _ = (i.1 + 1) * 3 ^ (L - ℓ) := by ring
          _ ≤ 3 ^ ℓ * 3 ^ (L - ℓ) := Nat.mul_le_mul_right _ hi
          _ = 3 ^ L := hpow⟩)
    (fun k _ ↦ ?_) (fun k₁ _ k₂ _ hEq ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_blockSet_iff]
    ext
    rw [blockOf_val_of_le hℓL]
    dsimp only
    rw [Nat.mul_comm, Nat.mul_add_div (pow_pos (by decide) (L - ℓ)), Nat.div_eq_of_lt k.2,
      add_zero]
  · have hval : i.1 * 3 ^ (L - ℓ) + k₁.1 = i.1 * 3 ^ (L - ℓ) + k₂.1 := congrArg Fin.val hEq
    ext
    omega
  · have hbi : blockOf L ℓ v = i := mem_blockSet_iff.mp hv
    have hdiv : v.1 / 3 ^ (L - ℓ) = i.1 := by
      rw [← blockOf_val_of_le hℓL v, hbi]
    have hmod_lt : v.1 % 3 ^ (L - ℓ) < 3 ^ (L - ℓ) := Nat.mod_lt _ (pow_pos (by decide) (L - ℓ))
    refine ⟨⟨v.1 % 3 ^ (L - ℓ), hmod_lt⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    rw [← hdiv, mul_comm, Nat.div_add_mod]

/-- At the final singleton level `ℓ = L`, `blockSet L L i = {i}`. -/
@[simp]
lemma blockSet_self (L : ℕ) (i : Fin (3 ^ L)) : blockSet L L i = {i} := by
  ext v
  simp [eq_comm]

/-- Compatibility of `blockOf` across consecutive levels `ℓ` and `ℓ + 1` when `ℓ + 1 ≤ L`. -/
lemma blockOf_succ_div_three {L ℓ : ℕ} (hℓL : ℓ + 1 ≤ L) (v : Fin (3 ^ L)) :
    (blockOf L (ℓ + 1) v).1 / 3 = (blockOf L ℓ v).1 := by
  rw [blockOf_val_of_le hℓL, blockOf_val_of_le (Nat.le_of_succ_le hℓL)]
  have hpow : 3 ^ (L - ℓ) = 3 ^ (L - (ℓ + 1)) * 3 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [hpow, Nat.div_div_eq_div_mul]

/-- The three child block indices at level `ℓ + 1` refining a level-`ℓ` block `i : Fin (3 ^ ℓ)`. -/
def childBlocks (ℓ : ℕ) (i : Fin (3 ^ ℓ)) : Finset (Fin (3 ^ (ℓ + 1))) :=
  Finset.univ.filter (fun c : Fin (3 ^ (ℓ + 1)) ↦ c.1 / 3 = i.1)

/-- Definitional unfolding of `childBlocks ℓ i`. -/
lemma childBlocks_def (ℓ : ℕ) (i : Fin (3 ^ ℓ)) :
    childBlocks ℓ i = Finset.univ.filter (fun c : Fin (3 ^ (ℓ + 1)) ↦ c.1 / 3 = i.1) := rfl

/-- Membership characterization for `childBlocks ℓ i`. -/
@[simp, grind =]
lemma mem_childBlocks_iff {ℓ : ℕ} {i : Fin (3 ^ ℓ)} {c : Fin (3 ^ (ℓ + 1))} :
    c ∈ childBlocks ℓ i ↔ c.1 / 3 = i.1 := by
  simp [childBlocks_def]

/-- Every level-`(ℓ + 1)` block belongs to `childBlocks ℓ` of its parent `⟨c.1 / 3, _⟩`. -/
lemma mem_childBlocks_parent (ℓ : ℕ) (c : Fin (3 ^ (ℓ + 1))) :
    c ∈ childBlocks ℓ ⟨c.1 / 3,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq c.2 (pow_succ' 3 ℓ))⟩ := by
  simp

/-- Each level-`ℓ` block `i : Fin (3 ^ ℓ)` has exactly `3` child blocks at level `ℓ + 1`. -/
theorem card_childBlocks (ℓ : ℕ) (i : Fin (3 ^ ℓ)) : #(childBlocks ℓ i) = 3 := by
  change #(childBlocks ℓ i) = #(Finset.univ : Finset (Fin 3))
  symm
  refine Finset.card_bij (fun (r : Fin 3) _ ↦
      ⟨3 * i.1 + r.1, by
        have hi : i.1 + 1 ≤ 3 ^ ℓ := i.2
        rw [pow_succ']
        omega⟩)
    (fun r _ ↦ by simp only [mem_childBlocks_iff]; omega)
    (fun r₁ _ r₂ _ hEq ↦ by
      have hv : 3 * i.1 + r₁.1 = 3 * i.1 + r₂.1 := congrArg Fin.val hEq
      ext; omega)
    (fun c hc ↦ ?_)
  have hdiv : c.1 / 3 = i.1 := mem_childBlocks_iff.mp hc
  refine ⟨⟨c.1 % 3, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
  ext; dsimp only; omega

/-- Distinct level-`ℓ` blocks have disjoint child sets at level `ℓ + 1`. -/
lemma disjoint_childBlocks (ℓ : ℕ) {i j : Fin (3 ^ ℓ)} (hij : i ≠ j) :
    Disjoint (childBlocks ℓ i) (childBlocks ℓ j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  exact hij (Fin.ext ((mem_childBlocks_iff.mp hci).symm.trans (mem_childBlocks_iff.mp hcj)))

/-- For `ℓ + 1 ≤ L`, each level-`ℓ` vertex block is the disjoint union of its three level-`(ℓ + 1)`
child vertex blocks. -/
theorem blockSet_eq_biUnion_childBlocks {L ℓ : ℕ} (hℓL : ℓ + 1 ≤ L) (i : Fin (3 ^ ℓ)) :
    blockSet L ℓ i = (childBlocks ℓ i).biUnion (blockSet L (ℓ + 1)) := by
  ext v
  simp only [mem_blockSet_iff, Finset.mem_biUnion, mem_childBlocks_iff]
  refine ⟨fun hv ↦ ⟨blockOf L (ℓ + 1) v, ?_, rfl⟩, ?_⟩
  · rw [blockOf_succ_div_three hℓL v, hv]
  · rintro ⟨c, hc, hvc⟩
    ext
    rw [← blockOf_succ_div_three hℓL v, hvc, hc]

end TernaryBlocks

/-! ### 2. Defective configurations, level block hypergraphs, and crossing-edge bounds -/

section LevelParameters

variable {L : ℕ}

/-- A single level-`ℓ` block `ℋ_i^(ℓ)` is **defective** in `H` if it contains at least one
hyperedge of `H`. -/
def IsDefectiveBlock (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i : Fin (3 ^ ℓ)) : Prop :=
  ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i

/-- Definitional unfolding of `IsDefectiveBlock H ℓ i`. -/
lemma isDefectiveBlock_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i : Fin (3 ^ ℓ)) :
    IsDefectiveBlock H ℓ i = ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i := rfl

/-- A pair `(ℋ_i^(ℓ), ℋ_j^(ℓ))` of level-`ℓ` blocks is **defective** in `H` if their union
contains at least one hyperedge of `H`. -/
def IsDefectivePair (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i j : Fin (3 ^ ℓ)) : Prop :=
  ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j

/-- Definitional unfolding of `IsDefectivePair H ℓ i j`. -/
lemma isDefectivePair_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i j : Fin (3 ^ ℓ)) :
    IsDefectivePair H ℓ i j = ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j := rfl

/-- Symmetry of `IsDefectivePair` in the two block indices. -/
lemma isDefectivePair_comm (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i j : Fin (3 ^ ℓ)) :
    IsDefectivePair H ℓ i j ↔ IsDefectivePair H ℓ j i := by
  simp only [isDefectivePair_def, Finset.union_comm]

/-- A triple `(ℋ_i^(ℓ), ℋ_j^(ℓ), ℋ_k^(ℓ))` of level-`ℓ` blocks is **defective** in `H` if their
union contains at least one hyperedge of `H`. -/
def IsDefectiveTriple (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i j k : Fin (3 ^ ℓ)) : Prop :=
  ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∪ blockSet L ℓ k

/-- Definitional unfolding of `IsDefectiveTriple H ℓ i j k`. -/
lemma isDefectiveTriple_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i j k : Fin (3 ^ ℓ)) :
    IsDefectiveTriple H ℓ i j k =
      ∃ e ∈ H.edges, e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∪ blockSet L ℓ k := rfl

/-- The **level-`ℓ` block hypergraph** `ℋ_g` (`g = 3 ^ ℓ`) on `Fin (3 ^ ℓ)`, whose hyperedges
are the `3`-element block sets `f` whose union contains at least one hyperedge of `H`. -/
noncomputable def levelHypergraph (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    UniformHypergraph 3 (Fin (3 ^ ℓ)) where
  edges := by
    classical
    exact (Finset.univ.powersetCard 3).filter
      (fun f : Finset (Fin (3 ^ ℓ)) ↦ ∃ e ∈ H.edges, e ⊆ f.biUnion (blockSet L ℓ))
  edge_card f hf := by
    classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1).2

/-- Membership characterization for `(levelHypergraph H ℓ).edges`. -/
@[simp, grind =]
lemma mem_levelHypergraph_edges_iff {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    {f : Finset (Fin (3 ^ ℓ))} :
    f ∈ (levelHypergraph H ℓ).edges ↔ #f = 3 ∧ ∃ e ∈ H.edges, e ⊆ f.biUnion (blockSet L ℓ) := by
  classical
  simp only [levelHypergraph, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]

/-- A `3`-element block set `{i, j, k}` is a hyperedge of `levelHypergraph H ℓ` if and only if
`(ℋ_i^(ℓ), ℋ_j^(ℓ), ℋ_k^(ℓ))` is defective in `H`. -/
lemma insert_mem_levelHypergraph_edges_iff {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    {i j k : Fin (3 ^ ℓ)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin (3 ^ ℓ))) ∈ (levelHypergraph H ℓ).edges ↔
      IsDefectiveTriple H ℓ i j k := by
  have hcard : #({i, j, k} : Finset (Fin (3 ^ ℓ))) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
    simp [hij, hik]
  have hunion : ({i, j, k} : Finset (Fin (3 ^ ℓ))).biUnion (blockSet L ℓ) =
      blockSet L ℓ i ∪ blockSet L ℓ j ∪ blockSet L ℓ k := by
    ext v
    simp
  rw [mem_levelHypergraph_edges_iff, hunion, isDefectiveTriple_def]
  exact and_iff_right hcard

/-- At the final singleton level `ℓ = L`, `levelHypergraph H L = H`. -/
@[simp]
theorem levelHypergraph_self (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    levelHypergraph H L = H := by
  ext f
  rw [mem_levelHypergraph_edges_iff]
  have hbi : f.biUnion (blockSet L L) = f := by
    ext v
    simp
  rw [hbi]
  refine ⟨fun ⟨hfcard, e, heH, hef⟩ ↦ ?_,
    fun hfH ↦ ⟨H.edge_card f hfH, f, hfH, Finset.Subset.refl f⟩⟩
  have heq : e = f :=
    Finset.eq_of_subset_of_card_le hef (by rw [H.edge_card e heH, hfcard])
  rwa [← heq]

/-- Number `ν_g^1` of defective single blocks at level `ℓ`. -/
noncomputable def nu1 (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  #(@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ IsDefectiveBlock H ℓ i)
    (Classical.decPred _) Finset.univ)

/-- Definitional unfolding of `nu1 H ℓ`. -/
lemma nu1_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    nu1 H ℓ = @Finset.card _ (@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ IsDefectiveBlock H ℓ i)
      (Classical.decPred _) Finset.univ) := rfl

/-- `nu1 H ℓ ≤ 3 ^ ℓ` unconditionally. -/
lemma nu1_le_three_pow (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    nu1 H ℓ ≤ 3 ^ ℓ :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin (3 ^ ℓ))

/-- `nu1 H ℓ = 0` when no level-`ℓ` block is defective. -/
lemma nu1_eq_zero_of_forall_not {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    (h : ∀ i : Fin (3 ^ ℓ), ¬ IsDefectiveBlock H ℓ i) : nu1 H ℓ = 0 := by
  rw [nu1_def]
  exact Finset.card_eq_zero.mpr
    ((@Finset.filter_eq_empty_iff _ _ (Classical.decPred _) Finset.univ).mpr fun i _ ↦ h i)

/-- Number `ν_g^2` of defective unordered pairs of blocks `{i, j}` in which neither `ℋ_i` nor
`ℋ_j` is individually defective. -/
noncomputable def nu2 (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  #(@Finset.filter _
    (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ i j, P = {i, j} ∧ IsDefectivePair H ℓ i j ∧
      ¬ IsDefectiveBlock H ℓ i ∧ ¬ IsDefectiveBlock H ℓ j)
    (Classical.decPred _) (Finset.univ.powersetCard 2))

/-- Definitional unfolding of `nu2 H ℓ`. -/
lemma nu2_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    nu2 H ℓ = @Finset.card _ (@Finset.filter _
      (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ i j, P = {i, j} ∧ IsDefectivePair H ℓ i j ∧
        ¬ IsDefectiveBlock H ℓ i ∧ ¬ IsDefectiveBlock H ℓ j)
      (Classical.decPred _) (Finset.univ.powersetCard 2)) := rfl

/-- `nu2 H ℓ ≤ (3 ^ ℓ).choose 2` unconditionally. -/
lemma nu2_le_choose_two (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    nu2 H ℓ ≤ (3 ^ ℓ).choose 2 := by
  rw [nu2_def]
  refine (@Finset.card_filter_le _ (Finset.univ.powersetCard 2) _ (Classical.decPred _)).trans_eq ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `nu2 H ℓ = 0` when no level-`ℓ` pair is defective. -/
lemma nu2_eq_zero_of_forall_not {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    (h : ∀ i j : Fin (3 ^ ℓ), ¬ IsDefectivePair H ℓ i j) : nu2 H ℓ = 0 := by
  rw [nu2_def]
  refine Finset.card_eq_zero.mpr
    ((@Finset.filter_eq_empty_iff _ _ (Classical.decPred _) (Finset.univ.powersetCard 2)).mpr
      fun P _ hEx ↦ ?_)
  obtain ⟨i, j, _, hij, _, _⟩ := hEx
  exact h i j hij

/-- For a block `ℋ_i`, `deg11Block H ℓ i` counts indices `j ≠ i` such that `(ℋ_i, ℋ_j)` is
defective while `ℋ_j` is non-defective. -/
noncomputable def deg11Block (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : ℕ :=
  #(@Finset.filter _
    (fun j : Fin (3 ^ ℓ) ↦ IsDefectivePair H ℓ i j ∧ ¬ IsDefectiveBlock H ℓ j)
    (Classical.decPred _) (Finset.univ.erase i))

/-- Definitional unfolding of `deg11Block H ℓ i`. -/
lemma deg11Block_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i : Fin (3 ^ ℓ)) :
    deg11Block H ℓ i = @Finset.card _ (@Finset.filter _
      (fun j : Fin (3 ^ ℓ) ↦ IsDefectivePair H ℓ i j ∧ ¬ IsDefectiveBlock H ℓ j)
      (Classical.decPred _) (Finset.univ.erase i)) := rfl

/-- `deg11Block H ℓ i ≤ #(Finset.univ.erase i)`. -/
lemma deg11Block_le_card_erase (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : deg11Block H ℓ i ≤ #(Finset.univ.erase i) := by
  rw [deg11Block_def]
  exact @Finset.card_filter_le _ (Finset.univ.erase i) _ (Classical.decPred _)

/-- For a block `ℋ_i`, `deg12Block H ℓ i` counts unordered pairs `{j₁, j₂} ⊆ [g] \ {i}` of
distinct blocks such that `(ℋ_i, ℋ_{j₁}, ℋ_{j₂})` is defective while all three pairs
`(ℋ_i, ℋ_{j₁})`, `(ℋ_i, ℋ_{j₂})`, and `(ℋ_{j₁}, ℋ_{j₂})` are non-defective. -/
noncomputable def deg12Block (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : ℕ :=
  #(@Finset.filter _
    (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ j₁ j₂, P = {j₁, j₂} ∧ IsDefectiveTriple H ℓ i j₁ j₂ ∧
      ¬ IsDefectivePair H ℓ i j₁ ∧ ¬ IsDefectivePair H ℓ i j₂ ∧ ¬ IsDefectivePair H ℓ j₁ j₂)
    (Classical.decPred _) ((Finset.univ.erase i).powersetCard 2))

/-- Definitional unfolding of `deg12Block H ℓ i`. -/
lemma deg12Block_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i : Fin (3 ^ ℓ)) :
    deg12Block H ℓ i = @Finset.card _ (@Finset.filter _
      (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ j₁ j₂, P = {j₁, j₂} ∧ IsDefectiveTriple H ℓ i j₁ j₂ ∧
        ¬ IsDefectivePair H ℓ i j₁ ∧ ¬ IsDefectivePair H ℓ i j₂ ∧ ¬ IsDefectivePair H ℓ j₁ j₂)
      (Classical.decPred _) ((Finset.univ.erase i).powersetCard 2)) := rfl

/-- `deg12Block H ℓ i ≤ #((Finset.univ.erase i).powersetCard 2)`. -/
lemma deg12Block_le_card_powerset (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : deg12Block H ℓ i ≤ #((Finset.univ.erase i).powersetCard 2) := by
  rw [deg12Block_def]
  exact @Finset.card_filter_le _ ((Finset.univ.erase i).powersetCard 2) _ (Classical.decPred _)

/-- For a pair `(ℋ_{i₁}, ℋ_{i₂})`, `deg21Pair H ℓ i₁ i₂` counts indices `j ∉ {i₁, i₂}` such
that `(ℋ_{i₁}, ℋ_{i₂}, ℋ_j)` is defective while `(ℋ_{i₁}, ℋ_j)` and `(ℋ_{i₂}, ℋ_j)` are
non-defective. -/
noncomputable def deg21Pair (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i₁ i₂ : Fin (3 ^ ℓ)) : ℕ :=
  #(@Finset.filter _
    (fun j : Fin (3 ^ ℓ) ↦ IsDefectiveTriple H ℓ i₁ i₂ j ∧
      ¬ IsDefectivePair H ℓ i₁ j ∧ ¬ IsDefectivePair H ℓ i₂ j)
    (Classical.decPred _) ((Finset.univ.erase i₁).erase i₂))

/-- Definitional unfolding of `deg21Pair H ℓ i₁ i₂`. -/
lemma deg21Pair_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i₁ i₂ : Fin (3 ^ ℓ)) :
    deg21Pair H ℓ i₁ i₂ = @Finset.card _ (@Finset.filter _
      (fun j : Fin (3 ^ ℓ) ↦ IsDefectiveTriple H ℓ i₁ i₂ j ∧
        ¬ IsDefectivePair H ℓ i₁ j ∧ ¬ IsDefectivePair H ℓ i₂ j)
      (Classical.decPred _) ((Finset.univ.erase i₁).erase i₂)) := rfl

/-- `deg21Pair H ℓ i₁ i₂ ≤ #((Finset.univ.erase i₁).erase i₂)`. -/
lemma deg21Pair_le_card_erase (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i₁ i₂ : Fin (3 ^ ℓ)) : deg21Pair H ℓ i₁ i₂ ≤ #((Finset.univ.erase i₁).erase i₂) := by
  rw [deg21Pair_def]
  exact @Finset.card_filter_le _ ((Finset.univ.erase i₁).erase i₂) _ (Classical.decPred _)

/-- Global level-`ℓ` parameter `d_g^{(1,1)} = max_{ℋ_i non-defective} d_g^{(1,1)}(ℋ_i)`. -/
noncomputable def deg11 (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  (@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ ¬ IsDefectiveBlock H ℓ i)
    (Classical.decPred _) Finset.univ).sup (deg11Block H ℓ)

/-- Definitional unfolding of `deg11 H ℓ`. -/
lemma deg11_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    deg11 H ℓ = (@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ ¬ IsDefectiveBlock H ℓ i)
      (Classical.decPred _) Finset.univ).sup (deg11Block H ℓ) := rfl

/-- Characterization of `deg11 H ℓ ≤ B`. -/
lemma deg11_le_iff {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ B : ℕ} :
    deg11 H ℓ ≤ B ↔ ∀ i : Fin (3 ^ ℓ), ¬ IsDefectiveBlock H ℓ i → deg11Block H ℓ i ≤ B := by
  simp [deg11, Finset.sup_le_iff]

/-- Global level-`ℓ` parameter `d_g^{(1,2)} = max_{ℋ_i non-defective} d_g^{(1,2)}(ℋ_i)`. -/
noncomputable def deg12 (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  (@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ ¬ IsDefectiveBlock H ℓ i)
    (Classical.decPred _) Finset.univ).sup (deg12Block H ℓ)

/-- Definitional unfolding of `deg12 H ℓ`. -/
lemma deg12_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    deg12 H ℓ = (@Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ ¬ IsDefectiveBlock H ℓ i)
      (Classical.decPred _) Finset.univ).sup (deg12Block H ℓ) := rfl

/-- Characterization of `deg12 H ℓ ≤ B`. -/
lemma deg12_le_iff {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ B : ℕ} :
    deg12 H ℓ ≤ B ↔ ∀ i : Fin (3 ^ ℓ), ¬ IsDefectiveBlock H ℓ i → deg12Block H ℓ i ≤ B := by
  simp [deg12, Finset.sup_le_iff]

/-- Global level-`ℓ` parameter
`d_g^{(2,1)} = max_{(ℋ_{i₁}, ℋ_{i₂}) non-defective} d_g^{(2,1)}(ℋ_{i₁}, ℋ_{i₂})`. -/
noncomputable def deg21 (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  (@Finset.filter _
    (fun p : Fin (3 ^ ℓ) × Fin (3 ^ ℓ) ↦ p.1 ≠ p.2 ∧ ¬ IsDefectivePair H ℓ p.1 p.2)
    (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)).sup (fun p ↦ deg21Pair H ℓ p.1 p.2)

/-- Definitional unfolding of `deg21 H ℓ`. -/
lemma deg21_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    deg21 H ℓ = (@Finset.filter _
      (fun p : Fin (3 ^ ℓ) × Fin (3 ^ ℓ) ↦ p.1 ≠ p.2 ∧ ¬ IsDefectivePair H ℓ p.1 p.2)
      (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)).sup
        (fun p ↦ deg21Pair H ℓ p.1 p.2) := rfl

/-- Characterization of `deg21 H ℓ ≤ B`. -/
lemma deg21_le_iff {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ B : ℕ} :
    deg21 H ℓ ≤ B ↔ ∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ → ¬ IsDefectivePair H ℓ i₁ i₂ →
      deg21Pair H ℓ i₁ i₂ ≤ B := by
  simp [deg21, Finset.sup_le_iff]

/-- **Deterministic crossing-edge upper bound** (`Appendix B`): at every level `ℓ`,
`|E_g| ≤ (g - 1).choose 2 * ν_g^1 + (g - 2) * ν_g^2 + M` where `g = 3 ^ ℓ` and `M = #H.edges`. -/
theorem card_levelHypergraph_edges_le (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    #(levelHypergraph H ℓ).edges ≤
      (3 ^ ℓ - 1).choose 2 * nu1 H ℓ + (3 ^ ℓ - 2) * nu2 H ℓ + #H.edges := by
  let defBlocks : Finset (Fin (3 ^ ℓ)) :=
    @Finset.filter _ (fun i : Fin (3 ^ ℓ) ↦ IsDefectiveBlock H ℓ i)
      (Classical.decPred _) Finset.univ
  let defPairs : Finset (Finset (Fin (3 ^ ℓ))) :=
    @Finset.filter _ (fun P : Finset (Fin (3 ^ ℓ)) ↦
      ∃ i j, P = {i, j} ∧ IsDefectivePair H ℓ i j ∧
        ¬ IsDefectiveBlock H ℓ i ∧ ¬ IsDefectiveBlock H ℓ j)
      (Classical.decPred _) (Finset.univ.powersetCard 2)
  let F1 : Finset (Finset (Fin (3 ^ ℓ))) :=
    @Finset.filter _ (fun f ↦ ∃ i ∈ defBlocks, i ∈ f)
      (Classical.decPred _) (levelHypergraph H ℓ).edges
  let F2 : Finset (Finset (Fin (3 ^ ℓ))) :=
    @Finset.filter _ (fun f ↦ ∃ P ∈ defPairs, P ⊆ f)
      (Classical.decPred _) ((levelHypergraph H ℓ).edges \ F1)
  let F3 : Finset (Finset (Fin (3 ^ ℓ))) :=
    ((levelHypergraph H ℓ).edges \ F1) \ F2
  have hpart : #(levelHypergraph H ℓ).edges ≤ #F1 + #F2 + #F3 := by
    have h1 : #(levelHypergraph H ℓ).edges ≤ #F1 + #((levelHypergraph H ℓ).edges \ F1) := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      exact Finset.card_le_card fun f hf ↦ by
        by_cases hf1 : f ∈ F1
        · exact Finset.mem_union_left _ hf1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hf1⟩)
    have h2 : #((levelHypergraph H ℓ).edges \ F1) ≤ #F2 + #F3 := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      exact Finset.card_le_card fun f hf ↦ by
        by_cases hf2 : f ∈ F2
        · exact Finset.mem_union_left _ hf2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hf2⟩)
    omega
  have hF1 : #F1 ≤ (3 ^ ℓ - 1).choose 2 * nu1 H ℓ := by
    have hsub : F1 ⊆ defBlocks.biUnion fun i ↦
        ((Finset.univ.erase i).powersetCard 2).image (insert i) := by
      intro f hf
      obtain ⟨hfE, i, hiDef, hif⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hf
      have hfcard : #f = 3 := (mem_levelHypergraph_edges_iff.mp hfE).1
      refine Finset.mem_biUnion.mpr ⟨i, hiDef, Finset.mem_image.mpr ⟨f.erase i, ?_, ?_⟩⟩
      · refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem hif, hfcard]
      · exact Finset.insert_erase hif
    have hstep1 : #F1 ≤ ∑ i ∈ defBlocks,
        #(((Finset.univ.erase i).powersetCard 2).image (insert i)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hstep2 : ∑ i ∈ defBlocks, #(((Finset.univ.erase i).powersetCard 2).image (insert i)) ≤
        ∑ _i ∈ defBlocks, (3 ^ ℓ - 1).choose 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hstep3 : ∑ _i ∈ defBlocks, (3 ^ ℓ - 1).choose 2 = (3 ^ ℓ - 1).choose 2 * nu1 H ℓ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    exact (hstep1.trans hstep2).trans_eq hstep3
  have hF2 : #F2 ≤ (3 ^ ℓ - 2) * nu2 H ℓ := by
    have hsub : F2 ⊆ defPairs.biUnion fun P ↦
        (Finset.univ \ P).image (fun k ↦ insert k P) := by
      intro f hf
      obtain ⟨hfE1, P, hPDef, hPf⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hf
      have hfE : f ∈ (levelHypergraph H ℓ).edges := (Finset.mem_sdiff.mp hfE1).1
      have hfcard : #f = 3 := (mem_levelHypergraph_edges_iff.mp hfE).1
      have hPcard : #P = 2 :=
        (Finset.mem_powersetCard.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hPDef).1).2
      have hdiff_card : #(f \ P) = 1 := by
        rw [Finset.card_sdiff_of_subset hPf, hfcard, hPcard]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff_card
      have hk_mem : k ∈ f \ P := hk ▸ Finset.mem_singleton_self k
      have hkP : k ∉ P := (Finset.mem_sdiff.mp hk_mem).2
      refine Finset.mem_biUnion.mpr ⟨P, hPDef, Finset.mem_image.mpr ⟨k, ?_, ?_⟩⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkP⟩
      · have hup : P ∪ (f \ P) = f := Finset.union_sdiff_of_subset hPf
        rw [← hup, hk, Finset.union_comm, Finset.singleton_union]
    have hstep1 : #F2 ≤ ∑ P ∈ defPairs, #((Finset.univ \ P).image (fun k ↦ insert k P)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hstep2 : ∑ P ∈ defPairs, #((Finset.univ \ P).image (fun k ↦ insert k P)) ≤
        ∑ _P ∈ defPairs, (3 ^ ℓ - 2) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hPcard : #P = 2 :=
        (Finset.mem_powersetCard.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hP).1).2
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ,
        Fintype.card_fin, hPcard]
    have hstep3 : ∑ _P ∈ defPairs, (3 ^ ℓ - 2) = (3 ^ ℓ - 2) * nu2 H ℓ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    exact (hstep1.trans hstep2).trans_eq hstep3
  have hF3 : #F3 ≤ #H.edges := by
    have hsub : F3 ⊆ H.edges.image (fun e ↦ e.image (blockOf L ℓ)) := by
      intro f hf
      have hf12 : f ∈ (levelHypergraph H ℓ).edges \ F1 ∧ f ∉ F2 := Finset.mem_sdiff.mp hf
      have hfE : f ∈ (levelHypergraph H ℓ).edges := (Finset.mem_sdiff.mp hf12.1).1
      have hnot1 : f ∉ F1 := (Finset.mem_sdiff.mp hf12.1).2
      have hnot2 : f ∉ F2 := hf12.2
      obtain ⟨hfcard, e, heH, hef⟩ := mem_levelHypergraph_edges_iff.mp hfE
      let B : Finset (Fin (3 ^ ℓ)) := e.image (blockOf L ℓ)
      have hBf : B ⊆ f := by
        intro b hb
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨b', hb'f, hvb'⟩ := Finset.mem_biUnion.mp (hef hve)
        rwa [← mem_blockSet_iff.mp hvb'] at hb'f
      have heB : e ⊆ B.biUnion (blockSet L ℓ) := by
        intro v hve
        exact Finset.mem_biUnion.mpr ⟨blockOf L ℓ v, Finset.mem_image_of_mem _ hve,
          mem_blockSet_self L ℓ v⟩
      have hBcard_le : #B ≤ 3 := (Finset.card_le_card hBf).trans_eq hfcard
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; decide)
      have hBcard_pos : 0 < #B := Finset.card_pos.mpr (he_ne.image _)
      have hBcard_eq : #B = 3 := by
        by_contra hne3
        have h12 : #B = 1 ∨ #B = 2 := by omega
        rcases h12 with h1 | h2
        · obtain ⟨i, hiB⟩ := Finset.card_eq_one.mp h1
          have hiDef : IsDefectiveBlock H ℓ i := by
            refine ⟨e, heH, ?_⟩
            simpa [hiB] using heB
          have hif : i ∈ f := hBf (hiB ▸ Finset.mem_singleton_self i)
          exact hnot1 ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hfE, i,
            (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ i, hiDef⟩, hif⟩)
        · obtain ⟨i, j, hij, hijB⟩ := Finset.card_eq_two.mp h2
          have hi_nd : ¬ IsDefectiveBlock H ℓ i := fun hiDef ↦
            hnot1 ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hfE, i,
              (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ i, hiDef⟩,
              hBf (hijB ▸ Finset.mem_insert_self i {j})⟩)
          have hj_nd : ¬ IsDefectiveBlock H ℓ j := fun hjDef ↦
            hnot1 ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hfE, j,
              (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ j, hjDef⟩,
              hBf (hijB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩)
          have hijDef : IsDefectivePair H ℓ i j := by
            refine ⟨e, heH, ?_⟩
            simpa [hijB] using heB
          have hBmem : B ∈ defPairs := (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, h2⟩,
              i, j, hijB, hijDef, hi_nd, hj_nd⟩
          exact hnot2 ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hf12.1, B, hBmem, hBf⟩)
      have hBeq : B = f := Finset.eq_of_subset_of_card_le hBf (by rw [hBcard_eq, hfcard])
      exact Finset.mem_image.mpr ⟨e, heH, hBeq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Real-valued corollary of `card_levelHypergraph_edges_le`:
`#(levelHypergraph H ℓ).edges ≤ (3 ^ ℓ) ^ 2 / 2 * ν_g^1 + 3 ^ ℓ * ν_g^2 + #H.edges`. -/
theorem card_levelHypergraph_edges_le_real (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    (#(levelHypergraph H ℓ).edges : ℝ) ≤
      ((3 ^ ℓ : ℝ) ^ 2 / 2) * (nu1 H ℓ : ℝ) + (3 ^ ℓ : ℝ) * (nu2 H ℓ : ℝ) + (#H.edges : ℝ) := by
  have hnat : (#(levelHypergraph H ℓ).edges : ℝ) ≤
      (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * (nu1 H ℓ : ℝ) +
        (((3 ^ ℓ - 2 : ℕ) : ℝ)) * (nu2 H ℓ : ℝ) + (#H.edges : ℝ) := by
    exact_mod_cast card_levelHypergraph_edges_le H ℓ
  have h1 : (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤ (3 ^ ℓ : ℝ) ^ 2 / 2 := by
    have h2 : 2 * (3 ^ ℓ - 1).choose 2 ≤ 3 ^ ℓ * 3 ^ ℓ := by
      have hch := Nat.choose_two_right (3 ^ ℓ - 1)
      have hle : (3 ^ ℓ - 1) * (3 ^ ℓ - 1 - 1) ≤ 3 ^ ℓ * 3 ^ ℓ :=
        Nat.mul_le_mul (Nat.sub_le (3 ^ ℓ) 1)
          ((Nat.sub_le (3 ^ ℓ - 1) 1).trans (Nat.sub_le (3 ^ ℓ) 1))
      omega
    have h2r : (2 : ℝ) * (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤ (3 ^ ℓ : ℝ) ^ 2 := by
      have h2r' : (2 : ℝ) * (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤ (3 ^ ℓ : ℝ) * (3 ^ ℓ : ℝ) := by
        exact_mod_cast h2
      linarith [sq (3 ^ ℓ : ℝ)]
    linarith
  have h2 : (((3 ^ ℓ - 2 : ℕ) : ℝ)) ≤ (3 ^ ℓ : ℝ) := by
    exact_mod_cast Nat.sub_le (3 ^ ℓ) 2
  calc (#(levelHypergraph H ℓ).edges : ℝ)
      ≤ (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * (nu1 H ℓ : ℝ) +
          (((3 ^ ℓ - 2 : ℕ) : ℝ)) * (nu2 H ℓ : ℝ) + (#H.edges : ℝ) := hnat
    _ ≤ ((3 ^ ℓ : ℝ) ^ 2 / 2) * (nu1 H ℓ : ℝ) + (3 ^ ℓ : ℝ) * (nu2 H ℓ : ℝ) + (#H.edges : ℝ) := by
        gcongr

end LevelParameters

/-! ### 3. Typical hypergraph sets (`Definition 1`) and non-vacuity witnesses -/

section TypicalSet

variable {L : ℕ}

/-- Initial recursion level `ℓ_min = ⌈log_3 (mBar ^ (1/3))⌉₊`. -/
noncomputable def minLevel (mBar : ℝ) : ℕ :=
  ⌈Real.logb 3 (mBar ^ ((1 : ℝ) / 3))⌉₊

/-- Definitional unfolding of `minLevel mBar`. -/
lemma minLevel_def (mBar : ℝ) :
    minLevel mBar = ⌈Real.logb 3 (mBar ^ ((1 : ℝ) / 3))⌉₊ := rfl

/-- When `0 < mBar`, `mBar ^ (1/3) ≤ 3 ^ (minLevel mBar)`. -/
lemma rpow_one_third_le_three_pow_minLevel {mBar : ℝ} (hm : 0 < mBar) :
    mBar ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ minLevel mBar := by
  have hceil : Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) ≤ (minLevel mBar : ℝ) := Nat.le_ceil _
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (mBar ^ ((1 : ℝ) / 3)) ≤ (minLevel mBar : ℝ) * Real.log 3 := by
    rw [Real.logb] at hceil
    exact (div_le_iff₀ hlog3).mp hceil
  have hrpos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm _
  calc mBar ^ ((1 : ℝ) / 3)
      = Real.exp (Real.log (mBar ^ ((1 : ℝ) / 3))) := (Real.exp_log hrpos).symm
    _ ≤ Real.exp ((minLevel mBar : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hlog_le
    _ = (3 : ℝ) ^ minLevel mBar := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]

/-- When `1 ≤ mBar`, `(3 : ℝ) ^ minLevel mBar < 3 * mBar ^ (1/3)`. -/
lemma three_pow_minLevel_lt {mBar : ℝ} (hm : 1 ≤ mBar) :
    (3 : ℝ) ^ minLevel mBar < 3 * mBar ^ ((1 : ℝ) / 3) := by
  have hm_pos : 0 < mBar := by linarith
  have hr_ge : 1 ≤ mBar ^ ((1 : ℝ) / 3) := Real.one_le_rpow hm (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogb_nn : 0 ≤ Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) :=
    div_nonneg (Real.log_nonneg hr_ge) hlog3.le
  have hceil : (minLevel mBar : ℝ) < Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) + 1 :=
    Nat.ceil_lt_add_one hlogb_nn
  have hlog_lt :
      (minLevel mBar : ℝ) * Real.log 3 < Real.log (mBar ^ ((1 : ℝ) / 3)) + Real.log 3 := by
    rw [Real.logb] at hceil
    have hmul : (minLevel mBar : ℝ) * Real.log 3 <
        (Real.log (mBar ^ ((1 : ℝ) / 3)) / Real.log 3 + 1) * Real.log 3 :=
      mul_lt_mul_of_pos_right hceil hlog3
    have hdiv : (Real.log (mBar ^ ((1 : ℝ) / 3)) / Real.log 3 + 1) * Real.log 3 =
        Real.log (mBar ^ ((1 : ℝ) / 3)) + Real.log 3 := by
      field_simp [hlog3.ne']
    linarith
  have hrpos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  calc (3 : ℝ) ^ minLevel mBar
      = Real.exp ((minLevel mBar : ℝ) * Real.log 3) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
    _ < Real.exp (Real.log (mBar ^ ((1 : ℝ) / 3)) + Real.log 3) :=
          Real.exp_lt_exp.mpr hlog_lt
    _ = Real.exp (Real.log (mBar ^ ((1 : ℝ) / 3))) * Real.exp (Real.log 3) :=
          Real.exp_add _ _
    _ = 3 * mBar ^ ((1 : ℝ) / 3) := by
          rw [Real.exp_log hrpos, Real.exp_log (by norm_num), mul_comm]

/-- Level-hyperedge threshold `E_max` from Definition 1 (`eq:eg`): `12 * mBar` when `θ > 2/3`
and `2 * mBar * (log mBar) ^ 2` when `θ ≤ 2/3`. -/
noncomputable def eMax (θ mBar : ℝ) : ℝ :=
  if θ > (2 : ℝ) / 3 then 12 * mBar else 2 * mBar * (Real.log mBar) ^ 2

/-- Definitional unfolding of `eMax θ mBar`. -/
lemma eMax_def (θ mBar : ℝ) :
    eMax θ mBar = if θ > (2 : ℝ) / 3 then 12 * mBar else 2 * mBar * (Real.log mBar) ^ 2 := rfl

/-- `eMax θ mBar` is nonnegative whenever `0 ≤ mBar`. -/
lemma eMax_nonneg {θ mBar : ℝ} (hm : 0 ≤ mBar) : 0 ≤ eMax θ mBar := by
  rw [eMax_def]
  split_ifs <;> positivity

/-- Defective-block threshold `ν_max^1` from Definition 1 (`eq:v1`): `3 * mBar / g ^ 2` when
`θ > 2/3` and `3 * mBar ^ (1/3)` when `θ ≤ 2/3`, where `g = 3 ^ ℓ`. -/
noncomputable def nu1Max (θ mBar : ℝ) (ℓ : ℕ) : ℝ :=
  if θ > (2 : ℝ) / 3 then 3 * mBar / ((3 : ℝ) ^ ℓ) ^ 2 else 3 * mBar ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `nu1Max θ mBar ℓ`. -/
lemma nu1Max_def (θ mBar : ℝ) (ℓ : ℕ) :
    nu1Max θ mBar ℓ =
      if θ > (2 : ℝ) / 3 then 3 * mBar / ((3 : ℝ) ^ ℓ) ^ 2 else 3 * mBar ^ ((1 : ℝ) / 3) := rfl

/-- `nu1Max θ mBar ℓ` is nonnegative whenever `0 ≤ mBar`. -/
lemma nu1Max_nonneg {θ mBar : ℝ} (hm : 0 ≤ mBar) (ℓ : ℕ) : 0 ≤ nu1Max θ mBar ℓ := by
  rw [nu1Max_def]
  split_ifs
  · positivity
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hm _)

/-- Defective-pair threshold `ν_max^2` from Definition 1 (`eq:v2`): `9 * mBar / g` when
`θ > 2/3` and `9 * mBar ^ (2/3)` when `θ ≤ 2/3`, where `g = 3 ^ ℓ`. -/
noncomputable def nu2Max (θ mBar : ℝ) (ℓ : ℕ) : ℝ :=
  if θ > (2 : ℝ) / 3 then 9 * mBar / (3 : ℝ) ^ ℓ else 9 * mBar ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `nu2Max θ mBar ℓ`. -/
lemma nu2Max_def (θ mBar : ℝ) (ℓ : ℕ) :
    nu2Max θ mBar ℓ =
      if θ > (2 : ℝ) / 3 then 9 * mBar / (3 : ℝ) ^ ℓ else 9 * mBar ^ ((2 : ℝ) / 3) := rfl

/-- `nu2Max θ mBar ℓ` is nonnegative whenever `0 ≤ mBar`. -/
lemma nu2Max_nonneg {θ mBar : ℝ} (hm : 0 ≤ mBar) (ℓ : ℕ) : 0 ≤ nu2Max θ mBar ℓ := by
  rw [nu2Max_def]
  split_ifs
  · positivity
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hm _)

/-- Degree threshold `d_max^{(1,1)} = 18 * mBar ^ (1/3)` from Definition 1 (`eq:d11`). -/
noncomputable def d11Max (mBar : ℝ) : ℝ :=
  18 * mBar ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `d11Max mBar`. -/
lemma d11Max_def (mBar : ℝ) : d11Max mBar = 18 * mBar ^ ((1 : ℝ) / 3) := rfl

/-- `d11Max mBar` is nonnegative whenever `0 ≤ mBar`. -/
lemma d11Max_nonneg {mBar : ℝ} (hm : 0 ≤ mBar) : 0 ≤ d11Max mBar :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg hm _)

/-- Degree threshold `d_max^{(1,2)} = 9 * mBar ^ (2/3)` from Definition 1 (`eq:d12`). -/
noncomputable def d12Max (mBar : ℝ) : ℝ :=
  9 * mBar ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `d12Max mBar`. -/
lemma d12Max_def (mBar : ℝ) : d12Max mBar = 9 * mBar ^ ((2 : ℝ) / 3) := rfl

/-- `d12Max mBar` is nonnegative whenever `0 ≤ mBar`. -/
lemma d12Max_nonneg {mBar : ℝ} (hm : 0 ≤ mBar) : 0 ≤ d12Max mBar :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg hm _)

/-- Degree threshold `d_max^{(2,1)} = 18 * mBar ^ (1/3)` from Definition 1 (`eq:d21`). -/
noncomputable def d21Max (mBar : ℝ) : ℝ :=
  18 * mBar ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `d21Max mBar`. -/
lemma d21Max_def (mBar : ℝ) : d21Max mBar = 18 * mBar ^ ((1 : ℝ) / 3) := rfl

/-- `d21Max mBar` is nonnegative whenever `0 ≤ mBar`. -/
lemma d21Max_nonneg {mBar : ℝ} (hm : 0 ≤ mBar) : 0 ≤ d21Max mBar :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg hm _)

/-- Condition (ii) of Definition 1 (`eq:definition-typical-set`): across every level
`ℓ ∈ {minLevel mBar, ..., L}`, the six structural quantities `|E_g|`, `ν_g^1`, `ν_g^2`,
`d_g^{(1,1)}`, `d_g^{(1,2)}`, `d_g^{(2,1)}` satisfy the regime bounds. -/
def IsTypicalLevelBounds (θ mBar : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) : Prop :=
  ∀ ℓ : ℕ, minLevel mBar ≤ ℓ → ℓ ≤ L →
    (#(levelHypergraph H ℓ).edges : ℝ) ≤ eMax θ mBar ∧
    (nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ ∧
    (nu2 H ℓ : ℝ) ≤ nu2Max θ mBar ℓ ∧
    (deg11 H ℓ : ℝ) ≤ d11Max mBar ∧
    (deg12 H ℓ : ℝ) ≤ d12Max mBar ∧
    (deg21 H ℓ : ℝ) ≤ d21Max mBar

/-- Definitional unfolding of `IsTypicalLevelBounds θ mBar H`. -/
lemma IsTypicalLevelBounds_def (θ mBar : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    IsTypicalLevelBounds θ mBar H ↔
      ∀ ℓ : ℕ, minLevel mBar ≤ ℓ → ℓ ≤ L →
        (#(levelHypergraph H ℓ).edges : ℝ) ≤ eMax θ mBar ∧
        (nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ ∧
        (nu2 H ℓ : ℝ) ≤ nu2Max θ mBar ℓ ∧
        (deg11 H ℓ : ℝ) ≤ d11Max mBar ∧
        (deg12 H ℓ : ℝ) ≤ d12Max mBar ∧
        (deg21 H ℓ : ℝ) ≤ d21Max mBar := Iff.rfl

/-- **Definition 1 (`eq:definition-typical-set`, `𝒯(ε)`)**: a `3`-uniform hypergraph `H` on
`Fin (3 ^ L)` is `(θ, mBar, ε)`-typical if `(1 - ε) * mBar ≤ #H.edges ≤ (1 + ε) * mBar` and
Condition (ii) (`IsTypicalLevelBounds θ mBar H`) holds across all levels `minLevel mBar ≤ ℓ ≤ L`. -/
def IsTypical (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) : Prop :=
  ((1 - ε) * mBar ≤ (#H.edges : ℝ) ∧ (#H.edges : ℝ) ≤ (1 + ε) * mBar) ∧
    IsTypicalLevelBounds θ mBar H

/-- Definitional unfolding of `IsTypical θ mBar ε H`. -/
lemma IsTypical_def (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    IsTypical θ mBar ε H ↔
      ((1 - ε) * mBar ≤ (#H.edges : ℝ) ∧ (#H.edges : ℝ) ≤ (1 + ε) * mBar) ∧
        IsTypicalLevelBounds θ mBar H := Iff.rfl

/-- One-sided upper-typical predicate used for general-`n` dummy-vertex padding, requiring
`#H.edges ≤ (1 + ε) * mBar` together with `IsTypicalLevelBounds θ mBar H`. -/
def IsUpperTypical (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) : Prop :=
  (#H.edges : ℝ) ≤ (1 + ε) * mBar ∧ IsTypicalLevelBounds θ mBar H

/-- Definitional unfolding of `IsUpperTypical θ mBar ε H`. -/
lemma IsUpperTypical_def (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    IsUpperTypical θ mBar ε H ↔
      (#H.edges : ℝ) ≤ (1 + ε) * mBar ∧ IsTypicalLevelBounds θ mBar H := Iff.rfl

/-- Every `IsTypical` hypergraph satisfies `IsUpperTypical`. -/
lemma IsTypical.isUpperTypical {θ mBar ε : ℝ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (h : IsTypical θ mBar ε H) : IsUpperTypical θ mBar ε H :=
  ⟨h.1.2, h.2⟩

private lemma level_one_deg_le (H : UniformHypergraph 3 (Fin (3 ^ 1))) {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    deg11 H ℓ ≤ 18 ∧ deg12 H ℓ ≤ 9 ∧ deg21 H ℓ ≤ 18 := by
  have hpow : 3 ^ ℓ ≤ 3 := (Nat.pow_le_pow_right (by decide) hℓ).trans_eq (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [deg11_le_iff]
    intro i _
    exact (deg11Block_le_card_erase H ℓ i).trans
      ((Finset.card_le_univ _).trans_eq (by simp) |>.trans (hpow.trans (by decide)))
  · rw [deg12_le_iff]
    intro i _
    refine (deg12Block_le_card_powerset H ℓ i).trans ?_
    rw [Finset.card_powersetCard]
    have hcard : #(Finset.univ.erase i) ≤ 3 :=
      ((Finset.card_le_univ _).trans_eq (by simp)).trans hpow
    exact (Nat.choose_le_choose 2 hcard).trans (by decide)
  · rw [deg21_le_iff]
    intro i₁ i₂ _ _
    exact (deg21Pair_le_card_erase H ℓ i₁ i₂).trans
      ((Finset.card_le_univ _).trans_eq (by simp) |>.trans (hpow.trans (by decide)))

/-- **Non-vacuity witness (`θ > 2/3` regime)**: the complete `3`-uniform hypergraph on `3 ^ 1`
vertices is non-empty (`#H.edges = 1`) and satisfies `IsTypical (3 / 4) 1 0`. -/
theorem exists_nontrivial_isTypical_witness_gt_two_thirds :
    ∃ H : UniformHypergraph 3 (Fin (3 ^ 1)),
      0 < #H.edges ∧ IsTypical ((3 : ℝ) / 4) 1 0 H := by
  let H : UniformHypergraph 3 (Fin (3 ^ 1)) := TauCeti.UniformHypergraph.complete 3 (Fin (3 ^ 1))
  have hcard : #H.edges = 1 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  refine ⟨H, by omega, ?_, ?_⟩
  · simp [hcard]
  · intro ℓ _ hℓ1
    have hgt : (3 : ℝ) / 4 > (2 : ℝ) / 3 := by norm_num
    obtain ⟨hd11, hd12, hd21⟩ := level_one_deg_le H hℓ1
    have hd11' : (deg11 H ℓ : ℝ) ≤ d11Max 1 := by
      simp only [d11Max_def, Real.one_rpow, mul_one]; exact_mod_cast hd11
    have hd12' : (deg12 H ℓ : ℝ) ≤ d12Max 1 := by
      simp only [d12Max_def, Real.one_rpow, mul_one]; exact_mod_cast hd12
    have hd21' : (deg21 H ℓ : ℝ) ≤ d21Max 1 := by
      simp only [d21Max_def, Real.one_rpow, mul_one]; exact_mod_cast hd21
    have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hℓ_cases with rfl | rfl
    · have hE0 : #(levelHypergraph H 0).edges = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun f hf ↦ ?_)
        have hfcard := (levelHypergraph H 0).edge_card f hf
        have hle := Finset.card_le_univ f
        rw [Fintype.card_fin] at hle
        omega
      have hnu1 : nu1 H 0 ≤ 1 := (nu1_le_three_pow H 0).trans_eq (by decide)
      have hnu2 : nu2 H 0 = 0 := by
        have hle := nu2_le_choose_two H 0
        rw [pow_zero] at hle
        exact Nat.eq_zero_of_le_zero hle
      refine ⟨?_, ?_, ?_, hd11', hd12', hd21'⟩
      · simp [eMax_def, hgt, hE0]
      · simp only [nu1Max_def, hgt, ↓reduceIte, pow_zero, mul_one, one_pow, div_one]
        exact_mod_cast hnu1.trans (by decide : 1 ≤ 3)
      · simp [nu2Max_def, hgt, hnu2]
    · have hnu1 : nu1 H 1 = 0 := by
        refine nu1_eq_zero_of_forall_not fun i ⟨e, heH, hesub⟩ ↦ ?_
        have hecard : #e = 3 := H.edge_card e heH
        have hle : #e ≤ 1 :=
          (Finset.card_le_card hesub).trans_eq (by rw [blockSet_self, Finset.card_singleton])
        omega
      have hnu2 : nu2 H 1 = 0 := by
        refine nu2_eq_zero_of_forall_not fun i j ⟨e, heH, hesub⟩ ↦ ?_
        have hecard : #e = 3 := H.edge_card e heH
        have hle := (Finset.card_le_card hesub).trans (Finset.card_union_le _ _)
        rw [blockSet_self, blockSet_self, Finset.card_singleton, Finset.card_singleton] at hle
        omega
      refine ⟨?_, ?_, ?_, hd11', hd12', hd21'⟩
      · simp [eMax_def, hgt, hcard]
      · simp only [nu1Max_def, hgt, ↓reduceIte, hnu1, CharP.cast_eq_zero]
        positivity
      · simp only [nu2Max_def, hgt, ↓reduceIte, pow_one, mul_one]
        rw [hnu2]
        norm_num

/-- **Non-vacuity witness (`θ ≤ 2/3` regime)**: the complete `3`-uniform hypergraph on `3 ^ 2`
vertices is non-empty (`#H.edges = 84`) and satisfies `IsTypical (1 / 2) 84 0`. -/
theorem exists_nontrivial_isTypical_witness_le_two_thirds :
    ∃ H : UniformHypergraph 3 (Fin (3 ^ 2)),
      0 < #H.edges ∧ IsTypical ((1 : ℝ) / 2) 84 0 H := by
  let H : UniformHypergraph 3 (Fin (3 ^ 2)) := TauCeti.UniformHypergraph.complete 3 (Fin (3 ^ 2))
  have hcard : #H.edges = 84 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hle : ¬ ((1 : ℝ) / 2 > (2 : ℝ) / 3) := by norm_num
  have hrpow1 : (1 : ℝ) ≤ (84 : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
      _ ≤ (84 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3_eq : (3 : ℝ) = (27 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hrpow3 : (3 : ℝ) ≤ (84 : ℝ) ^ ((1 : ℝ) / 3) :=
    h3_eq.trans_le (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
  have h4_eq : (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrpow23 : (4 : ℝ) ≤ (84 : ℝ) ^ ((2 : ℝ) / 3) :=
    h4_eq.trans_le (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
  have hlog : (1 : ℝ) ≤ Real.log 84 := by
    have hexp : Real.exp 1 ≤ 84 := Real.exp_one_lt_three.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  refine ⟨H, by omega, ?_, ?_⟩
  · simp [hcard]
  · intro ℓ _ hℓ2
    have hpow : 3 ^ ℓ ≤ 9 := (Nat.pow_le_pow_right (by decide) hℓ2).trans_eq (by decide)
    have hE : #(levelHypergraph H ℓ).edges ≤ 84 := by
      have hsub : (levelHypergraph H ℓ).edges ⊆ Finset.univ.powersetCard 3 := fun f hf ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ f, (levelHypergraph H ℓ).edge_card f hf⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact (Nat.choose_le_choose 3 hpow).trans_eq (by decide)
    have hnu1 : nu1 H ℓ ≤ 9 := (nu1_le_three_pow H ℓ).trans hpow
    have hnu2 : nu2 H ℓ ≤ 36 :=
      (nu2_le_choose_two H ℓ).trans ((Nat.choose_le_choose 2 hpow).trans_eq (by decide))
    have hd11 : deg11 H ℓ ≤ 18 := by
      rw [deg11_le_iff]
      intro i _
      exact (deg11Block_le_card_erase H ℓ i).trans
        (((Finset.card_le_univ _).trans_eq (by simp)).trans (hpow.trans (by decide)))
    have hd12 : deg12 H ℓ ≤ 36 := by
      rw [deg12_le_iff]
      intro i _
      refine (deg12Block_le_card_powerset H ℓ i).trans ?_
      rw [Finset.card_powersetCard]
      have hsub : #(Finset.univ.erase i) ≤ 9 :=
        ((Finset.card_le_univ _).trans_eq (by simp)).trans hpow
      exact (Nat.choose_le_choose 2 hsub).trans (by decide)
    have hd21 : deg21 H ℓ ≤ 18 := by
      rw [deg21_le_iff]
      intro i₁ i₂ _ _
      exact (deg21Pair_le_card_erase H ℓ i₁ i₂).trans
        (((Finset.card_le_univ _).trans_eq (by simp)).trans (hpow.trans (by decide)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [eMax_def, hle, ↓reduceIte]
      have hlogsq : (1 : ℝ) ≤ (Real.log 84) ^ 2 := by nlinarith
      calc (#(levelHypergraph H ℓ).edges : ℝ) ≤ 84 := by exact_mod_cast hE
        _ ≤ 2 * 84 * (Real.log 84) ^ 2 := by nlinarith
    · simp only [nu1Max_def, hle, ↓reduceIte]
      calc (nu1 H ℓ : ℝ) ≤ 9 := by exact_mod_cast hnu1
        _ ≤ 3 * (84 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    · simp only [nu2Max_def, hle, ↓reduceIte]
      calc (nu2 H ℓ : ℝ) ≤ 36 := by exact_mod_cast hnu2
        _ ≤ 9 * (84 : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    · rw [d11Max_def]
      calc (deg11 H ℓ : ℝ) ≤ 18 := by exact_mod_cast hd11
        _ ≤ 18 * (84 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    · rw [d12Max_def]
      calc (deg12 H ℓ : ℝ) ≤ 36 := by exact_mod_cast hd12
        _ ≤ 9 * (84 : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    · rw [d21Max_def]
      calc (deg21 H ℓ : ℝ) ≤ 18 := by exact_mod_cast hd21
        _ ≤ 18 * (84 : ℝ) ^ ((1 : ℝ) / 3) := by linarith

end TypicalSet

end Papers.arxiv_2605_09970
