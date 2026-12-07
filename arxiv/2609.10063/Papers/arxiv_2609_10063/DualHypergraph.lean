module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aksel Eruysal, S. Kaan Gürbüzer,
   "Asymptotic Bounds for Irredundant Covers of Square Grids by 2 x 2 Cards", arXiv:2609.10063
   (v2), https://arxiv.org/abs/2609.10063v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10063.Defs
public import PaperLib.Combinatorics.Hypergraph.MinimalTransversal

/-!
# Dual Board Hypergraph Formulation (`F(m) = Υ(ℋ_m)`)

This module formalizes the dual board hypergraph reformulation introduced in Section 1 of Aksel
Eruysal and S. Kaan Gürbüzer, *"Asymptotic Bounds for Irredundant Covers of Square Grids by
`2 × 2` Cards"* (`arXiv:2609.10063v2`), under standard Lean axioms. Taking the card positions
`𝒞_m` as vertices and the sets `E_x = {C ∈ 𝒞_m : x ∈ C}` (`x ∈ G_m`) as hyperedges defines the
dual board hypergraph `ℋ_m : Hypergraph (allCards m)`, under which covers correspond to
transversals (`Hypergraph.IsVertexCover`), irredundant covers correspond to minimal transversals
(`Hypergraph.IsMinimalVertexCover`), and `F(m)` equals the maximum minimal transversal cardinality
`Υ(ℋ_m)`.

## Main declarations

- `Papers.arxiv_2609_10063.dualBoardEdge`,
  `Papers.arxiv_2609_10063.dualBoardHypergraph`: the dual board hypergraph `ℋ_m` on `allCards m`.
- `Papers.arxiv_2609_10063.covers_iff_isVertexCover`: equivalence between covering `G_m` and
  `Hypergraph.IsVertexCover`.
- `Papers.arxiv_2609_10063.isIrredundantCover_iff_isMinimalVertexCover`: equivalence between
  `IsIrredundantCover` and `Hypergraph.IsMinimalVertexCover` for `m ≥ 2`.
- `Papers.arxiv_2609_10063.maxIrredundantCard_eq_sup_minimalVertexCoversFinset`: identity
  `F(m) = Υ(ℋ_m)` for `m ≥ 2`.

## Source correspondence

- `\label{sec:Intro}` (`arXiv:2609.10063v2`, lines 103–125): `dualBoardEdge`,
  `dualBoardHypergraph`, `covers_iff_isVertexCover`,
  `isIrredundantCover_iff_isMinimalVertexCover`,
  `maxIrredundantCard_eq_sup_minimalVertexCoversFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-- Hyperedge `E_x = {C ∈ 𝒞_m : x ∈ C}` of the dual board hypergraph `ℋ_m` associated with a
square `x`. -/
def dualBoardEdge (m : ℕ) (x : ℤ × ℤ) : Set (allCards m) :=
  {C : allCards m | x ∈ C.1}

theorem dualBoardEdge_def (m : ℕ) (x : ℤ × ℤ) :
    dualBoardEdge m x = {C : allCards m | x ∈ C.1} := by rfl

@[simp]
theorem mem_dualBoardEdge {m : ℕ} {x : ℤ × ℤ} {C : allCards m} :
    C ∈ dualBoardEdge m x ↔ x ∈ C.1 := by rfl

/-- The dual board hypergraph `ℋ_m` on vertex set `𝒞_m` (`allCards m`) with hyperedges `E_x` for
`x ∈ G_m`. -/
def dualBoardHypergraph (m : ℕ) : Hypergraph (allCards m) where
  vertexSet := Set.univ
  edgeSet := dualBoardEdge m '' (grid m : Set (ℤ × ℤ))
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem dualBoardHypergraph_vertexSet (m : ℕ) :
    (dualBoardHypergraph m).vertexSet = Set.univ := by rfl

@[simp]
theorem dualBoardHypergraph_edgeSet (m : ℕ) :
    (dualBoardHypergraph m).edgeSet = dualBoardEdge m '' (grid m : Set (ℤ × ℤ)) := by rfl

/-- Embedding a subset `T : Finset (allCards m)` into `Finset (Finset (ℤ × ℤ))`. -/
def liftCardFinset {m : ℕ} (T : Finset (allCards m)) : Finset (Finset (ℤ × ℤ)) :=
  T.map ⟨Subtype.val, Subtype.val_injective⟩

theorem liftCardFinset_def {m : ℕ} (T : Finset (allCards m)) :
    liftCardFinset T = T.map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

@[simp]
theorem card_liftCardFinset {m : ℕ} (T : Finset (allCards m)) :
    (liftCardFinset T).card = T.card :=
  card_map _

@[simp]
theorem mem_liftCardFinset {m : ℕ} {T : Finset (allCards m)} {C : Finset (ℤ × ℤ)} :
    C ∈ liftCardFinset T ↔ ∃ hC : C ∈ allCards m, (⟨C, hC⟩ : allCards m) ∈ T := by
  simp [liftCardFinset]

theorem liftCardFinset_subset_allCards {m : ℕ} (T : Finset (allCards m)) :
    liftCardFinset T ⊆ allCards m := by
  intro C hC
  rcases mem_liftCardFinset.mp hC with ⟨hCm, _⟩
  exact hCm

/-- A card family `T ⊆ 𝒞_m` covers every square of `G_m` if and only if `T` is a transversal
(`Hypergraph.IsVertexCover`) of the dual board hypergraph `ℋ_m`. -/
theorem covers_iff_isVertexCover {m : ℕ} (T : Finset (allCards m)) :
    (∀ x ∈ grid m, 1 ≤ coverMult (liftCardFinset T) x) ↔
      (dualBoardHypergraph m).IsVertexCover (T : Set (allCards m)) := by
  rw [Hypergraph.isVertexCover_iff, dualBoardHypergraph_edgeSet]
  constructor
  · intro hcov e he
    rcases he with ⟨x, hx, rfl⟩
    obtain ⟨C, hCT, hxC⟩ := coverMult_pos_iff.mp (hcov x hx)
    obtain ⟨hCm, hCmem⟩ := mem_liftCardFinset.mp hCT
    exact ⟨⟨C, hCm⟩, hxC, hCmem⟩
  · intro hvc x hx
    obtain ⟨C, hxC, hCT⟩ := hvc (dualBoardEdge m x) ⟨x, hx, rfl⟩
    exact coverMult_pos_iff.mpr ⟨C.1, mem_liftCardFinset.mpr ⟨C.2, hCT⟩, hxC⟩

/-- For `m ≥ 2`, `T ⊆ 𝒞_m` forms an irredundant cover of `G_m` if and only if `T` is a minimal
transversal (`Hypergraph.IsMinimalVertexCover`) of the dual board hypergraph `ℋ_m`. -/
theorem isIrredundantCover_iff_isMinimalVertexCover {m : ℕ} (hm : 2 ≤ m)
    (T : Finset (allCards m)) :
    IsIrredundantCover m (liftCardFinset T) ↔
      (dualBoardHypergraph m).IsMinimalVertexCover (T : Set (allCards m)) := by
  rw [Hypergraph.isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno,
    ← covers_iff_isVertexCover, Hypergraph.satisfiesMurakamiUno_iff,
    isIrredundantCover_def, isConfiguration_def]
  constructor
  · rintro ⟨_, hcov, hpriv⟩
    refine ⟨hcov, fun C hCT ↦ ?_⟩
    have hClift : C.1 ∈ liftCardFinset T := mem_liftCardFinset.mpr ⟨C.2, hCT⟩
    obtain ⟨x, hxpriv⟩ := hpriv C.1 hClift
    rw [isPrivateSquare_iff_unique] at hxpriv
    rcases hxpriv with ⟨_, hxC, huniq⟩
    have hxg : x ∈ grid m := subset_grid_of_mem_allCards C.2 hxC
    refine ⟨dualBoardEdge m x, ?_⟩
    rw [Hypergraph.mem_critEdges_iff, dualBoardHypergraph_edgeSet]
    refine ⟨⟨x, hxg, rfl⟩, ?_⟩
    ext D
    simp only [Set.mem_inter_iff, mem_dualBoardEdge, mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxD, hDT⟩ ↦ Subtype.ext ?_, fun hDC ↦ hDC ▸ ⟨hxC, hCT⟩⟩
    exact huniq D.1 (mem_liftCardFinset.mpr ⟨D.2, hDT⟩) hxD
  · rintro ⟨hcov, hmu⟩
    have hne : (liftCardFinset T).Nonempty := by
      obtain ⟨C, hCT, _⟩ := coverMult_pos_iff.mp (hcov (1, 1) (by simp; omega))
      exact ⟨C, hCT⟩
    refine ⟨⟨liftCardFinset_subset_allCards T, hne⟩, hcov, fun C hClift ↦ ?_⟩
    obtain ⟨hCm, hCT⟩ := mem_liftCardFinset.mp hClift
    obtain ⟨e, he⟩ := hmu ⟨C, hCm⟩ hCT
    rw [Hypergraph.mem_critEdges_iff, dualBoardHypergraph_edgeSet] at he
    rcases he with ⟨⟨x, _, rfl⟩, hinter⟩
    have hmemC : (⟨C, hCm⟩ : allCards m) ∈ dualBoardEdge m x ∩ (T : Set (allCards m)) := by
      rw [hinter]; exact Set.mem_singleton _
    refine ⟨x, isPrivateSquare_iff_unique.mpr ⟨hClift, hmemC.1, fun D hDlift hxD ↦ ?_⟩⟩
    obtain ⟨hDm, hDT⟩ := mem_liftCardFinset.mp hDlift
    have hmemD : (⟨D, hDm⟩ : allCards m) ∈ dualBoardEdge m x ∩ (T : Set (allCards m)) :=
      ⟨hxD, hDT⟩
    rw [hinter, Set.mem_singleton_iff] at hmemD
    exact congrArg Subtype.val hmemD

/-- Reformulation `F(m) = Υ(ℋ_m)`: for `m ≥ 2`, the maximum irredundant cover cardinality `F(m)`
equals the maximum cardinality over all minimal transversals of the dual board hypergraph `ℋ_m`. -/
theorem maxIrredundantCard_eq_sup_minimalVertexCoversFinset {m : ℕ} (hm : 2 ≤ m) :
    maxIrredundantCard m =
      ((dualBoardHypergraph m).minimalVertexCoversFinset).sup Finset.card := by
  apply le_antisymm
  · refine maxIrredundantCard_le_of_forall fun U hU ↦ ?_
    let T : Finset (allCards m) := Finset.univ.filter fun C ↦ C.1 ∈ U
    have hTU : liftCardFinset T = U := by
      ext C
      simp only [T, mem_liftCardFinset, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, hCU⟩ ↦ hCU, fun hCU ↦ ⟨hU.subset_allCards hCU, hCU⟩⟩
    have hmin : T ∈ (dualBoardHypergraph m).minimalVertexCoversFinset := by
      rw [Hypergraph.mem_minimalVertexCoversFinset_iff,
        ← isIrredundantCover_iff_isMinimalVertexCover hm, hTU]
      exact hU
    calc U.card = (liftCardFinset T).card := by rw [hTU]
      _ = T.card := card_liftCardFinset T
      _ ≤ ((dualBoardHypergraph m).minimalVertexCoversFinset).sup Finset.card :=
          le_sup (f := Finset.card) hmin
  · refine Finset.sup_le fun T hT ↦ ?_
    rw [Hypergraph.mem_minimalVertexCoversFinset_iff,
      ← isIrredundantCover_iff_isMinimalVertexCover hm] at hT
    calc T.card = (liftCardFinset T).card := (card_liftCardFinset T).symm
      _ ≤ maxIrredundantCard m := card_le_maxIrredundantCard hT

end Papers.arxiv_2609_10063
