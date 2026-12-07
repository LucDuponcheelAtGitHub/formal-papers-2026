module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2608_20051.GridModel

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-!
# Grid Matchings, Hall--Hole Equivalence, Deficiencies, and Grid König Theorem

This module develops grid matchings, Hall's condition, the hole condition, one-sided deficiencies,
matching factorization across maximum-hole auxiliary bricks, forbidden dots, proper vertex covers,
covering bricks, and the grid-model König theorem in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.DoNotSee`, `Papers.arxiv_2608_20051.IsGridMatching`,
  `Papers.arxiv_2608_20051.gridMatchingEquivSubgraphMatching`,
  `Papers.arxiv_2608_20051.maxMatchingSize`, `Papers.arxiv_2608_20051.IsMaxGridMatching`:
  grid matchings, bijection with `brickGraph` subgraph matchings, and matching number $\nu(T)$.
- `Papers.arxiv_2608_20051.SatisfiesHoleCondition`, `Papers.arxiv_2608_20051.SatisfiesColHall`,
  `Papers.arxiv_2608_20051.SatisfiesRowHall`, `Papers.arxiv_2608_20051.SatisfiesHall`,
  `Papers.arxiv_2608_20051.satisfiesHall_iff_satisfiesHoleCondition`,
  `Papers.arxiv_2608_20051.holeHallCounterexampleSubBrick_counterexample`: Hall--hole equivalence
  under `NoIsolated`, sharp isolated-free variant, and `Fin 6` sub-brick counterexample.
- `Papers.arxiv_2608_20051.sigmaA`, `Papers.arxiv_2608_20051.sigmaB`,
  `Papers.arxiv_2608_20051.not_isDeficient_vertAux`,
  `Papers.arxiv_2608_20051.not_isDeficient_horizAux`,
  `Papers.arxiv_2608_20051.isMaxGridMatching_iff_union_aux`,
  `Papers.arxiv_2608_20051.IsForbiddenDot`,
  `Papers.arxiv_2608_20051.isForbiddenDot_of_mem_remoteMate`: deficiencies, non-deficiency of
  auxiliary bricks, maximum-matching union decomposition, and forbidden dots in the remote mate.
- `Papers.arxiv_2608_20051.IsProperVertexCover`, `Papers.arxiv_2608_20051.tauP`,
  `Papers.arxiv_2608_20051.IsCoveringBrick`, `Papers.arxiv_2608_20051.tauPGrid`,
  `Papers.arxiv_2608_20051.holeEquivCoveringBrick`,
  `Papers.arxiv_2608_20051.maxHoleEquivMinCoveringBrick`,
  `Papers.arxiv_2608_20051.tauP_eq_maxMatchingSize`: proper vertex covers, covering bricks,
  remote-mate duality, and the grid-model König theorem $\tau_p(T_0) = \nu(T_0)$.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 5.2 (lines 612--636): proper vertex covers and $\alpha_p(G_0) + \tau_p(G_0) = |A| + |B|$.
- Section 5.3 (lines 639--654): grid matchings and correspondence with graph matchings.
- Section 5.4 (lines 729--1028): hole condition, Hall--hole equivalence, deficiencies $\sigma_A,
  \sigma_B$, auxiliary bricks, matching union, forbidden dots, covering bricks, and the
  grid-model König theorem.

## Formalization Notes

- Section 5.4 (Corollary 5.17, `GridModelFinal_rev.tex:763-765`): the source statement omits
  `NoIsolated` on a sub-brick $W$; isolated vertices can violate Hall's condition while all holes
  satisfy $\mathrm{vcount} \le \mathrm{long}(W)$ (`holeHallCounterexampleSubBrick` on `Fin 6`).
  Under `NoIsolated G W` (preserved on maximum-hole auxiliary bricks), the equivalence holds
  verbatim.
-/

public section

namespace Papers.arxiv_2608_20051

section Matchings

variable {V : Type*}

/-- Two grid cells `(b₁, a₁)` and `(b₂, a₂)` *do not see each other* if they lie in distinct rows
and distinct columns. -/
@[expose] def DoNotSee (c₁ c₂ : V × V) : Prop := c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2
theorem doNotSee_def (c₁ c₂ : V × V) : DoNotSee c₁ c₂ ↔ c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := Iff.rfl
@[simp, grind =] theorem doNotSee_iff {c₁ c₂ : V × V} :
    DoNotSee c₁ c₂ ↔ c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := Iff.rfl
theorem DoNotSee.symm {c₁ c₂ : V × V} (h : DoNotSee c₁ c₂) : DoNotSee c₂ c₁ := ⟨h.1.symm, h.2.symm⟩
theorem doNotSee_swap_iff (c₁ c₂ : V × V) :
    DoNotSee c₁.swap c₂.swap ↔ DoNotSee c₁ c₂ := by
  simp only [DoNotSee, Prod.fst_swap, Prod.snd_swap, and_comm]

/-- A set of grid cells `M` is a *grid matching* in `T` with respect to `G` if every cell in `M`
is a dot inside `T.row × T.col` and distinct cells in `M` do not see each other. -/
@[expose] def IsGridMatching (G : SimpleGraph V) (T : Brick V) (M : Finset (V × V)) : Prop :=
  (∀ c ∈ M, c.1 ∈ T.row ∧ c.2 ∈ T.col ∧ HasDot G c) ∧
    ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → DoNotSee c₁ c₂
theorem isGridMatching_def (G : SimpleGraph V) (T : Brick V) (M : Finset (V × V)) :
    IsGridMatching G T M ↔ (∀ c ∈ M, c.1 ∈ T.row ∧ c.2 ∈ T.col ∧ HasDot G c) ∧
      ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → DoNotSee c₁ c₂ := by rfl
@[grind =] theorem isGridMatching_iff {G : SimpleGraph V} {T : Brick V}
    {M : Finset (V × V)} :
    IsGridMatching G T M ↔ (∀ c ∈ M, c.1 ∈ T.row ∧ c.2 ∈ T.col ∧ HasDot G c) ∧
      ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → DoNotSee c₁ c₂ := Iff.rfl
theorem isGridMatching_empty (G : SimpleGraph V) (T : Brick V) :
    IsGridMatching G T ∅ := (isGridMatching_def G T ∅).mpr (by simp)

theorem isGridMatching_singleton {G : SimpleGraph V} {T : Brick V} {c : V × V}
    (hr : c.1 ∈ T.row) (hc : c.2 ∈ T.col) (hd : HasDot G c) : IsGridMatching G T {c} :=
  ⟨fun _ hc' ↦ Finset.mem_singleton.mp hc' ▸ ⟨hr, hc, hd⟩, fun _ hc₁ _ hc₂ hne ↦
    (hne ((Finset.mem_singleton.mp hc₁).trans (Finset.mem_singleton.mp hc₂).symm)).elim⟩
theorem IsGridMatching.subset {G : SimpleGraph V} {T : Brick V} {M₁ M₂ : Finset (V × V)}
    (h : IsGridMatching G T M₂) (hsub : M₁ ⊆ M₂) : IsGridMatching G T M₁ :=
  ⟨fun c hc ↦ h.1 c (hsub hc), fun c₁ hc₁ c₂ hc₂ hne ↦ h.2 c₁ (hsub hc₁) c₂ (hsub hc₂) hne⟩
theorem IsGridMatching.mono {G : SimpleGraph V} {T₁ T₂ : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T₁ M) (hsub : IsSubBrick T₁ T₂) : IsGridMatching G T₂ M :=
  ⟨fun c hc ↦ let ⟨hr, hc', hd⟩ := h.1 c hc; ⟨hsub.1 hr, hsub.2 hc', hd⟩, h.2⟩

theorem isGridMatching_brickGraph_iff (G : SimpleGraph V) (T : Brick V) (M : Finset (V × V)) :
    IsGridMatching (brickGraph G T) T M ↔ IsGridMatching G T M := by
  simp only [IsGridMatching, hasDot_iff, brickGraph_adj]
  exact and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ and_congr_right fun hr ↦
    and_congr_right fun hc' ↦ ⟨fun hd ↦ hd.1, fun hd ↦ ⟨hd, Or.inl ⟨hc', hr⟩⟩⟩

/-- Transpose of a set of grid cells, swapping row and column coordinates. -/
@[expose] def gridMatchingTranspose (M : Finset (V × V)) : Finset (V × V) :=
  M.map ⟨Prod.swap, Prod.swap_injective⟩
theorem gridMatchingTranspose_def (M : Finset (V × V)) :
    gridMatchingTranspose M = M.map ⟨Prod.swap, Prod.swap_injective⟩ := rfl
@[simp] theorem mem_gridMatchingTranspose {M : Finset (V × V)} {c : V × V} :
    c ∈ gridMatchingTranspose M ↔ c.swap ∈ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_map.mpr ⟨c.swap, h, Prod.swap_swap c⟩⟩
  obtain ⟨c', hc', hcc'⟩ := Finset.mem_map.mp h
  change c'.swap = c at hcc'; rwa [← hcc', Prod.swap_swap]
@[simp] theorem card_gridMatchingTranspose (M : Finset (V × V)) :
    (gridMatchingTranspose M).card = M.card := Finset.card_map _
@[simp] theorem gridMatchingTranspose_transpose (M : Finset (V × V)) :
    gridMatchingTranspose (gridMatchingTranspose M) = M := by ext c; simp

private lemma IsGridMatching.transpose {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : IsGridMatching G T.transpose (gridMatchingTranspose M) :=
  ⟨fun c hc ↦ let ⟨hr, hc', hd⟩ := h.1 c.swap (mem_gridMatchingTranspose.mp hc)
    ⟨hc', hr, (hasDot_swap_iff G c.swap).mpr hd⟩,
   fun c₁ hc₁ c₂ hc₂ hne ↦ (doNotSee_swap_iff c₁ c₂).mp (h.2 c₁.swap
    (mem_gridMatchingTranspose.mp hc₁) c₂.swap (mem_gridMatchingTranspose.mp hc₂)
    fun hs ↦ hne (Prod.swap_injective hs))⟩

theorem isGridMatching_transpose_iff (G : SimpleGraph V) (T : Brick V)
    (M : Finset (V × V)) :
    IsGridMatching G T.transpose (gridMatchingTranspose M) ↔ IsGridMatching G T M :=
  ⟨fun h ↦ by simpa only [Brick.transpose_transpose, gridMatchingTranspose_transpose] using
    h.transpose, IsGridMatching.transpose⟩

theorem IsGridMatching.injOn_fst {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : Set.InjOn Prod.fst (M : Set (V × V)) :=
  fun c₁ hc₁ c₂ hc₂ heq ↦ by_contra fun hne ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).1 heq
theorem IsGridMatching.injOn_snd {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : Set.InjOn Prod.snd (M : Set (V × V)) :=
  fun c₁ hc₁ c₂ hc₂ heq ↦ by_contra fun hne ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).2 heq
theorem IsGridMatching.card_le_row {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : M.card ≤ T.row.card :=
  Finset.card_le_card_of_injOn Prod.fst (fun c hc ↦ (h.1 c hc).1) h.injOn_fst
theorem IsGridMatching.card_le_col {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : M.card ≤ T.col.card :=
  Finset.card_le_card_of_injOn Prod.snd (fun c hc ↦ (h.1 c hc).2.1) h.injOn_snd

/-- A grid matching in `T` has cardinality at most `T.small`. -/
theorem IsGridMatching.card_le_small {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : M.card ≤ T.small := le_min h.card_le_row h.card_le_col

private lemma isGridMatching_of_subgraph_isMatching {G : SimpleGraph V} {T : Brick V}
    (M : (brickGraph G T).Subgraph) (hM : M.IsMatching) :
    IsGridMatching G T (by classical exact (T.row ×ˢ T.col).filter fun c ↦ M.Adj c.2 c.1) := by
  classical
  refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  · obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hc
    exact ⟨(Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hmem).2,
      (brickGraph_adj.mp (M.adj_sub hadj)).1⟩
  · obtain ⟨_, hadj₁⟩ := Finset.mem_filter.mp hc₁; obtain ⟨_, hadj₂⟩ := Finset.mem_filter.mp hc₂
    exact ⟨fun hr ↦ hne (Prod.ext hr (hM.eq_of_adj_right hadj₁ (hr ▸ hadj₂))),
      fun hc ↦ hne (Prod.ext (hM.eq_of_adj_left hadj₁ (hc ▸ hadj₂)) hc)⟩

/-- Canonical bijection between grid matchings in `T` and subgraph matchings of `brickGraph G T`.
-/
@[expose] noncomputable def gridMatchingEquivSubgraphMatching (G : SimpleGraph V) (T : Brick V) :
    {M : Finset (V × V) // IsGridMatching G T M} ≃
      {M : (brickGraph G T).Subgraph // M.IsMatching} where
  toFun M :=
    ⟨{ verts := {v : V | (∃ c ∈ M.1, c.1 = v) ∨ (∃ c ∈ M.1, c.2 = v)}
       Adj := fun u v ↦ (u, v) ∈ M.1 ∨ (v, u) ∈ M.1
       adj_sub := by
         rintro u v (huv | hvu)
         · have h := M.2.1 (u, v) huv; exact brickGraph_adj.mpr ⟨h.2.2.symm, Or.inr ⟨h.1, h.2.1⟩⟩
         · have h := M.2.1 (v, u) hvu; exact brickGraph_adj.mpr ⟨h.2.2, Or.inl ⟨h.2.1, h.1⟩⟩
       edge_vert := by
         rintro u v (huv | hvu)
         · exact Or.inl ⟨(u, v), huv, rfl⟩
         · exact Or.inr ⟨(v, u), hvu, rfl⟩
       symm := ⟨fun _ _ h ↦ h.symm⟩ }, by
      rintro v (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨c.2, Or.inl hc, fun w hw ↦ hw.elim
          (fun hw' ↦ congrArg Prod.snd (M.2.injOn_fst hc hw' rfl).symm)
          (fun hw' ↦ (T.notMem_row_of_mem_col (M.2.1 (w, c.1) hw').2.1 (M.2.1 c hc).1).elim)⟩
      · refine ⟨c.1, Or.inr hc, fun w hw ↦ hw.elim
          (fun hw' ↦ (T.notMem_row_of_mem_col (M.2.1 c hc).2.1 (M.2.1 (c.2, w) hw').1).elim)
          (fun hw' ↦ congrArg Prod.fst (M.2.injOn_snd hc hw' rfl).symm)⟩⟩
  invFun M :=
    ⟨by classical exact (T.row ×ˢ T.col).filter fun c ↦ M.1.Adj c.2 c.1,
      by exact isGridMatching_of_subgraph_isMatching M.1 M.2⟩
  left_inv M := by
    classical
    apply Subtype.ext; ext c; simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨⟨hr, _⟩, hadj⟩ ↦ hadj.elim
      (fun h1 ↦ (T.notMem_row_of_mem_col (M.2.1 (c.2, c.1) h1).2.1 hr).elim)
      (fun h2 ↦ by simpa only [Prod.mk.eta] using h2), fun hc ↦ ?_⟩
    have h := M.2.1 c hc; exact ⟨⟨h.1, h.2.1⟩, Or.inr (by simpa only [Prod.mk.eta] using hc)⟩
  right_inv M := by
    classical
    apply Subtype.ext; ext v w
    · refine ⟨?_, fun hv ↦ ?_⟩
      · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact M.1.edge_vert (Finset.mem_filter.mp hc).2.symm
        · exact M.1.edge_vert (Finset.mem_filter.mp hc).2
      · obtain ⟨w, hvw, -⟩ := M.2 hv
        rcases brickGraph_adj.mp (M.1.adj_sub hvw) with ⟨_, ⟨hvC, hwR⟩ | ⟨hvR, hwC⟩⟩
        · exact Or.inr ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwR, hvC⟩, hvw⟩,
            rfl⟩
        · exact Or.inl ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvR, hwC⟩,
            hvw.symm⟩, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.2.symm) And.right, fun hvw ↦ ?_⟩
      rcases brickGraph_adj.mp (M.1.adj_sub hvw) with ⟨_, ⟨hvC, hwR⟩ | ⟨hvR, hwC⟩⟩
      · exact Or.inr ⟨⟨hwR, hvC⟩, hvw⟩
      · exact Or.inl ⟨⟨hvR, hwC⟩, hvw.symm⟩

@[simp] theorem gridMatchingEquivSubgraphMatching_adj (G : SimpleGraph V) (T : Brick V)
    (M : {M : Finset (V × V) // IsGridMatching G T M}) (u v : V) :
    (gridMatchingEquivSubgraphMatching G T M).1.Adj u v ↔ (u, v) ∈ M.1 ∨ (v, u) ∈ M.1 := by rfl
theorem mem_gridMatching_iff_subgraph_adj (G : SimpleGraph V) (T : Brick V)
    (M : {M : Finset (V × V) // IsGridMatching G T M}) {c : V × V} (hr : c.1 ∈ T.row) :
    c ∈ M.1 ↔ (gridMatchingEquivSubgraphMatching G T M).1.Adj c.2 c.1 := by
  rw [gridMatchingEquivSubgraphMatching_adj]
  exact ⟨fun h ↦ Or.inr (by simpa only [Prod.mk.eta] using h), fun h ↦ h.elim
    (fun h1 ↦ (T.notMem_row_of_mem_col (M.2.1 (c.2, c.1) h1).2.1 hr).elim)
    (fun h2 ↦ by simpa only [Prod.mk.eta] using h2)⟩
theorem mem_gridMatchingEquivSubgraphMatching_symm_iff
    (G : SimpleGraph V) (T : Brick V) (M : {M : (brickGraph G T).Subgraph // M.IsMatching})
    {c : V × V} :
    c ∈ ((gridMatchingEquivSubgraphMatching G T).symm M).1 ↔
      c.1 ∈ T.row ∧ c.2 ∈ T.col ∧ M.1.Adj c.2 c.1 := by
  classical
  change c ∈ (T.row ×ˢ T.col).filter (fun c ↦ M.1.Adj c.2 c.1) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

theorem card_gridMatching_eq_card_filter_col (G : SimpleGraph V) (T : Brick V)
    (M : {M : Finset (V × V) // IsGridMatching G T M})
    [DecidablePred fun x ↦ x ∈ (gridMatchingEquivSubgraphMatching G T M).1.verts] :
    M.1.card =
      (T.col.filter fun x ↦ x ∈ (gridMatchingEquivSubgraphMatching G T M).1.verts).card :=
  Finset.card_bij (fun c _ ↦ c.2)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨(M.2.1 c hc).2.1, Or.inr ⟨c, hc, rfl⟩⟩)
    (fun _ hc₁ _ hc₂ h ↦ M.2.injOn_snd hc₁ hc₂ h) fun _ hx ↦
      let ⟨hxC, hxV⟩ := Finset.mem_filter.mp hx
      hxV.elim (fun ⟨c, hc, h⟩ ↦ (T.notMem_row_of_mem_col hxC (h ▸ (M.2.1 c hc).1)).elim)
        fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h⟩
theorem card_gridMatching_eq_card_filter_row (G : SimpleGraph V) (T : Brick V)
    (M : {M : Finset (V × V) // IsGridMatching G T M})
    [DecidablePred fun y ↦ y ∈ (gridMatchingEquivSubgraphMatching G T M).1.verts] :
    M.1.card =
      (T.row.filter fun y ↦ y ∈ (gridMatchingEquivSubgraphMatching G T M).1.verts).card :=
  Finset.card_bij (fun c _ ↦ c.1)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨(M.2.1 c hc).1, Or.inl ⟨c, hc, rfl⟩⟩)
    (fun _ hc₁ _ hc₂ h ↦ M.2.injOn_fst hc₁ hc₂ h) fun _ hy ↦
      let ⟨hyR, hyV⟩ := Finset.mem_filter.mp hy
      hyV.elim (fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h⟩)
        fun ⟨c, hc, h⟩ ↦ (T.notMem_col_of_mem_row hyR (h ▸ (M.2.1 c hc).2.1)).elim

/-- The matching number $\nu(G, T)$ of a brick `T`: the maximum cardinality of a grid matching
in `T`. -/
@[expose] noncomputable def maxMatchingSize (G : SimpleGraph V) (T : Brick V) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = n}
theorem maxMatchingSize_def (G : SimpleGraph V) (T : Brick V) :
    maxMatchingSize G T = sSup {n : ℕ | ∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = n} :=
  rfl

/-- `IsMaxGridMatching G T M` states that `M` is a grid matching in `T` of maximum cardinality. -/
@[expose] def IsMaxGridMatching (G : SimpleGraph V) (T : Brick V) (M : Finset (V × V)) : Prop :=
  IsGridMatching G T M ∧ ∀ M' : Finset (V × V), IsGridMatching G T M' → M'.card ≤ M.card
theorem isMaxGridMatching_def (G : SimpleGraph V) (T : Brick V) (M : Finset (V × V)) :
    IsMaxGridMatching G T M ↔
      IsGridMatching G T M ∧ ∀ M' : Finset (V × V), IsGridMatching G T M' → M'.card ≤ M.card :=
  by rfl

private lemma bddAbove_gridMatching_cards (G : SimpleGraph V) (T : Brick V) :
    BddAbove {n : ℕ | ∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = n} :=
  ⟨T.small, fun _ ⟨_, hM, hn⟩ ↦ hn ▸ hM.card_le_small⟩
theorem IsGridMatching.card_le_maxMatchingSize {G : SimpleGraph V} {T : Brick V}
    {M : Finset (V × V)} (h : IsGridMatching G T M) : M.card ≤ maxMatchingSize G T :=
  le_csSup (bddAbove_gridMatching_cards G T) ⟨M, h, rfl⟩
theorem maxMatchingSize_le_iff {G : SimpleGraph V} {T : Brick V} {k : ℕ} :
    maxMatchingSize G T ≤ k ↔ ∀ M : Finset (V × V), IsGridMatching G T M → M.card ≤ k :=
  ⟨fun h _ hM ↦ hM.card_le_maxMatchingSize.trans h,
    fun h ↦ csSup_le ⟨0, ∅, isGridMatching_empty G T, rfl⟩ fun _ ⟨_, hM, hn⟩ ↦ hn ▸ h _ hM⟩

/-- Every brick `T` contains at least one maximum grid matching. -/
theorem exists_isMaxGridMatching (G : SimpleGraph V) (T : Brick V) :
    ∃ M : Finset (V × V), IsMaxGridMatching G T M := by
  have hne : {n : ℕ | ∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = n}.Nonempty :=
    ⟨0, ∅, isGridMatching_empty G T, rfl⟩
  obtain ⟨M, hM, hc⟩ := Nat.sSup_mem hne (bddAbove_gridMatching_cards G T)
  exact ⟨M, hM, fun _ hM' ↦ hc ▸ hM'.card_le_maxMatchingSize⟩

theorem IsMaxGridMatching.card_eq_maxMatchingSize {G : SimpleGraph V} {T : Brick V}
    {M : Finset (V × V)} (h : IsMaxGridMatching G T M) : M.card = maxMatchingSize G T :=
  Nat.le_antisymm h.1.card_le_maxMatchingSize (maxMatchingSize_le_iff.mpr h.2)
theorem isMaxGridMatching_iff_card_eq {G : SimpleGraph V} {T : Brick V} {M : Finset (V × V)}
    (h : IsGridMatching G T M) : IsMaxGridMatching G T M ↔ M.card = maxMatchingSize G T :=
  ⟨IsMaxGridMatching.card_eq_maxMatchingSize,
    fun heq ↦ ⟨h, fun _ hM' ↦ heq ▸ hM'.card_le_maxMatchingSize⟩⟩
theorem maxMatchingSize_le_small (G : SimpleGraph V) (T : Brick V) :
    maxMatchingSize G T ≤ T.small := maxMatchingSize_le_iff.mpr fun _ hM ↦ hM.card_le_small (T := T)

@[simp] theorem maxMatchingSize_transpose (G : SimpleGraph V) (T : Brick V) :
    maxMatchingSize G T.transpose = maxMatchingSize G T := by
  refine Nat.le_antisymm (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_)
    (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_)
  · simpa only [card_gridMatchingTranspose] using
      ((isGridMatching_transpose_iff G T (gridMatchingTranspose M)).mp
        (by simpa only [gridMatchingTranspose_transpose] using hM)).card_le_maxMatchingSize
  · simpa only [card_gridMatchingTranspose] using
      ((isGridMatching_transpose_iff G T M).mpr hM).card_le_maxMatchingSize
@[simp] theorem maxMatchingSize_brickGraph (G : SimpleGraph V) (T : Brick V) :
    maxMatchingSize (brickGraph G T) T = maxMatchingSize G T :=
  Nat.le_antisymm
    (maxMatchingSize_le_iff.mpr fun _ hM ↦
      ((isGridMatching_brickGraph_iff G T _).mp hM).card_le_maxMatchingSize)
    (maxMatchingSize_le_iff.mpr fun _ hM ↦
      ((isGridMatching_brickGraph_iff G T _).mpr hM).card_le_maxMatchingSize)
theorem IsSubBrick.maxMatchingSize_mono {G : SimpleGraph V} {T₁ T₂ : Brick V}
    (h : IsSubBrick T₁ T₂) : maxMatchingSize G T₁ ≤ maxMatchingSize G T₂ :=
  maxMatchingSize_le_iff.mpr fun _ hM ↦ (hM.mono h).card_le_maxMatchingSize

end Matchings

section HallAndHole

variable {V : Type*}

/-- A brick `T` satisfies the *hole condition* with respect to `G` if every hole in `T` has
`vcount` at most `T.long`. -/
@[expose] def SatisfiesHoleCondition (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ V₀ : Brick V, IsHole G T V₀ → V₀.vcount ≤ T.long
theorem satisfiesHoleCondition_def (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHoleCondition G T ↔ ∀ V₀ : Brick V, IsHole G T V₀ → V₀.vcount ≤ T.long := by rfl
theorem satisfiesHoleCondition_iff_not_isDeficient (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHoleCondition G T ↔ ¬ IsDeficient G T := by
  rw [satisfiesHoleCondition_def G T, isDeficient_iff_exists_isHole_long_lt_vcount]; push Not; rfl
@[simp] theorem satisfiesHoleCondition_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHoleCondition G T.transpose ↔ SatisfiesHoleCondition G T := by
  simp only [satisfiesHoleCondition_iff_not_isDeficient G, isDeficient_transpose_iff G T]
@[simp] theorem satisfiesHoleCondition_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHoleCondition (brickGraph G T) T ↔ SatisfiesHoleCondition G T := by
  simp only [satisfiesHoleCondition_iff_not_isDeficient _ T, isDeficient_brickGraph_iff G T]

/-- Column-side Hall condition: every `X ⊆ T.col` has at least `X.card` neighbors in `T.row`. -/
@[expose] def SatisfiesColHall (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ X ⊆ T.col, X.card ≤ (neighborsInRow G T X).card
theorem satisfiesColHall_def (G : SimpleGraph V) (T : Brick V) :
    SatisfiesColHall G T ↔ ∀ X ⊆ T.col, X.card ≤ (neighborsInRow G T X).card := by rfl

/-- Row-side Hall condition: every `Y ⊆ T.row` has at least `Y.card` neighbors in `T.col`. -/
@[expose] def SatisfiesRowHall (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ Y ⊆ T.row, Y.card ≤ (neighborsInCol G T Y).card
theorem satisfiesRowHall_def (G : SimpleGraph V) (T : Brick V) :
    SatisfiesRowHall G T ↔ ∀ Y ⊆ T.row, Y.card ≤ (neighborsInCol G T Y).card := by rfl
@[simp] theorem satisfiesColHall_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesColHall G T.transpose ↔ SatisfiesRowHall G T := by rfl
@[simp] theorem satisfiesRowHall_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesRowHall G T.transpose ↔ SatisfiesColHall G T := by rfl
@[simp] theorem satisfiesColHall_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesColHall (brickGraph G T) T ↔ SatisfiesColHall G T :=
  forall₂_congr fun _ hX ↦ by rw [neighborsInRow_brickGraph_of_subset (T := T) hX]
@[simp] theorem satisfiesRowHall_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesRowHall (brickGraph G T) T ↔ SatisfiesRowHall G T :=
  forall₂_congr fun _ hY ↦ by rw [neighborsInCol_brickGraph_of_subset (T := T) hY]

/-- Orientation-aware Hall condition for an arbitrary brick `T`: requires `SatisfiesColHall` when
`T.col.card ≤ T.row.card` and `SatisfiesRowHall` when `T.row.card ≤ T.col.card`. -/
@[expose] def SatisfiesHall (G : SimpleGraph V) (T : Brick V) : Prop :=
  (T.col.card ≤ T.row.card → SatisfiesColHall G T) ∧
    (T.row.card ≤ T.col.card → SatisfiesRowHall G T)
theorem satisfiesHall_def (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHall G T ↔ (T.col.card ≤ T.row.card → SatisfiesColHall G T) ∧
      (T.row.card ≤ T.col.card → SatisfiesRowHall G T) := by rfl
@[simp] theorem satisfiesHall_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHall G T.transpose ↔ SatisfiesHall G T := by
  simp only [SatisfiesHall, Brick.transpose_col, Brick.transpose_row,
    satisfiesColHall_transpose_iff, satisfiesRowHall_transpose_iff, and_comm]
@[simp] theorem satisfiesHall_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHall (brickGraph G T) T ↔ SatisfiesHall G T := by
  simp only [SatisfiesHall, satisfiesColHall_brickGraph_iff G T,
    satisfiesRowHall_brickGraph_iff G T]

/-- A grid matching of size `T.col.card` exists in `T` iff `T` satisfies `SatisfiesColHall`. -/
theorem exists_isGridMatching_card_col_iff_satisfiesColHall (G : SimpleGraph V) (T : Brick V) :
    (∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = T.col.card) ↔
      SatisfiesColHall G T := by
  classical
  rw [← satisfiesColHall_brickGraph_iff]
  change _ ↔ ∀ S ⊆ T.col, S.card ≤ ((brickGraph G T).neighborsIn T.row S).card
  rw [← (brickGraph_isBipartiteWith G T).exists_isMatching_iff_hall]
  constructor
  · rintro ⟨M, hM, hcard⟩
    refine ⟨(gridMatchingEquivSubgraphMatching G T ⟨M, hM⟩).1,
      (gridMatchingEquivSubgraphMatching G T ⟨M, hM⟩).2, fun x hx ↦ ?_⟩
    have hfilt := card_gridMatching_eq_card_filter_col G T ⟨M, hM⟩
    have hsub : (T.col.filter fun x ↦ x ∈ (gridMatchingEquivSubgraphMatching G T ⟨M, hM⟩).1.verts) =
        T.col := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [← hfilt, hcard])
    exact (Finset.mem_filter.mp (by rwa [hsub])).2
  · rintro ⟨M, hM, hcol⟩
    refine ⟨((gridMatchingEquivSubgraphMatching G T).symm ⟨M, hM⟩).1,
      ((gridMatchingEquivSubgraphMatching G T).symm ⟨M, hM⟩).2, ?_⟩
    have hfilt := card_gridMatching_eq_card_filter_col G T
      ((gridMatchingEquivSubgraphMatching G T).symm ⟨M, hM⟩)
    rw [(gridMatchingEquivSubgraphMatching G T).apply_symm_apply ⟨M, hM⟩,
      Finset.filter_eq_self.mpr fun x hx ↦ hcol hx] at hfilt
    exact hfilt

/-- A grid matching of size `T.row.card` exists in `T` iff `T` satisfies `SatisfiesRowHall`. -/
theorem exists_isGridMatching_card_row_iff_satisfiesRowHall (G : SimpleGraph V) (T : Brick V) :
    (∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = T.row.card) ↔
      SatisfiesRowHall G T := by
  rw [← satisfiesColHall_transpose_iff, ← exists_isGridMatching_card_col_iff_satisfiesColHall]
  simp only [Brick.transpose_col]
  refine ⟨fun ⟨M, hM, hc⟩ ↦ ⟨gridMatchingTranspose M,
      (isGridMatching_transpose_iff G T M).mpr hM, by simpa only [card_gridMatchingTranspose]⟩,
    fun ⟨M, hM, hc⟩ ↦ ⟨gridMatchingTranspose M, ?_, by simpa only [card_gridMatchingTranspose]⟩⟩
  exact (isGridMatching_transpose_iff G T (gridMatchingTranspose M)).mp
    (by simpa only [gridMatchingTranspose_transpose] using hM)

theorem satisfiesColHall_iff_satisfiesRowHall_of_balanced {G : SimpleGraph V} {T : Brick V}
    (hbal : T.col.card = T.row.card) : SatisfiesColHall G T ↔ SatisfiesRowHall G T := by
  rw [← exists_isGridMatching_card_col_iff_satisfiesColHall,
    ← exists_isGridMatching_card_row_iff_satisfiesRowHall, hbal]

/-- A grid matching of size `T.small` exists in `T` iff `T` satisfies `SatisfiesHall`. -/
theorem exists_isGridMatching_card_small_iff_satisfiesHall (G : SimpleGraph V) (T : Brick V) :
    (∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = T.small) ↔ SatisfiesHall G T := by
  rcases le_total T.col.card T.row.card with hle | hge
  · rw [T.small_of_le hle, exists_isGridMatching_card_col_iff_satisfiesColHall, satisfiesHall_def]
    exact ⟨fun hc ↦ ⟨fun _ ↦ hc, fun hg ↦
      (satisfiesColHall_iff_satisfiesRowHall_of_balanced (le_antisymm hle hg)).mp hc⟩,
      fun h ↦ h.1 hle⟩
  · rw [T.small_of_ge hge, exists_isGridMatching_card_row_iff_satisfiesRowHall, satisfiesHall_def]
    exact ⟨fun hr ↦ ⟨fun hl ↦
      (satisfiesColHall_iff_satisfiesRowHall_of_balanced (le_antisymm hl hge)).mpr hr,
      fun _ ↦ hr⟩, fun h ↦ h.2 hge⟩

/-- `maxMatchingSize G T = T.small` iff `T` satisfies `SatisfiesHall`. -/
theorem maxMatchingSize_eq_small_iff_satisfiesHall (G : SimpleGraph V) (T : Brick V) :
    maxMatchingSize G T = T.small ↔ SatisfiesHall G T := by
  rw [← exists_isGridMatching_card_small_iff_satisfiesHall]
  exact ⟨fun heq ↦ let ⟨M, hM⟩ := exists_isMaxGridMatching G T
    ⟨M, hM.1, hM.card_eq_maxMatchingSize.trans heq⟩, fun ⟨_, hM, hc⟩ ↦
      Nat.le_antisymm (maxMatchingSize_le_small G T) (hc ▸ hM.card_le_maxMatchingSize)⟩

private lemma satisfiesHoleCondition_of_colHall {V : Type*} {G : SimpleGraph V} {T : Brick V}
    (hle : T.col.card ≤ T.row.card) (hcol : SatisfiesColHall G T) : SatisfiesHoleCondition G T := by
  classical
  intro V₀ hV₀
  have h1 := hcol V₀.col hV₀.1.2.subset
  have hdisj : Disjoint (neighborsInRow G T V₀.col) V₀.row := Finset.disjoint_left.mpr
    fun y hyN hyR ↦ let ⟨_, x, hxC, hadj⟩ := mem_neighborsInRow.mp hyN; hV₀.2 x hxC y hyR hadj
  have hN : (neighborsInRow G T V₀.col).card + V₀.row.card ≤ T.row.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset (neighborsInRow_subset G T V₀.col) hV₀.1.1.subset)
  rw [Brick.vcount_def, T.long_of_le hle]; omega

/-- Unconditional forward direction: `SatisfiesHall G T` always implies
`SatisfiesHoleCondition G T`. -/
theorem SatisfiesHall.satisfiesHoleCondition {G : SimpleGraph V} {T : Brick V}
    (h : SatisfiesHall G T) : SatisfiesHoleCondition G T := by
  rcases le_total T.col.card T.row.card with hle | hge
  · exact satisfiesHoleCondition_of_colHall hle (h.1 hle)
  · rw [← satisfiesHoleCondition_transpose_iff]
    exact satisfiesHoleCondition_of_colHall hge (h.2 hge)

private lemma exists_sdiff_hole_of_ssubset {V : Type*} {G : SimpleGraph V} {T : Brick V}
    {X : Finset V} (hXne : X.Nonempty) (hXss : X ⊂ T.col)
    (hNne : (neighborsInRow G T X).Nonempty) (hNR : neighborsInRow G T X ≠ T.row) :
    ∃ V₀ : Brick V, IsHole G T V₀ ∧
      V₀.vcount = (T.row.card - (neighborsInRow G T X).card) + X.card := by
  classical
  have hNss : neighborsInRow G T X ⊂ T.row :=
    Finset.ssubset_iff_subset_ne.mpr ⟨neighborsInRow_subset G T X, hNR⟩
  let Y' : Finset V := T.row \ neighborsInRow G T X
  have hY'ss : Y' ⊂ T.row := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    (let ⟨y, hy⟩ := hNne; ⟨y, neighborsInRow_subset G T X hy, Finset.notMem_sdiff_of_mem_right hy⟩)
  refine ⟨Brick.mk Y' X (Finset.sdiff_nonempty.mpr hNss.not_subset) hXne
    (T.disjoint.mono hXss.subset Finset.sdiff_subset), ⟨⟨hY'ss, hXss⟩,
      fun x hx y hy hadj ↦ (Finset.mem_sdiff.mp hy).2
        (mem_neighborsInRow.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hadj⟩)⟩, ?_⟩
  rw [Brick.vcount_def]; dsimp only [Y']
  rw [Finset.card_sdiff_of_subset (neighborsInRow_subset G T X)]

private lemma satisfiesColHall_of_hole_and_total {V : Type*} {G : SimpleGraph V} {T : Brick V}
    (hhole : SatisfiesHoleCondition G T) (hle : T.col.card ≤ T.row.card)
    (hcolNo : ∀ x ∈ T.col, ∃ y ∈ T.row, G.Adj x y)
    (htot : T.col.card ≤ (neighborsInRow G T T.col).card) : SatisfiesColHall G T := by
  classical
  intro X hX
  by_cases hXe : X = ∅
  · subst hXe; simp
  · by_cases hXall : X = T.col
    · subst hXall; exact htot
    · by_cases hNR : neighborsInRow G T X = T.row
      · rw [hNR]; exact (Finset.card_le_card hX).trans hle
      · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
        have hNne : (neighborsInRow G T X).Nonempty := by
          obtain ⟨x, hx⟩ := hXne; obtain ⟨y, hyR, hadj⟩ := hcolNo x (hX hx)
          exact ⟨y, mem_neighborsInRow.mpr ⟨hyR, x, hx, hadj⟩⟩
        obtain ⟨V₀, hV₀, hvc⟩ := exists_sdiff_hole_of_ssubset hXne
          (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hXall⟩) hNne hNR
        have hv := hhole V₀ hV₀
        have hsub := Finset.card_le_card (neighborsInRow_subset G T X)
        rw [hvc, T.long_of_le hle] at hv; omega

/-- Sharp characterization of `SatisfiesHall` without `NoIsolated`: the hole condition plus
non-isolatedness and the total neighborhood bound on the shorter side. -/
theorem satisfiesHall_iff_satisfiesHoleCondition_and_total (G : SimpleGraph V) (T : Brick V) :
    SatisfiesHall G T ↔
      SatisfiesHoleCondition G T ∧
        (T.col.card ≤ T.row.card →
          (∀ x ∈ T.col, ∃ y ∈ T.row, G.Adj x y) ∧
            T.col.card ≤ (neighborsInRow G T T.col).card) ∧
        (T.row.card ≤ T.col.card →
          (∀ y ∈ T.row, ∃ x ∈ T.col, G.Adj x y) ∧
            T.row.card ≤ (neighborsInCol G T T.row).card) := by
  refine ⟨fun h ↦ ⟨h.satisfiesHoleCondition, fun hle ↦ ⟨fun x hx ↦ ?_, h.1 hle T.col
      Finset.Subset.rfl⟩, fun hge ↦ ⟨fun y hy ↦ ?_, h.2 hge T.row Finset.Subset.rfl⟩⟩,
    fun ⟨hhole, hcol, hrow⟩ ↦ ⟨fun hle ↦ satisfiesColHall_of_hole_and_total hhole hle
        (hcol hle).1 (hcol hle).2, fun hge ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := Finset.one_le_card.mp (Finset.card_singleton x ▸
      h.1 hle {x} (Finset.singleton_subset_iff.mpr hx))
    obtain ⟨hyR, x', hx', hadj⟩ := mem_neighborsInRow.mp hy
    exact ⟨y, hyR, Finset.mem_singleton.mp hx' ▸ hadj⟩
  · obtain ⟨x, hx⟩ := Finset.one_le_card.mp (Finset.card_singleton y ▸
      h.2 hge {y} (Finset.singleton_subset_iff.mpr hy))
    obtain ⟨hxC, y', hy', hadj⟩ := mem_neighborsInCol.mp hx
    exact ⟨x, hxC, (Finset.mem_singleton.mp hy' ▸ hadj).symm⟩
  · rw [← satisfiesColHall_transpose_iff]
    refine satisfiesColHall_of_hole_and_total ((satisfiesHoleCondition_transpose_iff G T).mpr hhole)
      (by simpa) (fun y hy ↦ ?_) (by simpa using (hrow hge).2)
    obtain ⟨x, hx, hadj⟩ := (hrow hge).1 y hy; exact ⟨x, hx, hadj.symm⟩

/-- Under `NoIsolated G T`, `SatisfiesHall G T` and `SatisfiesHoleCondition G T` are equivalent. -/
theorem satisfiesHall_iff_satisfiesHoleCondition {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) : SatisfiesHall G T ↔ SatisfiesHoleCondition G T := by
  rw [satisfiesHall_iff_satisfiesHoleCondition_and_total, hno.neighborsInRow_col,
    hno.neighborsInCol_row]
  exact ⟨And.left, fun h ↦ ⟨h, fun hle ↦ ⟨hno.1, hle⟩, fun hge ↦ ⟨hno.2, hge⟩⟩⟩

/-- Under `NoIsolated G T`, `T` contains a grid matching of size `T.small` iff `T` satisfies the
hole condition. -/
theorem exists_isGridMatching_card_small_iff_satisfiesHoleCondition {G : SimpleGraph V}
    {T : Brick V} (hno : NoIsolated G T) :
    (∃ M : Finset (V × V), IsGridMatching G T M ∧ M.card = T.small) ↔
      SatisfiesHoleCondition G T :=
  (exists_isGridMatching_card_small_iff_satisfiesHall G T).trans
    (satisfiesHall_iff_satisfiesHoleCondition hno)

/-- Under `NoIsolated G T`, `maxMatchingSize G T = T.small` iff `T` satisfies the hole condition.
-/
theorem maxMatchingSize_eq_small_iff_satisfiesHoleCondition {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) :
    maxMatchingSize G T = T.small ↔ SatisfiesHoleCondition G T :=
  (maxMatchingSize_eq_small_iff_satisfiesHall G T).trans
    (satisfiesHall_iff_satisfiesHoleCondition hno)

/-- Ambient connected, isolated-free, non-complete $3 \times 3$ graph on `Fin 6` (columns
`{0, 1, 2}`, rows `{3, 4, 5}`). -/
@[expose] def holeHallSubBrickAmbientGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ (v = 3 ∨ v = 5)) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ (v = 4 ∨ v = 5))) ∨
    ((v = 0 ∧ (u = 3 ∨ u = 5)) ∨ (v = 1 ∧ u = 5) ∨ (v = 2 ∧ (u = 4 ∨ u = 5)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩
instance : DecidableRel holeHallSubBrickAmbientGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    ((u = 0 ∧ (v = 3 ∨ v = 5)) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ (v = 4 ∨ v = 5))) ∨
    ((v = 0 ∧ (u = 3 ∨ u = 5)) ∨ (v = 1 ∧ u = 5) ∨ (v = 2 ∧ (u = 4 ∨ u = 5)))))

/-- Ambient $3 \times 3$ brick on `Fin 6` with columns `{0, 1, 2}` and rows `{3, 4, 5}`. -/
@[expose] def holeHallSubBrickAmbientBrick : Brick (Fin 6) :=
  ⟨{3, 4, 5}, {0, 1, 2}, by decide, by decide, by decide⟩

/-- A $2 \times 2$ sub-brick `{3, 4} × {0, 1}` of `holeHallSubBrickAmbientBrick` with isolated
row `4` and isolated column `1`. -/
@[expose] def holeHallCounterexampleSubBrick : Brick (Fin 6) :=
  ⟨{3, 4}, {0, 1}, by decide, by decide, by decide⟩

/-- Ambient properties of `holeHallSubBrickAmbientBrick`: bipartite, connected, `NoIsolated`, and
not complete bipartite. -/
theorem holeHallSubBrickAmbient_properties :
    IsAmbientGraph holeHallSubBrickAmbientGraph holeHallSubBrickAmbientBrick ∧
      holeHallSubBrickAmbientGraph.Connected ∧
      NoIsolated holeHallSubBrickAmbientGraph holeHallSubBrickAmbientBrick ∧
      ¬ IsCompleteBipartiteBrick holeHallSubBrickAmbientGraph holeHallSubBrickAmbientBrick := by
  refine ⟨⟨⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩,
    by ext v; simp [holeHallSubBrickAmbientBrick]; omega⟩,
    ⟨fun u v ↦ ?_⟩, by rw [noIsolated_def]; decide, by rw [isCompleteBipartiteBrick_def]; decide⟩
  have hto5 : ∀ x : Fin 6, holeHallSubBrickAmbientGraph.Reachable x 5 := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide :
          holeHallSubBrickAmbientGraph.Adj 3 0)).trans (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide :
          holeHallSubBrickAmbientGraph.Adj 4 2)).trans (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Reachable.refl 5
  exact (hto5 u).trans (hto5 v).symm

/-- Sub-brick counterexample without `NoIsolated`: satisfies `SatisfiesHoleCondition` while failing
`SatisfiesHall` (`maxMatchingSize = 1 < 2 = small`). -/
theorem holeHallCounterexampleSubBrick_counterexample :
    IsSubBrick holeHallCounterexampleSubBrick holeHallSubBrickAmbientBrick ∧
      SatisfiesHoleCondition holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick ∧
      ¬ SatisfiesHall holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick ∧
      maxMatchingSize holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick = 1 ∧
      holeHallCounterexampleSubBrick.small = 2 := by
  have hsmall : holeHallCounterexampleSubBrick.small = 2 := by rw [Brick.small_def]; decide
  have hhole :
      SatisfiesHoleCondition holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick := by
    intro V₀ hV₀; have hv := hV₀.vcount_le_vcount_sub_two
    have hvc : holeHallCounterexampleSubBrick.vcount = 4 := by rw [Brick.vcount_def]; decide
    have hlg : holeHallCounterexampleSubBrick.long = 2 := by rw [Brick.long_def]; decide
    omega
  have hnotHall :
      ¬ SatisfiesHall holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick := fun hHall ↦ by
    have hcol := hHall.1 (by decide) {0, 1} (by decide)
    have hN : neighborsInRow holeHallSubBrickAmbientGraph holeHallCounterexampleSubBrick {0, 1} =
        {3} := by ext y; simp only [mem_neighborsInRow]; fin_cases y <;> decide
    rw [hN] at hcol; revert hcol; decide
  refine ⟨by rw [isSubBrick_iff]; decide, hhole, hnotHall,
    Nat.le_antisymm (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_) ?_, hsmall⟩
  · have hle : M.card ≤ 2 := hsmall ▸ hM.card_le_small
    by_contra! hgt; exact hnotHall ((exists_isGridMatching_card_small_iff_satisfiesHall _ _).mp
      ⟨M, hM, by omega⟩)
  · exact (isGridMatching_singleton (c := (3, 0)) (by decide) (by decide)
      (hasDot_iff _ _ |>.mpr (by decide))).card_le_maxMatchingSize

end HallAndHole

section DeficienciesAndMatchingUnion

variable {V : Type*}

/-- Left (column-side) deficiency $\sigma_A(G, T_0) = \max_{X \subseteq \mathrm{col}(T_0)}
(|X| - |N(X)|)$. -/
@[expose] noncomputable def sigmaA (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sSup {d : ℕ | ∃ X ⊆ T₀.col, X.card - (neighborsInRow G T₀ X).card = d}
theorem sigmaA_def (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaA G T₀ = sSup {d : ℕ | ∃ X ⊆ T₀.col, X.card - (neighborsInRow G T₀ X).card = d} := rfl

/-- Right (row-side) deficiency $\sigma_B(G, T_0) = \max_{Y \subseteq \mathrm{row}(T_0)}
(|Y| - |N(Y)|)$. -/
@[expose] noncomputable def sigmaB (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sSup {d : ℕ | ∃ Y ⊆ T₀.row, Y.card - (neighborsInCol G T₀ Y).card = d}
theorem sigmaB_def (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaB G T₀ = sSup {d : ℕ | ∃ Y ⊆ T₀.row, Y.card - (neighborsInCol G T₀ Y).card = d} := rfl
@[simp] theorem sigmaA_transpose (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaA G T₀.transpose = sigmaB G T₀ := rfl
@[simp] theorem sigmaB_transpose (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaB G T₀.transpose = sigmaA G T₀ := rfl
@[simp] theorem sigmaA_brickGraph (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaA (brickGraph G T₀) T₀ = sigmaA G T₀ := by
  simp only [sigmaA_def]; congr 1; ext d
  exact exists_congr fun _ ↦ and_congr_right fun hX ↦ by rw [neighborsInRow_brickGraph_of_subset hX]
@[simp] theorem sigmaB_brickGraph (G : SimpleGraph V) (T₀ : Brick V) :
    sigmaB (brickGraph G T₀) T₀ = sigmaB G T₀ := by
  simpa only [brickGraph_transpose, sigmaA_transpose] using sigmaA_brickGraph G T₀.transpose

private lemma bddAbove_sigmaA (G : SimpleGraph V) (T₀ : Brick V) :
    BddAbove {d : ℕ | ∃ X ⊆ T₀.col, X.card - (neighborsInRow G T₀ X).card = d} :=
  ⟨T₀.col.card, fun _ ⟨_, hX, hd⟩ ↦ hd ▸ (Nat.sub_le _ _).trans (Finset.card_le_card hX)⟩
private lemma bddAbove_sigmaB (G : SimpleGraph V) (T₀ : Brick V) :
    BddAbove {d : ℕ | ∃ Y ⊆ T₀.row, Y.card - (neighborsInCol G T₀ Y).card = d} :=
  bddAbove_sigmaA G T₀.transpose
theorem le_sigmaA {G : SimpleGraph V} {T₀ : Brick V} {X : Finset V} (hX : X ⊆ T₀.col) :
    X.card - (neighborsInRow G T₀ X).card ≤ sigmaA G T₀ :=
  le_csSup (bddAbove_sigmaA G T₀) ⟨X, hX, rfl⟩
theorem le_sigmaB {G : SimpleGraph V} {T₀ : Brick V} {Y : Finset V} (hY : Y ⊆ T₀.row) :
    Y.card - (neighborsInCol G T₀ Y).card ≤ sigmaB G T₀ :=
  le_sigmaA (T₀ := T₀.transpose) hY
theorem sigmaA_le_iff {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ} :
    sigmaA G T₀ ≤ k ↔ ∀ X ⊆ T₀.col, X.card - (neighborsInRow G T₀ X).card ≤ k :=
  ⟨fun h _ hX ↦ (le_sigmaA hX).trans h,
    fun h ↦ csSup_le ⟨0, ∅, Finset.empty_subset _, by simp⟩ fun _ ⟨_, hX, hd⟩ ↦ hd ▸ h _ hX⟩
theorem sigmaB_le_iff {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ} :
    sigmaB G T₀ ≤ k ↔ ∀ Y ⊆ T₀.row, Y.card - (neighborsInCol G T₀ Y).card ≤ k :=
  sigmaA_le_iff (T₀ := T₀.transpose)

/-- Every non-excessive brick `T₀` contains at least one maximum hole. -/
theorem exists_isMaxHole_of_not_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (hne : ¬ IsExcessive G T₀) : ∃ V₀, IsMaxHole G T₀ V₀ := by
  refine exists_isMaxHole (by_contra fun hno ↦ hne ?_)
  have h0 := (alphaP_eq_zero_iff G T₀).mpr hno; have := T₀.long_pos
  rw [isExcessive_iff, characteristic_def, h0]; omega

/-- For any maximum hole `V₀` in a vertically oriented brick `T₀` with `NoIsolated`, its column set
achieves deficiency `deficit G T₀`. -/
theorem IsMaxHole.col_sub_neighborsInRow_eq_deficit {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) (hle : T₀.col.card ≤ T₀.row.card) :
    (V₀.col.card : ℤ) - (neighborsInRow G T₀ V₀.col).card = deficit G T₀ := by
  classical
  have hcard : V₀.row.card = T₀.row.card - (neighborsInRow G T₀ V₀.col).card := by
    rw [hmh.row_eq_sdiff_neighborsInRow hno,
      Finset.card_sdiff_of_subset (neighborsInRow_subset G T₀ V₀.col)]
  have hsub := Finset.card_le_card (neighborsInRow_subset G T₀ V₀.col)
  have hv := hmh.vcount_eq_alphaP
  rw [Brick.vcount_def] at hv; rw [deficit_eq_sub, T₀.long_of_le hle]; omega

/-- For any maximum hole `V₀` in a vertically oriented brick `T₀` with `NoIsolated`, its row set
achieves deficiency `(T₀.row.card - T₀.col.card) + deficit G T₀`. -/
theorem IsMaxHole.row_sub_neighborsInCol_eq_deficit {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) (hle : T₀.col.card ≤ T₀.row.card) :
    (V₀.row.card : ℤ) - (neighborsInCol G T₀ V₀.row).card =
      ((T₀.row.card : ℤ) - (T₀.col.card : ℤ)) + deficit G T₀ := by
  classical
  have hcard : V₀.col.card = T₀.col.card - (neighborsInCol G T₀ V₀.row).card := by
    rw [hmh.col_eq_sdiff_neighborsInCol hno,
      Finset.card_sdiff_of_subset (neighborsInCol_subset G T₀ V₀.row)]
  have hsub := Finset.card_le_card (neighborsInCol_subset G T₀ V₀.row)
  have hv := hmh.vcount_eq_alphaP
  rw [Brick.vcount_def] at hv; rw [deficit_eq_sub, T₀.long_of_le hle]; omega

/-- For a non-excessive vertically oriented brick `T₀` with `NoIsolated`,
`(sigmaA G T₀ : ℤ) = deficit G T₀`. -/
theorem coe_sigmaA_eq_deficit {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) :
    (sigmaA G T₀ : ℤ) = deficit G T₀ := by
  classical
  obtain ⟨V₀, hmh⟩ := exists_isMaxHole_of_not_isExcessive hne
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hmh_col := hmh.col_sub_neighborsInRow_eq_deficit hno hle
  have hle_sigma : deficit G T₀ ≤ (sigmaA G T₀ : ℤ) := by
    have hs := le_sigmaA (G := G) hmh.1.1.2.subset; omega
  have hsigma_le : sigmaA G T₀ ≤ (deficit G T₀).toNat := by
    rw [sigmaA_le_iff]; intro X hX
    by_cases hXe : X = ∅
    · subst hXe; simp
    · by_cases hXall : X = T₀.col
      · subst hXall; rw [hno.neighborsInRow_col]; omega
      · by_cases hNR : neighborsInRow G T₀ X = T₀.row
        · rw [hNR]; have := Finset.card_le_card hX; omega
        · have hXne := Finset.nonempty_iff_ne_empty.mpr hXe
          obtain ⟨Z, hZ, hvc⟩ := exists_sdiff_hole_of_ssubset hXne
            (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hXall⟩)
            (hno.neighborsInRow_nonempty hX hXne) hNR
          have hv := hvc ▸ hZ.vcount_le_alphaP
          have hsub := Finset.card_le_card (neighborsInRow_subset G T₀ X)
          rw [deficit_eq_sub, T₀.long_of_le hle] at hdef ⊢; omega
  omega

/-- For a non-excessive vertically oriented brick `T₀` with `NoIsolated`,
`(sigmaB G T₀ : ℤ) = (T₀.row.card - T₀.col.card) + deficit G T₀`. -/
theorem coe_sigmaB_eq_imb_add_deficit {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) :
    (sigmaB G T₀ : ℤ) = ((T₀.row.card : ℤ) - (T₀.col.card : ℤ)) + deficit G T₀ := by
  classical
  obtain ⟨V₀, hmh⟩ := exists_isMaxHole_of_not_isExcessive hne
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hmh_row := hmh.row_sub_neighborsInCol_eq_deficit hno hle
  have hle_sigma : ((T₀.row.card : ℤ) - (T₀.col.card : ℤ)) + deficit G T₀ ≤ (sigmaB G T₀ : ℤ) := by
    have hs := le_sigmaB (G := G) hmh.1.1.1.subset; omega
  have hsigma_le : sigmaB G T₀ ≤ (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat := by
    rw [sigmaB_le_iff]; intro Y hY
    by_cases hYe : Y = ∅
    · subst hYe; simp
    · by_cases hYall : Y = T₀.row
      · subst hYall; rw [hno.neighborsInCol_row]; omega
      · by_cases hNC : neighborsInCol G T₀ Y = T₀.col
        · rw [hNC]; have := Finset.card_le_card hY; omega
        · have hYne := Finset.nonempty_iff_ne_empty.mpr hYe
          have hnoT : NoIsolated G T₀.transpose := (noIsolated_transpose_iff G T₀).mpr hno
          obtain ⟨Z, hZ, hvc⟩ := exists_sdiff_hole_of_ssubset (T := T₀.transpose) hYne
            (Finset.ssubset_iff_subset_ne.mpr ⟨hY, hYall⟩)
            (hnoT.neighborsInRow_nonempty hY hYne) hNC
          have hv : Z.vcount ≤ alphaP G T₀ := by
            simpa only [alphaP_transpose] using hZ.vcount_le_alphaP
          rw [hvc] at hv; simp only [Brick.transpose_row, neighborsInRow_transpose] at hv
          have hsub := Finset.card_le_card (neighborsInCol_subset G T₀ Y)
          rw [deficit_eq_sub, T₀.long_of_le hle] at hdef ⊢; omega
  omega

/-- Classical deficiency identity $\sigma_B(G, T_0) - \sigma_A(G, T_0) = |\mathrm{row}(T_0)| -
|\mathrm{col}(T_0)|$. -/
theorem sigmaB_sub_sigmaA {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) :
    (sigmaB G T₀ : ℤ) - (sigmaA G T₀ : ℤ) = (T₀.row.card : ℤ) - (T₀.col.card : ℤ) := by
  rw [coe_sigmaB_eq_imb_add_deficit hno hle hne, coe_sigmaA_eq_deficit hno hle hne]; omega

/-- Imbalance and side-length identities for the vertical and horizontal auxiliary bricks of a
maximum hole in a non-excessive vertically oriented brick. -/
theorem IsMaxHole.aux_imb_and_long {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) :
    (vertAux T₀ V₀ hmh.1.1).imb = (deficit G T₀).toNat ∧
      (horizAux T₀ V₀ hmh.1.1).imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
      (vertAux T₀ V₀ hmh.1.1).long = V₀.col.card ∧
      (horizAux T₀ V₀ hmh.1.1).long = V₀.row.card ∧
      ((vertAux T₀ V₀ hmh.1.1).IsHorizontal ↔ 0 < deficit G T₀) ∧
      ((vertAux T₀ V₀ hmh.1.1).IsBalanced ↔ deficit G T₀ = 0) ∧
      ((horizAux T₀ V₀ hmh.1.1).IsVertical ↔
        0 < (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat) ∧
      ((horizAux T₀ V₀ hmh.1.1).IsBalanced ↔
        (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat = 0) := by
  classical
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hv := hmh.vcount_eq_alphaP
  have hr_sub := Finset.card_le_card hmh.1.1.1.subset
  have hc_sub := Finset.card_le_card hmh.1.1.2.subset
  have hr_v : (vertAux T₀ V₀ hmh.1.1).row.card = T₀.row.card - V₀.row.card := by
    rw [vertAux_row, Finset.card_sdiff_of_subset hmh.1.1.1.subset]
  have hc_v : (vertAux T₀ V₀ hmh.1.1).col.card = V₀.col.card := by rw [vertAux_col]
  have hr_h : (horizAux T₀ V₀ hmh.1.1).row.card = V₀.row.card := by rw [horizAux_row]
  have hc_h : (horizAux T₀ V₀ hmh.1.1).col.card = T₀.col.card - V₀.col.card := by
    rw [horizAux_col, Finset.card_sdiff_of_subset hmh.1.1.2.subset]
  rw [Brick.vcount_def] at hv; rw [deficit_eq_sub, T₀.long_of_le hle] at hdef ⊢
  exact ⟨by rw [Brick.imb_def, hr_v, hc_v]; omega, by rw [Brick.imb_def, hr_h, hc_h]; omega,
    by rw [Brick.long_def, hr_v, hc_v]; omega, by rw [Brick.long_def, hr_h, hc_h]; omega,
    by rw [Brick.isHorizontal_iff, hr_v, hc_v]; omega,
    by rw [Brick.isBalanced_iff, hc_v, hr_v]; omega,
    by rw [Brick.isVertical_iff, hc_h, hr_h]; omega,
    by rw [Brick.isBalanced_iff, hc_h, hr_h]; omega⟩

/-- For any brick `T₀` and any maximum hole `V₀` in `T₀`, the vertical auxiliary brick
`vertAux T₀ V₀ hmh.1.1` is not deficient. -/
theorem not_isDeficient_vertAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : ¬ IsDeficient G (vertAux T₀ V₀ hmh.1.1) := by
  classical
  rw [← satisfiesHoleCondition_iff_not_isDeficient]; intro V₁ hV₁
  have hrsub : V₁.row ⊆ T₀.row \ V₀.row := by simpa only [vertAux_row] using hV₁.1.1.subset
  have hcsub : V₁.col ⊆ V₀.col := by simpa only [vertAux_col] using hV₁.1.2.subset
  have hdisjR : Disjoint V₀.row V₁.row :=
    Finset.disjoint_left.mpr fun y hy₀ hy₁ ↦ (Finset.mem_sdiff.mp (hrsub hy₁)).2 hy₀
  have hunion_sub : V₀.row ∪ V₁.row ⊆ T₀.row :=
    Finset.union_subset hmh.1.1.1.subset (hrsub.trans Finset.sdiff_subset)
  have hvert_row_card : (vertAux T₀ V₀ hmh.1.1).row.card = T₀.row.card - V₀.row.card := by
    rw [vertAux_row, Finset.card_sdiff_of_subset hmh.1.1.1.subset]
  by_cases hfull : V₀.row ∪ V₁.row = T₀.row
  · have hsum : V₀.row.card + V₁.row.card = T₀.row.card := by
      rw [← Finset.card_union_of_disjoint hdisjR, hfull]
    have hV₁_col_lt : V₁.col.card < V₀.col.card :=
      Finset.card_lt_card (vertAux_col T₀ V₀ hmh.1.1 ▸ hV₁.1.2)
    have hV₁_row_lt := Finset.card_lt_card hV₁.1.1
    rw [Brick.vcount_def, Brick.long_def, hvert_row_card, vertAux_col]; omega
  · have hunion_ss : V₀.row ∪ V₁.row ⊂ T₀.row :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hunion_sub, hfull⟩
    have hV₁_col_ss : V₁.col ⊂ T₀.col :=
      lt_of_le_of_lt (by simpa only [vertAux_col] using hV₁.1.2.subset) hmh.1.1.2
    let Z : Brick V := Brick.mk (V₀.row ∪ V₁.row) V₁.col
      (V₁.row_nonempty.mono Finset.subset_union_right) V₁.col_nonempty
      (T₀.disjoint.mono (hcsub.trans hmh.1.1.2.subset) hunion_sub)
    have hZ : IsHole G T₀ Z := ⟨⟨hunion_ss, hV₁_col_ss⟩, fun x hx y hy hadj ↦
      (Finset.mem_union.mp hy).elim (fun hy₀ ↦ hmh.1.2 x (hcsub hx) y hy₀ hadj)
        (fun hy₁ ↦ hV₁.2 x hx y hy₁ hadj)⟩
    have hle := hmh.2 Z hZ
    rw [Brick.vcount_def, Brick.vcount_def, Finset.card_union_of_disjoint hdisjR] at hle
    dsimp only [Z] at hle
    have hV₁_row_le : V₁.row.card ≤ T₀.row.card - V₀.row.card := by
      simpa only [← hvert_row_card] using Finset.card_le_card hV₁.1.1.subset
    rw [Brick.vcount_def, Brick.long_def, vertAux_col, hvert_row_card]; omega

/-- For any brick `T₀` and any maximum hole `V₀` in `T₀`, the horizontal auxiliary brick
`horizAux T₀ V₀ hmh.1.1` is not deficient. -/
theorem not_isDeficient_horizAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : ¬ IsDeficient G (horizAux T₀ V₀ hmh.1.1) := by
  have h := not_isDeficient_vertAux ((isMaxHole_transpose_iff G T₀ V₀).mpr hmh)
  rwa [vertAux_transpose_eq_transpose_horizAux T₀ V₀ hmh.1.1, isDeficient_transpose_iff] at h

theorem satisfiesHoleCondition_vertAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : SatisfiesHoleCondition G (vertAux T₀ V₀ hmh.1.1) :=
  (satisfiesHoleCondition_iff_not_isDeficient _ _).mpr (not_isDeficient_vertAux hmh)

theorem satisfiesHoleCondition_horizAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : SatisfiesHoleCondition G (horizAux T₀ V₀ hmh.1.1) :=
  (satisfiesHoleCondition_iff_not_isDeficient _ _).mpr (not_isDeficient_horizAux hmh)

/-- Under `NoIsolated G T₀`, both `vertAux` and `horizAux` satisfy `SatisfiesHall` and have
matching number equal to `small`. -/
theorem IsMaxHole.aux_satisfiesHall_and_maxMatchingSize {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    SatisfiesHall G (vertAux T₀ V₀ hmh.1.1) ∧
      SatisfiesHall G (horizAux T₀ V₀ hmh.1.1) ∧
      maxMatchingSize G (vertAux T₀ V₀ hmh.1.1) = (vertAux T₀ V₀ hmh.1.1).small ∧
      maxMatchingSize G (horizAux T₀ V₀ hmh.1.1) = (horizAux T₀ V₀ hmh.1.1).small := by
  have hh₁ := (satisfiesHall_iff_satisfiesHoleCondition (hmh.noIsolated_vertAux hno)).mpr
    (satisfiesHoleCondition_vertAux hmh)
  have hh₂ := (satisfiesHall_iff_satisfiesHoleCondition (hmh.noIsolated_horizAux hno)).mpr
    (satisfiesHoleCondition_horizAux hmh)
  exact ⟨hh₁, hh₂, (maxMatchingSize_eq_small_iff_satisfiesHall _ _).mpr hh₁,
    (maxMatchingSize_eq_small_iff_satisfiesHall _ _).mpr hh₂⟩

private lemma aux_small_of_long_le_vcount {V : Type*} {T₀ V₀ : Brick V}
    (hp : IsProperBrick V₀ T₀) (hle : T₀.long ≤ V₀.vcount) :
    (vertAux T₀ V₀ hp).small = T₀.row.card - V₀.row.card ∧
      (horizAux T₀ V₀ hp).small = T₀.col.card - V₀.col.card ∧
      (vertAux T₀ V₀ hp).small + (horizAux T₀ V₀ hp).small =
        T₀.small - (V₀.vcount - T₀.long) := by
  classical
  have hr_v : (vertAux T₀ V₀ hp).row.card = T₀.row.card - V₀.row.card := by
    rw [vertAux_row, Finset.card_sdiff_of_subset hp.1.subset]
  have hc_v : (vertAux T₀ V₀ hp).col.card = V₀.col.card := by rw [vertAux_col]
  have hr_h : (horizAux T₀ V₀ hp).row.card = V₀.row.card := by rw [horizAux_row]
  have hc_h : (horizAux T₀ V₀ hp).col.card = T₀.col.card - V₀.col.card := by
    rw [horizAux_col, Finset.card_sdiff_of_subset hp.2.subset]
  have hr_sub := Finset.card_le_card hp.1.subset
  have hc_sub := Finset.card_le_card hp.2.subset
  rw [Brick.vcount_def, Brick.long_def] at hle ⊢
  have hs1 : (vertAux T₀ V₀ hp).small = T₀.row.card - V₀.row.card := by
    rw [Brick.small_def, hr_v, hc_v]
    have := le_max_left T₀.row.card T₀.col.card; exact min_eq_left (by omega)
  have hs2 : (horizAux T₀ V₀ hp).small = T₀.col.card - V₀.col.card := by
    rw [Brick.small_def, hr_h, hc_h]
    have := le_max_right T₀.row.card T₀.col.card; exact min_eq_right (by omega)
  refine ⟨hs1, hs2, ?_⟩
  rw [hs1, hs2, Brick.small_def]
  rcases le_total T₀.row.card T₀.col.card with hrc | hcr
  · rw [max_eq_right hrc] at hle; rw [min_eq_left hrc, max_eq_right hrc]; omega
  · rw [max_eq_left hcr] at hle; rw [min_eq_right hcr, max_eq_left hcr]; omega

theorem IsMaxHole.vertAux_small_add_horizAux_small {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hne : ¬ IsExcessive G T₀) :
    (vertAux T₀ V₀ hmh.1.1).small + (horizAux T₀ V₀ hmh.1.1).small =
      T₀.small - (deficit G T₀).toNat := by
  have hv := hmh.vcount_eq_alphaP
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  rw [deficit_eq_sub] at hdef ⊢
  rw [(aux_small_of_long_le_vcount hmh.1.1 (by omega)).2.2]; congr 1; omega

private lemma card_matching_add_inter_remoteMate_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T₀ V₀ : Brick V} {M : Finset (V × V)} (hV₀ : IsHole G T₀ V₀)
    (hM : IsGridMatching G T₀ M) :
    M.card + (M.filter fun c ↦
        c.1 ∈ (remoteMate T₀ V₀ hV₀.1).row ∧ c.2 ∈ (remoteMate T₀ V₀ hV₀.1).col).card ≤
      (T₀.row.card - V₀.row.card) + (T₀.col.card - V₀.col.card) := by
  let M_U : Finset (V × V) := M.filter fun c ↦
    c.1 ∈ (remoteMate T₀ V₀ hV₀.1).row ∧ c.2 ∈ (remoteMate T₀ V₀ hV₀.1).col
  let M_rowRest : Finset (V × V) := M.filter fun c ↦ c.1 ∈ T₀.row \ V₀.row
  let M_colRest : Finset (V × V) := M.filter fun c ↦ c.2 ∈ T₀.col \ V₀.col
  have h3 : M_rowRest.card ≤ T₀.row.card - V₀.row.card := by
    rw [← Finset.card_sdiff_of_subset hV₀.1.1.subset]
    exact Finset.card_le_card_of_injOn Prod.fst (fun _ hc ↦ (Finset.mem_filter.mp hc).2)
      (hM.injOn_fst.mono (Finset.filter_subset _ _))
  have h4 : M_colRest.card ≤ T₀.col.card - V₀.col.card := by
    rw [← Finset.card_sdiff_of_subset hV₀.1.2.subset]
    exact Finset.card_le_card_of_injOn Prod.snd (fun _ hc ↦ (Finset.mem_filter.mp hc).2)
      (hM.injOn_snd.mono (Finset.filter_subset _ _))
  have hpart₁ : M_rowRest ∪ M_colRest = M := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, M_rowRest, M_colRest]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hcM ↦ ?_⟩
    have hcT := hM.1 c hcM
    by_cases hy : c.1 ∈ V₀.row
    · exact Or.inr ⟨hcM, hcT.2.1, fun hx ↦ hV₀.2 c.2 hx c.1 hy hcT.2.2⟩
    · exact Or.inl ⟨hcM, hcT.1, hy⟩
  have hinter₁ : M_rowRest ∩ M_colRest = M_U := by
    ext c; simp only [Finset.mem_inter, Finset.mem_filter, remoteMate_row, remoteMate_col,
      M_rowRest, M_colRest, M_U]; tauto
  have hcard1 : M.card + M_U.card = M_rowRest.card + M_colRest.card := by
    rw [← hpart₁, ← hinter₁]; exact Finset.card_union_add_card_inter M_rowRest M_colRest
  change M.card + M_U.card ≤ _; omega

private lemma isGridMatching_union_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (hV₀ : IsHole G T₀ V₀) {M₁ M₂ : Finset (V × V)}
    (hM₁ : IsGridMatching G (vertAux T₀ V₀ hV₀.1) M₁)
    (hM₂ : IsGridMatching G (horizAux T₀ V₀ hV₀.1) M₂) :
    Disjoint M₁ M₂ ∧ IsGridMatching G T₀ (M₁ ∪ M₂) := by
  have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
    Finset.notMem_sdiff_of_mem_right (horizAux_row T₀ V₀ hV₀.1 ▸ (hM₂.1 c hc₂).1)
      (vertAux_row T₀ V₀ hV₀.1 ▸ (hM₁.1 c hc₁).1)
  refine ⟨hdisj, ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne' ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · exact (hM₁.mono (isSubBrick_vertAux T₀ V₀ hV₀.1)).1 c hc₁
    · exact (hM₂.mono (isSubBrick_horizAux T₀ V₀ hV₀.1)).1 c hc₂
  · rcases Finset.mem_union.mp hc₁ with hc₁' | hc₁' <;>
      rcases Finset.mem_union.mp hc₂ with hc₂' | hc₂'
    · exact hM₁.2 c₁ hc₁' c₂ hc₂' hne'
    · refine ⟨fun heq ↦ Finset.notMem_sdiff_of_mem_right
          (heq ▸ horizAux_row T₀ V₀ hV₀.1 ▸ (hM₂.1 c₂ hc₂').1)
          (vertAux_row T₀ V₀ hV₀.1 ▸ (hM₁.1 c₁ hc₁').1),
        fun heq ↦ Finset.notMem_sdiff_of_mem_right
          (heq ▸ vertAux_col T₀ V₀ hV₀.1 ▸ (hM₁.1 c₁ hc₁').2.1)
          (horizAux_col T₀ V₀ hV₀.1 ▸ (hM₂.1 c₂ hc₂').2.1)⟩
    · refine ⟨fun heq ↦ Finset.notMem_sdiff_of_mem_right
          (heq ▸ horizAux_row T₀ V₀ hV₀.1 ▸ (hM₂.1 c₁ hc₁').1)
          (vertAux_row T₀ V₀ hV₀.1 ▸ (hM₁.1 c₂ hc₂').1),
        fun heq ↦ Finset.notMem_sdiff_of_mem_right
          (heq ▸ vertAux_col T₀ V₀ hV₀.1 ▸ (hM₁.1 c₂ hc₂').2.1)
          (horizAux_col T₀ V₀ hV₀.1 ▸ (hM₂.1 c₁ hc₁').2.1)⟩
    · exact hM₂.2 c₁ hc₁' c₂ hc₂' hne'

private lemma IsMaxHole.long_le_vcount {V : Type*} {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hne : ¬ IsExcessive G T₀) : T₀.long ≤ V₀.vcount := by
  have hv := hmh.vcount_eq_alphaP
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  rw [deficit_eq_sub] at hdef; omega

/-- Under `NoIsolated G T₀` and `¬ IsExcessive G T₀` (for any orientation), `maxMatchingSize G T₀`
equals `T₀.small - (deficit G T₀).toNat`. -/
theorem maxMatchingSize_eq_small_sub_deficit {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) :
    maxMatchingSize G T₀ = T₀.small - (deficit G T₀).toNat := by
  classical
  obtain ⟨V₀, hmh⟩ := exists_isMaxHole_of_not_isExcessive hne
  obtain ⟨_, _, hm1, hm2⟩ := hmh.aux_satisfiesHall_and_maxMatchingSize hno
  obtain ⟨M₁, hM₁⟩ := exists_isMaxGridMatching G (vertAux T₀ V₀ hmh.1.1)
  obtain ⟨M₂, hM₂⟩ := exists_isMaxGridMatching G (horizAux T₀ V₀ hmh.1.1)
  obtain ⟨hdisj, hM₁₂⟩ := isGridMatching_union_aux hmh.1 hM₁.1 hM₂.1
  obtain ⟨hs1, hs2, _⟩ := aux_small_of_long_le_vcount hmh.1.1 (hmh.long_le_vcount hne)
  have hlower : T₀.small - (deficit G T₀).toNat ≤ maxMatchingSize G T₀ := by
    rw [← hmh.vertAux_small_add_horizAux_small hne, ← hm1, ← hm2, ← hM₁.card_eq_maxMatchingSize,
      ← hM₂.card_eq_maxMatchingSize, ← Finset.card_union_of_disjoint hdisj]
    exact hM₁₂.card_le_maxMatchingSize
  refine Nat.le_antisymm (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_) hlower
  have hcard := card_matching_add_inter_remoteMate_le hmh.1 hM
  rw [← hmh.vertAux_small_add_horizAux_small hne, hs1, hs2]; omega

/-- Explicit decomposition properties for any maximum grid matching `M` relative to a maximum
hole `V₀` in a non-excessive brick `T₀` with `NoIsolated`. -/
theorem IsMaxGridMatching.union_aux_parts [DecidableEq V] {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) (hmh : IsMaxHole G T₀ V₀)
    {M : Finset (V × V)} (hM : IsMaxGridMatching G T₀ M) :
    let M₁ := M.filter fun c ↦ c.2 ∈ V₀.col
    let M₂ := M.filter fun c ↦ c.1 ∈ V₀.row
    Disjoint M₁ M₂ ∧
      IsMaxGridMatching G (vertAux T₀ V₀ hmh.1.1) M₁ ∧
      IsMaxGridMatching G (horizAux T₀ V₀ hmh.1.1) M₂ ∧
      M = M₁ ∪ M₂ ∧
      ∀ c ∈ M, ¬ (c.1 ∈ (remoteMate T₀ V₀ hmh.1.1).row ∧
        c.2 ∈ (remoteMate T₀ V₀ hmh.1.1).col) := by
  obtain ⟨_, _, hm1, hm2⟩ := hmh.aux_satisfiesHall_and_maxMatchingSize hno
  have hnu := maxMatchingSize_eq_small_sub_deficit hno hne
  have hsum : (vertAux T₀ V₀ hmh.1.1).small + (horizAux T₀ V₀ hmh.1.1).small =
      maxMatchingSize G T₀ := (hmh.vertAux_small_add_horizAux_small hne).trans hnu.symm
  obtain ⟨hs1, hs2, _⟩ := aux_small_of_long_le_vcount hmh.1.1 (hmh.long_le_vcount hne)
  have hMcard : M.card = maxMatchingSize G T₀ := hM.card_eq_maxMatchingSize
  let M_U : Finset (V × V) := M.filter fun c ↦
    c.1 ∈ (remoteMate T₀ V₀ hmh.1.1).row ∧ c.2 ∈ (remoteMate T₀ V₀ hmh.1.1).col
  have hbounds : M.card + M_U.card ≤ (T₀.row.card - V₀.row.card) + (T₀.col.card - V₀.col.card) :=
    card_matching_add_inter_remoteMate_le hmh.1 hM.1
  have hMU0 : M_U = ∅ := Finset.card_eq_zero.mp (by omega)
  have hnoU : ∀ c ∈ M, ¬ (c.1 ∈ (remoteMate T₀ V₀ hmh.1.1).row ∧
      c.2 ∈ (remoteMate T₀ V₀ hmh.1.1).col) := fun c hc hmem ↦
    Finset.notMem_empty c (hMU0 ▸ Finset.mem_filter.mpr ⟨hc, hmem⟩)
  let M₁ : Finset (V × V) := M.filter fun c ↦ c.2 ∈ V₀.col
  let M₂ : Finset (V × V) := M.filter fun c ↦ c.1 ∈ V₀.row
  have hM₁_sub : IsGridMatching G (vertAux T₀ V₀ hmh.1.1) M₁ :=
    ⟨fun c hc ↦ let ⟨hcM, hcC⟩ := Finset.mem_filter.mp hc; let hcT := hM.1.1 c hcM
      ⟨vertAux_row T₀ V₀ hmh.1.1 ▸ Finset.mem_sdiff.mpr
        ⟨hcT.1, fun hcR ↦ hmh.1.2 c.2 hcC c.1 hcR hcT.2.2⟩,
       vertAux_col T₀ V₀ hmh.1.1 ▸ hcC, hcT.2.2⟩,
     fun c₁ hc₁ c₂ hc₂ hne' ↦
      hM.1.2 c₁ (Finset.filter_subset _ _ hc₁) c₂ (Finset.filter_subset _ _ hc₂) hne'⟩
  have hM₂_sub : IsGridMatching G (horizAux T₀ V₀ hmh.1.1) M₂ :=
    ⟨fun c hc ↦ let ⟨hcM, hcR⟩ := Finset.mem_filter.mp hc; let hcT := hM.1.1 c hcM
      ⟨horizAux_row T₀ V₀ hmh.1.1 ▸ hcR, horizAux_col T₀ V₀ hmh.1.1 ▸ Finset.mem_sdiff.mpr
        ⟨hcT.2.1, fun hcC ↦ hmh.1.2 c.2 hcC c.1 hcR hcT.2.2⟩, hcT.2.2⟩,
     fun c₁ hc₁ c₂ hc₂ hne' ↦
      hM.1.2 c₁ (Finset.filter_subset _ _ hc₁) c₂ (Finset.filter_subset _ _ hc₂) hne'⟩
  have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
    hmh.1.2 c.2 (Finset.mem_filter.mp hc₁).2 c.1 (Finset.mem_filter.mp hc₂).2
      (hM.1.1 c (Finset.mem_filter.mp hc₁).1).2.2
  have hMeq : M = M₁ ∪ M₂ := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, M₁, M₂]
    refine ⟨fun hcM ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hx : c.2 ∈ V₀.col
    · exact Or.inl ⟨hcM, hx⟩
    · by_cases hy : c.1 ∈ V₀.row
      · exact Or.inr ⟨hcM, hy⟩
      · have hcT := hM.1.1 c hcM
        exact (hnoU c hcM ⟨remoteMate_row T₀ V₀ hmh.1.1 ▸ Finset.mem_sdiff.mpr ⟨hcT.1, hy⟩,
          remoteMate_col T₀ V₀ hmh.1.1 ▸ Finset.mem_sdiff.mpr ⟨hcT.2.1, hx⟩⟩).elim
  have hc1le := hM₁_sub.card_le_small
  have hc2le := hM₂_sub.card_le_small
  have hcard_sum : M₁.card + M₂.card = maxMatchingSize G T₀ := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hMeq, hMcard]
  exact ⟨hdisj, (isMaxGridMatching_iff_card_eq hM₁_sub).mpr (by omega),
    (isMaxGridMatching_iff_card_eq hM₂_sub).mpr (by omega), hMeq, hnoU⟩

/-- For any maximum hole `V₀` in a non-excessive brick `T₀` with `NoIsolated` (of any orientation),
a grid matching `M` in `T₀` is maximum iff it decomposes as `M₁ ∪ M₂` for maximum grid matchings
`M₁` of `vertAux` and `M₂` of `horizAux`. -/
theorem isMaxGridMatching_iff_union_aux [DecidableEq V] {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) (hmh : IsMaxHole G T₀ V₀)
    (M : Finset (V × V)) :
    IsMaxGridMatching G T₀ M ↔
      ∃ M₁ M₂ : Finset (V × V),
        IsMaxGridMatching G (vertAux T₀ V₀ hmh.1.1) M₁ ∧
        IsMaxGridMatching G (horizAux T₀ V₀ hmh.1.1) M₂ ∧
        M = M₁ ∪ M₂ := by
  refine ⟨fun hM ↦ let hp := hM.union_aux_parts hno hne hmh
    ⟨_, _, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, ?_⟩
  rintro ⟨M₁, M₂, hM₁, hM₂, rfl⟩
  obtain ⟨_, _, hm1, hm2⟩ := hmh.aux_satisfiesHall_and_maxMatchingSize hno
  obtain ⟨hdisj, hM₁₂⟩ := isGridMatching_union_aux hmh.1 hM₁.1 hM₂.1
  refine (isMaxGridMatching_iff_card_eq hM₁₂).mpr ?_
  rw [Finset.card_union_of_disjoint hdisj, hM₁.card_eq_maxMatchingSize,
    hM₂.card_eq_maxMatchingSize, hm1, hm2, hmh.vertAux_small_add_horizAux_small hne,
    maxMatchingSize_eq_small_sub_deficit hno hne]

/-- A dot `cell` in `T` is *forbidden* if it belongs to no maximum grid matching of `T`. -/
@[expose] def IsForbiddenDot (G : SimpleGraph V) (T : Brick V) (cell : V × V) : Prop :=
  cell.1 ∈ T.row ∧ cell.2 ∈ T.col ∧ HasDot G cell ∧
    ∀ M : Finset (V × V), IsMaxGridMatching G T M → cell ∉ M

theorem isForbiddenDot_def (G : SimpleGraph V) (T : Brick V) (cell : V × V) :
    IsForbiddenDot G T cell ↔ cell.1 ∈ T.row ∧ cell.2 ∈ T.col ∧ HasDot G cell ∧
      ∀ M : Finset (V × V), IsMaxGridMatching G T M → cell ∉ M := by rfl

@[grind =] theorem isForbiddenDot_iff {G : SimpleGraph V} {T : Brick V} {cell : V × V} :
    IsForbiddenDot G T cell ↔ cell.1 ∈ T.row ∧ cell.2 ∈ T.col ∧ HasDot G cell ∧
      ∀ M : Finset (V × V), IsMaxGridMatching G T M → cell ∉ M := Iff.rfl

/-- In a non-excessive brick `T₀` with `NoIsolated`, every dot inside `remoteMate T₀ V₀ hmh.1.1` of
a maximum hole `V₀` is forbidden in `T₀` (and belongs to no matching of size `T₀.small`). -/
theorem isForbiddenDot_of_mem_remoteMate {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) (hmh : IsMaxHole G T₀ V₀)
    {cell : V × V} (hr : cell.1 ∈ (remoteMate T₀ V₀ hmh.1.1).row)
    (hc : cell.2 ∈ (remoteMate T₀ V₀ hmh.1.1).col) (hd : HasDot G cell) :
    IsForbiddenDot G T₀ cell ∧
      ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card = T₀.small → cell ∉ M := by
  classical
  have hr₀ : cell.1 ∈ T₀.row := (Finset.mem_sdiff.mp (remoteMate_row T₀ V₀ hmh.1.1 ▸ hr)).1
  have hc₀ : cell.2 ∈ T₀.col := (Finset.mem_sdiff.mp (remoteMate_col T₀ V₀ hmh.1.1 ▸ hc)).1
  have hforb : ∀ M : Finset (V × V), IsMaxGridMatching G T₀ M → cell ∉ M := fun M hM hmem ↦
    (hM.union_aux_parts hno hne hmh).2.2.2.2 cell hmem ⟨hr, hc⟩
  refine ⟨⟨hr₀, hc₀, hd, hforb⟩, fun M hM hcard hmem ↦ hforb M ?_ hmem⟩
  exact (isMaxGridMatching_iff_card_eq hM).mpr
    (hcard.trans (Nat.le_antisymm (maxMatchingSize_le_small G T₀)
      (hcard ▸ hM.card_le_maxMatchingSize)).symm)

/-- Optimality criterion: if a hole `V₀` in `T₀` (`NoIsolated G T₀`) has `T₀.long ≤ V₀.vcount`
and both auxiliary bricks `vertAux` and `horizAux` satisfy `SatisfiesHall`, then `V₀` is a
maximum hole and `maxMatchingSize G T₀ = T₀.small - (V₀.vcount - T₀.long)`. -/
theorem isMaxHole_and_maxMatchingSize_of_aux_satisfiesHall {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (hno : NoIsolated G T₀) (hV₀ : IsHole G T₀ V₀)
    (hle : T₀.long ≤ V₀.vcount)
    (hh₁ : SatisfiesHall G (vertAux T₀ V₀ hV₀.1))
    (hh₂ : SatisfiesHall G (horizAux T₀ V₀ hV₀.1)) :
    IsMaxHole G T₀ V₀ ∧ maxMatchingSize G T₀ = T₀.small - (V₀.vcount - T₀.long) := by
  classical
  have hne : ¬ IsExcessive G T₀ := by
    rw [isExcessive_iff_forall_isHole_vcount_lt_long]; push Not; exact ⟨V₀, hV₀, hle⟩
  obtain ⟨M₁, hM₁, hM₁c⟩ :=
    (exists_isGridMatching_card_small_iff_satisfiesHall G (vertAux T₀ V₀ hV₀.1)).mpr hh₁
  obtain ⟨M₂, hM₂, hM₂c⟩ :=
    (exists_isGridMatching_card_small_iff_satisfiesHall G (horizAux T₀ V₀ hV₀.1)).mpr hh₂
  obtain ⟨hdisj, hM₁₂⟩ := isGridMatching_union_aux hV₀ hM₁ hM₂
  have hsum := (aux_small_of_long_le_vcount hV₀.1 hle).2.2
  have hle_nu : T₀.small - (V₀.vcount - T₀.long) ≤ maxMatchingSize G T₀ := by
    rw [← hsum, ← hM₁c, ← hM₂c, ← Finset.card_union_of_disjoint hdisj]
    exact hM₁₂.card_le_maxMatchingSize
  have hnu := maxMatchingSize_eq_small_sub_deficit hno hne
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hv_le : V₀.vcount ≤ alphaP G T₀ := hV₀.vcount_le_alphaP
  have hα_le : alphaP G T₀ ≤ V₀.vcount := by
    have ha_le := alphaP_le_vcount_sub_two G T₀
    rw [← T₀.long_add_small] at ha_le; rw [hnu, deficit_eq_sub] at hle_nu
    rw [deficit_eq_sub] at hdef; omega
  have hmh : IsMaxHole G T₀ V₀ :=
    (isMaxHole_iff_vcount_eq_alphaP hV₀).mpr (Nat.le_antisymm hv_le hα_le)
  exact ⟨hmh, by rw [hnu, deficit_eq_sub, ← hmh.vcount_eq_alphaP]; congr 1; omega⟩

end DeficienciesAndMatchingUnion

section CoveringAndKonig

variable {V : Type*}

/-- A subset `L ⊆ T₀.verts` is a *proper vertex cover* of `T₀` with respect to `G` if `L` covers
all edges of `brickGraph G T₀`, meets both `T₀.col` and `T₀.row`, and contains neither `T₀.col`
nor `T₀.row`. -/
def IsProperVertexCover (G : SimpleGraph V) (T₀ : Brick V) (L : Finset V) : Prop := by
  classical exact L ⊆ T₀.verts ∧ (brickGraph G T₀).IsVertexCover (L : Set V) ∧
    (L ∩ T₀.col).Nonempty ∧ (L ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ L ∧ ¬ T₀.row ⊆ L
theorem isProperVertexCover_def [DecidableEq V] (G : SimpleGraph V) (T₀ : Brick V)
    (L : Finset V) :
    IsProperVertexCover G T₀ L ↔ L ⊆ T₀.verts ∧ (brickGraph G T₀).IsVertexCover (L : Set V) ∧
      (L ∩ T₀.col).Nonempty ∧ (L ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ L ∧ ¬ T₀.row ⊆ L := by
  unfold IsProperVertexCover; convert Iff.rfl
theorem isProperVertexCover_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {L : Finset V} :
    IsProperVertexCover G T₀ L ↔ L ⊆ T₀.verts ∧ (brickGraph G T₀).IsVertexCover (L : Set V) ∧
      (L ∩ T₀.col).Nonempty ∧ (L ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ L ∧ ¬ T₀.row ⊆ L :=
  isProperVertexCover_def G T₀ L
@[simp] theorem isProperVertexCover_transpose_iff (G : SimpleGraph V) (T₀ : Brick V)
    (L : Finset V) : IsProperVertexCover G T₀.transpose L ↔ IsProperVertexCover G T₀ L := by
  classical simp only [isProperVertexCover_iff, Brick.verts_transpose, brickGraph_transpose,
    Brick.transpose_col, Brick.transpose_row]; tauto

/-- `IsMinProperVertexCover G T₀ L` states that `L` minimizes cardinality among proper vertex
covers of `T₀`. -/
@[expose] def IsMinProperVertexCover (G : SimpleGraph V) (T₀ : Brick V) (L : Finset V) : Prop :=
  IsProperVertexCover G T₀ L ∧ ∀ L' : Finset V, IsProperVertexCover G T₀ L' → L.card ≤ L'.card
theorem isMinProperVertexCover_def (G : SimpleGraph V) (T₀ : Brick V) (L : Finset V) :
    IsMinProperVertexCover G T₀ L ↔ IsProperVertexCover G T₀ L ∧
      ∀ L' : Finset V, IsProperVertexCover G T₀ L' → L.card ≤ L'.card := Iff.rfl

/-- Under `IsAmbientGraph G T₀`, `IsProperVertexCover` agrees with `G.IsVertexCover`. -/
theorem IsAmbientGraph.isProperVertexCover_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {L : Finset V} (hamb : IsAmbientGraph G T₀) :
    IsProperVertexCover G T₀ L ↔ L ⊆ T₀.verts ∧ G.IsVertexCover (L : Set V) ∧
      (L ∩ T₀.col).Nonempty ∧ (L ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ L ∧ ¬ T₀.row ⊆ L := by
  rw [Papers.arxiv_2608_20051.isProperVertexCover_iff,
    brickGraph_eq_self_of_isBipartiteWith hamb.1]

/-- For `L ⊆ T₀.verts`, `IsProperVertexCover G T₀ L` holds iff `T₀.verts \ L` is a proper
independent set. -/
theorem isProperVertexCover_iff_sdiff_isProperIndepSet [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} {L : Finset V} (hsub : L ⊆ T₀.verts) :
    IsProperVertexCover G T₀ L ↔ IsProperIndepSet G T₀ (T₀.verts \ L) := by
  rw [isProperVertexCover_iff, isProperIndepSet_iff]
  have hcol : (T₀.verts \ L) ∩ T₀.col = T₀.col \ L := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hxL⟩, hxC⟩ ↦ ⟨hxC, hxL⟩,
      fun ⟨hxC, hxL⟩ ↦ ⟨⟨T₀.col_subset_verts hxC, hxL⟩, hxC⟩⟩
  have hrow : (T₀.verts \ L) ∩ T₀.row = T₀.row \ L := by
    ext y; simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hyL⟩, hyR⟩ ↦ ⟨hyR, hyL⟩,
      fun ⟨hyR, hyL⟩ ↦ ⟨⟨T₀.row_subset_verts hyR, hyL⟩, hyR⟩⟩
  have hcov : (brickGraph G T₀).IsVertexCover (L : Set V) ↔
      (brickGraph G T₀).IsIndepSet ((T₀.verts \ L : Finset V) : Set V) := by
    refine ⟨fun hc u hu v hv _ hadj ↦ ?_, fun hi u v hadj ↦ ?_⟩
    · obtain ⟨_, huL⟩ := Finset.mem_sdiff.mp hu; obtain ⟨_, hvL⟩ := Finset.mem_sdiff.mp hv
      exact (hc hadj).elim huL hvL
    · by_contra! hh
      obtain ⟨_, hparts⟩ := brickGraph_adj.mp hadj
      have huV : u ∈ T₀.verts := hparts.elim (fun h ↦ T₀.col_subset_verts h.1)
        (fun h ↦ T₀.row_subset_verts h.1)
      have hvV : v ∈ T₀.verts := hparts.elim (fun h ↦ T₀.row_subset_verts h.2)
        (fun h ↦ T₀.col_subset_verts h.2)
      exact hi (Finset.mem_sdiff.mpr ⟨huV, hh.1⟩) (Finset.mem_sdiff.mpr ⟨hvV, hh.2⟩)
        ((brickGraph G T₀).ne_of_adj hadj) hadj
  have hnc : (L ∩ T₀.col).Nonempty ↔ ¬ T₀.col ⊆ T₀.verts \ L := by
    rw [Finset.Nonempty]; simp only [Finset.mem_inter, Finset.subset_iff, Finset.mem_sdiff]
    push Not; exact exists_congr fun x ↦ ⟨fun ⟨hxL, hxC⟩ ↦ ⟨hxC, fun _ ↦ hxL⟩,
      fun ⟨hxC, h⟩ ↦ ⟨h (T₀.col_subset_verts hxC), hxC⟩⟩
  have hnr : (L ∩ T₀.row).Nonempty ↔ ¬ T₀.row ⊆ T₀.verts \ L := by
    rw [Finset.Nonempty]; simp only [Finset.mem_inter, Finset.subset_iff, Finset.mem_sdiff]
    push Not; exact exists_congr fun y ↦ ⟨fun ⟨hyL, hyR⟩ ↦ ⟨hyR, fun _ ↦ hyL⟩,
      fun ⟨hyR, h⟩ ↦ ⟨h (T₀.row_subset_verts hyR), hyR⟩⟩
  rw [hcol, hrow, Finset.sdiff_nonempty, Finset.sdiff_nonempty, hcov, hnc, hnr]
  exact ⟨fun ⟨_, hc, h1, h2, h3, h4⟩ ↦ ⟨Finset.sdiff_subset, hc, h3, h4, h1, h2⟩,
    fun ⟨_, hc, h3, h4, h1, h2⟩ ↦ ⟨hsub, hc, h1, h2, h3, h4⟩⟩

/-- Canonical complementation bijection between proper vertex covers and proper independent sets. -/
@[expose] noncomputable def pcsEquivProperIndepSet (G : SimpleGraph V) (T₀ : Brick V) :
    {L : Finset V // IsProperVertexCover G T₀ L} ≃
      {F : Finset V // IsProperIndepSet G T₀ F} where
  toFun L := by
    classical exact ⟨T₀.verts \ L.1,
      (isProperVertexCover_iff_sdiff_isProperIndepSet (isProperVertexCover_iff.mp L.2).1).mp L.2⟩
  invFun F := by
    classical exact ⟨T₀.verts \ F.1, (isProperVertexCover_iff_sdiff_isProperIndepSet
      Finset.sdiff_subset).mpr (by rw [Finset.sdiff_sdiff_eq_self
        (isProperIndepSet_iff.mp F.2).1]; exact F.2)⟩
  left_inv L := by
    classical exact Subtype.ext (Finset.sdiff_sdiff_eq_self (isProperVertexCover_iff.mp L.2).1)
  right_inv F := by
    classical exact Subtype.ext (Finset.sdiff_sdiff_eq_self (isProperIndepSet_iff.mp F.2).1)

/-- Proper vertex covering number $\tau_p(G, T_0)$ (`T₀.vcount` when no proper cover exists). -/
@[expose] noncomputable def tauP (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sInf (insert T₀.vcount {n : ℕ | ∃ L : Finset V, IsProperVertexCover G T₀ L ∧ L.card = n})
theorem tauP_def (G : SimpleGraph V) (T₀ : Brick V) :
    tauP G T₀ = sInf (insert T₀.vcount
      {n : ℕ | ∃ L : Finset V, IsProperVertexCover G T₀ L ∧ L.card = n}) := rfl
@[simp] theorem tauP_transpose (G : SimpleGraph V) (T₀ : Brick V) :
    tauP G T₀.transpose = tauP G T₀ := by
  simp only [tauP_def, Brick.vcount_transpose, isProperVertexCover_transpose_iff]

/-- Proper Gallai identity $\alpha_p(G, T_0) + \tau_p(G, T_0) = |A| + |B|$. -/
theorem alphaP_add_tauP (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP G T₀ + tauP G T₀ = T₀.vcount := by
  classical
  let S : Set ℕ :=
    insert T₀.vcount {n : ℕ | ∃ L : Finset V, IsProperVertexCover G T₀ L ∧ L.card = n}
  have hmem : tauP G T₀ ∈ S := Nat.sInf_mem ⟨T₀.vcount, Set.mem_insert _ _⟩
  by_cases hex : ∃ L, IsProperVertexCover G T₀ L
  · obtain ⟨L', hL'⟩ := hex
    obtain ⟨V₁, hmh⟩ := exists_isMaxHole ⟨(pisEquivHole G T₀ (pcsEquivProperIndepSet G T₀
      ⟨L', hL'⟩)).1, (pisEquivHole G T₀ (pcsEquivProperIndepSet G T₀ ⟨L', hL'⟩)).2⟩
    let L₁ := (pcsEquivProperIndepSet G T₀).symm ((pisEquivHole G T₀).symm ⟨V₁, hmh.1⟩)
    have htau_le : tauP G T₀ ≤ L₁.1.card := Nat.sInf_le (Or.inr ⟨L₁.1, L₁.2, rfl⟩)
    have hL₁_card : L₁.1.card = T₀.vcount - alphaP G T₀ := by
      change (T₀.verts \ V₁.verts).card = T₀.vcount - alphaP G T₀
      rw [Finset.card_sdiff_of_subset hmh.1.1.isSubBrick.verts_subset, Brick.card_verts_eq_vcount,
        Brick.card_verts_eq_vcount, hmh.vcount_eq_alphaP]
    have ha_le : alphaP G T₀ ≤ T₀.vcount - 2 := alphaP_le_vcount_sub_two G T₀
    have ha_pos : 0 < alphaP G T₀ := by
      have := V₁.row_nonempty.card_pos; rw [← hmh.vcount_eq_alphaP, Brick.vcount_def]; omega
    rcases hmem with htau_eq | ⟨L₀, hL₀, hcard₀⟩
    · have := T₀.row_nonempty.card_pos; have := T₀.col_nonempty.card_pos
      rw [Brick.vcount_def] at ha_le htau_eq hL₁_card; omega
    · let V₀ := pisEquivHole G T₀ (pcsEquivProperIndepSet G T₀ ⟨L₀, hL₀⟩)
      have hV₀_le : V₀.1.vcount ≤ alphaP G T₀ := V₀.2.vcount_le_alphaP
      have hV₀_card : V₀.1.vcount = T₀.vcount - L₀.card := by
        rw [card_eq_vcount]; change (T₀.verts \ L₀).card = T₀.vcount - L₀.card
        rw [Finset.card_sdiff_of_subset (isProperVertexCover_iff.mp hL₀).1,
          Brick.card_verts_eq_vcount]
      have hL₀_sub : L₀.card ≤ T₀.vcount :=
        Brick.card_verts_eq_vcount T₀ ▸ Finset.card_le_card (isProperVertexCover_iff.mp hL₀).1
      omega
  · have htau : tauP G T₀ = T₀.vcount := hmem.elim id fun ⟨L, hL, _⟩ ↦ (hex ⟨L, hL⟩).elim
    have hnoH : ¬ ∃ V₀, IsHole G T₀ V₀ := fun ⟨V₀, hV₀⟩ ↦ hex
      ⟨_, ((pcsEquivProperIndepSet G T₀).symm ((pisEquivHole G T₀).symm ⟨V₀, hV₀⟩)).2⟩
    rw [htau, (alphaP_eq_zero_iff G T₀).mpr hnoH, zero_add]

/-- A proper sub-brick `U` of `T₀` is a *covering brick* if every dot of `T₀` lies in a row of `U`
or a column of `U`. -/
@[expose] def IsCoveringBrick (G : SimpleGraph V) (T₀ U : Brick V) : Prop :=
  IsProperBrick U T₀ ∧ ∀ x ∈ T₀.col, ∀ y ∈ T₀.row, G.Adj x y → x ∈ U.col ∨ y ∈ U.row
theorem isCoveringBrick_def (G : SimpleGraph V) (T₀ U : Brick V) :
    IsCoveringBrick G T₀ U ↔
      IsProperBrick U T₀ ∧ ∀ x ∈ T₀.col, ∀ y ∈ T₀.row, G.Adj x y → x ∈ U.col ∨ y ∈ U.row := Iff.rfl
@[grind =] theorem isCoveringBrick_iff {G : SimpleGraph V} {T₀ U : Brick V} :
    IsCoveringBrick G T₀ U ↔
      IsProperBrick U T₀ ∧ ∀ x ∈ T₀.col, ∀ y ∈ T₀.row, G.Adj x y → x ∈ U.col ∨ y ∈ U.row := Iff.rfl
theorem isCoveringBrick_transpose_iff (G : SimpleGraph V) (T₀ U : Brick V) :
    IsCoveringBrick G T₀.transpose U.transpose ↔ IsCoveringBrick G T₀ U :=
  ⟨fun ⟨hp, hc⟩ ↦ ⟨(isProperBrick_transpose_iff (T := U) (T₀ := T₀)).mp hp,
      fun x hx y hy hadj ↦ (hc y hy x hx hadj.symm).symm⟩,
   fun ⟨hp, hc⟩ ↦ ⟨(isProperBrick_transpose_iff (T := U) (T₀ := T₀)).mpr hp,
      fun y hy x hx hadj ↦ (hc x hx y hy hadj.symm).symm⟩⟩

/-- A proper sub-brick `V₀` is a hole iff its remote mate is a covering brick. -/
theorem isHole_iff_isCoveringBrick_remoteMate {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hV₀ : IsProperBrick V₀ T₀) :
    IsHole G T₀ V₀ ↔ IsCoveringBrick G T₀ (remoteMate T₀ V₀ hV₀) := by
  classical
  simp only [isHole_iff, isCoveringBrick_iff, isDotFree_iff, remoteMate_col, remoteMate_row,
    Finset.mem_sdiff, isProperBrick_remoteMate T₀ V₀ hV₀, hV₀, true_and]
  exact ⟨fun h x hx y hy hadj ↦ by_contra fun hn ↦ by
      push Not at hn; exact h x (hn.1 hx) y (hn.2 hy) hadj,
    fun h x hxV y hyV hadj ↦ (h x (hV₀.2.subset hxV) y (hV₀.1.subset hyV) hadj).elim
      (fun ⟨_, hnx⟩ ↦ hnx hxV) (fun ⟨_, hny⟩ ↦ hny hyV)⟩

/-- `remoteMate` bijection between holes and covering bricks. -/
@[expose] noncomputable def holeEquivCoveringBrick (G : SimpleGraph V) (T₀ : Brick V) :
    {V₀ : Brick V // IsHole G T₀ V₀} ≃ {U : Brick V // IsCoveringBrick G T₀ U} where
  toFun V₀ := ⟨remoteMate T₀ V₀.1 V₀.2.1, (isHole_iff_isCoveringBrick_remoteMate V₀.2.1).mp V₀.2⟩
  invFun U := ⟨remoteMate T₀ U.1 U.2.1, by
    rw [isHole_iff_isCoveringBrick_remoteMate (isProperBrick_remoteMate T₀ U.1 U.2.1),
      remoteMate_remoteMate]; exact U.2⟩
  left_inv V₀ := Subtype.ext (remoteMate_remoteMate T₀ V₀.1 V₀.2.1)
  right_inv U := Subtype.ext (remoteMate_remoteMate T₀ U.1 U.2.1)
@[simp] theorem holeEquivCoveringBrick_apply (G : SimpleGraph V) (T₀ : Brick V)
    (V₀ : {V₀ : Brick V // IsHole G T₀ V₀}) :
    (holeEquivCoveringBrick G T₀ V₀).1 = remoteMate T₀ V₀.1 V₀.2.1 := rfl
@[simp] theorem holeEquivCoveringBrick_symm_apply (G : SimpleGraph V) (T₀ : Brick V)
    (U : {U : Brick V // IsCoveringBrick G T₀ U}) :
    ((holeEquivCoveringBrick G T₀).symm U).1 = remoteMate T₀ U.1 U.2.1 := rfl

/-- Canonical bijection between proper vertex covers `L` and covering bricks `U`. -/
@[expose] noncomputable def pcsEquivCoveringBrick (G : SimpleGraph V) (T₀ : Brick V) :
    {L : Finset V // IsProperVertexCover G T₀ L} ≃ {U : Brick V // IsCoveringBrick G T₀ U} :=
  (pcsEquivProperIndepSet G T₀).trans ((pisEquivHole G T₀).trans (holeEquivCoveringBrick G T₀))
@[simp] theorem pcsEquivCoveringBrick_apply_verts (G : SimpleGraph V) (T₀ : Brick V)
    (L : {L : Finset V // IsProperVertexCover G T₀ L}) :
    (pcsEquivCoveringBrick G T₀ L).1.verts = L.1 := by
  classical
  let H := pisEquivHole G T₀ (pcsEquivProperIndepSet G T₀ L)
  change (remoteMate T₀ H.1 H.2.1).verts = L.1
  rw [remoteMate_verts, pisEquivHole_apply_verts]
  exact Finset.sdiff_sdiff_eq_self (isProperVertexCover_iff.mp L.2).1

/-- `IsMinCoveringBrick G T₀ U` states that `U` minimizes `vcount` among covering bricks of `T₀`. -/
@[expose] def IsMinCoveringBrick (G : SimpleGraph V) (T₀ U : Brick V) : Prop :=
  IsCoveringBrick G T₀ U ∧ ∀ U' : Brick V, IsCoveringBrick G T₀ U' → U.vcount ≤ U'.vcount
theorem isMinCoveringBrick_def (G : SimpleGraph V) (T₀ U : Brick V) :
    IsMinCoveringBrick G T₀ U ↔
      IsCoveringBrick G T₀ U ∧ ∀ U' : Brick V, IsCoveringBrick G T₀ U' → U.vcount ≤ U'.vcount :=
  Iff.rfl

/-- `remoteMate` bijection between maximum holes and minimum covering bricks. -/
@[expose] noncomputable def maxHoleEquivMinCoveringBrick (G : SimpleGraph V) (T₀ : Brick V) :
    {V₀ : Brick V // IsMaxHole G T₀ V₀} ≃ {U : Brick V // IsMinCoveringBrick G T₀ U} where
  toFun V₀ := ⟨remoteMate T₀ V₀.1 V₀.2.1.1, (holeEquivCoveringBrick G T₀ ⟨V₀.1, V₀.2.1⟩).2,
    fun U' hU' ↦ by
      have h1 := vcount_add_vcount_remoteMate T₀ V₀.1 V₀.2.1.1
      have h2 := vcount_add_vcount_remoteMate T₀ U' hU'.1
      have hle := V₀.2.2 _ ((holeEquivCoveringBrick G T₀).symm ⟨U', hU'⟩).2
      change (remoteMate T₀ U' hU'.1).vcount ≤ V₀.1.vcount at hle; omega⟩
  invFun U := ⟨remoteMate T₀ U.1 U.2.1.1, ((holeEquivCoveringBrick G T₀).symm ⟨U.1, U.2.1⟩).2,
    fun Z hZ ↦ by
      have h1 := vcount_add_vcount_remoteMate T₀ U.1 U.2.1.1
      have h2 := vcount_add_vcount_remoteMate T₀ Z hZ.1
      have hle := U.2.2 _ (holeEquivCoveringBrick G T₀ ⟨Z, hZ⟩).2
      change U.1.vcount ≤ (remoteMate T₀ Z hZ.1).vcount at hle; omega⟩
  left_inv V₀ := Subtype.ext (remoteMate_remoteMate T₀ V₀.1 V₀.2.1.1)
  right_inv U := Subtype.ext (remoteMate_remoteMate T₀ U.1 U.2.1.1)
@[simp] theorem maxHoleEquivMinCoveringBrick_apply (G : SimpleGraph V) (T₀ : Brick V)
    (V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀}) :
    (maxHoleEquivMinCoveringBrick G T₀ V₀).1 = remoteMate T₀ V₀.1 V₀.2.1.1 := rfl
@[simp] theorem maxHoleEquivMinCoveringBrick_symm_apply (G : SimpleGraph V) (T₀ : Brick V)
    (U : {U : Brick V // IsMinCoveringBrick G T₀ U}) :
    ((maxHoleEquivMinCoveringBrick G T₀).symm U).1 = remoteMate T₀ U.1 U.2.1.1 := rfl

/-- Grid covering number $\tau_p^{\mathrm{grid}}(G, T_0)$ defined over covering bricks. -/
@[expose] noncomputable def tauPGrid (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sInf (insert T₀.vcount {n : ℕ | ∃ U : Brick V, IsCoveringBrick G T₀ U ∧ U.vcount = n})
theorem tauPGrid_def (G : SimpleGraph V) (T₀ : Brick V) :
    tauPGrid G T₀ = sInf (insert T₀.vcount
      {n : ℕ | ∃ U : Brick V, IsCoveringBrick G T₀ U ∧ U.vcount = n}) := rfl

/-- Equivalence of graph and grid proper covering numbers: `tauPGrid G T₀ = tauP G T₀`. -/
theorem tauPGrid_eq_tauP (G : SimpleGraph V) (T₀ : Brick V) :
    tauPGrid G T₀ = tauP G T₀ := by
  have hset : {n : ℕ | ∃ U : Brick V, IsCoveringBrick G T₀ U ∧ U.vcount = n} =
      {n : ℕ | ∃ L : Finset V, IsProperVertexCover G T₀ L ∧ L.card = n} := by
    ext n; refine ⟨fun ⟨U, hU, hn⟩ ↦ ?_, fun ⟨L, hL, hn⟩ ↦ ?_⟩
    · let L := (pcsEquivCoveringBrick G T₀).symm ⟨U, hU⟩
      exact ⟨L.1, L.2, by rw [← pcsEquivCoveringBrick_apply_verts G T₀ L,
        (pcsEquivCoveringBrick G T₀).apply_symm_apply, Brick.card_verts_eq_vcount, hn]⟩
    · exact ⟨(pcsEquivCoveringBrick G T₀ ⟨L, hL⟩).1, (pcsEquivCoveringBrick G T₀ ⟨L, hL⟩).2,
        by rw [← Brick.card_verts_eq_vcount, pcsEquivCoveringBrick_apply_verts, hn]⟩
  rw [tauPGrid_def, tauP_def, hset]

/-- Every minimum covering brick `U` of `T₀` has `U.vcount = tauP G T₀`. -/
theorem IsMinCoveringBrick.vcount_eq_tauP {G : SimpleGraph V} {T₀ U : Brick V}
    (hU : IsMinCoveringBrick G T₀ U) : U.vcount = tauP G T₀ := by
  have hmh := ((maxHoleEquivMinCoveringBrick G T₀).symm ⟨U, hU⟩).2
  have hv := hmh.vcount_eq_alphaP
  have hsum := vcount_add_vcount_remoteMate T₀ U hU.1.1
  have hgallai := alphaP_add_tauP G T₀
  change (remoteMate T₀ U hU.1.1).vcount = alphaP G T₀ at hv; omega

/-- Grid König theorem: for any non-excessive brick `T₀` with `NoIsolated`,
`tauP G T₀ = maxMatchingSize G T₀` (`= T₀.small - (deficit G T₀).toNat`). -/
theorem tauP_eq_maxMatchingSize {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) :
    tauP G T₀ = maxMatchingSize G T₀ := by
  have hgallai := alphaP_add_tauP G T₀
  have hls := T₀.long_add_small
  have hnu := maxMatchingSize_eq_small_sub_deficit hno hne
  have hdef : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  rw [deficit_eq_sub] at hdef hnu; omega

/-- Grid König theorem in covering-brick form (`tauPGrid G T₀ = maxMatchingSize G T₀`). -/
theorem tauPGrid_eq_maxMatchingSize {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀) :
    tauPGrid G T₀ = maxMatchingSize G T₀ :=
  (tauPGrid_eq_tauP G T₀).trans (tauP_eq_maxMatchingSize hno hne)

/-- Matching-partition and saturation form of the Grid König theorem: for any minimum covering
brick `U` and maximum grid matching `M` in a non-excessive brick `T₀` with `NoIsolated`, `M`
splits into disjoint matchings `M₁` (`card = U.row.card`, saturating `U.row`) and `M₂`
(`card = U.col.card`, saturating `U.col`). -/
theorem IsMinCoveringBrick.konig_matching_partition [DecidableEq V] {G : SimpleGraph V}
    {T₀ U : Brick V} (hno : NoIsolated G T₀) (hne : ¬ IsExcessive G T₀)
    (hU : IsMinCoveringBrick G T₀ U) {M : Finset (V × V)} (hM : IsMaxGridMatching G T₀ M) :
    let V₀ := remoteMate T₀ U hU.1.1
    let hmh : IsMaxHole G T₀ V₀ := ((maxHoleEquivMinCoveringBrick G T₀).symm ⟨U, hU⟩).2
    let M₁ := M.filter fun c ↦ c.2 ∈ V₀.col
    let M₂ := M.filter fun c ↦ c.1 ∈ V₀.row
    Disjoint M₁ M₂ ∧ M = M₁ ∪ M₂ ∧
      (vertAux T₀ V₀ hmh.1.1).row = U.row ∧ (horizAux T₀ V₀ hmh.1.1).col = U.col ∧
      IsMaxGridMatching G (vertAux T₀ V₀ hmh.1.1) M₁ ∧ M₁.card = U.row.card ∧
      IsMaxGridMatching G (horizAux T₀ V₀ hmh.1.1) M₂ ∧ M₂.card = U.col.card := by
  let V₀ := remoteMate T₀ U hU.1.1
  have hmh : IsMaxHole G T₀ V₀ := ((maxHoleEquivMinCoveringBrick G T₀).symm ⟨U, hU⟩).2
  obtain ⟨hdisj, hM₁, hM₂, hMeq, _⟩ := hM.union_aux_parts hno hne hmh
  obtain ⟨_, _, hm1, hm2⟩ := hmh.aux_satisfiesHall_and_maxMatchingSize hno
  obtain ⟨hs1, hs2, _⟩ := aux_small_of_long_le_vcount hmh.1.1 (hmh.long_le_vcount hne)
  have hr_eq : (vertAux T₀ V₀ hmh.1.1).row = U.row := by
    rw [vertAux_row, remoteMate_row, Finset.sdiff_sdiff_eq_self hU.1.1.1.subset]
  have hc_eq : (horizAux T₀ V₀ hmh.1.1).col = U.col := by
    rw [horizAux_col, remoteMate_col, Finset.sdiff_sdiff_eq_self hU.1.1.2.subset]
  have hrc : T₀.row.card - V₀.row.card = U.row.card := by
    rw [← Finset.card_sdiff_of_subset hmh.1.1.1.subset, ← vertAux_row T₀ V₀ hmh.1.1, hr_eq]
  have hcc : T₀.col.card - V₀.col.card = U.col.card := by
    rw [← Finset.card_sdiff_of_subset hmh.1.1.2.subset, ← horizAux_col T₀ V₀ hmh.1.1, hc_eq]
  exact ⟨hdisj, hMeq, hr_eq, hc_eq, hM₁,
    hM₁.card_eq_maxMatchingSize.trans (hm1.trans (hs1.trans hrc)),
    hM₂, hM₂.card_eq_maxMatchingSize.trans (hm2.trans (hs2.trans hcc))⟩

end CoveringAndKonig

end Papers.arxiv_2608_20051
