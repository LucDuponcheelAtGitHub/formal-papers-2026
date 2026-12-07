module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00621.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multipartite Walk Generating Series and Spectral Radius Monotonicity

This module formalizes the preliminary spectral graph lemmas and the complete multipartite
walk-generating series identity in Wenqian Zhang's *Some lemmas on spectral radius of graphs:
including an application* (`arXiv:2601.00621v3`) under standard Lean axioms:
- Subgraph, copy (`SimpleGraph.Copy`), embedding (`↪g`), and disjoint-union monotonicity of
  `graphSpectralRadius`, plus `< 2` spectral bounds for path unions.
- Convergence (`Summable`) and strict monotonicity of infinite walk series for $x > \rho(G)$.
- Complete $r$-partite walk-series identities (`sum_multipartiteTerm_multipartiteEmbed` and
  `sum_multipartiteTerm_multipartiteEmbed_subset`) proved via Perron--Frobenius block
  decomposition and geometric resolvent telescoping.
- Two-part join (`SimpleGraph.join`) spectral comparisons via `joinWalkFun`, complete bipartite
  spectral radii, and join lower bounds.

## Main declarations
- `Papers.«arxiv-2601.00621».graphSpectralRadius_mono`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_le_and_eq_iff`,
  `Papers.«arxiv-2601.00621».Subgraph.graphSpectralRadius_le`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_lt_of_subgraph_ne_top`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_eq_iff_eq_top`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_le_and_eq_top_iff`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_lt_of_subgraph_ne_top_of_nonempty`,
  `Papers.«arxiv-2601.00621».Connected.graphSpectralRadius_le_and_eq_top_iff_of_nonempty`,
  `Papers.«arxiv-2601.00621».Copy.graphSpectralRadius_le`,
  `Papers.«arxiv-2601.00621».Embedding.graphSpectralRadius_le`
- `Papers.«arxiv-2601.00621».summable_walkCount_div_pow`,
  `Papers.«arxiv-2601.00621».multipartiteTerm_strictMonoOn`,
  `Papers.«arxiv-2601.00621».joinWalkFun_strictMonoOn`
- `Papers.«arxiv-2601.00621».multipartiteEmbed_eq_completeMultipartiteGraph_sup`,
  `Papers.«arxiv-2601.00621».sum_multipartiteTerm_multipartiteEmbed`,
  `Papers.«arxiv-2601.00621».sum_multipartiteTerm_multipartiteEmbed_subset`
- `Papers.«arxiv-2601.00621».joinIsoMultipartiteEmbed`,
  `Papers.«arxiv-2601.00621».joinWalkFun_at_graphSpectralRadius`,
  `Papers.«arxiv-2601.00621».graphSpectralRadius_join_lt_of_walkSeries_lt_at_left`,
  `Papers.«arxiv-2601.00621».graphSpectralRadius_join_lt_of_walkSeries_lt_at_right`,
  `Papers.«arxiv-2601.00621».graphSpectralRadius_completeBipartiteGraph_fin2`,
  `Papers.«arxiv-2601.00621».sqrt_card_le_graphSpectralRadius_join`

## Source correspondence
Corresponds to `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 158–160 (`\label{multi-set}`): `multipartiteEmbed_eq_completeMultipartiteGraph_sup`,
  `sum_multipartiteTerm_multipartiteEmbed`, `sum_multipartiteTerm_multipartiteEmbed_subset`.
- Lines 166–168 (`\label{subgraph}`): `graphSpectralRadius_mono`,
  `Connected.graphSpectralRadius_le_and_eq_iff`, `Connected.graphSpectralRadius_lt_of_lt`,
  `Subgraph.graphSpectralRadius_le`, `Connected.graphSpectralRadius_lt_of_subgraph_ne_top`,
  `Connected.graphSpectralRadius_eq_iff_eq_top`,
  `Connected.graphSpectralRadius_le_and_eq_top_iff`,
  `Connected.graphSpectralRadius_lt_of_subgraph_ne_top_of_nonempty`,
  `Connected.graphSpectralRadius_le_and_eq_top_iff_of_nonempty`,
  `Copy.graphSpectralRadius_le`, `Embedding.graphSpectralRadius_le`.
- Lines 171–173 (`\label{exist}`): `summable_walkCount_div_pow`,
  `summable_walkCount_div_pow_add_two`.
- Lines 302–335 (`\label{1-path}`, `\label{2-path}`, `\label{3-path}`): `joinWalkFun` root
  identity, strict monotonicity, join comparison lemmas, and star/bipartite lower bounds.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2601_00621
open SimpleGraph Finset Matrix
open scoped Topology

/-! ### 1. Subgraph, Disjoint-Union, and Embedding Monotonicity -/

section SubgraphMonotonicity
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Nonnegativity of `graphSpectralRadius` for any finite simple graph. -/
theorem graphSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ graphSpectralRadius G := by
  classical rw [graphSpectralRadius_eq_adjSpectralRadius]; exact G.adjSpectralRadius_nonneg

/-- On an empty vertex type, `graphSpectralRadius` is zero. -/
@[simp] theorem graphSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    graphSpectralRadius G = 0 := by
  classical rw [graphSpectralRadius_eq_adjSpectralRadius]; exact G.adjSpectralRadius_isEmpty

/-- The edgeless graph `⊥` has spectral radius zero. -/
theorem graphSpectralRadius_bot : graphSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  classical rw [graphSpectralRadius_eq_adjSpectralRadius]; exact SimpleGraph.adjSpectralRadius_bot

/-- Monotonicity of `graphSpectralRadius` with respect to spanning subgraphs `H ≤ G`. -/
theorem graphSpectralRadius_mono {H G : SimpleGraph V} (hHG : H ≤ G) :
    graphSpectralRadius H ≤ graphSpectralRadius G := by
  classical
  rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius]
  exact SimpleGraph.adjSpectralRadius_mono hHG

/-- Equality characterization of `graphSpectralRadius` for spanning subgraphs of connected `G`. -/
theorem Connected.graphSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H ≤ G) :
    graphSpectralRadius H = graphSpectralRadius G ↔ H = G := by
  classical
  rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius]
  exact hG.adjSpectralRadius_eq_iff_eq_of_le_right hHG

/-- For `H ≤ G` with `G` connected, `ρ(H) ≤ ρ(G)` with equality iff `H = G`. -/
theorem Connected.graphSpectralRadius_le_and_eq_iff {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H ≤ G) :
    graphSpectralRadius H ≤ graphSpectralRadius G ∧
      (graphSpectralRadius H = graphSpectralRadius G ↔ H = G) :=
  ⟨graphSpectralRadius_mono hHG, Connected.graphSpectralRadius_eq_iff_eq_of_le_right hG hHG⟩

/-- Strict spectral radius inequality for proper spanning subgraphs `H < G` of connected `G`. -/
theorem Connected.graphSpectralRadius_lt_of_lt {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H < G) : graphSpectralRadius H < graphSpectralRadius G := by
  classical
  rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius]
  exact hG.adjSpectralRadius_lt_of_lt_right hHG

private lemma graphSpectralRadius_le_sum_left (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    graphSpectralRadius G₁ ≤ graphSpectralRadius (G₁ ⊕g G₂) := by
  classical
  by_cases hV : Nonempty V
  · rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius]
    obtain ⟨v, _, hv_unit, hv_eig⟩ := G₁.exists_unit_nonneg_eigenvector_adjSpectralRadius
    let c : V ⊕ W → ℝ := Sum.elim v 0
    have hc_dot : c ⬝ᵥ c = 1 := by simpa [dotProduct, Fintype.sum_sum_type, c] using hv_unit
    have hc_ne : c ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [h0, zero_dotProduct] at hc_dot; exact hc_dot)
    refine SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
    have hmul : (G₁ ⊕g G₂).adjMatrix ℝ *ᵥ c = Sum.elim (G₁.adjMatrix ℝ *ᵥ v) 0 := by
      ext (u | w) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, c]
    have hv_dot : v ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ v) = G₁.adjSpectralRadius := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
    rw [hmul, hc_dot, mul_one]; simp [dotProduct, Fintype.sum_sum_type, c, ← hv_dot]
  · rw [not_nonempty_iff] at hV; simpa using graphSpectralRadius_nonneg (G₁ ⊕g G₂)

/-- The spectral radius of `G₁ ⊕g G₂` equals the maximum of the two component spectral radii. -/
theorem graphSpectralRadius_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    graphSpectralRadius (G₁ ⊕g G₂) = max (graphSpectralRadius G₁) (graphSpectralRadius G₂) := by
  classical
  refine le_antisymm ?_ (max_le (graphSpectralRadius_le_sum_left G₁ G₂) ?_)
  · by_cases hVW : Nonempty (V ⊕ W)
    · rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius,
        graphSpectralRadius_eq_adjSpectralRadius]
      obtain ⟨v, _, hv_unit, hv_eig⟩ :=
        (G₁ ⊕g G₂).exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hne : (v ∘ Sum.inl) ≠ 0 ∨ (v ∘ Sum.inr) ≠ 0 := by
        by_contra! h0
        have hv0 : v = 0 := by ext (u | w) <;> [exact congrFun h0.1 u; exact congrFun h0.2 w]
        rw [hv0, zero_dotProduct] at hv_unit; exact zero_ne_one hv_unit
      rcases hne with h1 | h2
      · have heig1 : G₁.adjMatrix ℝ *ᵥ (v ∘ Sum.inl) =
            (G₁ ⊕g G₂).adjSpectralRadius • (v ∘ Sum.inl) := by
          ext u; simpa [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply] using
            congrFun hv_eig (Sum.inl u)
        have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul h1 heig1
        rw [abs_of_nonneg (G₁ ⊕g G₂).adjSpectralRadius_nonneg, ← G₁.adjSpectralRadius_def] at hle
        exact le_max_of_le_left hle
      · have heig2 : G₂.adjMatrix ℝ *ᵥ (v ∘ Sum.inr) =
            (G₁ ⊕g G₂).adjSpectralRadius • (v ∘ Sum.inr) := by
          ext w; simpa [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply] using
            congrFun hv_eig (Sum.inr w)
        have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul h2 heig2
        rw [abs_of_nonneg (G₁ ⊕g G₂).adjSpectralRadius_nonneg, ← G₂.adjSpectralRadius_def] at hle
        exact le_max_of_le_right hle
    · rw [not_nonempty_iff] at hVW; simpa using le_max_of_le_left (graphSpectralRadius_nonneg G₁)
  · have e : G₂ ⊕g G₁ ≃g G₁ ⊕g G₂ :=
      { toEquiv := Equiv.sumComm W V, map_rel_iff' := by rintro (w₁ | u₁) (w₂ | u₂) <;> simp }
    rw [← Iso.graphSpectralRadius_eq e]; exact graphSpectralRadius_le_sum_left G₂ G₁

/-- Adding isolated vertices via `⊕g ⊥` preserves `graphSpectralRadius`. -/
@[simp] theorem graphSpectralRadius_sum_bot (H : SimpleGraph V) :
    graphSpectralRadius (H ⊕g (⊥ : SimpleGraph W)) = graphSpectralRadius H := by
  rw [graphSpectralRadius_sum, graphSpectralRadius_bot, max_eq_left (graphSpectralRadius_nonneg H)]

private noncomputable def mapIsoSumBot {X Y : Type*} (H : SimpleGraph Y) (e : Y ↪ X) :
    H.map e ≃g H ⊕g (⊥ : SimpleGraph ↥(Set.range e)ᶜ) := by
  classical
  have hno : ∀ ⦃u v : X⦄, u ∈ Set.range e → v ∉ Set.range e → ¬ (H.map e).Adj u v := by
    rintro u v _ hv ⟨_, u', v', _, _, rfl⟩; exact hv ⟨v', rfl⟩
  have eRange : (H.map e).induce (Set.range e) ≃g H :=
    ({ toEquiv := Equiv.ofInjective e e.injective
       map_rel_iff' := fun {a b} ↦ SimpleGraph.map_adj_apply (G := H) (f := e) } :
      H ≃g (H.map e).induce (Set.range e)).symm
  have hbot : (H.map e).induce (Set.range e)ᶜ = (⊥ : SimpleGraph ↥(Set.range e)ᶜ) := by
    ext ⟨x, hx⟩ ⟨y, _⟩; simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    rintro ⟨_, u', _, _, rfl, _⟩; exact hx ⟨u', rfl⟩
  exact (SimpleGraph.clopenSumIso (H.map e) (Set.range e) hno).trans
    (Iso.sumCongr eRange (hbot ▸ Iso.refl))

/-- Pushing a finite graph `H` forward along `e : W ↪ V` preserves `walkCount` for `ℓ ≥ 1`. -/
theorem walkCount_map (H : SimpleGraph W) (e : W ↪ V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    walkCount (H.map e) ℓ = walkCount H ℓ := by
  classical rw [walkCount_congr (mapIsoSumBot H e), walkCount_sum, walkCount_bot hℓ, add_zero]

/-- Pushing a finite graph `H` forward along `e : W ↪ V` preserves `graphSpectralRadius`. -/
@[simp] theorem graphSpectralRadius_map (H : SimpleGraph W) (e : W ↪ V) :
    graphSpectralRadius (H.map e) = graphSpectralRadius H := by
  classical rw [Iso.graphSpectralRadius_eq (mapIsoSumBot H e), graphSpectralRadius_sum_bot]

/-- Every injective graph homomorphism (`Copy H G`) is monotone in `graphSpectralRadius`. -/
theorem Copy.graphSpectralRadius_le {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    graphSpectralRadius H ≤ graphSpectralRadius G := by
  rw [← graphSpectralRadius_map H ⟨f, f.injective⟩]
  exact graphSpectralRadius_mono
    (SimpleGraph.map_le_iff_le_comap.mpr fun _ _ hadj ↦ f.toHom.map_adj hadj)

/-- Every induced graph embedding `H ↪g G` is monotone in `graphSpectralRadius`. -/
theorem Embedding.graphSpectralRadius_le {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    graphSpectralRadius H ≤ graphSpectralRadius G :=
  Copy.graphSpectralRadius_le f.toCopy

/-- Monotonicity of `graphSpectralRadius` with respect to general (possibly non-spanning) subgraphs
`H : G.Subgraph` (Lemma 2.2, `\label{subgraph}`). -/
theorem Subgraph.graphSpectralRadius_le {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype ↑H.verts] :
    graphSpectralRadius H.coe ≤ graphSpectralRadius G :=
  Copy.graphSpectralRadius_le H.coeCopy

/-- Strict spectral radius inequality for proper subgraphs `H : G.Subgraph` (`H ≠ ⊤`) of a
nontrivial connected graph `G` (Lemma 2.2, `\label{subgraph}`). Note: when `|V| = 1`, the empty
subgraph `⊥ : G.Subgraph` satisfies `⊥ ≠ ⊤` and `ρ(⊥) = 0 = ρ(K_1)`, so `Nontrivial V` (or
`H.verts.Nonempty`) is sharp. -/
theorem Connected.graphSpectralRadius_lt_of_subgraph_ne_top {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) {H : G.Subgraph} [Fintype ↑H.verts] (hH : H ≠ ⊤) :
    graphSpectralRadius H.coe < graphSpectralRadius G := by
  classical
  have hle : H.spanningCoe ≤ G := H.spanningCoe_le
  have hlt : H.spanningCoe < G := by
    refine lt_of_le_of_ne hle fun heq ↦ hH ?_
    ext v w
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨u, huv⟩ := exists_ne v
      rcases Classical.choice (hG.preconnected v u) with _ | @⟨_, w, _, hvw, _⟩
      · exact absurd rfl huv
      · have hGvw : H.Adj v w := by rw [← H.spanningCoe_adj, heq]; exact hvw
        exact H.edge_vert (H.mem_edgeSet.mpr hGvw)
    · rw [← H.spanningCoe_adj, heq]; rfl
  have hiso : H.spanningCoe ≃g H.coe ⊕g (⊥ : SimpleGraph ↥(H.vertsᶜ)) := by
    have hno : ∀ ⦃u v : V⦄, u ∈ H.verts → v ∉ H.verts → ¬ H.spanningCoe.Adj u v := by
      intro u v _ hv hadj
      rw [H.spanningCoe_adj] at hadj
      exact hv (H.edge_vert (H.mem_edgeSet.mpr hadj.symm))
    have eVerts : H.spanningCoe.induce H.verts ≃g H.coe :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          change H.spanningCoe.Adj a.1 b.1 ↔ H.Adj a.1 b.1
          rw [H.spanningCoe_adj] }
    have hbot : H.spanningCoe.induce (H.vertsᶜ) = (⊥ : SimpleGraph ↥(H.vertsᶜ)) := by
      ext ⟨u, hu⟩ ⟨v, _⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, Subgraph.spanningCoe_adj, bot_adj,
        iff_false]
      intro hadj
      exact hu (H.edge_vert (H.mem_edgeSet.mpr hadj))
    exact (SimpleGraph.clopenSumIso H.spanningCoe H.verts hno).trans
      (Iso.sumCongr eVerts (hbot ▸ Iso.refl))
  have hρ_eq : graphSpectralRadius H.coe = graphSpectralRadius H.spanningCoe := by
    rw [Iso.graphSpectralRadius_eq hiso, graphSpectralRadius_sum_bot]
  exact hρ_eq ▸ Connected.graphSpectralRadius_lt_of_lt hG hlt

private lemma graphSpectralRadius_coe_of_eq_top {G : SimpleGraph V} {H : G.Subgraph}
    [Fintype ↑H.verts] (hH : H = ⊤) :
    graphSpectralRadius H.coe = graphSpectralRadius G := by
  let e : H.coe ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by rw [hH, Subgraph.verts_top]; exact Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj u.1 v.1 ↔ H.Adj u.1 v.1
        rw [show H.Adj = G.Adj from congrArg Subgraph.Adj hH] }
  exact Iso.graphSpectralRadius_eq e

/-- Equality characterization of `graphSpectralRadius` for subgraphs `H : G.Subgraph` of a
nontrivial connected graph `G` (`\label{subgraph}`). -/
theorem Connected.graphSpectralRadius_eq_iff_eq_top {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) {H : G.Subgraph} [Fintype ↑H.verts] :
    graphSpectralRadius H.coe = graphSpectralRadius G ↔ H = ⊤ := by
  refine ⟨fun heq ↦ ?_, graphSpectralRadius_coe_of_eq_top⟩
  by_contra hne
  exact (Connected.graphSpectralRadius_lt_of_subgraph_ne_top hG hne).ne heq

/-- For `H : G.Subgraph` with `G` connected and `Nontrivial V`, `ρ(H) ≤ ρ(G)` with equality
iff `H = ⊤` (`\label{subgraph}`). -/
theorem Connected.graphSpectralRadius_le_and_eq_top_iff {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) (H : G.Subgraph) [Fintype ↑H.verts] :
    graphSpectralRadius H.coe ≤ graphSpectralRadius G ∧
      (graphSpectralRadius H.coe = graphSpectralRadius G ↔ H = ⊤) :=
  ⟨Subgraph.graphSpectralRadius_le H, Connected.graphSpectralRadius_eq_iff_eq_top hG⟩

/-- Strict spectral radius inequality for proper subgraphs `H ≠ ⊤` with nonempty vertex set in
a connected graph `G` (`\label{subgraph}`). -/
theorem Connected.graphSpectralRadius_lt_of_subgraph_ne_top_of_nonempty {G : SimpleGraph V}
    (hG : G.Connected) {H : G.Subgraph} [Fintype ↑H.verts] [Nonempty ↑H.verts] (hH : H ≠ ⊤) :
    graphSpectralRadius H.coe < graphSpectralRadius G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : Subsingleton V := hsub
    obtain ⟨⟨v₀, hv₀⟩⟩ := (inferInstance : Nonempty ↑H.verts)
    refine absurd (Subgraph.ext ?_ ?_) hH
    · ext v
      rw [Subgraph.verts_top]
      exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ Subsingleton.elim v₀ v ▸ hv₀⟩
    · ext v w
      rw [Subgraph.top_adj]
      exact ⟨fun h ↦ H.adj_sub h, fun h ↦ absurd (Subsingleton.elim v w) h.ne⟩
  · have : Nontrivial V := hnt
    exact Connected.graphSpectralRadius_lt_of_subgraph_ne_top hG hH

/-- For `H : G.Subgraph` with nonempty vertex set and `G` connected, `ρ(H) ≤ ρ(G)` with
equality iff `H = ⊤` (`\label{subgraph}`). -/
theorem Connected.graphSpectralRadius_le_and_eq_top_iff_of_nonempty {G : SimpleGraph V}
    (hG : G.Connected) (H : G.Subgraph) [Fintype ↑H.verts] [Nonempty ↑H.verts] :
    graphSpectralRadius H.coe ≤ graphSpectralRadius G ∧
      (graphSpectralRadius H.coe = graphSpectralRadius G ↔ H = ⊤) := by
  refine ⟨Subgraph.graphSpectralRadius_le H, ⟨fun heq ↦ ?_, graphSpectralRadius_coe_of_eq_top⟩⟩
  by_contra hne
  exact (Connected.graphSpectralRadius_lt_of_subgraph_ne_top_of_nonempty hG hne).ne heq

/-- If `f : Copy H G` misses an endpoint of an edge of connected `G`, then `ρ(H) < ρ(G)`. -/
theorem Connected.graphSpectralRadius_lt_of_copy_of_adj_notMem_range {H : SimpleGraph W}
    {G : SimpleGraph V} (hG : G.Connected) (f : Copy H G) {x y : V} (hadj : G.Adj x y)
    (hy : y ∉ Set.range f) : graphSpectralRadius H < graphSpectralRadius G := by
  let e : W ↪ V := ⟨f, f.injective⟩
  have hle : H.map e ≤ G := SimpleGraph.map_le_iff_le_comap.mpr fun _ _ h ↦ f.toHom.map_adj h
  have hlt : H.map e < G := lt_of_le_of_ne hle fun heq ↦ by
    rcases (SimpleGraph.map_adj e H x y).mp (heq ▸ hadj) with ⟨_, v', _, _, rfl⟩
    exact hy ⟨v', rfl⟩
  rw [← graphSpectralRadius_map H e]; exact Connected.graphSpectralRadius_lt_of_lt hG hlt

/-- Componentwise upper bound `< r` (`r > 0`) lifts to `SimpleGraph.sigmaSum K`. -/
theorem graphSpectralRadius_sigmaSum_lt {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (K : ∀ i, SimpleGraph (U i)) {r : ℝ} (hr : 0 < r)
    (hK : ∀ i, graphSpectralRadius (K i) < r) :
    graphSpectralRadius (SimpleGraph.sigmaSum K) < r := by
  classical
  by_cases hne : Nonempty (Σ i, U i)
  · obtain ⟨v, _, hv_unit, hv_eig⟩ :=
      (SimpleGraph.sigmaSum K).exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hex : ∃ i : ι, (fun w : U i ↦ v ⟨i, w⟩) ≠ 0 := by
      by_contra! hall
      have hv0 : v = 0 := by ext ⟨i, w⟩; exact congrFun (hall i) w
      rw [hv0, zero_dotProduct] at hv_unit; exact zero_ne_one hv_unit
    rcases hex with ⟨i, hi⟩
    have heig_i : (K i).adjMatrix ℝ *ᵥ (fun w : U i ↦ v ⟨i, w⟩) =
        (SimpleGraph.sigmaSum K).adjSpectralRadius • (fun w : U i ↦ v ⟨i, w⟩) := by
      ext u; have hu := congrFun hv_eig ⟨i, u⟩
      simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul] at hu ⊢
      rw [← hu, Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun w _ ↦ by simp [adjMatrix_apply, sigmaSum_adj_mk_same]
      · intro j _ hji; refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hnad : ¬ (SimpleGraph.sigmaSum K).Adj ⟨i, u⟩ ⟨j, w⟩ := by
          rw [SimpleGraph.sigmaSum_adj]; rintro ⟨heq, _⟩; exact hji heq.symm
        simp [adjMatrix_apply, hnad]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hi heig_i
    rw [abs_of_nonneg (SimpleGraph.sigmaSum K).adjSpectralRadius_nonneg,
      ← (K i).adjSpectralRadius_def, ← graphSpectralRadius_eq_adjSpectralRadius (sigmaSum K),
      ← graphSpectralRadius_eq_adjSpectralRadius (K i)] at hle
    exact lt_of_le_of_lt hle (hK i)
  · rw [not_nonempty_iff] at hne; simpa using hr

/-- Every finite path graph `pathGraph n` has spectral radius strictly less than `2`. -/
theorem graphSpectralRadius_pathGraph_lt_two (n : ℕ) :
    graphSpectralRadius (pathGraph n) < 2 := by
  by_cases hn : n = 0
  · subst hn; have : IsEmpty (Fin 0) := inferInstance; simp
  · rw [graphSpectralRadius_eq_adjSpectralRadius, SimpleGraph.adjSpectralRadius_pathGraph hn]
    have hdiv_pos : 0 < Real.pi / ((n : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
    have hdiv_le : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hcos : Real.cos (Real.pi / ((n : ℝ) + 1)) < 1 :=
      (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hdiv_le hdiv_pos).trans_eq Real.cos_zero
    linarith

/-- Every disjoint union of path graphs `disjointPaths n` has spectral radius `< 2`. -/
theorem graphSpectralRadius_disjointPaths_lt_two {t : ℕ} (n : Fin t → ℕ) :
    graphSpectralRadius (disjointPaths n) < 2 := by
  have heq : disjointPaths n = SimpleGraph.sigmaSum (fun i ↦ pathGraph (n i)) := by
    ext x y; simp [SimpleGraph.sigmaSum_adj]
  rw [heq]; exact graphSpectralRadius_sigmaSum_lt _ (by norm_num) fun i ↦
    graphSpectralRadius_pathGraph_lt_two (n i)

/-- Every replicated path union `copyPath t m` has spectral radius `< 2`. -/
theorem graphSpectralRadius_copyPath_lt_two (t m : ℕ) :
    graphSpectralRadius (copyPath t m) < 2 := by
  rw [copyPath_def]; exact graphSpectralRadius_disjointPaths_lt_two _
end SubgraphMonotonicity

/-! ### 2. Convergence and Monotonicity of Infinite Walk Series -/

section WalkSeriesConvergence
variable {V : Type*} [Fintype V]

/-- For `x > graphSpectralRadius G`, `fun k : ℕ ↦ (walkCount G k : ℝ) / x ^ k` is summable. -/
theorem summable_walkCount_div_pow_nat (G : SimpleGraph V) {x : ℝ}
    (hx : graphSpectralRadius G < x) : Summable fun k : ℕ ↦ (walkCount G k : ℝ) / x ^ k := by
  classical
  have hx0 : 0 < x := lt_of_le_of_lt (graphSpectralRadius_nonneg G) hx
  have hfun : (fun k : ℕ ↦ (walkCount G k : ℝ) / x ^ k) =
      fun k : ℕ ↦ ∑ μ ∈ G.spectrumMultiset.toFinset, G.mainAngleWeight μ * (μ / x) ^ k := by
    ext k; rw [walkCount_eq_adjWalkCount, G.adjWalkCount_cast_eq_sum_mainAngleWeight, sum_div]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [mul_div_assoc, div_pow]
  rw [hfun]
  refine summable_sum fun μ hμ ↦ Summable.mul_left _ (summable_geometric_of_abs_lt_one ?_)
  rw [Multiset.mem_toFinset, G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hμ
  rcases hμ with ⟨i, _, rfl⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have habs : |G.adjEigenvalues i| ≤ graphSpectralRadius G := by
    calc |G.adjEigenvalues i|
        ≤ G.spectralRadius := G.abs_adjEigenvalues_le_spectralRadius i
      _ = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := G.spectralRadius_eq_adjEigenvalues_zero
      _ = G.adjSpectralRadius := G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
      _ = graphSpectralRadius G := (graphSpectralRadius_eq_adjSpectralRadius G).symm
  rw [abs_div, abs_of_pos hx0]; exact (div_lt_one hx0).mpr (lt_of_le_of_lt habs hx)

/-- Convergence of $\sum_{k=1}^\infty W^k(G) / x^k$ for every `x > graphSpectralRadius G`. -/
theorem summable_walkCount_div_pow (G : SimpleGraph V) {x : ℝ} (hx : graphSpectralRadius G < x) :
    Summable fun k : ℕ ↦ (walkCount G (k + 1) : ℝ) / x ^ (k + 1) :=
  (summable_nat_add_iff 1).mpr (summable_walkCount_div_pow_nat G hx)

/-- Convergence of $\sum_{k=1}^\infty W^k(G) / x^{k+1}$ for `x > graphSpectralRadius G`. -/
theorem summable_walkCount_div_pow_add_two (G : SimpleGraph V) {x : ℝ}
    (hx : graphSpectralRadius G < x) :
    Summable fun k : ℕ ↦ (walkCount G (k + 1) : ℝ) / x ^ (k + 2) := by
  have hEq : (fun k : ℕ ↦ (walkCount G (k + 1) : ℝ) / x ^ (k + 2)) =
      fun k : ℕ ↦ ((walkCount G (k + 1) : ℝ) / x ^ (k + 1)) * x⁻¹ := by
    ext k; rw [pow_succ, ← div_div, div_eq_mul_inv]
  rw [hEq]; exact (summable_walkCount_div_pow G hx).mul_right x⁻¹

/-- For `x > graphSpectralRadius G`, `(walkCount G k : ℝ) / x ^ k → 0` as `k → ∞`. -/
theorem tendsto_walkCount_div_pow_atTop_nhds_zero (G : SimpleGraph V) {x : ℝ}
    (hx : graphSpectralRadius G < x) :
    Filter.Tendsto (fun k : ℕ ↦ (walkCount G k : ℝ) / x ^ k) Filter.atTop (𝓝 0) :=
  (summable_walkCount_div_pow_nat G hx).tendsto_atTop_zero

/-- Nonnegativity of `walkSeries G x` for `x ≥ 0`. -/
theorem walkSeries_nonneg (G : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ walkSeries G x := by
  rw [walkSeries_def]; exact tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

/-- For `x ≥ 0`, `multipartiteDenom H x` is at least `1`. -/
theorem one_le_multipartiteDenom (H : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ multipartiteDenom H x := by
  rw [multipartiteDenom_eq_one_add_div]
  have hnn : 0 ≤ ((Fintype.card V : ℝ) + walkSeries H x) / x :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (walkSeries_nonneg H hx)) hx
  linarith

/-- Positivity of `multipartiteDenom H x` for `x ≥ 0`. -/
theorem multipartiteDenom_pos (H : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) :
    0 < multipartiteDenom H x := lt_of_lt_of_le zero_lt_one (one_le_multipartiteDenom H hx)

/-- On a nonempty vertex set and for `x > 0`, `1 < multipartiteDenom H x`. -/
theorem one_lt_multipartiteDenom [Nonempty V] (H : SimpleGraph V) {x : ℝ} (hx : 0 < x) :
    1 < multipartiteDenom H x := by
  rw [multipartiteDenom_eq_one_add_div]
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith [div_pos (add_pos_of_pos_of_nonneg hcard (walkSeries_nonneg H hx.le)) hx]

/-- Positivity of `multipartiteTerm H x` for `x ≥ 0`. -/
theorem multipartiteTerm_pos (H : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) :
    0 < multipartiteTerm H x := by
  rw [multipartiteTerm_def]; exact one_div_pos.mpr (multipartiteDenom_pos H hx)

/-- Strict anti-monotonicity of `multipartiteDenom H` on `{x : ℝ | graphSpectralRadius H < x}`. -/
theorem multipartiteDenom_strictAntiOn [Nonempty V] (H : SimpleGraph V) :
    StrictAntiOn (multipartiteDenom H) {x : ℝ | graphSpectralRadius H < x} := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_le_of_lt (graphSpectralRadius_nonneg H) hx
  have hdiv : (Fintype.card V : ℝ) / y < (Fintype.card V : ℝ) / x :=
    div_lt_div_of_pos_left (Nat.cast_pos.mpr Fintype.card_pos) hx0 hxy
  have htsum : (∑' k : ℕ, (walkCount H (k + 1) : ℝ) / y ^ (k + 2)) ≤
      ∑' k : ℕ, (walkCount H (k + 1) : ℝ) / x ^ (k + 2) :=
    Summable.tsum_le_tsum
      (fun _ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hx0 _)
        (pow_le_pow_left₀ hx0.le hxy.le _))
      (summable_walkCount_div_pow_add_two H hy) (summable_walkCount_div_pow_add_two H hx)
  rw [multipartiteDenom_def, multipartiteDenom_def]; linarith

/-- Strict monotonicity of `multipartiteTerm H` on `{x : ℝ | graphSpectralRadius H < x}`. -/
theorem multipartiteTerm_strictMonoOn [Nonempty V] (H : SimpleGraph V) :
    StrictMonoOn (multipartiteTerm H) {x : ℝ | graphSpectralRadius H < x} := by
  intro x hx y hy hxy; rw [multipartiteTerm_def, multipartiteTerm_def]
  exact one_div_lt_one_div_of_lt
    (multipartiteDenom_pos H (le_trans (graphSpectralRadius_nonneg H) hy.le))
    (multipartiteDenom_strictAntiOn H hx hy hxy)
end WalkSeriesConvergence

/-! ### 3. Complete Multipartite Embedded Walk-Series Identity -/
section MultipartiteIdentity

/-- Decomposition of `multipartiteEmbed H` as the edge union of `completeMultipartiteGraph V`
and `SimpleGraph.sigmaSum H`. -/
theorem multipartiteEmbed_eq_completeMultipartiteGraph_sup {ι : Type*} {V : ι → Type*}
    (H : ∀ i, SimpleGraph (V i)) :
    multipartiteEmbed H = completeMultipartiteGraph V ⊔ SimpleGraph.sigmaSum H := by
  ext x y
  rw [SimpleGraph.sigmaJoin_adj, SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj,
    SimpleGraph.sigmaSum_adj]

/-- Connectedness of `multipartiteEmbed H` when `2 ≤ Fintype.card ι` and parts are nonempty. -/
theorem connected_multipartiteEmbed {ι : Type*} [Fintype ι] (hr : 2 ≤ Fintype.card ι)
    {V : ι → Type*} [∀ i, Nonempty (V i)] (H : ∀ i, SimpleGraph (V i)) :
    (multipartiteEmbed H).Connected := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance; obtain ⟨v₀⟩ : Nonempty (V i₀) := inferInstance
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, v₀⟩⟩
  refine ⟨?_⟩; rintro ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · obtain ⟨k, hki⟩ := exists_ne i; obtain ⟨w⟩ : Nonempty (V k) := inferInstance
    have h1 : (multipartiteEmbed H).Adj ⟨i, u⟩ ⟨k, w⟩ := sigmaJoin_adj.mpr (Or.inl hki.symm)
    have h2 : (multipartiteEmbed H).Adj ⟨k, w⟩ ⟨j, v⟩ := sigmaJoin_adj.mpr (Or.inl (hij ▸ hki))
    exact h1.reachable.trans h2.reachable
  · have hadj : (multipartiteEmbed H).Adj ⟨i, u⟩ ⟨j, v⟩ := sigmaJoin_adj.mpr (Or.inl hij)
    exact hadj.reachable

/-- Each part `H s` has spectral radius `< graphSpectralRadius (multipartiteEmbed H)`. -/
theorem graphSpectralRadius_lt_multipartiteEmbed {ι : Type*} [Fintype ι]
    (hr : 2 ≤ Fintype.card ι) {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (H : ∀ i, SimpleGraph (V i)) (s : ι) :
    graphSpectralRadius (H s) < graphSpectralRadius (multipartiteEmbed H) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, hts⟩ := exists_ne s
  obtain ⟨u⟩ : Nonempty (V s) := inferInstance; obtain ⟨v⟩ : Nonempty (V t) := inferInstance
  have hadj : (multipartiteEmbed H).Adj ⟨s, u⟩ ⟨t, v⟩ := sigmaJoin_adj.mpr (Or.inl hts.symm)
  have hnot : (⟨t, v⟩ : Σ i, V i) ∉
      Set.range (Embedding.sigmaJoinIn s : H s ↪g multipartiteEmbed H).toCopy := by
    rintro ⟨_, hw⟩; exact hts (congrArg Sigma.fst hw).symm
  exact Connected.graphSpectralRadius_lt_of_copy_of_adj_notMem_range
    (connected_multipartiteEmbed hr H)
    (Embedding.sigmaJoinIn s : H s ↪g multipartiteEmbed H).toCopy hadj hnot

/-- Positivity of `graphSpectralRadius (multipartiteEmbed H)` for `2 ≤ Fintype.card ι`. -/
theorem graphSpectralRadius_multipartiteEmbed_pos {ι : Type*} [Fintype ι]
    (hr : 2 ≤ Fintype.card ι) {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (H : ∀ i, SimpleGraph (V i)) : 0 < graphSpectralRadius (multipartiteEmbed H) := by
  obtain ⟨s⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact lt_of_le_of_lt (graphSpectralRadius_nonneg (H s))
    (graphSpectralRadius_lt_multipartiteEmbed hr H s)

private lemma adjMatrix_pow_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (N : ℕ) (u v : W) :
    0 ≤ ((G.adjMatrix ℝ) ^ N) u v := by
  induction N generalizing u v with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) ?_
    rw [adjMatrix_apply]; split_ifs <;> norm_num

/-- Complete multipartite walk-series formula: for `r = Fintype.card ι ≥ 2` nonempty parts `V i`
carrying graphs `H i`, summing `multipartiteTerm (H s)` at `ρ(multipartiteEmbed H)` yields `r - 1`.
-/
theorem sum_multipartiteTerm_multipartiteEmbed {ι : Type*} [Fintype ι]
    (hr : 2 ≤ Fintype.card ι) {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (H : ∀ i, SimpleGraph (V i)) :
    ∑ s : ι, multipartiteTerm (H s) (graphSpectralRadius (multipartiteEmbed H)) =
      (Fintype.card ι : ℝ) - 1 := by
  classical
  set G := multipartiteEmbed H; set ρ := graphSpectralRadius G
  have hρ_pos : 0 < ρ := graphSpectralRadius_multipartiteEmbed_pos hr H
  obtain ⟨z, hz_pos, _, hz_eig⟩ :=
    (connected_multipartiteEmbed hr H).exists_pos_unit_eigenvector_adjSpectralRadius
  rw [(graphSpectralRadius_eq_adjSpectralRadius G).symm] at hz_eig
  let zPart : ∀ s : ι, V s → ℝ := fun s u ↦ z ⟨s, u⟩
  let σ : ι → ℝ := fun s ↦ ∑ u : V s, zPart s u
  let S : ℝ := ∑ t : ι, σ t
  have hσ_pos : ∀ s : ι, 0 < σ s := fun s ↦
    Finset.sum_pos (fun u _ ↦ hz_pos ⟨s, u⟩) Finset.univ_nonempty
  have hS_pos : 0 < S := Finset.sum_pos (fun t _ ↦ hσ_pos t)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  have hterm : ∀ s : ι, multipartiteTerm (H s) ρ = 1 - σ s / S := by
    intro s; let A : Matrix (V s) (V s) ℝ := (H s).adjMatrix ℝ
    have hvec : ρ • zPart s - A *ᵥ zPart s = (S - σ s) • (1 : V s → ℝ) := by
      ext u; have hu := congrFun hz_eig ⟨s, u⟩
      simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul] at hu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hu
      have hsame : (∑ v : V s, G.adjMatrix ℝ ⟨s, u⟩ ⟨s, v⟩ * z ⟨s, v⟩) = (A *ᵥ zPart s) u := by
        simp only [mulVec, dotProduct, A, zPart]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [G, adjMatrix_apply, sigmaJoin_adj_mk_same]
      have hdiff : (∑ t ∈ Finset.univ.erase s, ∑ v : V t, G.adjMatrix ℝ ⟨s, u⟩ ⟨t, v⟩ * z ⟨t, v⟩) =
          S - σ s := by
        have herase : ∀ t ∈ Finset.univ.erase s,
            (∑ v : V t, G.adjMatrix ℝ ⟨s, u⟩ ⟨t, v⟩ * z ⟨t, v⟩) = σ t := by
          intro t ht; refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hadj : G.Adj ⟨s, u⟩ ⟨t, v⟩ :=
            SimpleGraph.sigmaJoin_adj.mpr (Or.inl (Finset.ne_of_mem_erase ht).symm)
          simp [adjMatrix_apply, hadj, zPart]
        rw [Finset.sum_congr rfl herase]
        linarith [Finset.add_sum_erase (Finset.univ : Finset ι) σ (Finset.mem_univ s)]
      rw [hsame, hdiff] at hu
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; linarith
    let a : ℕ → ℝ := fun k ↦ (1 : V s → ℝ) ⬝ᵥ ((A ^ k) *ᵥ zPart s)
    have hstep : ∀ k : ℕ, a k / ρ ^ k - a (k + 1) / ρ ^ (k + 1) =
        (S - σ s) * ((walkCount (H s) k : ℝ) / ρ ^ (k + 1)) := by
      intro k
      have hAk1 : (A ^ (k + 1)) *ᵥ zPart s = (A ^ k) *ᵥ (A *ᵥ zPart s) := by
        rw [pow_succ, Matrix.mulVec_mulVec]
      have hdiff_a : ρ * a k - a (k + 1) = (S - σ s) * (walkCount (H s) k : ℝ) := by
        calc ρ * a k - a (k + 1)
            = (1 : V s → ℝ) ⬝ᵥ ((A ^ k) *ᵥ (ρ • zPart s - A *ᵥ zPart s)) := by
              simp only [a, hAk1, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
                smul_eq_mul]
          _ = (S - σ s) * ((1 : V s → ℝ) ⬝ᵥ ((A ^ k) *ᵥ (1 : V s → ℝ))) := by
              rw [hvec, mulVec_smul, dotProduct_smul, smul_eq_mul]
          _ = (S - σ s) * (walkCount (H s) k : ℝ) := by
              rw [walkCount_eq_adjWalkCount, (H s).adjWalkCount_cast_eq_dotProduct ℝ k]
      rw [pow_succ', ← mul_div_mul_left (a k) (ρ ^ k) hρ_pos.ne', ← sub_div, hdiff_a,
        mul_div_assoc]
    have htele : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (S - σ s) * ((walkCount (H s) k : ℝ) / ρ ^ (k + 1))) =
          σ s - a N / ρ ^ N := fun N ↦ by
      rw [Finset.sum_congr rfl fun k _ ↦ (hstep k).symm, Finset.sum_range_sub']
      simp [a, σ, dotProduct]
    have hρH : graphSpectralRadius (H s) < ρ := graphSpectralRadius_lt_multipartiteEmbed hr H s
    have ha_tendsto : Filter.Tendsto (fun N : ℕ ↦ a N / ρ ^ N) Filter.atTop (𝓝 0) := by
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (zPart s)
      have ha_nn : ∀ N : ℕ, 0 ≤ a N / ρ ^ N := fun N ↦ div_nonneg
        (by simp only [a, dotProduct, mulVec, Pi.one_apply, one_mul]
            exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
              mul_nonneg (adjMatrix_pow_nonneg (H s) N u v) (hz_pos ⟨s, v⟩).le)
        (pow_nonneg hρ_pos.le N)
      have ha_ub : ∀ N : ℕ, a N / ρ ^ N ≤ M * ((walkCount (H s) N : ℝ) / ρ ^ N) := by
        intro N; rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hρ_pos.le N)
        have hwalk : M * (walkCount (H s) N : ℝ) = ∑ u : V s, ∑ v : V s, (A ^ N) u v * M := by
          rw [walkCount_eq_adjWalkCount, (H s).adjWalkCount_cast_eq_dotProduct ℝ N]
          simp only [dotProduct, mulVec, Pi.one_apply, one_mul, mul_one, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm M _
        rw [hwalk]; simp only [a, dotProduct, mulVec, Pi.one_apply, one_mul]
        exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (zPart s) (Finset.mem_univ v))
            (adjMatrix_pow_nonneg (H s) N u v)
      have hM_lim : Filter.Tendsto (fun N : ℕ ↦ M * ((walkCount (H s) N : ℝ) / ρ ^ N))
          Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_walkCount_div_pow_atTop_nhds_zero (H s) hρH).const_mul M
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_lim ha_nn ha_ub
    have hsum_k : Summable fun k : ℕ ↦ (walkCount (H s) k : ℝ) / ρ ^ (k + 1) := by
      have hEq : (fun k : ℕ ↦ (walkCount (H s) k : ℝ) / ρ ^ (k + 1)) =
          fun k : ℕ ↦ ((walkCount (H s) k : ℝ) / ρ ^ k) * ρ⁻¹ := by
        ext k; rw [pow_succ, ← div_div, div_eq_mul_inv]
      rw [hEq]; exact (summable_walkCount_div_pow_nat (H s) hρH).mul_right ρ⁻¹
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (S - σ s) * ((walkCount (H s) k : ℝ) / ρ ^ (k + 1)))
        Filter.atTop (𝓝 (σ s)) := by
      simp only [htele]; simpa only [sub_zero] using tendsto_const_nhds.sub ha_tendsto
    have htsum_eq : (S - σ s) * (∑' k : ℕ, (walkCount (H s) k : ℝ) / ρ ^ (k + 1)) = σ s := by
      rw [← tsum_mul_left]
      exact tendsto_nhds_unique (hsum_k.mul_left (S - σ s)).hasSum.tendsto_sum_nat hlim
    have hdenom : 1 + (∑' k : ℕ, (walkCount (H s) k : ℝ) / ρ ^ (k + 1)) =
        multipartiteDenom (H s) ρ := by
      rw [hsum_k.tsum_eq_zero_add, walkCount_zero, pow_one, multipartiteDenom_def, add_assoc]
    have hprod : (S - σ s) * multipartiteDenom (H s) ρ = S := by
      rw [← hdenom, mul_add, mul_one]; linarith
    have hden_ne : multipartiteDenom (H s) ρ ≠ 0 := (multipartiteDenom_pos (H s) hρ_pos.le).ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    rw [multipartiteTerm_def]; field_simp [hden_ne, hS_ne]; linarith
  calc ∑ s : ι, multipartiteTerm (H s) ρ
      = ∑ s : ι, (1 - σ s / S) := Finset.sum_congr rfl fun s _ ↦ hterm s
    _ = (∑ _s : ι, (1 : ℝ)) - (∑ s : ι, σ s) / S := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    _ = (Fintype.card ι : ℝ) - 1 := by simp [S, div_self hS_pos.ne']

/-- Subset-embedded complete multipartite walk-series formula when `H s` is defined on `S s ⊆ V s`
and embedded via `SimpleGraph.map`. -/
theorem sum_multipartiteTerm_multipartiteEmbed_subset {ι : Type*} [Fintype ι]
    (hr : 2 ≤ Fintype.card ι) {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {S : ∀ i, Set (V i)} [∀ i, Fintype (S i)] (H : ∀ i, SimpleGraph (S i)) :
    let H' : ∀ i, SimpleGraph (V i) := fun i ↦ (H i).map (Function.Embedding.subtype (· ∈ S i))
    let ρ : ℝ := graphSpectralRadius (multipartiteEmbed H')
    ∑ s : ι,
      1 / (1 + (Fintype.card (V s) : ℝ) / ρ +
        ∑' k : ℕ, (walkCount (H s) (k + 1) : ℝ) / ρ ^ (k + 2)) =
      (Fintype.card ι : ℝ) - 1 := by
  intro H' ρ; rw [← sum_multipartiteTerm_multipartiteEmbed hr H']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have htsum : (∑' k : ℕ, (walkCount (H s) (k + 1) : ℝ) / ρ ^ (k + 2)) =
      ∑' k : ℕ, (walkCount (H' s) (k + 1) : ℝ) / ρ ^ (k + 2) :=
    tsum_congr fun k ↦ by
      rw [walkCount_map (H s) (Function.Embedding.subtype (· ∈ S s)) (Nat.succ_pos k)]
  rw [multipartiteTerm_def, multipartiteDenom_def, htsum]

end MultipartiteIdentity

/-! ### 4. Two-Part Join Interface and Complete Bipartite Spectral Radius Bounds -/

section JoinInterface

/-- Two-part vertex family over `Fin 2` sending `0` to `V` and `1` to `W`. -/
abbrev twoPartVerts.{u} (V W : Type u) : Fin 2 → Type u | ⟨0, _⟩ => V | ⟨_ + 1, _⟩ => W

/-- Two-part graph family over `Fin 2` sending `0` to `H` and `1` to `K`. -/
abbrev twoPartGraph.{u} {V W : Type u} (H : SimpleGraph V) (K : SimpleGraph W) :
    ∀ i : Fin 2, SimpleGraph (twoPartVerts V W i) | ⟨0, _⟩ => H | ⟨_ + 1, _⟩ => K

/-- Graph isomorphism identifying `H.join K` with `multipartiteEmbed` over `Fin 2`. -/
def joinIsoMultipartiteEmbed.{u} {V W : Type u} (H : SimpleGraph V) (K : SimpleGraph W) :
    H.join K ≃g multipartiteEmbed (twoPartGraph H K) where
  toFun | .inl u => ⟨0, u⟩ | .inr w => ⟨1, w⟩
  invFun
    | ⟨⟨0, _⟩, u⟩ => .inl u
    | ⟨⟨1, _⟩, w⟩ => .inr w
    | ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  left_inv := by rintro (u | w) <;> rfl
  right_inv
    | ⟨⟨0, _⟩, _⟩ => rfl
    | ⟨⟨1, _⟩, _⟩ => rfl
    | ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  map_rel_iff' := by
    rintro (u₁ | w₁) (u₂ | w₂)
    · simp [SimpleGraph.join_adj_inl, SimpleGraph.sigmaJoin_adj_mk_same]
    · simp [SimpleGraph.join_adj_inl_inr, SimpleGraph.sigmaJoin_adj]
    · simp [SimpleGraph.join_adj_inr_inl, SimpleGraph.sigmaJoin_adj]
    · simp [SimpleGraph.join_adj_inr, SimpleGraph.sigmaJoin_adj_mk_same]

private def uliftIso.{w, u} {V : Type u} (G : SimpleGraph V) :
    G.comap Equiv.ulift.{w, u}.toEmbedding ≃g G :=
  { toEquiv := Equiv.ulift.{w, u}, map_rel_iff' := Iff.rfl }

/-- Two-part join connectedness when both parts are nonempty. -/
theorem connected_join {V W : Type*} [Nonempty V] [Nonempty W]
    (H : SimpleGraph V) (K : SimpleGraph W) : (H.join K).Connected := by
  obtain ⟨v₀⟩ : Nonempty V := inferInstance; obtain ⟨w₀⟩ : Nonempty W := inferInstance
  have : Nonempty (V ⊕ W) := ⟨.inl v₀⟩
  refine ⟨?_⟩; rintro (u₁ | w₁) (u₂ | w₂)
  · exact (join_adj_inl_inr u₁ w₀).reachable.trans (join_adj_inr_inl w₀ u₂).reachable
  · exact (join_adj_inl_inr u₁ w₂).reachable
  · exact (join_adj_inr_inl w₁ u₂).reachable
  · exact (join_adj_inr_inl w₁ v₀).reachable.trans (join_adj_inl_inr v₀ w₂).reachable

/-- Strict inequality `graphSpectralRadius H < graphSpectralRadius (H.join K)` on nonempty parts. -/
theorem graphSpectralRadius_lt_join_left {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (H : SimpleGraph V) (K : SimpleGraph W) :
    graphSpectralRadius H < graphSpectralRadius (H.join K) := by
  obtain ⟨u₀⟩ : Nonempty V := inferInstance; obtain ⟨w₀⟩ : Nonempty W := inferInstance
  have hnot : (Sum.inr w₀ : V ⊕ W) ∉ Set.range (Embedding.joinInl : H ↪g H.join K).toCopy := by
    rintro ⟨_, hu⟩; exact Sum.inl_ne_inr hu
  exact Connected.graphSpectralRadius_lt_of_copy_of_adj_notMem_range (connected_join H K)
    (Embedding.joinInl : H ↪g H.join K).toCopy (SimpleGraph.join_adj_inl_inr u₀ w₀) hnot

/-- Strict inequality `graphSpectralRadius K < graphSpectralRadius (H.join K)` on nonempty parts. -/
theorem graphSpectralRadius_lt_join_right {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (H : SimpleGraph V) (K : SimpleGraph W) :
    graphSpectralRadius K < graphSpectralRadius (H.join K) := by
  rw [Iso.graphSpectralRadius_eq (Iso.joinComm : H.join K ≃g K.join H)]
  exact graphSpectralRadius_lt_join_left K H

/-- Positivity of `graphSpectralRadius (H.join K)` when both vertex sets are nonempty. -/
theorem graphSpectralRadius_join_pos {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (H : SimpleGraph V) (K : SimpleGraph W) :
    0 < graphSpectralRadius (H.join K) :=
  lt_of_le_of_lt (graphSpectralRadius_nonneg H) (graphSpectralRadius_lt_join_left H K)

/-- At `x = graphSpectralRadius (H.join K)`, `joinWalkFun H K` evaluates to `1`. -/
theorem joinWalkFun_at_graphSpectralRadius.{u, v} {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (H : SimpleGraph V) (K : SimpleGraph W) :
    joinWalkFun H K (graphSpectralRadius (H.join K)) = 1 := by
  let V' := ULift.{v, u} V; let W' := ULift.{u, v} W
  let H' : SimpleGraph V' := H.comap Equiv.ulift.{v, u}.toEmbedding
  let K' : SimpleGraph W' := K.comap Equiv.ulift.{u, v}.toEmbedding
  have eH : H' ≃g H := uliftIso H; have eK : K' ≃g K := uliftIso K
  let hfin : ∀ i : Fin 2, Fintype (twoPartVerts V' W' i)
    | ⟨0, _⟩ => inferInstance
    | ⟨_ + 1, _⟩ => inferInstance
  have hne : ∀ i : Fin 2, Nonempty (twoPartVerts V' W' i)
    | ⟨0, _⟩ => inferInstance
    | ⟨_ + 1, _⟩ => inferInstance
  have hsum := @sum_multipartiteTerm_multipartiteEmbed (Fin 2) _ (by decide)
    (twoPartVerts V' W') hfin hne (twoPartGraph H' K')
  rw [Fin.sum_univ_two] at hsum
  have hρ : graphSpectralRadius (multipartiteEmbed (twoPartGraph H' K')) =
      graphSpectralRadius (H.join K) :=
    Iso.graphSpectralRadius_eq ((joinIsoMultipartiteEmbed H' K').symm.trans (Iso.joinCongr eH eK))
  change multipartiteTerm H' (graphSpectralRadius (multipartiteEmbed (twoPartGraph H' K'))) +
      multipartiteTerm K' (graphSpectralRadius (multipartiteEmbed (twoPartGraph H' K'))) =
      (Fintype.card (Fin 2) : ℝ) - 1 at hsum
  rw [hρ, multipartiteTerm_congr eH, multipartiteTerm_congr eK, Fintype.card_fin] at hsum
  norm_num at hsum; rw [joinWalkFun_def]; exact hsum

/-- Strict monotonicity of `joinWalkFun H K` above `max (ρ(H)) (ρ(K))`. -/
theorem joinWalkFun_strictMonoOn {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (H : SimpleGraph V) (K : SimpleGraph W) :
    StrictMonoOn (joinWalkFun H K)
      {x : ℝ | max (graphSpectralRadius H) (graphSpectralRadius K) < x} := by
  intro x hx y hy hxy
  change max (graphSpectralRadius H) (graphSpectralRadius K) < x at hx
  change max (graphSpectralRadius H) (graphSpectralRadius K) < y at hy
  rw [joinWalkFun_def, joinWalkFun_def]
  exact add_lt_add (multipartiteTerm_strictMonoOn H (max_lt_iff.mp hx).1 (max_lt_iff.mp hy).1 hxy)
    (multipartiteTerm_strictMonoOn K (max_lt_iff.mp hx).2 (max_lt_iff.mp hy).2 hxy)

/-- Join spectral radius comparison evaluated at `ρ₁ = graphSpectralRadius (H.join K₁)`: if
`|W₁| = |W₂|`, `ρ(K₂) < ρ₁`, and `walkSeries K₁ ρ₁ < walkSeries K₂ ρ₁`, then `ρ₁ < ρ₂`. -/
theorem graphSpectralRadius_join_lt_of_walkSeries_lt_at_left {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂] [Nonempty V] [Nonempty W₁] [Nonempty W₂]
    {H : SimpleGraph V} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂}
    (hcard : Fintype.card W₁ = Fintype.card W₂)
    (hρ : graphSpectralRadius K₂ < graphSpectralRadius (H.join K₁))
    (hws : walkSeries K₁ (graphSpectralRadius (H.join K₁)) <
      walkSeries K₂ (graphSpectralRadius (H.join K₁))) :
    graphSpectralRadius (H.join K₁) < graphSpectralRadius (H.join K₂) := by
  set ρ₁ := graphSpectralRadius (H.join K₁); set ρ₂ := graphSpectralRadius (H.join K₂)
  have hρ₁_pos : 0 < ρ₁ := graphSpectralRadius_join_pos H K₁
  have hden_lt : multipartiteDenom K₁ ρ₁ < multipartiteDenom K₂ ρ₁ := by
    rw [multipartiteDenom_eq_one_add_div, multipartiteDenom_eq_one_add_div, hcard]
    have hdiv : ((Fintype.card W₂ : ℝ) + walkSeries K₁ ρ₁) / ρ₁ <
        ((Fintype.card W₂ : ℝ) + walkSeries K₂ ρ₁) / ρ₁ :=
      (div_lt_div_iff_of_pos_right hρ₁_pos).mpr (by linarith)
    linarith
  have hterm_lt : multipartiteTerm K₂ ρ₁ < multipartiteTerm K₁ ρ₁ := by
    rw [multipartiteTerm_def, multipartiteTerm_def]
    exact one_div_lt_one_div_of_lt (multipartiteDenom_pos K₁ hρ₁_pos.le) hden_lt
  have hf_lt : joinWalkFun H K₂ ρ₁ < joinWalkFun H K₂ ρ₂ := by
    calc joinWalkFun H K₂ ρ₁
        < joinWalkFun H K₁ ρ₁ := by rw [joinWalkFun_def, joinWalkFun_def]; linarith
      _ = 1 := joinWalkFun_at_graphSpectralRadius H K₁
      _ = joinWalkFun H K₂ ρ₂ := (joinWalkFun_at_graphSpectralRadius H K₂).symm
  have hmem₁ : ρ₁ ∈ {x : ℝ | max (graphSpectralRadius H) (graphSpectralRadius K₂) < x} :=
    max_lt (graphSpectralRadius_lt_join_left H K₁) hρ
  have hmem₂ : ρ₂ ∈ {x : ℝ | max (graphSpectralRadius H) (graphSpectralRadius K₂) < x} :=
    max_lt (graphSpectralRadius_lt_join_left H K₂) (graphSpectralRadius_lt_join_right H K₂)
  by_contra! hge; rcases eq_or_lt_of_le hge with heq | hlt
  · exact lt_irrefl _ (heq ▸ hf_lt)
  · exact not_lt_of_gt hf_lt (joinWalkFun_strictMonoOn H K₂ hmem₂ hmem₁ hlt)

/-- Join spectral radius comparison evaluated at `ρ₂ = graphSpectralRadius (H.join K₂)`: if
`|W₁| = |W₂|`, `ρ(K₁) < ρ₂`, and `walkSeries K₂ ρ₂ < walkSeries K₁ ρ₂`, then `ρ₂ < ρ₁`. -/
theorem graphSpectralRadius_join_lt_of_walkSeries_lt_at_right {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂] [Nonempty V] [Nonempty W₁] [Nonempty W₂]
    {H : SimpleGraph V} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂}
    (hcard : Fintype.card W₁ = Fintype.card W₂)
    (hρ : graphSpectralRadius K₁ < graphSpectralRadius (H.join K₂))
    (hws : walkSeries K₂ (graphSpectralRadius (H.join K₂)) <
      walkSeries K₁ (graphSpectralRadius (H.join K₂))) :
    graphSpectralRadius (H.join K₂) < graphSpectralRadius (H.join K₁) :=
  graphSpectralRadius_join_lt_of_walkSeries_lt_at_left hcard.symm hρ hws

/-- Exact adjacency spectral radius $\sqrt{|V| \cdot |W|}$ of `completeBipartiteGraph V W`. -/
theorem graphSpectralRadius_completeBipartiteGraph (V W : Type*) [Fintype V] [Fintype W] :
    graphSpectralRadius (completeBipartiteGraph V W) =
      Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) := by
  classical
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · rw [graphSpectralRadius_eq_adjSpectralRadius, SimpleGraph.adjSpectralRadius_def]
      let r : ℝ := Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ))
      let c : V ⊕ W → ℝ := Sum.elim (fun _ ↦ Real.sqrt (Fintype.card W : ℝ))
        (fun _ ↦ Real.sqrt (Fintype.card V : ℝ))
      have hc_pos : ∀ p : V ⊕ W, 0 < c p := by
        rintro (u | w) <;> exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have hA_nn : ∀ i j : V ⊕ W, 0 ≤ (completeBipartiteGraph V W).adjMatrix ℝ i j := by
        intro i j; rw [adjMatrix_apply]; split_ifs <;> norm_num
      have heig : (completeBipartiteGraph V W).adjMatrix ℝ *ᵥ c = r • c := by
        ext (u | w)
        · have hV_nn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
          have hW_nn : 0 ≤ (Fintype.card W : ℝ) := Nat.cast_nonneg _
          have hsum : ((completeBipartiteGraph V W).adjMatrix ℝ *ᵥ c) (Sum.inl u) =
              (Fintype.card W : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
            simp [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, c]
          rw [hsum, Pi.smul_apply, smul_eq_mul]
          simp only [c, Sum.elim_inl, r, Real.sqrt_mul hV_nn]
          rw [mul_assoc, Real.mul_self_sqrt hW_nn, mul_comm]
        · have hV_nn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
          have hsum : ((completeBipartiteGraph V W).adjMatrix ℝ *ᵥ c) (Sum.inr w) =
              (Fintype.card V : ℝ) * Real.sqrt (Fintype.card W : ℝ) := by
            simp [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, c]
          rw [hsum, Pi.smul_apply, smul_eq_mul]
          simp only [c, Sum.elim_inr, r, Real.sqrt_mul hV_nn]
          rw [mul_right_comm, Real.mul_self_sqrt hV_nn]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA_nn hc_pos heig
    · rw [not_nonempty_iff] at hW
      have hbot : completeBipartiteGraph V W = ⊥ := by
        ext (u₁ | w₁) (u₂ | w₂) <;> [simp; exact isEmptyElim w₂; exact isEmptyElim w₁;
          exact isEmptyElim w₁]
      simp [hbot]
  · rw [not_nonempty_iff] at hV
    have hbot : completeBipartiteGraph V W = ⊥ := by
      ext (u₁ | w₁) (u₂ | w₂) <;> [exact isEmptyElim u₁; exact isEmptyElim u₁;
        exact isEmptyElim u₂; simp]
    simp [hbot]

/-- Exact spectral radius $\sqrt{2m}$ of `completeBipartiteGraph (Fin 2) (Fin m)`. -/
theorem graphSpectralRadius_completeBipartiteGraph_fin2 (m : ℕ) :
    graphSpectralRadius (completeBipartiteGraph (Fin 2) (Fin m)) = Real.sqrt (2 * (m : ℝ)) := by
  rw [graphSpectralRadius_completeBipartiteGraph]; simp

/-- Lower bound $\sqrt{|V| \cdot |W|} \le \rho(H \vee K)$ on the spectral radius of a join. -/
theorem sqrt_mul_card_le_graphSpectralRadius_join {V W : Type*}
    [Fintype V] [Fintype W] (H : SimpleGraph V) (K : SimpleGraph W) :
    Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) ≤
      graphSpectralRadius (H.join K) := by
  rw [← graphSpectralRadius_completeBipartiteGraph V W,
    SimpleGraph.join_eq_sup_completeBipartiteGraph]
  exact graphSpectralRadius_mono le_sup_right

/-- Lower bound $\sqrt{|W|} \le \rho(H \vee K)$ whenever `V` is nonempty. -/
theorem sqrt_card_le_graphSpectralRadius_join {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty V] (H : SimpleGraph V) (K : SimpleGraph W) :
    Real.sqrt (Fintype.card W : ℝ) ≤ graphSpectralRadius (H.join K) := by
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact le_trans (Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) h1))
    (sqrt_mul_card_le_graphSpectralRadius_join H K)

/-- Lower bound $\sqrt{2 |W|} \le \rho(K_2 \vee K)$ on the spectral radius of `joinK2 K`. -/
theorem sqrt_two_mul_card_le_graphSpectralRadius_joinK2 {W : Type*} [Fintype W]
    (K : SimpleGraph W) :
    Real.sqrt (2 * (Fintype.card W : ℝ)) ≤ graphSpectralRadius (joinK2 K) := by
  rw [joinK2_def]
  simpa using sqrt_mul_card_le_graphSpectralRadius_join (completeGraph (Fin 2)) K

end JoinInterface
end Papers.arxiv_2601_00621
