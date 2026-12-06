module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.InducedVertexRamsey
public import PaperLib.Combinatorics.Hypergraph.HighGirthMulticolor
public import PaperLib.Combinatorics.SimpleGraph.BlockOrder
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Hypergraph Copy-Placement Construction, Independence Preservation, and Block Avoidance

This module formalizes the uniform high-girth hypergraph copy-placement construction and its
induced vertex-Ramsey, clique/independence-number preservation, and block-avoidance properties
for finite simple graphs:

1. **Hypergraph copy-placement graph (`hypergraphCopyGraph`)**: Given an `r`-uniform hypergraph
   `ℋ` on `V` and a finite simple graph `H` on `W` with `Nat.card W = r`, `hypergraphCopyGraph`
   places a copy of `H` along a chosen bijection `edgeEquiv ℋ H hu hcard e : W ≃ e.1` on each
   hyperedge `e ∈ E(ℋ)`.
2. **Induced hyperedge embeddings and vertex-Ramsey property**: When `(3 : ℕ∞) ≤ ℋ.egirth`,
   `ℋ` is linear, so each hyperedge supports a genuine induced graph embedding `edgeEmbedding`
   of `H`. When `¬ ℋ.IsKColorable k`, every `k`-coloring of `V` produces a monochromatic induced
   copy of `H`.
3. **Clique-number preservation at girth four and independence-number preservation**: When
   `1 ≤ r`, `E(ℋ).Nonempty`, and `(4 : ℕ∞) ≤ ℋ.egirth`, every clique of size at least `2` in
   `hypergraphCopyGraph ℋ H hu hcard` lies inside a single hyperedge of `ℋ`, so `cliqueNum` is
   preserved. Applying this to `Hᶜ` together with uniform high-girth multicolor hypergraph
   existence yields finite nonempty `k`-color induced vertex-Ramsey witnesses `G` for `H` with
   `G.indepNum = H.indepNum`.
4. **High-girth block avoidance**: If `B` is a finite nonempty-edge `2`-connected block or bridge
   (`B.IsBlock Set.univ`, `B ≠ ⊥`) with `¬ B ⊑ H` and
   `((Nat.card B.edgeSet + 2 : ℕ) : ℕ∞) ≤ ℋ.egirth`, then `¬ B ⊑ hypergraphCopyGraph ℋ H hu hcard`.

## Main declarations

- `Papers.arxiv_2610_03704.edgeEquiv`,
  `Papers.arxiv_2610_03704.hypergraphCopyGraph`,
  `Papers.arxiv_2610_03704.hypergraphCopyGraph_def`,
  `Papers.arxiv_2610_03704.hypergraphCopyGraph_adj`: hyperedge bijection and copy-placement
  simple graph on `V`.
- `Papers.arxiv_2610_03704.edgeEmbedding`,
  `Papers.arxiv_2610_03704.isInducedVertexRamsey_hypergraphCopyGraph`: induced copy of `H` on
  each hyperedge of a girth-at-least-`3` hypergraph and the resulting `k`-color induced
  vertex-Ramsey property.
- `Papers.arxiv_2610_03704.cliqueNum_hypergraphCopyGraph_eq`,
  `Papers.arxiv_2610_03704.exists_fin_isInducedVertexRamsey_indepNum_eq`: clique-number
  preservation at girth at least `4` and existence of finite induced vertex-Ramsey hosts
  preserving `indepNum`.
- `Papers.arxiv_2610_03704.not_isContained_hypergraphCopyGraph_of_isBlock`,
  `Papers.arxiv_2610_03704.isBlock_univ_induce_of_isBlock`,
  `Papers.arxiv_2610_03704.exists_fin_isInducedVertexRamsey_and_not_isContained_of_blockOrder_lt`:
  high-girth block avoidance and existence of induced vertex-Ramsey hosts forbidding larger-block
  supergraphs.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 2, Construction 1: `edgeEquiv`, `hypergraphCopyGraph`,
    `edgeEmbedding`, `isInducedVertexRamsey_hypergraphCopyGraph`,
    `cliqueNum_hypergraphCopyGraph_eq`, `exists_fin_isInducedVertexRamsey_indepNum_eq`.
  - Section 3, block-forbidding Construction 1 step:
    `not_isContained_hypergraphCopyGraph_of_isBlock`, `isBlock_univ_induce_of_isBlock`,
    `exists_fin_isInducedVertexRamsey_and_not_isContained_of_blockOrder_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph
open scoped Finset Hypergraph

/-! ### 1. Hypergraph Copy-Placement Graph -/

section Construction

variable {V W : Type*} [Finite W] {r : ℕ}

/-- Chosen bijection between the vertex type `W` of a finite target graph `H` of cardinality `r`
and a hyperedge `e : E(ℋ)` of an `r`-uniform hypergraph `ℋ`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeEquiv (ℋ : Hypergraph V) (_ : SimpleGraph W) (hu : ℋ.IsUniform r)
    (hcard : Nat.card W = r) (e : E(ℋ)) : W ≃ e.1 := by
  have : Finite e.1 := (hu.finite_of_mem e.2).to_subtype
  have hcard_e : Nat.card W = Nat.card e.1 :=
    hcard.trans ((hu.ncard_eq e.2).symm.trans (Nat.card_coe_set_eq e.1).symm)
  exact (Finite.equivFin W).trans ((finCongr hcard_e).trans (Finite.equivFin e.1).symm)

/-- The simple graph obtained by placing a copy of `H` along `edgeEquiv ℋ H hu hcard e` inside
each hyperedge `e ∈ E(ℋ)` of an `r`-uniform hypergraph `ℋ`. -/
@[nolint defsWithUnderscore]
def hypergraphCopyGraph (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r)
    (hcard : Nat.card W = r) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (e : E(ℋ)) (hu_e : u ∈ e.1) (hv_e : v ∈ e.1),
    H.Adj ((edgeEquiv ℋ H hu hcard e).symm ⟨u, hu_e⟩)
      ((edgeEquiv ℋ H hu hcard e).symm ⟨v, hv_e⟩)
  symm := ⟨fun _ _ ⟨hne, e, hu_e, hv_e, hadj⟩ ↦ ⟨hne.symm, e, hv_e, hu_e, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unapplied adjacency characterization of `hypergraphCopyGraph`. -/
lemma hypergraphCopyGraph_def (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r)
    (hcard : Nat.card W = r) :
    (hypergraphCopyGraph ℋ H hu hcard).Adj = fun u v ↦
      u ≠ v ∧ ∃ (e : E(ℋ)) (hu_e : u ∈ e.1) (hv_e : v ∈ e.1),
        H.Adj ((edgeEquiv ℋ H hu hcard e).symm ⟨u, hu_e⟩)
          ((edgeEquiv ℋ H hu hcard e).symm ⟨v, hv_e⟩) := by
  rfl

/-- Two vertices are adjacent in `hypergraphCopyGraph ℋ H hu hcard` if and only if they are
distinct and belong to some hyperedge `e : E(ℋ)` on which their preimages under `edgeEquiv` are
adjacent in `H`. -/
@[simp]
theorem hypergraphCopyGraph_adj {ℋ : Hypergraph V} {H : SimpleGraph W} {hu : ℋ.IsUniform r}
    {hcard : Nat.card W = r} {u v : V} :
    (hypergraphCopyGraph ℋ H hu hcard).Adj u v ↔
      u ≠ v ∧ ∃ (e : E(ℋ)) (hu_e : u ∈ e.1) (hv_e : v ∈ e.1),
        H.Adj ((edgeEquiv ℋ H hu hcard e).symm ⟨u, hu_e⟩)
          ((edgeEquiv ℋ H hu hcard e).symm ⟨v, hv_e⟩) := by
  rfl

/-! ### 2. Induced Hyperedge Embeddings and Induced Vertex-Ramsey Property -/

/-- When `(3 : ℕ∞) ≤ ℋ.egirth`, `ℋ` is linear, so each hyperedge `e : E(ℋ)` induces an isomorphic
embedded copy of `H` inside `hypergraphCopyGraph ℋ H hu hcard`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeEmbedding (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r)
    (hcard : Nat.card W = r) (hgirth : (3 : ℕ∞) ≤ ℋ.egirth) (e : E(ℋ)) :
    H ↪g hypergraphCopyGraph ℋ H hu hcard where
  toFun w := (edgeEquiv ℋ H hu hcard e w).1
  inj' w₁ w₂ h := (edgeEquiv ℋ H hu hcard e).injective (Subtype.ext h)
  map_rel_iff' := by
    intro w₁ w₂
    let φ := edgeEquiv ℋ H hu hcard e
    rw [hypergraphCopyGraph_adj]
    constructor
    · rintro ⟨hne, e', hu_e', hv_e', hadj'⟩
      have hlin := Hypergraph.isLinear_def.mp
        (Hypergraph.three_le_egirth_iff_isLinear.mp hgirth)
      have heq : e.1 = e'.1 := by
        by_contra hne_e
        exact hne (hlin e.2 e'.2 hne_e ⟨(φ w₁).2, hu_e'⟩ ⟨(φ w₂).2, hv_e'⟩)
      have he_sub : e = e' := Subtype.ext heq
      subst he_sub
      change H.Adj (φ.symm ⟨(φ w₁).1, hu_e'⟩) (φ.symm ⟨(φ w₂).1, hv_e'⟩) at hadj'
      rwa [Subtype.coe_eta, Subtype.coe_eta, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at hadj'
    · intro hadj
      have hne_v : (φ w₁).1 ≠ (φ w₂).1 :=
        fun h ↦ hadj.ne (φ.injective (Subtype.ext h))
      refine ⟨hne_v, e, (φ w₁).2, (φ w₂).2, ?_⟩
      change H.Adj (φ.symm ⟨(φ w₁).1, (φ w₁).2⟩) (φ.symm ⟨(φ w₂).1, (φ w₂).2⟩)
      rwa [Subtype.coe_eta, Subtype.coe_eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Pointwise evaluation of `edgeEmbedding`. -/
@[simp]
theorem edgeEmbedding_apply (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r)
    (hcard : Nat.card W = r) (hgirth : (3 : ℕ∞) ≤ ℋ.egirth) (e : E(ℋ)) (w : W) :
    edgeEmbedding ℋ H hu hcard hgirth e w = (edgeEquiv ℋ H hu hcard e w).1 := by
  rfl

/-- If `(3 : ℕ∞) ≤ ℋ.egirth` and `ℋ` is not `k`-colorable, then `hypergraphCopyGraph ℋ H hu hcard`
is `k`-color induced vertex-Ramsey for any nonempty finite target graph `H`. -/
theorem isInducedVertexRamsey_hypergraphCopyGraph [Nonempty W] {k : ℕ}
    (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r) (hcard : Nat.card W = r)
    (hgirth : (3 : ℕ∞) ≤ ℋ.egirth) (hcol : ¬ ℋ.IsKColorable k) :
    (hypergraphCopyGraph ℋ H hu hcard).IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
  rw [isInducedVertexRamsey_iff]
  intro c
  have hnot_proper : ¬ ℋ.IsProperColoring c :=
    fun hp ↦ hcol (Hypergraph.isKColorable_iff.mpr ⟨c, hp⟩)
  rw [Hypergraph.isProperColoring_def] at hnot_proper
  push Not at hnot_proper
  obtain ⟨e, he, hmono⟩ := hnot_proper
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let f := edgeEmbedding ℋ H hu hcard hgirth ⟨e, he⟩
  refine ⟨c (f w₀), f, fun w ↦ ?_⟩
  exact hmono (f w) (edgeEquiv ℋ H hu hcard ⟨e, he⟩ w).2
    (f w₀) (edgeEquiv ℋ H hu hcard ⟨e, he⟩ w₀).2

end Construction

/-! ### 3. Clique-Number Preservation at Girth Four and Independence-Number Preservation -/

section CliqueAndIndepNum

private lemma exists_hyperedge_superset_of_isClique {V W : Type*} [Finite W] {r : ℕ}
    {ℋ : Hypergraph V} {H : SimpleGraph W} {hu : ℋ.IsUniform r} {hcard : Nat.card W = r}
    (hgirth : (4 : ℕ∞) ≤ ℋ.egirth) {s : Finset V}
    (hs : (hypergraphCopyGraph ℋ H hu hcard).IsClique s) (hcard_s : 2 ≤ #s) :
    ∃ e : E(ℋ), (s : Set V) ⊆ e.1 := by
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #s)
  have hadj₀ : (hypergraphCopyGraph ℋ H hu hcard).Adj u₀ v₀ := hs hu₀ hv₀ huv₀
  obtain ⟨_, e₀, hu₀_e₀, hv₀_e₀, -⟩ := hypergraphCopyGraph_adj.mp hadj₀
  refine ⟨e₀, fun w hw ↦ ?_⟩
  by_contra hw_not
  have hwu₀ : w ≠ u₀ := fun h ↦ hw_not (h ▸ hu₀_e₀)
  have hwv₀ : w ≠ v₀ := fun h ↦ hw_not (h ▸ hv₀_e₀)
  obtain ⟨_, e₁, hu₀_e₁, hw_e₁, -⟩ :=
    hypergraphCopyGraph_adj.mp (hs hu₀ hw hwu₀.symm)
  obtain ⟨_, e₂, hv₀_e₂, hw_e₂, -⟩ :=
    hypergraphCopyGraph_adj.mp (hs hv₀ hw hwv₀.symm)
  have he₀₁ : e₀.1 ≠ e₁.1 := fun h ↦ hw_not (h ▸ hw_e₁)
  have he₀₂ : e₀.1 ≠ e₂.1 := fun h ↦ hw_not (h ▸ hw_e₂)
  have hlin := Hypergraph.isLinear_def.mp (Hypergraph.isLinear_of_four_le_egirth hgirth)
  have he₂₁ : e₂.1 ≠ e₁.1 := by
    intro h
    exact huv₀ (hlin e₀.2 e₁.2 he₀₁ ⟨hu₀_e₀, hu₀_e₁⟩ ⟨hv₀_e₀, h ▸ hv₀_e₂⟩)
  let cyc : ℋ.Walk u₀ u₀ :=
    .cons e₀.1 e₀.2 hu₀_e₀ hv₀_e₀ huv₀
      (.cons e₂.1 e₂.2 hv₀_e₂ hw_e₂ hwv₀.symm
        (.cons e₁.1 e₁.2 hw_e₁ hu₀_e₁ hwu₀
          (.nil (ℋ.mem_vertexSet_of_mem_edgeSet e₀.2 hu₀_e₀))))
  have hcyc : cyc.IsCycle := by
    refine ⟨by simp [cyc], ?_, ?_⟩
    · simp [cyc, hwv₀.symm, huv₀.symm, hwu₀]
    · simp [cyc, he₀₂, he₀₁, he₂₁]
  have h4 := Hypergraph.le_egirth.mp (show ((4 : ℕ) : ℕ∞) ≤ ℋ.egirth from hgirth) u₀ cyc hcyc
  simp [cyc] at h4

/-- If `1 ≤ r`, `E(ℋ).Nonempty`, and `(4 : ℕ∞) ≤ ℋ.egirth`, then `hypergraphCopyGraph` preserves
the clique number of `H`. -/
theorem cliqueNum_hypergraphCopyGraph_eq {V W : Type*} [Finite V] [Finite W] {r : ℕ}
    (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r) (hcard : Nat.card W = r)
    (hr : 1 ≤ r) (hne : E(ℋ).Nonempty) (hgirth : (4 : ℕ∞) ≤ ℋ.egirth) :
    (hypergraphCopyGraph ℋ H hu hcard).cliqueNum = H.cliqueNum := by
  let G := hypergraphCopyGraph ℋ H hu hcard
  change G.cliqueNum = H.cliqueNum
  have hg3 : (3 : ℕ∞) ≤ ℋ.egirth := le_trans (by decide) hgirth
  have _ : Nonempty W := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).1
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    by_cases h2 : 2 ≤ #s
    · obtain ⟨e₀, hsub⟩ := exists_hyperedge_superset_of_isClique hgirth hs.isClique h2
      let φ := edgeEquiv ℋ H hu hcard e₀
      let emb := edgeEmbedding ℋ H hu hcard hg3 e₀
      let g : {x // x ∈ s} ↪ W :=
        { toFun := fun x ↦ φ.symm ⟨x.1, hsub x.2⟩
          inj' := fun x y hxy ↦ Subtype.ext <| by
            have := congrArg (fun z ↦ (φ z).1) hxy
            simpa [φ] using this }
      have ht_clique : H.IsClique (s.attach.map g) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_map] at ha hb
        obtain ⟨x, _, rfl⟩ := ha
        obtain ⟨y, _, rfl⟩ := hb
        have hxy : x.1 ≠ y.1 := fun h ↦ hab (congrArg g (Subtype.ext h))
        have hadjG : G.Adj x.1 y.1 := hs.isClique x.2 y.2 hxy
        have hx_eq : emb (g x) = x.1 := by
          change (φ (φ.symm ⟨x.1, hsub x.2⟩)).1 = x.1
          simp
        have hy_eq : emb (g y) = y.1 := by
          change (φ (φ.symm ⟨y.1, hsub y.2⟩)).1 = y.1
          simp
        rw [← hx_eq, ← hy_eq] at hadjG
        exact emb.map_adj_iff.mp hadjG
      calc G.cliqueNum = #s := hs.card_eq.symm
        _ = #(s.attach.map g) := by simp
        _ ≤ H.cliqueNum := ht_clique.card_le_cliqueNum
    · have h1 : 1 ≤ H.cliqueNum := Nat.one_le_iff_ne_zero.mpr H.cliqueNum_ne_zero_of_finite
      have hs_le : G.cliqueNum ≤ 1 := by rw [← hs.card_eq]; omega
      omega
  · obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨e, he⟩ := hne
    let emb := edgeEmbedding ℋ H hu hcard hg3 ⟨e, he⟩
    have ht_clique : G.IsClique (s.map emb.toEmbedding) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have hxy : x ≠ y := fun h ↦ hab (congrArg emb h)
      exact emb.map_adj_iff.mpr (hs.isClique hx hy hxy)
    calc H.cliqueNum = #s := hs.card_eq.symm
      _ = #(s.map emb.toEmbedding) := by simp
      _ ≤ G.cliqueNum := ht_clique.card_le_cliqueNum

/-- For every `1 ≤ k` and every finite nonempty simple graph `H`, there exists a finite nonempty
simple graph `G : SimpleGraph (Fin m)` that is `k`-color induced vertex-Ramsey for `H` and has
the same independence number `G.indepNum = H.indepNum`. -/
theorem exists_fin_isInducedVertexRamsey_indepNum_eq {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      0 < m ∧ G.IsInducedVertexRamsey (fun _ : Fin k ↦ H) ∧ G.indepNum = H.indepNum := by
  have hr : 1 ≤ Nat.card W := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨m, ℋ, hm, -, hne, hu, hg4, hcol⟩ :=
    Hypergraph.exists_uniform_egirth_ge_and_not_isKColorable hr hk 4
  let G₀ : SimpleGraph (Fin m) := hypergraphCopyGraph ℋ Hᶜ hu rfl
  have hg3 : (3 : ℕ∞) ≤ ℋ.egirth := le_trans (by decide) hg4
  have hR₀ : G₀.IsInducedVertexRamsey (fun _ : Fin k ↦ Hᶜ) :=
    isInducedVertexRamsey_hypergraphCopyGraph ℋ Hᶜ hu rfl hg3 hcol
  have hR : G₀ᶜ.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
    have hc := hR₀.compl
    simpa only [compl_compl] using hc
  have hindep : G₀ᶜ.indepNum = H.indepNum := by
    rw [indepNum_compl, cliqueNum_hypergraphCopyGraph_eq ℋ Hᶜ hu rfl hr hne hg4, cliqueNum_compl]
  exact ⟨m, G₀ᶜ, by omega, hR, hindep⟩

end CliqueAndIndepNum

/-! ### 4. High-Girth Block Avoidance -/

section BlockAvoidance

private lemma exists_last_exit_of_walk {V_B : Type*} {B : SimpleGraph V_B} {S : Set V_B} :
    ∀ {z u : V_B} (r : B.Walk z u), z ∉ S → u ∈ S →
      ∃ a b : V_B, a ∈ S ∧ b ∉ S ∧ a ∈ r.support ∧ B.Adj a b ∧
        ∃ q : B.Walk z b, ∀ x ∈ q.support, x ∉ S
  | _, _, .nil, hz, hu => False.elim (hz hu)
  | z, _, @Walk.cons _ _ _ w _ hzw rest, hz, hu => by
    by_cases hw : w ∈ S
    · refine ⟨w, z, hw, hz, ?_, hzw.symm, .nil, ?_⟩
      · simp
      · simp [hz]
    · obtain ⟨a, b, ha, hb, ha_mem, hadj, q, hq⟩ := exists_last_exit_of_walk rest hw hu
      refine ⟨a, b, ha, hb, List.mem_cons_of_mem z ha_mem, hadj, .cons hzw q, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hz
      · exact hq x hx'

private lemma exists_exit_suffix_of_walk {V_B : Type*} {B : SimpleGraph V_B} {S : Set V_B}
    {u z : V_B} (p : B.Walk u z) (hu : u ∈ S) (hz : z ∉ S) :
    ∃ a b : V_B, a ∈ S ∧ b ∉ S ∧ a ∈ p.support ∧ B.Adj a b ∧
      ∃ q : B.Walk b z, ∀ x ∈ q.support, x ∉ S := by
  obtain ⟨a, b, ha, hb, ha_rev, hadj, q_rev, hq_rev⟩ :=
    exists_last_exit_of_walk p.reverse hz hu
  refine ⟨a, b, ha, hb, ?_, hadj, q_rev.reverse, ?_⟩
  · simpa [Walk.support_reverse] using ha_rev
  · intro x hx
    exact hq_rev x (by simpa [Walk.support_reverse] using hx)

private noncomputable def copyEdgeWitness {V W V_B : Type*} [Finite W] {r : ℕ}
    {ℋ : Hypergraph V} {H : SimpleGraph W} {hu : ℋ.IsUniform r} {hcard : Nat.card W = r}
    {B : SimpleGraph V_B} (f : Copy B (hypergraphCopyGraph ℋ H hu hcard))
    (eB : B.edgeSet) : E(ℋ) := by
  have hex : ∃ a b : V_B, eB.1 = s(a, b) ∧ B.Adj a b := by
    obtain ⟨a, b, hab⟩ := Sym2.exists.mp ⟨eB.1, rfl⟩
    exact ⟨a, b, hab, B.mem_edgeSet.mp (hab ▸ eB.2)⟩
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  have hab : B.Adj a b := (Classical.choose_spec (Classical.choose_spec hex)).2
  have hadjG : (hypergraphCopyGraph ℋ H hu hcard).Adj (f a) (f b) := f.toHom.map_adj hab
  exact Classical.choose (hypergraphCopyGraph_adj.mp hadjG).2

private lemma mem_copyEdgeWitness_of_adj {V W V_B : Type*} [Finite W] {r : ℕ}
    {ℋ : Hypergraph V} {H : SimpleGraph W} {hu : ℋ.IsUniform r} {hcard : Nat.card W = r}
    {B : SimpleGraph V_B} (f : Copy B (hypergraphCopyGraph ℋ H hu hcard))
    {x y : V_B} (hadj : B.Adj x y) :
    f x ∈ (copyEdgeWitness f ⟨s(x, y), B.mem_edgeSet.mpr hadj⟩).1 ∧
      f y ∈ (copyEdgeWitness f ⟨s(x, y), B.mem_edgeSet.mpr hadj⟩).1 := by
  let eB : B.edgeSet := ⟨s(x, y), B.mem_edgeSet.mpr hadj⟩
  have hex : ∃ a b : V_B, eB.1 = s(a, b) ∧ B.Adj a b := by
    obtain ⟨a, b, hab⟩ := Sym2.exists.mp ⟨eB.1, rfl⟩
    exact ⟨a, b, hab, B.mem_edgeSet.mp (hab ▸ eB.2)⟩
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hadjG : (hypergraphCopyGraph ℋ H hu hcard).Adj (f a) (f b) := f.toHom.map_adj hspec.2
  have hw := Classical.choose_spec (hypergraphCopyGraph_adj.mp hadjG).2
  obtain ⟨ha_mem, hb_mem, -⟩ := hw
  have ha_mem' : f a ∈ (copyEdgeWitness f eB).1 := ha_mem
  have hb_mem' : f b ∈ (copyEdgeWitness f eB).1 := hb_mem
  have heq : s(x, y) = s(a, b) := hspec.1
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← hx] at ha_mem'
    rw [← hy] at hb_mem'
    exact ⟨ha_mem', hb_mem'⟩
  · rw [← hx] at hb_mem'
    rw [← hy] at ha_mem'
    exact ⟨hb_mem', ha_mem'⟩

private lemma exists_leviWalk_avoiding {V W V_B : Type*} [Finite W] {r : ℕ}
    {ℋ : Hypergraph V} {H : SimpleGraph W} {hu : ℋ.IsUniform r} {hcard : Nat.card W = r}
    {B : SimpleGraph V_B} (f : Copy B (hypergraphCopyGraph ℋ H hu hcard))
    (e₁ : E(ℋ.edgeInduce (Set.range fun eB ↦ (copyEdgeWitness f eB).1)))
    {x y : V_B} (w : B.Walk x y) :
    ∀ (hx : f x ∈ V(ℋ.edgeInduce (Set.range fun eB ↦ (copyEdgeWitness f eB).1)))
      (hy : f y ∈ V(ℋ.edgeInduce (Set.range fun eB ↦ (copyEdgeWitness f eB).1))),
      (∀ ⦃c d : V_B⦄, s(c, d) ∈ w.edges → f c ∉ e₁.1 ∨ f d ∉ e₁.1) →
      ∃ L : (ℋ.edgeInduce (Set.range fun eB ↦ (copyEdgeWitness f eB).1)).leviGraph.Walk
          (Sum.inl ⟨f x, hx⟩) (Sum.inl ⟨f y, hy⟩),
        Sum.inr e₁ ∉ L.support := by
  induction w with
  | nil =>
    intro hx hy _
    cases Subsingleton.elim hx hy
    refine ⟨.nil, fun h ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at h
    exact nomatch h
  | @cons x x' y hadj rest ih =>
    intro hx hy havoid
    let ℰ : Set (Set V) := Set.range fun eB ↦ (copyEdgeWitness f eB).1
    let ℋ' := ℋ.edgeInduce ℰ
    let eB : B.edgeSet := ⟨s(x, x'), B.mem_edgeSet.mpr hadj⟩
    let e : Set V := (copyEdgeWitness f eB).1
    have he_ℰ : e ∈ ℰ := ⟨eB, rfl⟩
    have he_H' : e ∈ E(ℋ') := by
      rw [Hypergraph.edgeInduce_edgeSet]
      exact ⟨he_ℰ, (copyEdgeWitness f eB).2⟩
    have hmem := mem_copyEdgeWitness_of_adj f hadj
    have hx' : f x' ∈ V(ℋ') := by
      rw [Hypergraph.edgeInduce_vertexSet]
      exact ⟨e, ⟨he_ℰ, (copyEdgeWitness f eB).2⟩, hmem.2⟩
    obtain ⟨L_rest, hL_rest⟩ :=
      ih hx' hy fun c d hcd ↦ havoid (List.mem_cons_of_mem _ hcd)
    have hadj₁ : ℋ'.leviGraph.Adj (Sum.inl ⟨f x, hx⟩) (Sum.inr ⟨e, he_H'⟩) := hmem.1
    have hadj₂ : ℋ'.leviGraph.Adj (Sum.inr ⟨e, he_H'⟩) (Sum.inl ⟨f x', hx'⟩) := hmem.2
    refine ⟨.cons hadj₁ (.cons hadj₂ L_rest), ?_⟩
    rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons]
    rintro (h1 | h2 | h3)
    · exact nomatch h1
    · have he₁_eq : e = e₁.1 := congrArg Subtype.val (Sum.inr.inj h2).symm
      rcases havoid (List.mem_cons_self ..) with hfx | hfx'
      · exact hfx (he₁_eq ▸ hmem.1)
      · exact hfx' (he₁_eq ▸ hmem.2)
    · exact hL_rest h3

/-- **High-Girth Block Avoidance.** If `B` is a finite nonempty-edge `2`-connected block or bridge
(`B.IsBlock Set.univ`, `B ≠ ⊥`) not contained as a subgraph in `H`, and the extended Berge girth
of `ℋ` is at least `Nat.card B.edgeSet + 2`, then `B` is not contained as a subgraph in
`hypergraphCopyGraph ℋ H hu hcard`. -/
theorem not_isContained_hypergraphCopyGraph_of_isBlock {V W V_B : Type*}
    [Finite W] [Finite V_B] {r : ℕ}
    (ℋ : Hypergraph V) (H : SimpleGraph W) (hu : ℋ.IsUniform r) (hcard : Nat.card W = r)
    {B : SimpleGraph V_B} (hB : B.IsBlock Set.univ) (hneB : B ≠ ⊥) (hnotB : ¬ B ⊑ H)
    (hgirth : ((Nat.card B.edgeSet + 2 : ℕ) : ℕ∞) ≤ ℋ.egirth) :
    ¬ B ⊑ hypergraphCopyGraph ℋ H hu hcard := by
  classical
  rintro ⟨f⟩
  let G := hypergraphCopyGraph ℋ H hu hcard
  have hed_ne : B.edgeSet.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (B.edgeSet_eq_empty.not.mpr hneB)
  obtain ⟨e₀_sym, he₀_sym⟩ := hed_ne
  obtain ⟨u₀, v₀, hu₀v₀_eq⟩ := Sym2.exists.mp ⟨e₀_sym, rfl⟩
  have hu₀v₀ : B.Adj u₀ v₀ := B.mem_edgeSet.mp (hu₀v₀_eq ▸ he₀_sym)
  have : Nonempty B.edgeSet := ⟨⟨s(u₀, v₀), B.mem_edgeSet.mpr hu₀v₀⟩⟩
  let _ := Fintype.ofFinite V_B
  have hcard_pos : 1 ≤ Nat.card B.edgeSet := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hg3 : (3 : ℕ∞) ≤ ℋ.egirth :=
    le_trans (show (3 : ℕ∞) ≤ ((Nat.card B.edgeSet + 2 : ℕ) : ℕ∞) by norm_cast; omega) hgirth
  let ℰ : Set (Set V) := Set.range fun eB : B.edgeSet ↦ (copyEdgeWitness f eB).1
  have hℰ_sub : ℰ ⊆ E(ℋ) := by
    rintro _ ⟨eB, rfl⟩
    exact (copyEdgeWitness f eB).2
  have hℰ_fin : ℰ.Finite := Set.finite_range _
  have hℰ_card : ℰ.ncard ≤ Nat.card B.edgeSet := by
    let _ := Fintype.ofFinite B.edgeSet
    have hsub_fin : hℰ_fin.toFinset ⊆
        Finset.univ.image (fun eB : B.edgeSet ↦ (copyEdgeWitness f eB).1) := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨eB, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ eB)
    calc ℰ.ncard = #(hℰ_fin.toFinset) := Set.ncard_eq_toFinset_card ℰ hℰ_fin
      _ ≤ #(Finset.univ.image (fun eB : B.edgeSet ↦ (copyEdgeWitness f eB).1)) :=
          Finset.card_le_card hsub_fin
      _ ≤ #(Finset.univ : Finset B.edgeSet) := Finset.card_image_le
      _ = Nat.card B.edgeSet := by simp [Nat.card_eq_fintype_card]
  let ℋ' := ℋ.edgeInduce ℰ
  have hℋ'_eq := Hypergraph.edgeInduce_eq_of_subset hℰ_sub
  have hAcyc : ℋ'.IsAcyclic := by
    rw [Hypergraph.isAcyclic_def]
    intro x w hw
    have hw_nodup : w.edges.Nodup := hw.2.2
    have hw_sub : w.edges.toFinset ⊆ hℰ_fin.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      rw [Set.Finite.mem_toFinset, ← hℋ'_eq.2]
      exact w.mem_edgeSet_of_mem_edges he
    have hw_le : w.length ≤ Nat.card B.edgeSet := by
      calc w.length = w.edges.length := w.length_edges.symm
        _ = #(w.edges.toFinset) := (List.toFinset_card_of_nodup hw_nodup).symm
        _ ≤ #(hℰ_fin.toFinset) := Finset.card_le_card hw_sub
        _ = ℰ.ncard := (Set.ncard_eq_toFinset_card ℰ hℰ_fin).symm
        _ ≤ Nat.card B.edgeSet := hℰ_card
    have hsub_H : ℋ'.IsSubhypergraph ℋ := ℋ.isSubhypergraph_edgeInduce ℰ
    have hge := Hypergraph.le_egirth.mp hgirth x (w.ofSubhypergraph hsub_H)
      (hw.ofSubhypergraph hsub_H)
    rw [Hypergraph.Walk.length_ofSubhypergraph] at hge
    omega
  have hAcyc_levi : ℋ'.leviGraph.IsAcyclic :=
    (Hypergraph.isAcyclic_iff_leviGraph_isAcyclic ℋ').mp hAcyc
  have hnot_range : ∀ e ∈ ℰ, ¬ Set.range f ⊆ e := by
    intro e he hsub_range
    let e_sub : E(ℋ) := ⟨e, hℰ_sub he⟩
    let φ := edgeEquiv ℋ H hu hcard e_sub
    let emb := edgeEmbedding ℋ H hu hcard hg3 e_sub
    let g : V_B → W := fun b ↦ φ.symm ⟨f b, hsub_range ⟨b, rfl⟩⟩
    have hg_emb : ∀ b, emb (g b) = f b := fun b ↦ by simp [emb, g, φ]
    have hg_inj : Function.Injective g := fun b₁ b₂ h ↦
      f.injective (show f b₁ = f b₂ by rw [← hg_emb b₁, ← hg_emb b₂, h])
    have hg_hom : ∀ {b₁ b₂ : V_B}, B.Adj b₁ b₂ → H.Adj (g b₁) (g b₂) := by
      intro b₁ b₂ hadj
      have hadjG : G.Adj (f b₁) (f b₂) := f.toHom.map_adj hadj
      rw [← hg_emb b₁, ← hg_emb b₂] at hadjG
      exact emb.map_adj_iff.mp hadjG
    exact hnotB ⟨⟨⟨g, @hg_hom⟩, hg_inj⟩⟩
  let eB₀ : B.edgeSet := ⟨s(u₀, v₀), B.mem_edgeSet.mpr hu₀v₀⟩
  let e₁ : Set V := (copyEdgeWitness f eB₀).1
  have he₁_ℰ : e₁ ∈ ℰ := ⟨eB₀, rfl⟩
  have he₁_H' : e₁ ∈ E(ℋ') := hℋ'_eq.2 ▸ he₁_ℰ
  have hu₀v₀_mem := mem_copyEdgeWitness_of_adj f hu₀v₀
  let S : Set V_B := {x | f x ∈ e₁}
  have hu₀_S : u₀ ∈ S := hu₀v₀_mem.1
  have hv₀_S : v₀ ∈ S := hu₀v₀_mem.2
  have hex_z : ∃ z₀ : V_B, z₀ ∉ S := by
    by_contra! hall
    exact hnot_range e₁ he₁_ℰ (by rintro _ ⟨x, rfl⟩; exact hall x)
  obtain ⟨z₀, hz₀_S⟩ := hex_z
  have hz₀_ne_v₀ : z₀ ≠ v₀ := fun h ↦ hz₀_S (h ▸ hv₀_S)
  obtain ⟨p₁, hp₁⟩ := exists_walk_forall_mem_support_mem_and_ne
    hB.connected hB.not_isCutVertex (Set.mem_univ u₀) (Set.mem_univ z₀) hu₀v₀.ne hz₀_ne_v₀
  obtain ⟨a₁, b₁, ha₁_S, hb₁_S, ha₁_sup, hadj₁, q₁, hq₁⟩ :=
    exists_exit_suffix_of_walk p₁ hu₀_S hz₀_S
  have ha₁_ne_v₀ : a₁ ≠ v₀ := (hp₁ a₁ ha₁_sup).2
  have hz₀_ne_a₁ : z₀ ≠ a₁ := fun h ↦ hz₀_S (h ▸ ha₁_S)
  obtain ⟨p₂, hp₂⟩ := exists_walk_forall_mem_support_mem_and_ne
    hB.connected hB.not_isCutVertex (Set.mem_univ v₀) (Set.mem_univ z₀) ha₁_ne_v₀.symm hz₀_ne_a₁
  obtain ⟨a₂, b₂, ha₂_S, hb₂_S, ha₂_sup, hadj₂, q₂, hq₂⟩ :=
    exists_exit_suffix_of_walk p₂ hv₀_S hz₀_S
  have ha₂_ne_a₁ : a₂ ≠ a₁ := (hp₂ a₂ ha₂_sup).2
  let w_mid : B.Walk b₁ b₂ := q₁.append q₂.reverse
  have hw_mid_out : ∀ x ∈ w_mid.support, x ∉ S := by
    intro x hx
    rcases (q₁.mem_support_append_iff q₂.reverse).mp hx with hx₁ | hx₂
    · exact hq₁ x hx₁
    · exact hq₂ x (by simpa [Walk.support_reverse] using hx₂)
  let w_full : B.Walk a₁ a₂ := .cons hadj₁ (w_mid.concat hadj₂.symm)
  have hw_full_edges : ∀ ⦃c d : V_B⦄, s(c, d) ∈ w_full.edges → f c ∉ e₁ ∨ f d ∉ e₁ := by
    intro c d hcd
    dsimp only [w_full] at hcd
    rw [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.mem_singleton] at hcd
    rcases hcd with h1 | hmid | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hb₁_S
      · exact Or.inl hb₁_S
    · have hc_sup : c ∈ w_mid.support := w_mid.fst_mem_support_of_mem_edges hmid
      exact Or.inl (hw_mid_out c hc_sup)
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hb₂_S
      · exact Or.inr hb₂_S
  have ha₁_V' : f a₁ ∈ V(ℋ') := hℋ'_eq.1 ▸ ⟨e₁, he₁_ℰ, ha₁_S⟩
  have ha₂_V' : f a₂ ∈ V(ℋ') := hℋ'_eq.1 ▸ ⟨e₁, he₁_ℰ, ha₂_S⟩
  let e₁' : E(ℋ') := ⟨e₁, he₁_H'⟩
  let a₁' : V(ℋ') := ⟨f a₁, ha₁_V'⟩
  let a₂' : V(ℋ') := ⟨f a₂, ha₂_V'⟩
  obtain ⟨L, he₁_not_L⟩ :=
    exists_leviWalk_avoiding f e₁' w_full ha₁_V' ha₂_V' hw_full_edges
  let P : ℋ'.leviGraph.Walk (Sum.inl a₁') (Sum.inl a₂') := L.toPath
  have he₁_not_P : Sum.inr e₁' ∉ P.support :=
    fun h ↦ he₁_not_L (L.support_toPath_subset_support h)
  have hadj_e₁_a₁ : ℋ'.leviGraph.Adj (Sum.inr e₁') (Sum.inl a₁') := ha₁_S
  have hadj_a₂_e₁ : ℋ'.leviGraph.Adj (Sum.inl a₂') (Sum.inr e₁') := ha₂_S
  let Q := P.concat hadj_a₂_e₁
  have hQ_path : Q.IsPath := L.toPath.2.concat he₁_not_P hadj_a₂_e₁
  have hnot_edge : s(Sum.inr e₁', Sum.inl a₁') ∉ Q.edges := by
    dsimp only [Q]
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hP_ed | hlast)
    · exact he₁_not_P (P.fst_mem_support_of_mem_edges hP_ed)
    · rcases Sym2.eq_iff.mp hlast with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact nomatch h1
      · have hfa : f a₁ = f a₂ := congrArg Subtype.val (Sum.inl.inj h2)
        exact ha₂_ne_a₁ (f.injective hfa).symm
  have hcyc_levi : (Walk.cons hadj_e₁_a₁ Q).IsCycle :=
    (Walk.cons_isCycle_iff Q hadj_e₁_a₁).mpr ⟨hQ_path, hnot_edge⟩
  exact hAcyc_levi (Walk.cons hadj_e₁_a₁ Q) hcyc_levi

private lemma exists_walk_induce_support_subset {W₁ : Type*} {G : SimpleGraph W₁} {B : Set W₁}
    {u v : W₁} (p : G.Walk u v) :
    ∀ (hu : u ∈ B) (hv : v ∈ B),
      (∀ y ∈ p.support, y ∈ B) →
      ∃ q : (G.induce B).Walk ⟨u, hu⟩ ⟨v, hv⟩, ∀ z ∈ q.support, z.1 ∈ p.support := by
  induction p with
  | nil =>
    intro hu _ _
    exact ⟨.nil, by simp⟩
  | @cons u w v hadj rest ih =>
    intro hu hv hmem
    have hw : w ∈ B := hmem w (List.mem_cons_of_mem u rest.start_mem_support)
    obtain ⟨q_rest, hq_rest⟩ := ih hw hv fun y hy ↦ hmem y (List.mem_cons_of_mem u hy)
    have hadj' : (G.induce B).Adj ⟨u, hu⟩ ⟨w, hw⟩ := hadj
    refine ⟨.cons hadj' q_rest, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · simp
    · exact List.mem_cons_of_mem u (hq_rest z hz')

/-- Restricting a simple graph `G` to any block `B` (`G.IsBlock B`) yields a graph whose entire
vertex set `Set.univ` is a block. -/
theorem isBlock_univ_induce_of_isBlock {W₁ : Type*} {G : SimpleGraph W₁} {B : Set W₁}
    (hB : G.IsBlock B) : (G.induce B).IsBlock Set.univ := by
  let e : (G.induce B).induce Set.univ ≃g G.induce B :=
    { toEquiv := Equiv.Set.univ B
      map_rel_iff' := Iff.rfl }
  rw [isBlock_iff]
  refine ⟨?_, ?_, fun {_} _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
  · have : Nonempty ↑(Set.univ : Set B) := e.toEquiv.nonempty_congr.mpr hB.connected.nonempty
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hB.connected.preconnected (e u) (e v)
    have hmap := w.map e.symm.toHom
    have hu_eq : e.symm (e u) = u := e.symm_apply_apply u
    have hv_eq : e.symm (e v) = v := e.symm_apply_apply v
    exact hu_eq ▸ hv_eq ▸ hmap.reachable
  · apply not_isCutVertex_induce_of_exists_walk
    intro x _ a _ b _ hax hbx
    obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne
      hB.connected hB.not_isCutVertex a.2 b.2
      (fun h ↦ hax (Subtype.ext h)) (fun h ↦ hbx (Subtype.ext h))
    obtain ⟨q, hq⟩ := exists_walk_induce_support_subset p a.2 b.2 fun y hy ↦ (hp y hy).1
    refine ⟨q, fun z hz ↦ ⟨trivial, fun hzx ↦ ?_⟩⟩
    exact (hp z.1 (hq z hz)).2 (congrArg Subtype.val hzx)

/-- If `1 ≤ k`, `2 ≤ H₁.blockOrder`, and `F.blockOrder < H₁.blockOrder` for finite nonempty graphs
`H₁` and `F`, then there exists a finite nonempty graph `A : SimpleGraph (Fin m)` that is `k`-color
induced vertex-Ramsey for `F` and contains no copy (and hence no induced copy) of `H₁`. -/
theorem exists_fin_isInducedVertexRamsey_and_not_isContained_of_blockOrder_lt {k : ℕ} (hk : 1 ≤ k)
    {W₁ W_F : Type*} [Finite W₁] [Nonempty W₁] [Finite W_F] [Nonempty W_F]
    (H₁ : SimpleGraph W₁) (F : SimpleGraph W_F)
    (hβ₂ : 2 ≤ H₁.blockOrder) (hβ : F.blockOrder < H₁.blockOrder) :
    ∃ (m : ℕ) (A : SimpleGraph (Fin m)),
      0 < m ∧ A.IsInducedVertexRamsey (fun _ : Fin k ↦ F) ∧ ¬ H₁ ⊑ A ∧ ¬ H₁ ⊴ A := by
  obtain ⟨B, hB, hB_card⟩ := H₁.exists_isBlock_ncard_eq_blockOrder
  have hB_fin : B.Finite := Set.toFinite B
  have : Finite B := hB_fin.to_subtype
  let G_B := H₁.induce B
  have hGB_block : G_B.IsBlock Set.univ := isBlock_univ_induce_of_isBlock hB
  have hGB_ne : G_B ≠ ⊥ := by
    obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hB_fin).mp (by omega : 1 < B.ncard)
    obtain ⟨w, hw, hadj⟩ := hB.exists_adj_of_mem_of_ne hx hy hxy
    intro hbot
    have hadj_B : G_B.Adj ⟨x, hx⟩ ⟨w, hw⟩ := hadj
    rw [hbot] at hadj_B
    exact hadj_B
  have hnot_GB_F : ¬ G_B ⊑ F := by
    intro hcont
    have hle := hcont.blockOrder_le
    have hcard_univ : (Set.univ : Set B).ncard = B.ncard := by
      rw [Set.ncard_univ, Nat.card_coe_set_eq]
    have hGB_ge : B.ncard ≤ G_B.blockOrder := hcard_univ ▸ hGB_block.ncard_le_blockOrder
    omega
  have hr : 1 ≤ Nat.card W_F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨m, ℋ, hm, -, -, hu, hgirth, hcol⟩ :=
    Hypergraph.exists_uniform_egirth_ge_and_not_isKColorable hr hk (Nat.card G_B.edgeSet + 2)
  let A := hypergraphCopyGraph ℋ F hu rfl
  have hg3 : (3 : ℕ∞) ≤ ℋ.egirth := by
    have hed_ne : G_B.edgeSet.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (G_B.edgeSet_eq_empty.not.mpr hGB_ne)
    obtain ⟨e₀, he₀⟩ := hed_ne
    have : Nonempty G_B.edgeSet := ⟨⟨e₀, he₀⟩⟩
    let _ := Fintype.ofFinite B
    have hpos : 1 ≤ Nat.card G_B.edgeSet := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
    exact le_trans (show (3 : ℕ∞) ≤ ((Nat.card G_B.edgeSet + 2 : ℕ) : ℕ∞) by norm_cast; omega)
      hgirth
  have hRA : A.IsInducedVertexRamsey (fun _ : Fin k ↦ F) :=
    isInducedVertexRamsey_hypergraphCopyGraph ℋ F hu rfl hg3 hcol
  have hnot_GB_A : ¬ G_B ⊑ A :=
    not_isContained_hypergraphCopyGraph_of_isBlock ℋ F hu rfl hGB_block hGB_ne hnot_GB_F hgirth
  have hnot_H₁_A : ¬ H₁ ⊑ A := fun hcont ↦
    hnot_GB_A ((Embedding.induce B).isIndContained.isContained.trans hcont)
  exact ⟨m, A, by omega, hRA, hnot_H₁_A, fun hind ↦ hnot_H₁_A hind.isContained⟩

end BlockAvoidance

end Papers.arxiv_2610_03704
