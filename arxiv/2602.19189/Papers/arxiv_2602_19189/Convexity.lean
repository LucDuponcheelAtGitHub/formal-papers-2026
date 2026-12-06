module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Monophonic
public import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
public import PaperLib.Combinatorics.SimpleGraph.ConvexSeparator
public import Papers.arxiv_2602_19189.Separators

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Convex Subgraphs and Canonical Monophonic Convex Hulls

This module formalizes convex subgraphs and convex hulls from Section 2 (lines
256–264) of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for
undirected graphs* (`arXiv:2602.19189v1`), linking the paper's literal path-internal definition
(`IsConvexSubgraph`) directly to the canonical `SimpleGraph.IsMonophonicConvex` and
`SimpleGraph.monophonicHull` carriers from `PaperLib.Combinatorics.GraphConvexity.Monophonic`.

## Main declarations

- `Papers.arxiv_2602_19189.IsConvexSubgraph`,
  `Papers.arxiv_2602_19189.isConvexSubgraph_iff_isMonophonicConvex`,
  `Papers.arxiv_2602_19189.isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique`
- `Papers.arxiv_2602_19189.isConvexSubgraph_monophonicHull`,
  `Papers.arxiv_2602_19189.isConvexSubgraph_monophonicHull_and_not_of_ssubset`,
  `Papers.arxiv_2602_19189.eq_monophonicHull_of_isConvexSubgraph_of_forall_ssubset`,
  `Papers.arxiv_2602_19189.connected_induce_monophonicHull_of_connected`,
  `Papers.arxiv_2602_19189.hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset`

## Source correspondence

- `main.tex`, Section 2 (lines 256–264).
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section ConvexSubgraphsAndHulls

variable {V : Type*} {G : SimpleGraph V}

/-- An induced subgraph $G_A$ is **convex** in $G$ if for every pair of distinct non-adjacent
vertices $u, v \in A$, there is no simple path $p$ connecting $u$ and $v$ whose internal vertices
$V^o(p)$ lie entirely in $V \setminus A$. -/
@[nolint defsWithUnderscore]
def IsConvexSubgraph (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ A → v ∈ A → u ≠ v → ¬ G.Adj u v →
    ∀ p : G.Walk u v, p.IsPath → ¬ (walkInternalVerts p ⊆ Aᶜ)

lemma isConvexSubgraph_def (G : SimpleGraph V) (A : Set V) :
    IsConvexSubgraph G A =
      (∀ ⦃u v : V⦄, u ∈ A → v ∈ A → u ≠ v → ¬ G.Adj u v →
        ∀ p : G.Walk u v, p.IsPath → ¬ (walkInternalVerts p ⊆ Aᶜ)) := by rfl

@[grind =]
theorem isConvexSubgraph_iff {A : Set V} :
    IsConvexSubgraph G A ↔
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ A → u ≠ v → ¬ G.Adj u v →
        ∀ p : G.Walk u v, p.IsPath → ¬ (walkInternalVerts p ⊆ Aᶜ) := Iff.rfl

/-- Equivalence between the paper's path-internal convexity definition `IsConvexSubgraph G A` and
canonical monophonic (induced-path) convexity `G.IsMonophonicConvex A`. -/
theorem isConvexSubgraph_iff_isMonophonicConvex {A : Set V} :
    IsConvexSubgraph G A ↔ G.IsMonophonicConvex A := by
  classical
  rw [G.isMonophonicConvex_iff_forall_isInducedPath]
  refine ⟨fun hA ↦ ?_, fun hmono u v hu hv hne hnadj p _ hsub ↦ ?_⟩
  · have step : ∀ (n : ℕ) ⦃u v : V⦄, u ∈ A → v ∈ A → ∀ ⦃p : G.Walk u v⦄,
        p.length ≤ n → p.IsInducedPath → ∀ ⦃z : V⦄, z ∈ p.support → z ∈ A := by
      intro n
      induction n with
      | zero =>
        intro u v hu _ p hlen _ z hz
        cases p with
        | nil => rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro u v hu hv p hlen hp z hz
        by_cases huv : u = v
        · subst huv
          cases p with
          | nil => rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
          | cons hadj q =>
            exact False.elim (((Walk.cons_isPath_iff hadj q).mp hp.isPath).2 q.end_mem_support)
        · by_cases hadj : G.Adj u v
          · rw [hp.support_eq_of_adj hadj] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption
          · have hnotSub := hA hu hv huv hadj p hp.isPath
            rw [Set.not_subset] at hnotSub
            obtain ⟨w, hw_int, hwA⟩ := hnotSub
            obtain ⟨hw_supp, hwu, hwv⟩ := mem_walkInternalVerts_iff.mp hw_int
            rw [Set.notMem_compl_iff] at hwA
            let p₁ := p.takeUntil w hw_supp
            let p₂ := p.dropUntil w hw_supp
            have hspec : p₁.append p₂ = p := p.take_spec hw_supp
            have hlen_sum : p₁.length + p₂.length = p.length := by
              rw [← Walk.length_append, hspec]
            have hp₁_pos : 0 < p₁.length := by
              cases p₁ with
              | nil => exact (hwu rfl).elim
              | cons _ _ => simp
            have hp₂_pos : 0 < p₂.length := by
              cases p₂ with
              | nil => exact (hwv rfl).elim
              | cons _ _ => simp
            have hp₁ : p₁.IsInducedPath := hp.takeUntil hw_supp
            have hp₂ : p₂.IsInducedPath := hp.dropUntil hw_supp
            have hz_app : z ∈ (p₁.append p₂).support := hspec.symm ▸ hz
            rcases (Walk.mem_support_append_iff p₁ p₂).mp hz_app with hz₁ | hz₂
            · exact ih hu hwA (by omega) hp₁ hz₁
            · exact ih hwA hv (by omega) hp₂ hz₂
    intro u v hu hv p hp z hz
    exact step p.length hu hv le_rfl hp hz
  · let S : Set V := {w : V | w ∈ p.support}
    have hreach : (G.induce S).Reachable ⟨u, p.start_mem_support⟩ ⟨v, p.end_mem_support⟩ :=
      reachable_induce_iff.mpr ⟨p, fun _ hw ↦ hw⟩
    obtain ⟨q, hq, -⟩ := hreach.exists_isInducedPath_length_eq_dist
    let q' : G.Walk u v := q.map (Embedding.induce S).toHom
    have hq' : q'.IsInducedPath := hq.map_embedding (Embedding.induce S)
    have hq'_sub : ∀ z ∈ q'.support, z = u ∨ z = v := by
      intro z hz
      have hzA : z ∈ A := hmono hu hv hq' hz
      have hz_map : z ∈ (q.map (Embedding.induce S).toHom).support := hz
      rw [Walk.support_map, List.mem_map] at hz_map
      obtain ⟨w, -, rfl⟩ := hz_map
      by_contra! hne_uv
      exact hsub (mem_walkInternalVerts_iff.mpr ⟨w.2, hne_uv.1, hne_uv.2⟩) hzA
    cases hq_eq : q' with
    | nil => exact hne rfl
    | @cons _ w _ hadj r =>
      rcases hq'_sub w (hq_eq ▸ by simp) with rfl | rfl
      · exact hadj.ne rfl
      · exact hnadj hadj

/-- Component-boundary clique characterization of convex subgraphs: $G_A$ is convex in $G$ if and
only if for every connected component $M$ of $G_{V \setminus A}$, its external neighborhood
$N_G(M)$ is a clique in $G$. -/
theorem isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique {A : Set V} :
    IsConvexSubgraph G A ↔
      ∀ M : Set V, IsConnectedComponentOf G Aᶜ M → G.IsClique (G.externalNeighborSet M) :=
  isConvexSubgraph_iff_isMonophonicConvex.trans
    G.isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique

@[simp]
theorem isConvexSubgraph_empty (G : SimpleGraph V) : IsConvexSubgraph G ∅ :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr G.isMonophonicConvex_empty

@[simp]
theorem isConvexSubgraph_univ (G : SimpleGraph V) : IsConvexSubgraph G Set.univ :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr G.isMonophonicConvex_univ

theorem IsClique.isConvexSubgraph {S : Set V} (hS : G.IsClique S) : IsConvexSubgraph G S :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr hS.isMonophonicConvex

/-- Arbitrary intersections of convex subgraphs are convex. -/
theorem isConvexSubgraph_sInter {D : Set (Set V)} (hD : ∀ H ∈ D, IsConvexSubgraph G H) :
    IsConvexSubgraph G (⋂₀ D) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr <|
    G.mem_monophonicConvexity_iff.mp <|
      G.isConvexityFamily_monophonicConvexity.sInter_mem fun H hHD ↦
        G.mem_monophonicConvexity_iff.mpr (isConvexSubgraph_iff_isMonophonicConvex.mp (hD H hHD))

/-- Binary intersection of convex subgraphs is convex. -/
theorem IsConvexSubgraph.inter {A B : Set V}
    (hA : IsConvexSubgraph G A) (hB : IsConvexSubgraph G B) : IsConvexSubgraph G (A ∩ B) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr <|
    (isConvexSubgraph_iff_isMonophonicConvex.mp hA).inter
      (isConvexSubgraph_iff_isMonophonicConvex.mp hB)

/-- If `S` is a clique in `G` and `X` is anti-complete to `(X ∪ S)ᶜ`, then `X ∪ S` is convex in
`G`. -/
theorem isConvexSubgraph_union_of_isClique_of_isAntiCompleteBetween {X S : Set V}
    (hS : G.IsClique S) (hanti : G.IsAntiCompleteBetween X (X ∪ S)ᶜ) :
    IsConvexSubgraph G (X ∪ S) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr <|
    hS.isMonophonicConvex_union_of_isAntiCompleteBetween
      fun _ hx _ hy ↦ hanti hx (fun h ↦ h.elim hy.2 hy.1)

/-- If the external neighborhood `G.externalNeighborSet M` of `M` is a clique in `G`, then
`G.setClosedNeighborSet M = M ∪ G.externalNeighborSet M` is convex in `G`. -/
theorem isConvexSubgraph_setClosedNeighborSet_of_isClique_externalNeighborSet {M : Set V}
    (hM : G.IsClique (G.externalNeighborSet M)) :
    IsConvexSubgraph G (G.setClosedNeighborSet M) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr
    (G.isMonophonicConvex_setClosedNeighborSet_of_isClique_externalNeighborSet hM)

/-- In a clique minimal separator decomposition `(A, B, S)_G`, `A ∪ S` is convex in `G`. -/
theorem IsCliqueSepDecomp.isConvexSubgraph_left_union_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : IsConvexSubgraph G (A ∪ S) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr
    (SimpleGraph.IsCliqueSepDecomp.isMonophonicConvex_left_union_sep h)

/-- In a clique minimal separator decomposition `(A, B, S)_G`, `B ∪ S` is convex in `G`. -/
theorem IsCliqueSepDecomp.isConvexSubgraph_right_union_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : IsConvexSubgraph G (B ∪ S) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr
    (SimpleGraph.IsCliqueSepDecomp.isMonophonicConvex_right_union_sep h)

/-- Every connected component `C` of a convex subgraph `H` is itself a convex subgraph of `G`. -/
theorem IsConvexSubgraph.isConvexSubgraph_of_isConnectedComponentOf {H C : Set V}
    (hH : IsConvexSubgraph G H) (hC : IsConnectedComponentOf G H C) : IsConvexSubgraph G C :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr <|
    IsMonophonicConvex.isMonophonicConvex_of_isConnectedComponentOf
      (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hC

/-- The canonical monophonic convex hull `G.monophonicHull R` is a convex subgraph in the sense of
the paper (`IsConvexSubgraph`). -/
@[simp]
theorem isConvexSubgraph_monophonicHull (G : SimpleGraph V) (R : Set V) :
    IsConvexSubgraph G (G.monophonicHull R) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr (G.isMonophonicConvex_monophonicHull R)

/-- Minimality of `G.monophonicHull R` among `IsConvexSubgraph` supersets of `R`. -/
theorem monophonicHull_min_of_isConvexSubgraph {R H : Set V}
    (hRH : R ⊆ H) (hH : IsConvexSubgraph G H) : G.monophonicHull R ⊆ H :=
  G.monophonicHull_min hRH (isConvexSubgraph_iff_isMonophonicConvex.mp hH)

theorem monophonicHull_eq_self_of_isConvexSubgraph {H : Set V} (hH : IsConvexSubgraph G H) :
    G.monophonicHull H = H :=
  G.monophonicHull_eq_self (isConvexSubgraph_iff_isMonophonicConvex.mp hH)

theorem monophonicHull_eq_self_iff_isConvexSubgraph {H : Set V} :
    G.monophonicHull H = H ↔ IsConvexSubgraph G H :=
  G.monophonicHull_eq_self_iff.trans isConvexSubgraph_iff_isMonophonicConvex.symm

/-- The convex hull `H = G.monophonicHull R` contains `R`, is convex in `G`, and no proper subset
`R ⊆ B ⊂ H` is convex in `G` (Section 2, line 257). -/
theorem isConvexSubgraph_monophonicHull_and_not_of_ssubset (G : SimpleGraph V) (R : Set V) :
    R ⊆ G.monophonicHull R ∧ IsConvexSubgraph G (G.monophonicHull R) ∧
      ∀ B : Set V, R ⊆ B → B ⊂ G.monophonicHull R → ¬ IsConvexSubgraph G B :=
  ⟨G.subset_monophonicHull R, isConvexSubgraph_monophonicHull G R,
    fun _ hRB hssub hB ↦ hssub.2 (monophonicHull_min_of_isConvexSubgraph hRB hB)⟩

/-- Uniqueness of the minimal convex subgraph containing `R`: any convex subgraph `H ⊇ R` such that
no `R ⊆ B ⊂ H` is convex equals `G.monophonicHull R` (Section 2, line 257). -/
theorem eq_monophonicHull_of_isConvexSubgraph_of_forall_ssubset {R H : Set V}
    (hRH : R ⊆ H) (hH : IsConvexSubgraph G H)
    (hmin : ∀ B : Set V, R ⊆ B → B ⊂ H → ¬ IsConvexSubgraph G B) :
    H = G.monophonicHull R :=
  Classical.byContradiction fun hne ↦
    hmin (G.monophonicHull R) (G.subset_monophonicHull R)
      (Set.ssubset_iff_subset_ne.mpr ⟨monophonicHull_min_of_isConvexSubgraph hRH hH, Ne.symm hne⟩)
      (isConvexSubgraph_monophonicHull G R)

/-- If `G_R` is connected, then the convex hull `G_{G.monophonicHull R}` is connected. -/
theorem connected_induce_monophonicHull_of_connected {R : Set V} (hR : (G.induce R).Connected) :
    (G.induce (G.monophonicHull R)).Connected :=
  hR.nonempty.elim fun ⟨v, hvR⟩ ↦
    let hvH : v ∈ G.monophonicHull R := G.subset_monophonicHull R hvR
    let C := connectedComponentOf G (G.monophonicHull R) v hvH
    have hC : IsConnectedComponentOf G (G.monophonicHull R) C :=
      isConnectedComponentOf_connectedComponentOf G (G.monophonicHull R) hvH
    have hRC : R ⊆ C :=
      hC.subset_of_connected hR (G.subset_monophonicHull R)
        ⟨v, self_mem_connectedComponentOf G (G.monophonicHull R) hvH, hvR⟩
    have hEq : G.monophonicHull R = C :=
      Set.Subset.antisymm
        (monophonicHull_min_of_isConvexSubgraph hRC
          ((isConvexSubgraph_monophonicHull G R).isConvexSubgraph_of_isConnectedComponentOf hC))
        hC.subset
    hEq ▸ hC.connected

/-- On a finite graph, if `H` is a convex subgraph containing `G.closedNeighborSet v` and
`H ⊂ A`, then `G_A` contains a clique minimal separator (used in Proposition 3.1, line 281). -/
theorem hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset [Finite V] {v : V}
    {H A : Set V} (hH : IsConvexSubgraph G H) (hv : G.closedNeighborSet v ⊆ H) (hHA : H ⊂ A) :
    HasCliqueMinimalSeparatorIn G A :=
  G.hasCliqueMinimalSeparatorIn_of_isMonophonicConvex_of_ssubset
    (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hv hHA

end ConvexSubgraphsAndHulls

end Papers.arxiv_2602_19189
