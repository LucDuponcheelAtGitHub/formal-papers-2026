module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredDrift

/-!
# Vertex-and-Edge Coloring Characterization of Colored Cladograms

This module formalizes the vertex-and-edge coloring characterization of colored cladograms
(`Section 2.1`, lines 1024–1030), proves that any valid coloring of a cladogram with at least $3$
leaves has at least $3$ active positive colors, and proves that every `ColoredCladogram n` induces
a valid coloring on its underlying uncolored cladogram `X.forgetColors.reprGraph`.

## Main declarations

- `IsValidCladogramColoring`, `three_le_card_active_of_isValidCladogramColoring`:
  vertex/edge characterization of colored cladograms and the lower bound
  $|\{i \ge 1 : \mathcal{P}_i \ne \emptyset\}| \ge 3$ on active positive colors.
- `ColoredCladogram.exists_isValidCladogramColoring`: canonical instantiation of
  `IsValidCladogramColoring` on `X.forgetColors.reprGraph` realizing `X.activeColors`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.1 (`\label{s: signed partially colored cladograms}`, lines 1024–1030).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open Finset PhylogeneticTree SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Vertex and Edge Coloring Characterization -/

/-- Vertex-and-edge coloring characterization of a colored cladogram on leaf set $L$ with labels in
$\{0, \dots, n\}$:
- every vertex and edge has label $\le n$, and every leaf has color in $\{1, \dots, n\}$;
- color $0$ edges have both endpoints of color $0$, and any two color-$0$ vertices are connected by
  a walk whose vertices and edges all have color $0$;
- for each $i \in \{1, \dots, n\}$, if no vertex has color $i$ then no edge has color $i$; if at
  least one vertex has color $i$, then any two color-$i$ vertices are connected by a monochromatic
  color-$i$ walk and there exists a unique color-$i$ edge with one color-$i$ endpoint and one
  color-$0$ endpoint, while every other color-$i$ edge has both endpoints of color $i$. -/
def IsValidCladogramColoring {L : Finset ℕ} (G : SimpleGraph (CladogramVert L))
    (vertColor : CladogramVert L → ℕ) (edgeColor : G.edgeSet → ℕ) (n : ℕ) : Prop :=
  (∀ v, vertColor v ≤ n) ∧
  (∀ e, edgeColor e ≤ n) ∧
  (∀ x : {a : ℕ // a ∈ L}, vertColor (.inl x) ∈ Finset.Icc 1 n) ∧
  ((∀ e : G.edgeSet, edgeColor e = 0 → ∀ v ∈ e.1, vertColor v = 0) ∧
    ∀ u v, vertColor u = 0 → vertColor v = 0 →
      ∃ p : G.Walk u v, (∀ w ∈ p.support, vertColor w = 0) ∧
        ∀ e : G.edgeSet, e.1 ∈ p.edges → edgeColor e = 0) ∧
  ∀ i ∈ Finset.Icc 1 n,
    ((¬ ∃ v, vertColor v = i) → ∀ e : G.edgeSet, edgeColor e ≠ i) ∧
    ((∃ v, vertColor v = i) →
      (∀ u v, vertColor u = i → vertColor v = i →
        ∃ p : G.Walk u v, (∀ w ∈ p.support, vertColor w = i) ∧
          ∀ e : G.edgeSet, e.1 ∈ p.edges → edgeColor e = i) ∧
      ∃ e₀ : G.edgeSet,
        (edgeColor e₀ = i ∧ ∃ u v, e₀.1 = s(u, v) ∧ vertColor u = i ∧ vertColor v = 0) ∧
        (∀ e : G.edgeSet,
          (edgeColor e = i ∧ ∃ u v, e.1 = s(u, v) ∧ vertColor u = i ∧ vertColor v = 0) →
            e = e₀) ∧
        ∀ e : G.edgeSet, edgeColor e = i → e ≠ e₀ → ∀ v ∈ e.1, vertColor v = i)

/-- Every valid vertex-and-edge coloring of a cladogram graph with at least $3$ leaves has at
least $3$ active positive colors: the color-$0$ vertices form a non-empty induced subtree of
internal degree-$3$ vertices of size $k \ge 1$, yielding $3k - 2(k - 1) = k + 2 \ge 3$ boundary
edges of pairwise distinct positive colors. -/
theorem three_le_card_active_of_isValidCladogramColoring {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hG : IsCladogramGraph L G) (hL : 3 ≤ #L)
    {vertColor : CladogramVert L → ℕ} {edgeColor : G.edgeSet → ℕ} {n : ℕ}
    (hcol : IsValidCladogramColoring G vertColor edgeColor n) :
    3 ≤ #((Finset.Icc 1 n).filter fun i ↦ ∃ v, vertColor v = i) := by
  classical
  rcases hcol with ⟨_, he_le, hleaf, ⟨he0, hconn0⟩, hpos⟩
  let V₀ : Set (CladogramVert L) := {v | vertColor v = 0}
  let H₀ : SimpleGraph V₀ := G.induce V₀
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #L)
  let x₀ : {a : ℕ // a ∈ L} := ⟨a₀, ha₀⟩
  obtain ⟨_, ⟨_, ⟨_, _, v_init, _, _, hv_init⟩, _, _⟩⟩ :=
    (hpos (vertColor (.inl x₀)) (hleaf x₀)).2 ⟨.inl x₀, rfl⟩
  have _ : Nonempty V₀ := ⟨⟨v_init, hv_init⟩⟩
  have hH₀_tree : H₀.IsTree :=
    ⟨⟨fun u v ↦ let ⟨p, hp, _⟩ := hconn0 u.1 v.1 u.2 v.2; (p.induce V₀ hp).reachable⟩,
      IsAcyclic.comap (Embedding.induce V₀).toHom Subtype.val_injective hG.isTree.isAcyclic⟩
  have hcard_e₀ := hH₀_tree.card_edgeFinset
  have hsum_deg₀ := H₀.sum_degrees_eq_twice_card_edges
  let N_all : V₀ → Finset (CladogramVert L) :=
    fun u ↦ Finset.univ.filter (fun w ↦ G.Adj u.1 w)
  have hdeg_G : ∀ u : V₀, #(N_all u) = 3 := by
    rintro ⟨x | k, hu⟩
    · change vertColor (.inl x) = 0 at hu
      have := Finset.mem_Icc.mp (hleaf x); omega
    · have hset : (N_all ⟨.inr k, hu⟩ : Set (CladogramVert L)) = G.neighborSet (.inr k) := by
        ext w; simp [N_all, SimpleGraph.mem_neighborSet]
      have hnc := congrArg Set.ncard hset
      rwa [Set.ncard_coe_finset, hG.ncard_neighborSet_inr k] at hnc
  let N_in : V₀ → Finset (CladogramVert L) :=
    fun u ↦ (N_all u).filter (fun w ↦ vertColor w = 0)
  let N_out : V₀ → Finset (CladogramVert L) :=
    fun u ↦ (N_all u).filter (fun w ↦ ¬ vertColor w = 0)
  have hcard_in : ∀ u : V₀, #(N_in u) = H₀.degree u := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : (H₀.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ = N_in u := by
      ext w
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, N_in, N_all, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun ⟨hadj, hw0⟩ ↦ ⟨⟨w, hw0⟩, ?_, rfl⟩⟩
      · subst hzw
        have hadj : H₀.Adj u z := by simpa using hz
        exact ⟨hadj, z.2⟩
      · simpa [H₀] using hadj
    rw [← hmap, Finset.card_map]
  let D : Finset (Σ _u : V₀, CladogramVert L) := Finset.univ.sigma N_out
  have hcard_D : 3 ≤ #D := by
    have hsplit_u : ∀ u : V₀, H₀.degree u + #(N_out u) = 3 := fun u ↦ by
      have hunion : N_in u ∪ N_out u = N_all u := by
        ext w; simp only [N_in, N_out, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (N_in u) (N_out u) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hcard_in u, hdeg_G u] at hcard_u
      exact hcard_u
    have hsum3 : ∑ u : V₀, (H₀.degree u + #(N_out u)) = 3 * Fintype.card V₀ := by
      simp [hsplit_u, mul_comm]
    rw [Finset.sum_add_distrib, hsum_deg₀] at hsum3
    have hcard_V₀ : 1 ≤ Fintype.card V₀ := Fintype.card_pos
    rw [Finset.card_sigma]
    change 3 ≤ ∑ u : V₀, #(N_out u)
    omega
  let colOf : (Σ _u : V₀, CladogramVert L) → ℕ :=
    fun p ↦ if hadj : G.Adj p.1.1 p.2 then edgeColor ⟨s(p.1.1, p.2), hadj⟩ else 0
  have hD_adj : ∀ {p}, p ∈ D → G.Adj p.1.1 p.2 ∧ vertColor p.2 ≠ 0 := fun hp ↦ by
    have hm := (Finset.mem_sigma.mp hp).2
    simpa [N_out, N_all] using hm
  have hmaps : ∀ p ∈ D, colOf p ∈ (Finset.Icc 1 n).filter (fun i ↦ ∃ v, vertColor v = i) := by
    intro p hp
    obtain ⟨hadj, hne0⟩ := hD_adj hp
    let e : G.edgeSet := ⟨s(p.1.1, p.2), hadj⟩
    have hc : colOf p = edgeColor e := by simp [colOf, hadj, e]
    rw [hc]
    have he_ne0 : edgeColor e ≠ 0 := fun h0 ↦ hne0 (he0 e h0 p.2 (Sym2.mem_mk_right _ _))
    have he_icc : edgeColor e ∈ Finset.Icc 1 n := by
      have := he_le e; simp only [Finset.mem_Icc]; omega
    exact Finset.mem_filter.mpr ⟨he_icc, by_contra fun hno ↦ (hpos _ he_icc).1 hno e rfl⟩
  have hinj : Set.InjOn colOf D := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hadj₁, _⟩ := hD_adj hp₁
    obtain ⟨hadj₂, hne₂⟩ := hD_adj hp₂
    let e₁ : G.edgeSet := ⟨s(p₁.1.1, p₁.2), hadj₁⟩
    let e₂ : G.edgeSet := ⟨s(p₂.1.1, p₂.2), hadj₂⟩
    have hc₁ : colOf p₁ = edgeColor e₁ := by simp [colOf, hadj₁, e₁]
    have hc₂ : colOf p₂ = edgeColor e₂ := by simp [colOf, hadj₂, e₂]
    have hi_mem := Finset.mem_filter.mp (hc₁ ▸ hmaps p₁ hp₁)
    have hi_pos : 1 ≤ edgeColor e₁ := (Finset.mem_Icc.mp hi_mem.1).1
    obtain ⟨_, ⟨e₀, _, _, hother⟩⟩ := (hpos (edgeColor e₁) hi_mem.1).2 hi_mem.2
    have he₁_eq : e₁ = e₀ := by_contra fun hne ↦ by
      have h0 := hother e₁ rfl hne p₁.1.1 (Sym2.mem_mk_left _ _); rw [p₁.1.2] at h0; omega
    have he₂_eq : e₂ = e₀ := by_contra fun hne ↦ by
      have h0 := hother e₂ (hc₂.symm.trans (heq.symm.trans hc₁)) hne p₂.1.1 (Sym2.mem_mk_left _ _)
      rw [p₂.1.2] at h0; omega
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (he₁_eq.trans he₂_eq.symm)) with
      ⟨hu, hw⟩ | ⟨huw, _⟩
    · exact Sigma.ext (Subtype.ext hu) (heq_of_eq hw)
    · exact absurd (huw ▸ p₁.1.2) hne₂
  exact hcard_D.trans (Finset.card_le_card_of_injOn colOf hmaps hinj)

/-! ### 2. Valid Coloring Induced by `ColoredCladogram n` -/

private lemma embedColoredVert_ne_inl_local {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (i : C) {w : CladogramVert (insert 0 (A i.1))}
    (hw : w ≠ .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩) :
    ∃ z, embedColoredVert C hC A hAbi i w = .inr z := by
  cases w with
  | inl x =>
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
    exact ⟨.inr ⟨x.1, hAbi ▸ Finset.mem_biUnion.mpr
      ⟨i.1, i.2, (Finset.mem_insert.mp x.2).resolve_left hx0⟩⟩,
      embedColoredVert_inl_ne_zero C hC A hAbi i x.2 hx0⟩
  | inr m => exact ⟨.inl ⟨i, m⟩, rfl⟩

private noncomputable def graftColoredVertLocal {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) (w : CladogramVert (insert 0 (A i.1))) :
    GraftVert (L := L) C A :=
  if w = .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩ then
    .inl (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i)
  else
    embedColoredVert C hC A hAbi i w

private lemma graftColoredVertLocal_adj {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C)
    (i : C) {w₁ w₂ : CladogramVert (insert 0 (A i.1))} (hadj : (T i).reprGraph.Adj w₁ w₂) :
    (graftSimpleGraph C hC A hAbi T S).Adj
      (graftColoredVertLocal C hC A hAbi S i w₁)
      (graftColoredVertLocal C hC A hAbi S i w₂) := by
  let z0 : {a : ℕ // a ∈ insert 0 (A i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
  let hGT := (T i).isCladogramGraph_reprGraph
  have hr_uniq : ∀ w, (T i).reprGraph.Adj (.inl z0) w →
      w = (hGT.existsUnique_adj_inl z0).choose := (hGT.existsUnique_adj_inl z0).choose_spec.2
  by_cases hw₁ : w₁ = .inl z0
  · subst hw₁
    have hw₂_eq := hr_uniq w₂ hadj
    have hw₂_ne : w₂ ≠ .inl z0 := fun h ↦ (T i).reprGraph.loopless.irrefl _ (h ▸ hadj)
    obtain ⟨z, hz⟩ := embedColoredVert_ne_inl_local C hC A hAbi i hw₂_ne
    have hg1 : graftColoredVertLocal C hC A hAbi S i (.inl z0) =
        .inl (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hg2 : graftColoredVertLocal C hC A hAbi S i w₂ = embedColoredVert C hC A hAbi i w₂ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hw₂_ne
    rw [hg1, hg2, hz]
    exact ⟨i, rfl, by dsimp only; rwa [← hw₂_eq]⟩
  · by_cases hw₂ : w₂ = .inl z0
    · subst hw₂
      have hw₁_eq := hr_uniq w₁ hadj.symm
      obtain ⟨z, hz⟩ := embedColoredVert_ne_inl_local C hC A hAbi i hw₁
      have hg1 : graftColoredVertLocal C hC A hAbi S i w₁ = embedColoredVert C hC A hAbi i w₁ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hw₁
      have hg2 : graftColoredVertLocal C hC A hAbi S i (.inl z0) =
          .inl (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i) :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hg1, hg2, hz]
      exact ⟨i, rfl, by dsimp only; rwa [← hw₁_eq]⟩
    · have hg1 : graftColoredVertLocal C hC A hAbi S i w₁ = embedColoredVert C hC A hAbi i w₁ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hw₁
      have hg2 : graftColoredVertLocal C hC A hAbi S i w₂ = embedColoredVert C hC A hAbi i w₂ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hw₂
      rw [hg1, hg2]
      rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
      · exfalso
        have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
        have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
        by_cases hle1 : #(A i.1) ≤ 1
        · obtain rfl : a₁ = a₂ := Finset.card_le_one.mp hle1 a₁ ha1A a₂ ha2A
          exact (T i).reprGraph.loopless.irrefl _ hadj
        · have h0 : (0 : ℕ) ∉ A i.1 := fun h0 ↦
            h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, h0⟩)
          exact hGT.not_adj_inl_inl
            (by rw [Finset.card_insert_of_notMem h0]; omega) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
      · have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
        change (graftSimpleGraph C hC A hAbi T S).Adj (if h : a₁ = 0 then _ else _)
          (.inr (.inl ⟨i, m₂⟩))
        simp only [ha1, ↓reduceDIte]
        exact ⟨ha1A, hadj⟩
      · have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
        change (graftSimpleGraph C hC A hAbi T S).Adj (.inr (.inl ⟨i, m₁⟩))
          (if h : a₂ = 0 then _ else _)
        simp only [ha2, ↓reduceDIte]
        exact ⟨ha2A, hadj⟩
      · exact ⟨rfl, hadj⟩

private lemma walk_edges_max_eq {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {c : ℕ}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, f w = c)
    (e : Sym2 V) (he : e ∈ p.edges) :
    Sym2.lift ⟨fun x y ↦ max (f x) (f y), fun _ _ ↦ Nat.max_comm _ _⟩ e = c := by
  induction p with
  | nil => cases he
  | @cons a b _ _ q ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · have ha := hp a (Walk.start_mem_support _)
      have hb := hp b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      simp [ha, hb]
    · exact ih (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)) hmem

private lemma walk_cons_of_ne' {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (q : G.Walk u v) :
    ∃ (z : V) (h : G.Adj u z) (r : G.Walk z v), q = Walk.cons h r := by
  cases q with
  | nil => exact (huv rfl).elim
  | cons h r => exact ⟨_, h, r, rfl⟩

namespace ColoredCladogram

/-- Every colored cladogram $X \in \widetilde{\mathcal{C}}_n$ induces a valid vertex-and-edge
coloring on its underlying uncolored cladogram representative `X.forgetColors.reprGraph` assigning
each leaf its color in $X$ and realizing `X.activeColors` as the set of active positive colors. -/
theorem exists_isValidCladogramColoring {n : ℕ} (X : ColoredCladogram n) :
    ∃ (vertColor : CladogramVert (Finset.Icc 1 n) → ℕ)
      (edgeColor : X.forgetColors.reprGraph.edgeSet → ℕ),
      IsValidCladogramColoring X.forgetColors.reprGraph vertColor edgeColor n ∧
      (∀ a : {x : ℕ // x ∈ Finset.Icc 1 n}, vertColor (.inl a) = (X.leafColor a).1) ∧
      ((Finset.Icc 1 n).filter fun i ↦ ∃ v, vertColor v = i) = X.activeColors := by
  classical
  have h0L : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  let C := X.activeColors
  let hC := X.three_le_card_activeColors
  let A := X.leafSet
  let hAne := X.leafSet_nonempty
  let hAdisj := X.pairwiseDisjoint_leafSet
  let hAbi := X.biUnion_leafSet
  let T := X.coloredTree
  let S := X.skeleton
  let H := graftSimpleGraph C hC A hAbi T S
  let eqv := graftVertEquiv h0L C hC A hAne hAdisj hAbi
  have hmk :
      Cladogram.mk (H.map eqv.toEmbedding)
        (isCladogramGraph_graftSimpleGraph h0L C hC A hAne hAdisj hAbi T S) =
      Cladogram.mk X.forgetColors.reprGraph X.forgetColors.isCladogramGraph_reprGraph :=
    X.forgetColors.mk_reprGraph.symm
  let lf := (Cladogram.mk_eq_mk_iff.mp hmk).some
  let φ : H ≃g X.forgetColors.reprGraph := (Iso.map eqv H).trans lf.1
  have hφ_inl : ∀ a : {x : ℕ // x ∈ Finset.Icc 1 n}, φ (.inr (.inr a)) = .inl a := fun a ↦ by
    change lf (eqv (.inr (.inr a))) = .inl a
    rw [graftVertEquiv_inr_inr, lf.map_inl]
  have hφ_symm_inl : ∀ a : {x : ℕ // x ∈ Finset.Icc 1 n}, φ.symm (.inl a) = .inr (.inr a) :=
    fun a ↦ φ.injective (by rw [φ.apply_symm_apply, hφ_inl])
  let gVert : GraftVert (L := Finset.Icc 1 n) C A → ℕ
    | .inl _ => 0
    | .inr (.inl ⟨i, _⟩) => i.1
    | .inr (.inr a) => (X.leafColor a).1
  let vertColor : CladogramVert (Finset.Icc 1 n) → ℕ := fun v ↦ gVert (φ.symm v)
  let edgeColor : X.forgetColors.reprGraph.edgeSet → ℕ :=
    fun e ↦ Sym2.lift ⟨fun u v ↦ max (vertColor u) (vertColor v), fun _ _ ↦ Nat.max_comm _ _⟩ e.1
  have hgVert_le : ∀ w, gVert w ≤ n := by
    rintro (k | (⟨i, _⟩ | a))
    · exact Nat.zero_le n
    · exact (Finset.mem_Icc.mp (X.activeColors_subset i.2)).2
    · exact (Finset.mem_Icc.mp (X.activeColors_subset (X.leafColor a).2)).2
  have hgVert_pos_inr : ∀ z, 1 ≤ gVert (.inr z) := by
    rintro (⟨i, _⟩ | a)
    · exact (Finset.mem_Icc.mp (X.activeColors_subset i.2)).1
    · exact (Finset.mem_Icc.mp (X.activeColors_subset (X.leafColor a).2)).1
  have hgVert_zero_iff : ∀ w, gVert w = 0 ↔ ∃ k, w = .inl k := by
    rintro (k | z)
    · exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by cases hk⟩
      have := hgVert_pos_inr z; omega
  have hgVert_emb : ∀ (i : C) (w : CladogramVert (insert 0 (A i.1))),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ →
      gVert (embedColoredVert C hC A hAbi i w) = i.1 := by
    rintro i (⟨a, ha⟩ | m) hw
    · have ha0 : a ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
      have haA : a ∈ A i.1 := (Finset.mem_insert.mp ha).resolve_left ha0
      have haL : a ∈ Finset.Icc 1 n := X.leafSet_subset_icc i.1 haA
      have hcol : X.leafColor ⟨a, haL⟩ = i := (X.leafColor_eq_iff ⟨a, haL⟩ i).mpr haA
      rw [embedColoredVert_inl_ne_zero C hC A hAbi i ha ha0]
      simp [gVert, hcol]
    · rfl
  have hgVert_active_iff : ∀ (i : C) (w : GraftVert (L := Finset.Icc 1 n) C A),
      gVert w = i.1 ↔ ∃ u : CladogramVert (insert 0 (A i.1)),
        u ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ ∧ embedColoredVert C hC A hAbi i u = w := by
    intro i w
    refine ⟨fun h ↦ ?_, fun ⟨u, hu, huw⟩ ↦ huw ▸ hgVert_emb i u hu⟩
    rcases w with k | (⟨j, m⟩ | a)
    · have := (Finset.mem_Icc.mp (X.activeColors_subset i.2)).1
      dsimp only [gVert] at h; omega
    · obtain rfl : j = i := Subtype.ext h
      exact ⟨.inr m, by rintro ⟨⟩, rfl⟩
    · have hcol : X.leafColor a = i := Subtype.ext h
      have haA : a.1 ∈ A i.1 := (X.leafColor_eq_iff a i).mp hcol
      have ha0 : a.1 ≠ 0 := by have := Finset.mem_Icc.mp a.2; omega
      exact ⟨.inl ⟨a.1, Finset.mem_insert_of_mem haA⟩,
        fun h0 ↦ ha0 (congrArg Subtype.val (Sum.inl.inj h0)),
        embedColoredVert_inl_ne_zero C hC A hAbi i _ ha0⟩
  have hgVert_adj_tri : ∀ {w₁ w₂}, H.Adj w₁ w₂ →
      gVert w₁ = gVert w₂ ∨ gVert w₁ = 0 ∨ gVert w₂ = 0 := by
    rintro (k₁ | (⟨i₁, m₁⟩ | a₁)) (k₂ | (⟨i₂, m₂⟩ | a₂)) hadj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases hadj with ⟨rfl, _⟩; exact Or.inl rfl
    · rcases hadj with ⟨ha, _⟩
      exact Or.inl (congrArg Subtype.val ((X.leafColor_eq_iff a₂ i₁).mpr ha)).symm
    · exact Or.inr (Or.inr rfl)
    · rcases hadj with ⟨ha, _⟩
      exact Or.inl (congrArg Subtype.val ((X.leafColor_eq_iff a₁ i₂).mpr ha))
    · exact hadj.elim
  have hleaf_col : ∀ a : {x : ℕ // x ∈ Finset.Icc 1 n}, vertColor (.inl a) = (X.leafColor a).1 :=
    fun a ↦ by simp [vertColor, hφ_symm_inl, gVert]
  have hactive_eq : ((Finset.Icc 1 n).filter fun i ↦ ∃ v, vertColor v = i) = X.activeColors := by
    ext i
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hi_icc, v, hv⟩ ↦ ?_, fun hi ↦ ⟨X.activeColors_subset hi, ?_⟩⟩
    · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
      rcases hw : φ.symm v with k | (⟨c, _⟩ | a)
      · dsimp only [vertColor] at hv; rw [hw] at hv; dsimp only [gVert] at hv; omega
      · dsimp only [vertColor] at hv; rw [hw] at hv; exact hv ▸ c.2
      · dsimp only [vertColor] at hv; rw [hw] at hv; exact hv ▸ (X.leafColor a).2
    · obtain ⟨a, ha⟩ := X.leafSet_nonempty i hi
      have ha_icc : a ∈ Finset.Icc 1 n := X.leafSet_subset_icc i ha
      refine ⟨.inl ⟨a, ha_icc⟩, ?_⟩
      rw [hleaf_col]
      exact congrArg Subtype.val ((X.leafColor_eq_iff ⟨a, ha_icc⟩ ⟨i, hi⟩).mpr ha)
  refine ⟨vertColor, edgeColor, ?_, hleaf_col, hactive_eq⟩
  have hvert_le : ∀ v, vertColor v ≤ n := fun v ↦ hgVert_le (φ.symm v)
  refine ⟨hvert_le, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e₀, _⟩
    induction e₀ using Sym2.ind with
    | h u v => exact max_le (hvert_le u) (hvert_le v)
  · intro x
    rw [hleaf_col]
    exact X.activeColors_subset (X.leafColor x).2
  · rintro ⟨e₀, _⟩ h0 w hw
    induction e₀ using Sym2.ind with
    | h u v =>
      change max (vertColor u) (vertColor v) = 0 at h0
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
  · intro u v hu0 hv0
    obtain ⟨k₁, hk₁⟩ := (hgVert_zero_iff (φ.symm u)).mp hu0
    obtain ⟨k₂, hk₂⟩ := (hgVert_zero_iff (φ.symm v)).mp hv0
    have hconnS := (S.isCladogramGraph_reprGraph.isTree_induce_range_inr hC).connected
    obtain ⟨q₀⟩ := hconnS ⟨.inr k₁, k₁, rfl⟩ ⟨.inr k₂, k₂, rfl⟩
    have hwalk0 : ∀ {x y : Set.range (Sum.inr : Fin (#C - 2) → CladogramVert C)}
        (q : (S.reprGraph.induce (Set.range (Sum.inr : Fin (#C - 2) → CladogramVert C))).Walk x y),
        ∀ {kx ky}, x.1 = .inr kx → y.1 = .inr ky →
        ∃ p : H.Walk (.inl kx) (.inl ky), ∀ w ∈ p.support, gVert w = 0 := by
      intro x y q
      induction q with
      | nil =>
        intro kx ky hx hy
        cases Sum.inr.inj (hx.symm.trans hy)
        exact ⟨Walk.nil, by simp [gVert]⟩
      | @cons a b c hab _ ih =>
        intro kx kc ha hc
        obtain ⟨kb, hb⟩ := b.2
        have hab' : H.Adj (.inl kx) (.inl kb) := by
          change S.reprGraph.Adj (.inr kx) (.inr kb)
          rw [← ha, hb]; exact hab
        obtain ⟨p', hp'⟩ := ih hb.symm hc
        refine ⟨Walk.cons hab' p', fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · rfl
        · exact hp' w hw'
    obtain ⟨pH, hpH⟩ := hwalk0 q₀ rfl rfl
    have hu_eq : φ (.inl k₁) = u := by rw [← hk₁, φ.apply_symm_apply]
    have hv_eq : φ (.inl k₂) = v := by rw [← hk₂, φ.apply_symm_apply]
    let pG : X.forgetColors.reprGraph.Walk u v := (pH.map φ.toHom).copy hu_eq hv_eq
    have hpG_vert : ∀ w ∈ pG.support, vertColor w = 0 := by
      intro w hw
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      change gVert (φ.symm (φ z)) = 0
      rw [φ.symm_apply_apply]
      exact hpH z hz
    exact ⟨pG, hpG_vert, fun e he ↦ walk_edges_max_eq pG hpG_vert e.1 he⟩
  · intro i hi_icc
    refine ⟨fun hno ⟨e_val, he⟩ hcol ↦ hno ?_, fun hex ↦ ?_⟩
    · induction e_val using Sym2.ind with
      | h x y =>
        change max (vertColor x) (vertColor y) = i at hcol
        rcases max_choice (vertColor x) (vertColor y) with hmax | hmax
        · exact ⟨x, hmax.symm.trans hcol⟩
        · exact ⟨y, hmax.symm.trans hcol⟩
    · have hi_mem : i ∈ X.activeColors := by
        rw [← hactive_eq, Finset.mem_filter]
        exact ⟨hi_icc, hex⟩
      let ic : C := ⟨i, hi_mem⟩
      let z0 : {a : ℕ // a ∈ insert 0 (A ic.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
      let hGT := (T ic).isCladogramGraph_reprGraph
      refine ⟨?_, ?_⟩
      · intro u v hui hvi
        obtain ⟨w₁, hw₁, hw₁_eq⟩ := (hgVert_active_iff ic (φ.symm u)).mp hui
        obtain ⟨w₂, hw₂, hw₂_eq⟩ := (hgVert_active_iff ic (φ.symm v)).mp hvi
        obtain ⟨p₀, hp₀⟩ := (hGT.isTree.existsUnique_path w₁ w₂).exists
        have hnot0 : .inl z0 ∉ p₀.support := by
          intro hmem
          let q₁ := p₀.takeUntil (.inl z0) hmem
          let q₂ := p₀.dropUntil (.inl z0) hmem
          have hspec : q₁.append q₂ = p₀ := Walk.take_spec p₀ hmem
          obtain ⟨z₁, hadj₁, r₁, hq₁⟩ := walk_cons_of_ne' hw₁.symm q₁.reverse
          obtain ⟨z₂, hadj₂, r₂, hq₂⟩ := walk_cons_of_ne' hw₂.symm q₂
          have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
            rw [← Walk.support_append, hspec]; exact hp₀.support_nodup
          have hz₁_mem : z₁ ∈ q₁.support := by
            rw [← List.mem_reverse, ← Walk.support_reverse, hq₁, Walk.support_cons]
            exact List.mem_cons_of_mem _ r₁.start_mem_support
          have hz₂_mem : z₁ ∈ q₂.support.tail := by
            have hz12 : z₁ = z₂ := (hGT.existsUnique_adj_inl z0).unique hadj₁ hadj₂
            rw [hq₂, Walk.support_cons, List.tail_cons, hz12]
            exact r₂.start_mem_support
          exact List.disjoint_of_nodup_append hnodup hz₁_mem hz₂_mem
        have hwalk_col : ∀ {x y : CladogramVert (insert 0 (A ic.1))}
            (q : (T ic).reprGraph.Walk x y), .inl z0 ∉ q.support →
            ∃ pH : H.Walk (embedColoredVert C hC A hAbi ic x)
              (embedColoredVert C hC A hAbi ic y),
              ∀ w ∈ pH.support, gVert w = i := by
          intro x y q hq
          induction q with
          | nil =>
            refine ⟨Walk.nil, fun w hw ↦ ?_⟩
            rw [Walk.support_nil, List.mem_singleton] at hw
            subst hw
            exact hgVert_emb ic _
              (fun h ↦ hq (by rw [Walk.support_nil, List.mem_singleton]; exact h.symm))
          | @cons a b d hab q' ih =>
            rw [Walk.support_cons, List.mem_cons, not_or] at hq
            have ha_ne : a ≠ .inl z0 := Ne.symm hq.1
            have hb_ne : b ≠ .inl z0 := fun h ↦ hq.2 (h ▸ q'.start_mem_support)
            have hadjH : H.Adj (embedColoredVert C hC A hAbi ic a)
                (embedColoredVert C hC A hAbi ic b) := by
              have h := graftColoredVertLocal_adj h0L C hC A hAbi T S ic hab
              simpa [graftColoredVertLocal, z0, ha_ne, hb_ne] using h
            obtain ⟨p', hp'⟩ := ih hq.2
            refine ⟨Walk.cons hadjH p', fun w hw ↦ ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hgVert_emb ic a ha_ne
            · exact hp' w hw'
        obtain ⟨pH, hpH⟩ := hwalk_col p₀ hnot0
        have hu_eq : φ (embedColoredVert C hC A hAbi ic w₁) = u := by
          rw [hw₁_eq, φ.apply_symm_apply]
        have hv_eq : φ (embedColoredVert C hC A hAbi ic w₂) = v := by
          rw [hw₂_eq, φ.apply_symm_apply]
        let pG : X.forgetColors.reprGraph.Walk u v := (pH.map φ.toHom).copy hu_eq hv_eq
        have hpG_vert : ∀ w ∈ pG.support, vertColor w = i := by
          intro w hw
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
          obtain ⟨z, hz, rfl⟩ := hw
          change gVert (φ.symm (φ z)) = i
          rw [φ.symm_apply_apply]
          exact hpH z hz
        exact ⟨pG, hpG_vert, fun e he ↦ walk_edges_max_eq pG hpG_vert e.1 he⟩
      · let r₀ := (hGT.existsUnique_adj_inl z0).choose
        have hr₀_adj : (T ic).reprGraph.Adj (.inl z0) r₀ :=
          (hGT.existsUnique_adj_inl z0).choose_spec.1
        have hr₀_ne : r₀ ≠ .inl z0 := fun h ↦
          (T ic).reprGraph.loopless.irrefl _ (h ▸ hr₀_adj)
        let uS₀ := S.isCladogramGraph_reprGraph.leafInternalNeighbor hC ic
        have hadj₀ : H.Adj (embedColoredVert C hC A hAbi ic r₀) (.inl uS₀) := by
          have h := (graftColoredVertLocal_adj h0L C hC A hAbi T S ic hr₀_adj).symm
          simpa [graftColoredVertLocal, z0, hr₀_ne, uS₀] using h
        let u₀ := φ (embedColoredVert C hC A hAbi ic r₀)
        let v₀ := φ (.inl uS₀)
        let e₀ : X.forgetColors.reprGraph.edgeSet := ⟨s(u₀, v₀), φ.map_adj_iff.mpr hadj₀⟩
        have hu₀_col : vertColor u₀ = i := by
          change gVert (φ.symm (φ _)) = i
          rw [φ.symm_apply_apply]
          exact hgVert_emb ic r₀ hr₀_ne
        have hv₀_col : vertColor v₀ = 0 := by
          change gVert (φ.symm (φ _)) = 0
          rw [φ.symm_apply_apply]
        have he₀_col : edgeColor e₀ = i := by
          change max (vertColor u₀) (vertColor v₀) = i
          rw [hu₀_col, hv₀_col]; omega
        have huniq : ∀ e : X.forgetColors.reprGraph.edgeSet,
            (edgeColor e = i ∧ ∃ u v, e.1 = s(u, v) ∧ vertColor u = i ∧ vertColor v = 0) →
            e = e₀ := by
          rintro e ⟨_, u, v, he_uv, hui, hv0⟩
          have hadjG : X.forgetColors.reprGraph.Adj u v := by
            rw [← X.forgetColors.reprGraph.mem_edgeSet, ← he_uv]; exact e.2
          have hadjH : H.Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr hadjG
          obtain ⟨k, hk⟩ := (hgVert_zero_iff (φ.symm v)).mp hv0
          obtain ⟨z, hz⟩ : ∃ z, φ.symm u = .inr z := by
            cases hsu : φ.symm u with
            | inr z => exact ⟨z, rfl⟩
            | inl k' =>
              have hi1 := (Finset.mem_Icc.mp hi_icc).1
              dsimp only [vertColor] at hui; rw [hsu] at hui; dsimp only [gVert] at hui; omega
          rw [hz, hk] at hadjH
          obtain ⟨j, rfl, hj_emb⟩ := hadjH
          have hrj_ne :
              ((T j).isCladogramGraph_reprGraph.existsUnique_adj_inl
                ⟨0, Finset.mem_insert_self 0 _⟩).choose ≠
              .inl ⟨0, Finset.mem_insert_self 0 _⟩ := fun h ↦
            (T j).reprGraph.loopless.irrefl _
              (h ▸ ((T j).isCladogramGraph_reprGraph.existsUnique_adj_inl _).choose_spec.1)
          have hj_col : j.1 = i := by
            have h1 := hgVert_emb j _ hrj_ne
            rw [hj_emb, ← hz] at h1
            exact h1.symm.trans hui
          obtain rfl : j = ic := Subtype.ext hj_col
          have hu_eq : u = u₀ := φ.symm.injective (by
            rw [hz, ← hj_emb]
            exact (φ.symm_apply_apply _).symm)
          have hv_eq : v = v₀ := φ.symm.injective (by
            rw [hk]
            exact (φ.symm_apply_apply _).symm)
          exact Subtype.ext (he_uv.trans (by rw [hu_eq, hv_eq]))
        refine ⟨e₀, ⟨he₀_col, ⟨u₀, v₀, rfl, hu₀_col, hv₀_col⟩⟩, huniq, ?_⟩
        rintro ⟨e_val, he_mem⟩ hei hne w hw
        induction e_val using Sym2.ind with
        | h x y =>
          have hadjH : H.Adj (φ.symm x) (φ.symm y) := φ.symm.map_adj_iff.mpr he_mem
          change max (vertColor x) (vertColor y) = i at hei
          rcases hgVert_adj_tri hadjH with hsame | hx0 | hy0
          · have hxy : vertColor x = vertColor y := hsame
            have hxi : vertColor x = i := by rw [hxy, max_self] at hei; rw [hxy, hei]
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
          · have hx0' : vertColor x = 0 := hx0
            have hyi : vertColor y = i := by rw [hx0'] at hei; simpa using hei
            exact (hne (huniq ⟨s(x, y), he_mem⟩ ⟨by simp [edgeColor, hx0', hyi], y, x,
              Sym2.eq_swap, hyi, hx0'⟩)).elim
          · have hy0' : vertColor y = 0 := hy0
            have hxi : vertColor x = i := by rw [hy0'] at hei; simpa using hei
            exact (hne (huniq ⟨s(x, y), he_mem⟩ ⟨by simp [edgeColor, hxi, hy0'], x, y,
              rfl, hxi, hy0'⟩)).elim

end ColoredCladogram

end Papers.arxiv_2609_16955
