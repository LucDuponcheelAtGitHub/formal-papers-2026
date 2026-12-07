module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06082.Defs

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Connected Uniform Hypergraph Order Bounds and Subhypergraph Enumeration

This module establishes the order-size inequality $|V(H)| \le |E(H)|(r - 1) + 1$ for finite
connected $r$-uniform hypergraphs and bounds the number of connected subhypergraphs of size
$2 \le |E(H')| \le m$ containing a given vertex by $2 d (4 r d)^{m - 1}$ via Catalan
spanning-tree decomposition of the line graph.

## Main declarations

- `Papers.arxiv_2607_06082.IsConnected.vertexSet_eq_sUnion_edgeSet`,
  `Papers.arxiv_2607_06082.IsConnected.order_le_size_mul_pred_add_one`: edge-cover and order
  bound for connected uniform hypergraphs.
- `Papers.arxiv_2607_06082.ncard_connected_subhypergraphs_mem_le`: connected subhypergraph count
  bound $2 d (4 r d)^{m - 1}$.

## Source correspondence

- Section 3.1 (`submission_arxiv2026.tex:204-292`, proof of Theorem 1):
  `IsConnected.order_le_size_mul_pred_add_one`, `ncard_connected_subhypergraphs_mem_le`.

## Formalization Notes

In Section 3.1 (lines 216–222), the count $i \Delta (r \Delta)^{i - 1}$ enumerates hyperedge
walks rather than arbitrary branched connected subhypergraphs when $i \ge 4$; counting connected
line-graph subsets via Catalan numbers yields the corrected bound $2 d (4 r d)^{m - 1}$ proved
here.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

/-! ### 2. Connected uniform hypergraph order and size bounds -/

section ConnectedOrderBound

variable {V : Type*}

/-- Every connected hypergraph of order at least `2` has no isolated vertices: its vertex set
equals the union of its hyperedges. -/
theorem IsConnected.vertexSet_eq_sUnion_edgeSet {H : Hypergraph V} (hconn : H.IsConnected)
    (hord : 2 ≤ H.order) : V(H) = ⋃₀ E(H) := by
  classical
  refine Set.Subset.antisymm (fun u hu ↦ ?_)
    (Set.sUnion_subset fun _ he ↦ H.subset_vertexSet_of_mem_edgeSet he)
  have hV : V(H).Finite := Set.finite_of_ncard_pos (by rw [← order_def]; omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hV).mp (by rw [← order_def]; omega)
  obtain ⟨v, hv, huv⟩ : ∃ v ∈ V(H), v ≠ u :=
    if hux : x = u then ⟨y, hy, hux ▸ hxy.symm⟩ else ⟨x, hx, hux⟩
  rcases ((isConnected_def H).mp hconn).2 hv hu |>.2.2 with _ | ⟨_, ⟨e, he, _, hue⟩⟩
  · exact (huv rfl).elim
  · exact ⟨e, he, hue⟩

/-- In any connected `r`-uniform hypergraph with finite vertex set, the order satisfies
`H.order ≤ H.size * (r - 1) + 1`. -/
theorem IsConnected.order_le_size_mul_pred_add_one {H : Hypergraph V} {r : ℕ}
    (hconn : H.IsConnected) (hV : V(H).Finite) (hu : H.IsUniform r) :
    H.order ≤ H.size * (r - 1) + 1 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · by_contra! hgt
    have hV_eq := IsConnected.vertexSet_eq_sUnion_edgeSet hconn (by omega)
    obtain ⟨v₀, hv₀⟩ := ((isConnected_def H).mp hconn).1
    rw [hV_eq, Set.mem_sUnion] at hv₀
    obtain ⟨e, he, hv₀e⟩ := hv₀
    have hemp : e = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he)).mp (hu.ncard_eq he)
    exact Set.notMem_empty v₀ (hemp ▸ hv₀e)
  · have hstep : ∀ (S : Finset (Set V)), (S : Set (Set V)) ⊆ E(H) →
        H.order ≤ (H.spanningSub (S : Set (Set V))).componentCount + #S * (r - 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.coe_empty, H.componentCount_spanningSub_empty]
        simp
      | @insert e S heS ih =>
        intro hsub
        have heH : e ∈ E(H) := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e S))
        have hS_sub : (S : Set (Set V)) ⊆ E(H) := fun f hf ↦
          hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hf)))
        have hmerge :=
          H.componentCount_le_add_componentCount_spanningSub_union_singleton hV (S : Set (Set V))
            heH (hu.hasNonemptyEdges hr e heH)
        have hcoe : ((insert e S : Finset (Set V)) : Set (Set V)) = (S : Set (Set V)) ∪ {e} := by
          rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
        rw [hu.ncard_eq heH, ← hcoe] at hmerge
        have hih := ih hS_sub
        rw [Finset.card_insert_of_notMem heS, Nat.add_mul, one_mul]
        omega
    let E₀ := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
    have hE₀ : (E₀ : Set (Set V)) = E(H) := Set.Finite.coe_toFinset _
    have hcard : #E₀ = H.size := by
      rw [size_def, Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet hV)]
    have hfin := hstep E₀ hE₀.le
    rw [hE₀, H.spanningSub_edgeSet_self, (H.isConnected_iff_componentCount_eq_one).mp hconn,
      hcard] at hfin
    omega

private lemma finite_and_two_le_size_of_order_ge {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hconn : H.IsConnected) (hu : H.IsUniform r) (hord : r + 1 ≤ H.order) :
    V(H).Finite ∧ 2 ≤ H.size ∧ H.order ≤ H.size * (r - 1) + 1 := by
  have hV : V(H).Finite := Set.finite_of_ncard_pos (by rw [← order_def]; omega)
  have hle := IsConnected.order_le_size_mul_pred_add_one hconn hV hu
  have hsize : 2 ≤ H.size := by
    by_contra! hs
    have hs1 : H.size * (r - 1) ≤ 1 * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨hV, hsize, hle⟩

end ConnectedOrderBound

/-! ### 3. Catalan spanning-tree bound and connected subhypergraph count -/

section ConnectedSubhypergraphCount

private lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n :=
  (catalan_eq_centralBinom_div n).trans_le
    ((Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n))

private lemma connected_induce_reachable_image {α : Type*} [DecidableEq α] (L : SimpleGraph α)
    (S : Finset α) {G' : SimpleGraph (S : Set α)} (hG' : G' ≤ L.induce (S : Set α))
    (u₀ : (S : Set α)) [Fintype (S : Set α)] [DecidablePred (G'.Reachable u₀)] :
    let W : Finset α := (Finset.univ.filter (G'.Reachable u₀ ·)).image Subtype.val
    (L.induce (W : Set α)).Connected := by
  intro W
  have hu₀_mem : u₀.1 ∈ W := Finset.mem_image.mpr
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩, rfl⟩
  have hreach_from : ∀ (y : (S : Set α)), G'.Reachable u₀ y → ∀ (hyW : y.1 ∈ W),
      (L.induce (W : Set α)).Reachable ⟨u₀.1, hu₀_mem⟩ ⟨y.1, hyW⟩ := by
    intro y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | @tail a b hab hadj ih =>
      intro hbW
      have ha_reach : G'.Reachable u₀ a := by
        rw [SimpleGraph.reachable_iff_reflTransGen]; exact hab
      have haW : a.1 ∈ W := Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_reach⟩, rfl⟩
      have hadjW : (L.induce (W : Set α)).Adj ⟨a.1, haW⟩ ⟨b.1, hbW⟩ :=
        SimpleGraph.induce_adj.mp (hG' hadj)
      exact (ih haW).trans hadjW.reachable
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨u₀.1, hu₀_mem⟩⟩
  obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact (hreach_from ux (Finset.mem_filter.mp hux).2 hx).symm.trans
    (hreach_from uy (Finset.mem_filter.mp huy).2 hy)

private lemma reachable_or_reachable_deleteEdges {β : Type*} {T : SimpleGraph β}
    (hT : T.Connected) {u₀ v₁ : β} (x : β) :
    (T.deleteEdges {s(u₀, v₁)}).Reachable u₀ x ∨
      (T.deleteEdges {s(u₀, v₁)}).Reachable v₁ x := by
  have hux : Relation.ReflTransGen T.Adj u₀ x := by
    rw [← SimpleGraph.reachable_iff_reflTransGen]; exact hT u₀ x
  induction hux with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @tail a b _ hadj ih =>
    by_cases h_eq : s(a, b) = s(u₀, v₁)
    · rcases Sym2.eq_iff.mp h_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl _)
      · exact Or.inl (SimpleGraph.Reachable.refl _)
    · have hadj' : (T.deleteEdges {s(u₀, v₁)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, h_eq⟩
      exact ih.imp (fun h ↦ h.trans hadj'.reachable) (fun h ↦ h.trans hadj'.reachable)

private noncomputable def connectedSubsets {α : Type*} [Fintype α] (L : SimpleGraph α)
    (i : ℕ) (e₀ : α) : Finset (Finset α) := by
  classical
  exact (Finset.univ.powersetCard i).filter
    fun S : Finset α ↦ e₀ ∈ S ∧ (L.induce (S : Set α)).Connected

private lemma mem_connectedSubsets_iff {α : Type*} [Fintype α] {L : SimpleGraph α}
    {i : ℕ} {e₀ : α} {S : Finset α} :
    S ∈ connectedSubsets L i e₀ ↔
      #S = i ∧ e₀ ∈ S ∧ (L.induce (S : Set α)).Connected := by
  classical
  simp [connectedSubsets, Finset.mem_powersetCard]

private lemma card_connectedSubsets_le_catalan {α : Type*} [Fintype α]
    (L : SimpleGraph α) [DecidableRel L.Adj] (D : ℕ)
    (hD : ∀ u : α, #(Finset.univ.filter (L.Adj u ·)) ≤ D) (k : ℕ) (e₀ : α) :
    #(connectedSubsets L (k + 1) e₀) ≤ catalan k * D ^ k := by
  classical
  induction k using Nat.strong_induction_on generalizing e₀ with
  | ind k ih =>
    rcases k with _ | m
    · have hsub : connectedSubsets L 1 e₀ ⊆ {({e₀} : Finset α)} := fun S hS ↦ by
        obtain ⟨hcard, huS, -⟩ := mem_connectedSubsets_iff.mp hS
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [Finset.mem_singleton] at huS ⊢; rw [huS]
      calc #(connectedSubsets L 1 e₀) ≤ #{({e₀} : Finset α)} := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = catalan 0 * D ^ 0 := by simp
    · let N : Finset α := Finset.univ.filter (L.Adj e₀ ·)
      let cover : Finset (Finset α) :=
        (Finset.antidiagonal m).biUnion fun p ↦
          N.biUnion fun e₁ ↦
            ((connectedSubsets L (p.1 + 1) e₁ ×ˢ
              connectedSubsets L (p.2 + 1) e₀).image fun P ↦ P.1 ∪ P.2)
      have hcov : connectedSubsets L (m + 2) e₀ ⊆ cover := fun S hS ↦ by
        obtain ⟨hcardS, huS, hconn⟩ := mem_connectedSubsets_iff.mp hS
        obtain ⟨T, hTL, hT⟩ := hconn.exists_isTree_le
        let u₀ : (S : Set α) := ⟨e₀, huS⟩
        have hnt : Nontrivial (S : Set α) := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
          exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
        obtain ⟨v₁, hadjT⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u₀
        have hv₁N : v₁.1 ∈ N :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.induce_adj.mp (hTL hadjT)⟩
        let T' := T.deleteEdges {s(u₀, v₁)}
        have hnot_reach : ¬ T'.Reachable u₀ v₁ :=
          SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadjT
        have hTL' : T' ≤ L.induce (S : Set α) := (SimpleGraph.deleteEdges_le _).trans hTL
        let U₁ : Finset (S : Set α) := Finset.univ.filter (T'.Reachable v₁ ·)
        let U₂ : Finset (S : Set α) := Finset.univ.filter (T'.Reachable u₀ ·)
        have hU_disj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hnot_reach ((Finset.mem_filter.mp hx₂).2.trans (Finset.mem_filter.mp hx₁).2.symm)
        have hU_union : U₁ ∪ U₂ = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true, U₁, U₂]
          exact (reachable_or_reachable_deleteEdges hT.connected x).symm
        let S₁ : Finset α := U₁.image Subtype.val
        let S₂ : Finset α := U₂.image Subtype.val
        have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_iff_ne.mpr fun a ha b hb hab ↦ by
          obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨xb, hxb, hb_eq⟩ := Finset.mem_image.mp hb
          exact Finset.disjoint_left.mp hU_disj hxa (Subtype.ext (hab.trans hb_eq.symm) ▸ hxb)
        have hS_union : S₁ ∪ S₂ = S := by
          calc S₁ ∪ S₂ = (U₁ ∪ U₂).image Subtype.val := (Finset.image_union _ _).symm
            _ = (Finset.univ : Finset (S : Set α)).image Subtype.val := by rw [hU_union]
            _ = S := by
                ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
                exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
        have hv₁S₁ : v₁.1 ∈ S₁ := Finset.mem_image.mpr
          ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, SimpleGraph.Reachable.refl _⟩, rfl⟩
        have hu₀S₂ : e₀ ∈ S₂ := Finset.mem_image.mpr
          ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl _⟩, rfl⟩
        have hS₁_pos : 1 ≤ #S₁ := Finset.card_pos.mpr ⟨v₁.1, hv₁S₁⟩
        have hS₂_pos : 1 ≤ #S₂ := Finset.card_pos.mpr ⟨e₀, hu₀S₂⟩
        have hsum_card : #S₁ + #S₂ = m + 2 := by
          rw [← Finset.card_union_of_disjoint hS_disj, hS_union, hcardS]
        let j₁ : ℕ := #S₁ - 1
        let j₂ : ℕ := #S₂ - 1
        have hS₁_mem : S₁ ∈ connectedSubsets L (j₁ + 1) v₁.1 := mem_connectedSubsets_iff.mpr
          ⟨by omega, hv₁S₁, connected_induce_reachable_image L S hTL' v₁⟩
        have hS₂_mem : S₂ ∈ connectedSubsets L (j₂ + 1) e₀ := mem_connectedSubsets_iff.mpr
          ⟨by omega, hu₀S₂, connected_induce_reachable_image L S hTL' u₀⟩
        exact Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_antidiagonal.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨v₁.1, hv₁N,
            Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁_mem, hS₂_mem⟩,
              hS_union⟩⟩⟩
      calc #(connectedSubsets L (m + 2) e₀) ≤ #cover := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ Finset.antidiagonal m,
              #(N.biUnion fun e₁ ↦
                (connectedSubsets L (p.1 + 1) e₁ ×ˢ
                  connectedSubsets L (p.2 + 1) e₀).image fun P ↦ P.1 ∪ P.2) :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.antidiagonal m,
              ∑ e₁ ∈ N,
                #((connectedSubsets L (p.1 + 1) e₁ ×ˢ
                  connectedSubsets L (p.2 + 1) e₀).image fun P ↦ P.1 ∪ P.2) :=
            Finset.sum_le_sum fun p _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.antidiagonal m,
              ∑ e₁ ∈ N, #(connectedSubsets L (p.1 + 1) e₁) *
                #(connectedSubsets L (p.2 + 1) e₀) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun e₁ _ ↦
              Finset.card_image_le.trans_eq (Finset.card_product _ _)
        _ ≤ ∑ p ∈ Finset.antidiagonal m,
              ∑ _e₁ ∈ N, (catalan p.1 * D ^ p.1) * (catalan p.2 * D ^ p.2) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun e₁ _ ↦ by
              have hsum := Finset.mem_antidiagonal.mp hp
              exact Nat.mul_le_mul (ih p.1 (by omega) e₁) (ih p.2 (by omega) e₀)
        _ ≤ ∑ p ∈ Finset.antidiagonal m,
              D * ((catalan p.1 * D ^ p.1) * (catalan p.2 * D ^ p.2)) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD e₀)
        _ = ∑ p ∈ Finset.antidiagonal m, (catalan p.1 * catalan p.2) * D ^ (m + 1) :=
            Finset.sum_congr rfl fun p hp ↦ by
              have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
              calc D * ((catalan p.1 * D ^ p.1) * (catalan p.2 * D ^ p.2))
                  = (catalan p.1 * catalan p.2) * (D * (D ^ p.1 * D ^ p.2)) := by ring
                _ = (catalan p.1 * catalan p.2) * D ^ (m + 1) := by
                    rw [← pow_add, hsum, pow_succ']
        _ = (∑ p ∈ Finset.antidiagonal m, catalan p.1 * catalan p.2) * D ^ (m + 1) := by
            rw [Finset.sum_mul]
        _ = catalan (m + 1) * D ^ (m + 1) := by rw [← catalan_succ']

private lemma card_connectedSubsets_le {α : Type*} [Fintype α]
    (L : SimpleGraph α) [DecidableRel L.Adj] (D : ℕ)
    (hD : ∀ u : α, #(Finset.univ.filter (L.Adj u ·)) ≤ D)
    {i : ℕ} (hi : 1 ≤ i) (e₀ : α) :
    #(connectedSubsets L i e₀) ≤ (4 * D) ^ (i - 1) := by
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  have hcat := card_connectedSubsets_le_catalan L D hD (i - 1) e₀
  rw [hi_eq] at hcat
  calc #(connectedSubsets L i e₀) ≤ catalan (i - 1) * D ^ (i - 1) := hcat
    _ ≤ 4 ^ (i - 1) * D ^ (i - 1) := Nat.mul_le_mul_right _ (catalan_le_four_pow (i - 1))
    _ = (4 * D) ^ (i - 1) := (mul_pow 4 D (i - 1)).symm

private lemma card_filter_mem_edge_le {n d : ℕ} {H : Hypergraph (Fin n)}
    (hdeg : H.maxDegree ≤ d) [Fintype E(H)] (w : Fin n)
    [DecidablePred fun f : E(H) ↦ w ∈ (f : Set (Fin n))] :
    #(Finset.univ.filter fun f : E(H) ↦ w ∈ (f : Set (Fin n))) ≤ d := by
  let Iw : Finset E(H) := Finset.univ.filter fun f : E(H) ↦ w ∈ (f : Set (Fin n))
  have himg : Subtype.val '' (Iw : Set E(H)) = H.incEdges w := by
    ext f; constructor
    · rintro ⟨⟨a, ha⟩, hmem, rfl⟩
      exact ⟨ha, (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2⟩
    · rintro ⟨hf, hw⟩
      exact ⟨⟨f, hf⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩), rfl⟩
  have hcard : #Iw = H.degree w := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
      himg, degree_def]
  rw [hcard]
  by_cases hwV : w ∈ V(H)
  · exact (H.degree_le_maxDegree (Set.toFinite _) hwV).trans hdeg
  · rw [H.degree_eq_zero_of_notMem hwV]; exact Nat.zero_le d

private lemma lineGraph_degree_le {r n d : ℕ} {H : Hypergraph (Fin n)}
    (hsub : H.IsSubhypergraph (completeUniform r n)) (hdeg : H.maxDegree ≤ d)
    [Fintype E(H)] [DecidableRel H.lineGraph.Adj] (e : E(H)) :
    #(Finset.univ.filter (H.lineGraph.Adj e ·)) ≤ r * d := by
  classical
  have hu : H.IsUniform r := isUniform_of_isSubhypergraph_completeUniform hsub
  let ef : Finset (Fin n) := (Set.toFinite (e : Set (Fin n))).toFinset
  have hef_card : #ef = r := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hu.ncard_eq e.2]
  let Iw : Fin n → Finset E(H) := fun w ↦ Finset.univ.filter fun f : E(H) ↦ w ∈ (f : Set (Fin n))
  have hcov : Finset.univ.filter (H.lineGraph.Adj e ·) ⊆ ef.biUnion Iw := fun f hf ↦ by
    obtain ⟨-, w, hwe, hwf⟩ := lineGraph_adj.mp (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr hwe,
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, hwf⟩⟩
  calc #(Finset.univ.filter (H.lineGraph.Adj e ·))
      ≤ #(ef.biUnion Iw) := Finset.card_le_card hcov
    _ ≤ ∑ w ∈ ef, #(Iw w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ ef, d := Finset.sum_le_sum fun w _ ↦ card_filter_mem_edge_le hdeg w
    _ = r * d := by rw [Finset.sum_const, hef_card, smul_eq_mul]

private lemma lineGraph_induce_connected_of_isConnected {r n : ℕ} {H H' : Hypergraph (Fin n)}
    (hr : 2 ≤ r) (hsub_c : H.IsSubhypergraph (completeUniform r n))
    (hsub : H'.IsSubhypergraph H) (hconn : H'.IsConnected) (hsize : 2 ≤ H'.size)
    [Fintype E(H)] [DecidablePred fun e : E(H) ↦ (e : Set (Fin n)) ∈ E(H')] :
    let S : Finset E(H) := Finset.univ.filter fun e : E(H) ↦ (e : Set (Fin n)) ∈ E(H')
    (H.lineGraph.induce (S : Set E(H))).Connected := by
  classical
  intro S
  have hu' : H'.IsUniform r := isUniform_of_isSubhypergraph_completeUniform (hsub.trans hsub_c)
  have hsubE : E(H') ⊆ E(H) := (isSubhypergraph_iff.mp hsub).2
  have himgS : Subtype.val '' (S : Set E(H)) = E(H') := by
    ext f; constructor
    · rintro ⟨⟨a, _⟩, hmem, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
    · intro hf
      exact ⟨⟨f, hsubE hf⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩), rfl⟩
  have hcardS : #S = H'.size := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
      himgS, size_def]
  obtain ⟨e₀, he₀S⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  have hsame : ∀ (a b : (S : Set E(H))) (z : Fin n),
      z ∈ (a.1 : Set (Fin n)) → z ∈ (b.1 : Set (Fin n)) →
      (H.lineGraph.induce (S : Set E(H))).Reachable a b := fun a b z hza hzb ↦ by
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · have hadj : (H.lineGraph.induce (S : Set E(H))).Adj a b :=
        lineGraph_adj.mpr ⟨fun h ↦ hab (Subtype.ext h), ⟨z, hza, hzb⟩⟩
      exact hadj.reachable
  have hstep : ∀ {x y : Fin n}, Relation.ReflTransGen H'.Adj x y →
      ∀ (ex ey : (S : Set E(H))), x ∈ (ex.1 : Set (Fin n)) → y ∈ (ey.1 : Set (Fin n)) →
        (H.lineGraph.induce (S : Set E(H))).Reachable ex ey := by
    intro x y hrel
    induction hrel with
    | refl => exact fun ex ey hx hy ↦ hsame ex ey x hx hy
    | @tail z w _ hadj ih =>
      intro ex ew hx hw
      obtain ⟨f, hfE', hzf, hwf⟩ := hadj
      let ef : (S : Set E(H)) := ⟨⟨f, hsubE hfE'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfE'⟩⟩
      exact (ih ex ef hx hzf).trans (hsame ef ew w hwf hw)
  refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨e₀, he₀S⟩⟩
  have haE' : (a.1 : Set (Fin n)) ∈ E(H') := (Finset.mem_filter.mp a.2).2
  have hbE' : (b.1 : Set (Fin n)) ∈ E(H') := (Finset.mem_filter.mp b.2).2
  obtain ⟨x, hx⟩ := hu'.hasNonemptyEdges (by omega) _ haE'
  obtain ⟨y, hy⟩ := hu'.hasNonemptyEdges (by omega) _ hbE'
  have hxy := ((isConnected_def H').mp hconn).2
    (H'.mem_vertexSet_of_mem_edgeSet haE' hx) (H'.mem_vertexSet_of_mem_edgeSet hbE' hy)
  exact hstep hxy.2.2 a b hx hy

private lemma sum_Icc_pow_pred_le {Q m : ℕ} (hQ : 2 ≤ Q) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 2 m, Q ^ (i - 1) ≤ 2 * Q ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; omega
  | succ k hk ih =>
    have h_ins : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_ins, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    calc Q ^ k + ∑ i ∈ Finset.Icc 2 k, Q ^ (i - 1)
        ≤ Q ^ k + 2 * Q ^ (k - 1) := Nat.add_le_add_left ih (Q ^ k)
      _ ≤ Q ^ k + Q * Q ^ (k - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hQ) (Q ^ k)
      _ = Q ^ k + Q ^ k := by rw [← pow_succ', show (k - 1) + 1 = k by omega]
      _ = 2 * Q ^ k := (two_mul (Q ^ k)).symm

private lemma finite_hypergraph (V : Type*) [Finite V] : Finite (Hypergraph V) :=
  Finite.of_injective (fun H : Hypergraph V ↦ (V(H), E(H))) fun _ _ h ↦
    Hypergraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **Connected subhypergraph enumeration bound.** For any subhypergraph `H` of
`completeUniform r n` (`2 ≤ r`) with `H.maxDegree ≤ d` (`1 ≤ d`), `2 ≤ m`, and any vertex
`v : Fin n`, the number of connected subhypergraphs `H'` of `H` of size `2 ≤ H'.size ≤ m`
containing `v` is at most `2 * d * (4 * r * d) ^ (m - 1)`. -/
theorem ncard_connected_subhypergraphs_mem_le {r n d m : ℕ} {H : Hypergraph (Fin n)}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hm : 2 ≤ m) (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) (v : Fin n) :
    {H' : Hypergraph (Fin n) |
      H'.IsSubhypergraph H ∧ H'.IsConnected ∧ 2 ≤ H'.size ∧ H'.size ≤ m ∧ v ∈ V(H')}.ncard ≤
      2 * d * (4 * r * d) ^ (m - 1) := by
  classical
  have : Finite (Hypergraph (Fin n)) := finite_hypergraph (Fin n)
  have : Fintype (Hypergraph (Fin n)) := Fintype.ofFinite _
  have : Fintype E(H) := Fintype.ofFinite _
  let M : Set (Hypergraph (Fin n)) :=
    {H' | H'.IsSubhypergraph H ∧ H'.IsConnected ∧ 2 ≤ H'.size ∧ H'.size ≤ m ∧ v ∈ V(H')}
  let Mf : Finset (Hypergraph (Fin n)) := (Set.toFinite M).toFinset
  let φ : Hypergraph (Fin n) → Finset E(H) :=
    fun H' ↦ Finset.univ.filter fun e : E(H) ↦ (e : Set (Fin n)) ∈ E(H')
  have hE_eq : ∀ {G : Hypergraph (Fin n)}, G.IsSubhypergraph H →
      Subtype.val '' (φ G : Set E(H)) = E(G) := fun {G} hG ↦ by
    ext f; constructor
    · rintro ⟨⟨a, _⟩, hmem, rfl⟩; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
    · intro hf
      exact ⟨⟨f, (isSubhypergraph_iff.mp hG).2 hf⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩), rfl⟩
  have hord3 : ∀ H' ∈ M, 3 ≤ H'.order := fun H' hH' ↦ by
    have hu' : H'.IsUniform r := isUniform_of_isSubhypergraph_completeUniform (hH'.1.trans hsub)
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
      (Set.one_lt_ncard (Set.toFinite E(H'))).mp (by rw [← size_def]; have := hH'.2.2.1; omega)
    have hnot_sub : ¬ e₁ ⊆ e₂ := fun h12 ↦ hne (Set.eq_of_subset_of_ncard_le h12
      (by rw [hu'.ncard_eq he₁, hu'.ncard_eq he₂]) (Set.toFinite e₂))
    obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp hnot_sub
    have hins : insert x e₂ ⊆ V(H') := Set.insert_subset (H'.mem_vertexSet_of_mem_edgeSet he₁ hx₁)
      (H'.subset_vertexSet_of_mem_edgeSet he₂)
    have hle := Set.ncard_le_ncard hins (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hx₂ (Set.toFinite e₂), hu'.ncard_eq he₂, ← order_def] at hle
    omega
  have hφ_inj : Set.InjOn φ M := fun H₁ h₁ H₂ h₂ heq ↦ by
    have hE₁₂ : E(H₁) = E(H₂) := by rw [← hE_eq h₁.1, ← hE_eq h₂.1, heq]
    have hV₁ : V(H₁) = ⋃₀ E(H₁) :=
      IsConnected.vertexSet_eq_sUnion_edgeSet h₁.2.1 (by have := hord3 H₁ h₁; omega)
    have hV₂ : V(H₂) = ⋃₀ E(H₂) :=
      IsConnected.vertexSet_eq_sUnion_edgeSet h₂.2.1 (by have := hord3 H₂ h₂; omega)
    exact Hypergraph.ext (by rw [hV₁, hV₂, hE₁₂]) hE₁₂
  let Iv : Finset E(H) := Finset.univ.filter fun e : E(H) ↦ v ∈ (e : Set (Fin n))
  let target : Finset (Finset E(H)) :=
    (Finset.Icc 2 m).biUnion fun i ↦ Iv.biUnion fun e₀ ↦ connectedSubsets H.lineGraph i e₀
  have hsub_img : Mf.image φ ⊆ target := by
    intro S hS
    obtain ⟨H', hH'f, rfl⟩ := Finset.mem_image.mp hS
    have hH' : H' ∈ M := (Set.Finite.mem_toFinset _).mp hH'f
    have ⟨hH'sub, hconn, hs2, hsm, hvV⟩ := hH'
    have hV_eq := IsConnected.vertexSet_eq_sUnion_edgeSet hconn (by have := hord3 H' hH'; omega)
    rw [hV_eq, Set.mem_sUnion] at hvV
    obtain ⟨e, heE', hve⟩ := hvV
    let e₀ : E(H) := ⟨e, (isSubhypergraph_iff.mp hH'sub).2 heE'⟩
    have he₀Iv : e₀ ∈ Iv := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hve⟩
    have he₀φ : e₀ ∈ φ H' := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, heE'⟩
    have hcard_φ : #(φ H') = H'.size := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
        hE_eq hH'sub, size_def]
    have hconnL : (H.lineGraph.induce (φ H' : Set E(H))).Connected :=
      lineGraph_induce_connected_of_isConnected hr hsub hH'sub hconn hs2
    exact Finset.mem_biUnion.mpr ⟨H'.size, Finset.mem_Icc.mpr ⟨hs2, hsm⟩,
      Finset.mem_biUnion.mpr ⟨e₀, he₀Iv,
        mem_connectedSubsets_iff.mpr ⟨hcard_φ, he₀φ, hconnL⟩⟩⟩
  have hdegL : ∀ u : E(H), #(Finset.univ.filter (H.lineGraph.Adj u ·)) ≤ r * d :=
    lineGraph_degree_le hsub hdeg
  have hIv : #Iv ≤ d := card_filter_mem_edge_le hdeg v
  have hMf_coe : (Mf : Set (Hypergraph (Fin n))) = M := Set.Finite.coe_toFinset (Set.toFinite M)
  have hMf_card : M.ncard = #(Mf.image φ) := by
    rw [Set.ncard_eq_toFinset_card M (Set.toFinite M),
      Finset.card_image_of_injOn (hMf_coe.symm ▸ hφ_inj)]
  rw [hMf_card]
  calc #(Mf.image φ) ≤ #target := Finset.card_le_card hsub_img
    _ ≤ ∑ i ∈ Finset.Icc 2 m, #(Iv.biUnion fun e₀ ↦ connectedSubsets H.lineGraph i e₀) :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc 2 m, ∑ e₀ ∈ Iv, #(connectedSubsets H.lineGraph i e₀) :=
        Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc 2 m, ∑ _e₀ ∈ Iv, (4 * (r * d)) ^ (i - 1) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun e₀ _ ↦ by
          have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
          exact card_connectedSubsets_le H.lineGraph (r * d) hdegL hi1 e₀
    _ ≤ ∑ i ∈ Finset.Icc 2 m, d * (4 * r * d) ^ (i - 1) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.sum_const, smul_eq_mul, show 4 * (r * d) = 4 * r * d by ring]
          exact Nat.mul_le_mul_right _ hIv
    _ = d * ∑ i ∈ Finset.Icc 2 m, (4 * r * d) ^ (i - 1) := (Finset.mul_sum _ _ d).symm
    _ ≤ d * (2 * (4 * r * d) ^ (m - 1)) :=
        Nat.mul_le_mul_left d (sum_Icc_pow_pred_le (by nlinarith : 2 ≤ 4 * r * d) hm)
    _ = 2 * d * (4 * r * d) ^ (m - 1) := by ring

end ConnectedSubhypergraphCount

end Papers.arxiv_2607_06082
