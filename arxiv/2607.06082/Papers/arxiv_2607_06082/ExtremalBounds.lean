module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06082.Colorings

import Mathlib.Tactic.Ring

/-!
# Extremal Attainment, Distance-2 Coloring Bounds, and Chromatic Monotonicity

This module proves boundedness and attainment of extremal chromatic parameters, the deterministic
distance-`2` greedy coloring upper bound $(r - 1)^2 d^2 + (r - 1) d + 1$, padding bounds for
hypergraphs of maximum degree at most $d$, and the monotonicity $\chi_a^r(d) \le \chi_s^r(d)$ from
Section 2 of Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`).

## Main declarations

- `Papers.arxiv_2607_06082.exists_isSubhypergraph_completeUniform_maxDegree_eq`: existence of
  subhypergraphs of $K_n^r$ realizing any maximum degree $d$.
- `Papers.arxiv_2607_06082.isKStarColorable_of_isSubhypergraph_completeUniform`,
  `Papers.arxiv_2607_06082.isKFamilyColorable_of_isSubhypergraph_completeUniform`,
  `Papers.arxiv_2607_06082.isKAcyclicColorable_of_isSubhypergraph_completeUniform`: distance-`2`
  greedy bounds.
- `Papers.arxiv_2607_06082.exists_maxFamilyChromaticNumber_eq`,
  `Papers.arxiv_2607_06082.exists_maxStarChromaticNumber_eq`,
  `Papers.arxiv_2607_06082.exists_maxAcyclicChromaticNumber_eq`: extremal attainment.
- `Papers.arxiv_2607_06082.familyChromaticNumber_le_maxFamilyChromaticNumber_of_maxDegree_le`,
  `Papers.arxiv_2607_06082.starChromaticNumber_le_maxStarChromaticNumber_of_maxDegree_le`,
  `Papers.arxiv_2607_06082.acyclicChromaticNumber_le_maxAcyclicChromaticNumber_of_maxDegree_le`:
  padding bounds for subhypergraphs with maximum degree at most $d$.
- `Papers.arxiv_2607_06082.maxAcyclicChromaticNumber_le_maxStarChromaticNumber`: monotonicity
  $\chi_a^r(d) \le \chi_s^r(d)$.

## Source correspondence

- Section 2 (`submission_arxiv2026.tex:118-166`):
  `maxAcyclicChromaticNumber_le_maxStarChromaticNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

private lemma ncard_fin_Ico {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ({i : Fin N | a ≤ i.val ∧ i.val < b} : Set (Fin N)).ncard = b - a := by
  let e : Fin (b - a) ≃ {i : Fin N // a ≤ i.val ∧ i.val < b} :=
    { toFun := fun j ↦ ⟨⟨a + j.val, by omega⟩, by dsimp; omega⟩
      invFun := fun i ↦ ⟨i.1.val - a, by omega⟩
      left_inv := fun j ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

section BoundednessAttainmentAndLowerBound

/-- For every `2 ≤ r` and `d : ℕ`, there exists a subhypergraph of `completeUniform r n` with
maximum degree `d`. -/
theorem exists_isSubhypergraph_completeUniform_maxDegree_eq {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, trivialOn Set.univ, isSubhypergraph_iff.mpr
      ⟨by rw [completeUniform_vertexSet]; exact Set.subset_univ _, Set.empty_subset _⟩, ?_⟩
    have himg : (trivialOn (Set.univ : Set (Fin 1))).degree '' Set.univ = {0} := by
      ext k; simp only [Set.mem_image, Set.mem_univ, true_and, trivialOn_degree,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [maxDegree_def, trivialOn_vertexSet, himg, csSup_singleton]
  · let base : Finset (Fin (d + r)) := Finset.univ.filter fun v : Fin (d + r) ↦ v.val < r - 1
    have hbase_card : #base = r - 1 := by
      rw [← Set.ncard_coe_finset]
      have heq : (base : Set (Fin (d + r))) = {v : Fin (d + r) | 0 ≤ v.val ∧ v.val < r - 1} := by
        ext v; simp [base]
      rw [heq, ncard_fin_Ico (by omega) (by omega)]; omega
    let tip : Fin d → Fin (d + r) := fun i ↦ ⟨r - 1 + i.val, by omega⟩
    have htip_notMem : ∀ i : Fin d, tip i ∉ base := fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; simp only [tip] at this; omega
    let edge : Fin d → Set (Fin (d + r)) := fun i ↦ ((insert (tip i) base : Finset _) : Set _)
    have hedge_card : ∀ i : Fin d, (edge i).ncard = r := fun i ↦ by
      rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (htip_notMem i), hbase_card]; omega
    have hedge_inj : Function.Injective edge := fun i j hij ↦ by
      have hmem : tip i ∈ edge j := hij ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with hEq | hB
      · exact Fin.ext (by have := congrArg Fin.val hEq; simp only [tip] at this; omega)
      · exact (htip_notMem i hB).elim
    let H : Hypergraph (Fin (d + r)) :=
      { vertexSet := Set.univ, edgeSet := Set.range edge,
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    have hsub : H.IsSubhypergraph (completeUniform r (d + r)) :=
      isSubhypergraph_iff.mpr ⟨by rw [completeUniform_vertexSet],
        by rintro _ ⟨i, rfl⟩; exact mem_completeUniform_edgeSet_iff.mpr (hedge_card i)⟩
    have hE_card : E(H).ncard = d := by
      change (Set.range edge).ncard = d
      rw [Set.ncard_range_of_injective hedge_inj, Nat.card_fin]
    have h0_mem : (⟨0, by omega⟩ : Fin (d + r)) ∈ base := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    have h0_deg : H.degree ⟨0, by omega⟩ = d := by
      have hinc : H.incEdges ⟨0, by omega⟩ = E(H) := by
        ext e; simp only [mem_incEdges_iff, and_iff_left_iff_imp]
        rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem h0_mem)
      rw [degree_def, hinc, hE_card]
    refine ⟨d + r, H, hsub, le_antisymm ?_
      (h0_deg.symm.le.trans (H.degree_le_maxDegree (Set.toFinite _) (Set.mem_univ _)))⟩
    rw [maxDegree_def]
    refine csSup_le ⟨H.degree ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    exact (Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) (Set.toFinite _)).trans_eq hE_card

private lemma exists_greedy_coloring_of_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ)
    (hD : ∀ v : Fin n, (G.neighborSet v).ncard ≤ D) :
    ∃ c : Fin n → ℕ, (∀ v, c v < D + 1) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∃ c : Fin n → ℕ,
      (∀ v ∈ S, c v < D + 1) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hlt, hadj⟩ := h Finset.univ
    exact ⟨c, fun v ↦ hlt v (Finset.mem_univ v),
      fun u v h ↦ hadj u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hlt, hadj⟩ := ih
    let forb : Finset ℕ := (S.filter fun w ↦ G.Adj a w).image c
    have hforb : #forb ≤ D := by
      have hsub : ((S.filter fun w ↦ G.Adj a w : Finset (Fin n)) : Set (Fin n)) ⊆ G.neighborSet a :=
        fun w hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      calc #forb ≤ #(S.filter fun w ↦ G.Adj a w) := Finset.card_image_le
        _ = ((S.filter fun w ↦ G.Adj a w : Finset (Fin n)) : Set (Fin n)).ncard :=
          (Set.ncard_coe_finset _).symm
        _ ≤ (G.neighborSet a).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ D := hD a
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < #(Finset.range (D + 1) \ forb) by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.range (D + 1)) forb
      have h2 := Finset.card_range (D + 1)
      have h3 : #(Finset.range (D + 1) ∩ forb) ≤ #forb :=
        Finset.card_le_card Finset.inter_subset_right
      omega)
    obtain ⟨hk_lt, hk_not⟩ := Finset.mem_sdiff.mp hk
    rw [Finset.mem_range] at hk_lt
    refine ⟨Function.update c a k, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvS
      · simpa using hk_lt
      · simpa [Function.update_of_ne (show v ≠ a from fun h ↦ ha (h ▸ hvS))] using hlt v hvS
    · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact (G.loopless.irrefl _ huv).elim
      · have hne : v ≠ u := fun h ↦ ha (h ▸ hvS)
        rw [Function.update_self, Function.update_of_ne hne]
        exact fun heq ↦
          hk_not (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩, heq.symm⟩)
      · have hne : u ≠ v := fun h ↦ ha (h ▸ huS)
        rw [Function.update_self, Function.update_of_ne hne]
        exact fun heq ↦
          hk_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, huv.symm⟩, heq⟩)
      · rw [Function.update_of_ne (show u ≠ a from fun h ↦ ha (h ▸ huS)),
          Function.update_of_ne (show v ≠ a from fun h ↦ ha (h ▸ hvS))]
        exact hadj u huS v hvS huv

private lemma exists_primalGraph_path_two {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hord : 3 ≤ H.order) :
    ∃ a b w : V, a ∈ V(H) ∧ b ∈ V(H) ∧ w ∈ V(H) ∧
      a ≠ b ∧ b ≠ w ∧ a ≠ w ∧ H.primalGraph.Adj a b ∧ H.primalGraph.Adj b w := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hV).mp (by rw [← order_def]; omega)
  obtain ⟨p, -⟩ := (isConnected_iff_exists_isPath.mp hconn).2 hx hy
  cases p with
  | nil _ => exact (hxy rfl).elim
  | @cons _ v _ e he hxe hve hxv _ =>
    have hv : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hve
    have hnot_sub : ¬ V(H) ⊆ ({x, v} : Set V) := fun hsub ↦ by
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hxv, ← order_def] at this; omega
    obtain ⟨z, hz, hz_not⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨q, hq⟩ := (isConnected_iff_exists_isPath.mp hconn).2 hz hx
    obtain ⟨v₁, hv₁, v₂, hv₂, q', -, -, hq'_only⟩ :=
      hq.exists_minimal_connector (S₁ := {z}) (S₂ := {x, v}) rfl (Or.inl rfl)
    have hv₁z : v₁ = z := hv₁
    subst hv₁z
    have hzv₂ : v₁ ≠ v₂ := fun h ↦ hz_not (h ▸ hv₂)
    cases hrev : q'.reverse with
    | nil _ => exact (hzv₂ rfl).elim
    | @cons _ w _ e' he' hv₂e' hwe' hv₂w r =>
      have hw_mem : w ∈ q'.vertices := by
        have h1 : w ∈ q'.reverse.vertices := by
          rw [hrev]; exact List.mem_cons_of_mem _ r.start_mem_vertices
        rwa [Walk.vertices_reverse, List.mem_reverse] at h1
      have hwV : w ∈ V(H) := q'.mem_vertexSet_of_mem_vertices hw_mem
      have hw_not : w ∉ ({x, v} : Set V) := fun hwin ↦ hv₂w (hq'_only w hw_mem hwin).symm
      have hxv_adj : H.primalGraph.Adj x v := primalGraph_adj.mpr ⟨hxv, e, he, hxe, hve⟩
      have hv₂w_adj : H.primalGraph.Adj v₂ w := primalGraph_adj.mpr ⟨hv₂w, e', he', hv₂e', hwe'⟩
      rcases hv₂ with h2x | h2v
      · subst h2x
        exact ⟨v, v₂, w, hv, hx, hwV, hxv.symm, fun h ↦ hw_not (Or.inl h.symm),
          fun h ↦ hw_not (Or.inr h.symm), hxv_adj.symm, hv₂w_adj⟩
      · subst h2v
        exact ⟨x, v₂, w, hx, hv, hwV, hxv, fun h ↦ hw_not (Or.inr h.symm),
          fun h ↦ hw_not (Or.inl h.symm), hxv_adj, hv₂w_adj⟩

private lemma exists_dist_two_coloring_of_isSubhypergraph_completeUniform {r n d : ℕ}
    (hr : 2 ≤ r) {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    ∃ c : Fin n → ℕ,
      (∀ v, c v < (r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1) ∧ H.IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph (Fin n)⦄, H'.IsSubhypergraph H → H'.IsConnected → 3 ≤ H'.order →
        ¬ IsBicolored H' c := by
  classical
  have hu : H.IsUniform r := isUniform_of_isSubhypergraph_completeUniform hsub
  let G := H.primalGraph
  let N₁ : Fin n → Finset (Fin n) := fun u ↦ Finset.univ.filter fun w ↦ G.Adj u w
  have hN₁ : ∀ u : Fin n, #(N₁ u) ≤ (r - 1) * d := fun u ↦ by
    by_cases huV : u ∈ V(H)
    · let I : Finset (Set (Fin n)) := (Set.toFinite (H.incEdges u)).toFinset
      have hI : #I ≤ d := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← degree_def]
        exact (H.degree_le_maxDegree (Set.toFinite _) huV).trans hdeg
      have hcov : N₁ u ⊆ I.biUnion fun e ↦ ((Set.toFinite e).toFinset).erase u := fun w hw ↦ by
        obtain ⟨hne, e, he, hue, hwe⟩ := primalGraph_adj.mp (Finset.mem_filter.mp hw).2
        exact Finset.mem_biUnion.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr ⟨he, hue⟩,
          Finset.mem_erase.mpr ⟨hne.symm, (Set.Finite.mem_toFinset _).mpr hwe⟩⟩
      calc #(N₁ u) ≤ ∑ e ∈ I, #(((Set.toFinite e).toFinset).erase u) :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ I, (r - 1) := Finset.sum_le_sum fun e he ↦ by
            obtain ⟨heE, hue⟩ := (Set.Finite.mem_toFinset _).mp he
            rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr hue),
              ← Set.ncard_eq_toFinset_card e (Set.toFinite e), hu.ncard_eq heE]
        _ ≤ (r - 1) * d := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ hI
    · have hemp : N₁ u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        obtain ⟨-, e, he, hue, -⟩ := primalGraph_adj.mp (Finset.mem_filter.mp hw).2
        exact huV (H.mem_vertexSet_of_mem_edgeSet he hue)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let G₂ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
        h.elim (fun h₁ ↦ Or.inl h₁.symm) fun ⟨w, h₁, h₂⟩ ↦ Or.inr ⟨w, h₂.symm, h₁.symm⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG₂_deg : ∀ u : Fin n, (G₂.neighborSet u).ncard ≤ (r - 1) ^ 2 * d ^ 2 + (r - 1) * d := by
    intro u
    have hcov : G₂.neighborSet u ⊆ ((N₁ u ∪ (N₁ u).biUnion N₁ : Finset (Fin n)) : Set (Fin n)) := by
      rintro v ⟨-, h1 | ⟨w, huw, hwv⟩⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩⟩))
    calc (G₂.neighborSet u).ncard
        ≤ #(N₁ u ∪ (N₁ u).biUnion N₁) :=
          (Set.ncard_le_ncard hcov (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
      _ ≤ #(N₁ u) + ∑ w ∈ N₁ u, #(N₁ w) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ (r - 1) * d + ∑ _w ∈ N₁ u, ((r - 1) * d) :=
          Nat.add_le_add (hN₁ u) (Finset.sum_le_sum fun w _ ↦ hN₁ w)
      _ ≤ (r - 1) * d + ((r - 1) * d) * ((r - 1) * d) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hN₁ u)) _
      _ = (r - 1) ^ 2 * d ^ 2 + (r - 1) * d := by ring
  obtain ⟨c, hlt, hcG₂⟩ := exists_greedy_coloring_of_degree_le G₂ _ hG₂_deg
  refine ⟨c, hlt, fun e he ↦ ?_, fun H' hH' hconn hord hbi ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ :=
      (Set.one_lt_ncard (Set.toFinite e)).mp (by rw [hu.ncard_eq he]; omega)
    exact ⟨u, hu, v, hv, hcG₂ u v ⟨huv, Or.inl (primalGraph_adj.mpr ⟨huv, e, he, hu, hv⟩)⟩⟩
  · obtain ⟨a, b, w, ha, hb, hw, hab, hbw, haw, h1, h2⟩ :=
      exists_primalGraph_path_two (Set.toFinite _) hconn hord
    have h1' : G.Adj a b := primalGraph_mono (isSubhypergraph_iff.mp hH').2 h1
    have h2' : G.Adj b w := primalGraph_mono (isSubhypergraph_iff.mp hH').2 h2
    have hcab : c a ≠ c b := hcG₂ a b ⟨hab, Or.inl h1'⟩
    have hcbw : c b ≠ c w := hcG₂ b w ⟨hbw, Or.inl h2'⟩
    have hcaw : c a ≠ c w := hcG₂ a w ⟨haw, Or.inr ⟨b, h1', h2'⟩⟩
    have htri : ({c a, c b, c w} : Set ℕ) ⊆ c '' V(H') := by
      rintro _ (rfl | rfl | rfl) <;> [exact ⟨a, ha, rfl⟩; exact ⟨b, hb, rfl⟩; exact ⟨w, hw, rfl⟩]
    have hcard3 : ({c a, c b, c w} : Set ℕ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hcab, hcaw]), Set.ncard_pair hcbw]
    obtain ⟨hbi_fin, hbi_card⟩ := isBicolored_iff.mp hbi
    have h3 : 3 ≤ (c '' V(H')).ncard := hcard3 ▸ Set.ncard_le_ncard htri hbi_fin
    omega

/-- Any subhypergraph of `completeUniform r n` (`2 ≤ r`) with maximum degree at most `d` is
`((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1)`-star-colorable. -/
theorem isKStarColorable_of_isSubhypergraph_completeUniform {r n d : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    IsKStarColorable H ((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1) := by
  obtain ⟨c, hlt, hprop, hno3⟩ :=
    exists_dist_two_coloring_of_isSubhypergraph_completeUniform hr hsub hdeg
  refine (isKStarColorable_def _ _).mpr ⟨c, fun v _ ↦ hlt v, (isStarColoring_def _ _).mpr
    ⟨hprop, fun H' hH' hconn hsize hbi ↦ ?_⟩⟩
  have hu' : H'.IsUniform r := isUniform_of_isSubhypergraph_completeUniform (hH'.trans hsub)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    (Set.one_lt_ncard (Set.toFinite E(H'))).mp (by rw [← size_def]; omega)
  have hnot_sub : ¬ e₁ ⊆ e₂ := fun h12 ↦ hne (Set.eq_of_subset_of_ncard_le h12
    (by rw [hu'.ncard_eq he₁, hu'.ncard_eq he₂]) (Set.toFinite e₂))
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp hnot_sub
  have h3 : 3 ≤ H'.order := by
    have hins : insert x e₂ ⊆ V(H') := Set.insert_subset (H'.mem_vertexSet_of_mem_edgeSet he₁ hx₁)
      (H'.subset_vertexSet_of_mem_edgeSet he₂)
    have hle := Set.ncard_le_ncard hins (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hx₂ (Set.toFinite e₂), hu'.ncard_eq he₂, ← order_def] at hle
    omega
  exact (hno3 hH' hconn h3 hbi).elim

/-- Any subhypergraph of `completeUniform r n` (`2 ≤ r`) with maximum degree at most `d` is
`((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1)`-`ℱ`-colorable whenever every `F ∈ ℱ` is connected of
order at least `3`. -/
theorem isKFamilyColorable_of_isSubhypergraph_completeUniform {U : Type*} {r n d : ℕ}
    (hr : 2 ≤ r) {ℱ : Set (Hypergraph U)} (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order)
    {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    IsKFamilyColorable H ℱ ((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1) := by
  obtain ⟨c, hlt, hprop, hno3⟩ :=
    exists_dist_two_coloring_of_isSubhypergraph_completeUniform hr hsub hdeg
  exact (isKFamilyColorable_def _ _ _).mpr ⟨c, fun v _ ↦ hlt v, (isFamilyColoring_def _ _ _).mpr
    ⟨hprop, fun H' hH' ⟨F, hF, ⟨φ⟩⟩ ↦
      hno3 hH' (φ.isConnected_iff.mpr (hℱ F hF).1) (by rw [φ.order_eq]; exact (hℱ F hF).2)⟩⟩

/-- Any subhypergraph of `completeUniform r n` (`2 ≤ r`) with maximum degree at most `d` is
`((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1)`-acyclic-colorable. -/
theorem isKAcyclicColorable_of_isSubhypergraph_completeUniform {r n d : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    IsKAcyclicColorable H ((r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1) := by
  obtain ⟨c, hlt, hc⟩ :=
    (isKStarColorable_def _ _).mp (isKStarColorable_of_isSubhypergraph_completeUniform hr hsub hdeg)
  exact (isKAcyclicColorable_def _ _).mpr ⟨c, hlt, hc.isAcyclicColoring⟩

/-- The set defining `maxFamilyChromaticNumber r ℱ d` is nonempty for `2 ≤ r`. -/
theorem nonempty_maxFamilyChromaticNumber_set {U : Type*} {r : ℕ} (hr : 2 ≤ r)
    (ℱ : Set (Hypergraph U)) (d : ℕ) :
    {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ familyChromaticNumber H ℱ = k}.Nonempty :=
  let ⟨n, H, hsub, hdeg⟩ := exists_isSubhypergraph_completeUniform_maxDegree_eq hr d
  ⟨familyChromaticNumber H ℱ, n, H, hsub, hdeg, rfl⟩
/-- The set defining `maxFamilyChromaticNumber r ℱ d` is bounded above for `2 ≤ r` when every
`F ∈ ℱ` is connected of order at least `3`. -/
theorem bddAbove_maxFamilyChromaticNumber_set {U : Type*} {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order) (d : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ familyChromaticNumber H ℱ = k} :=
  ⟨(r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1, fun _ ⟨_, _, hsub, hdeg, hk⟩ ↦
    hk ▸ familyChromaticNumber_le
      (isKFamilyColorable_of_isSubhypergraph_completeUniform hr hℱ hsub hdeg.le)⟩
/-- For `2 ≤ r` and connected `F ∈ ℱ` of order at least `3`,
`familyChromaticNumber H ℱ ≤ maxFamilyChromaticNumber r ℱ H.maxDegree`. -/
theorem familyChromaticNumber_le_maxFamilyChromaticNumber {U : Type*} {r n : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph (Fin n)} (hr : 2 ≤ r)
    (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order) (hsub : H.IsSubhypergraph (completeUniform r n)) :
    familyChromaticNumber H ℱ ≤ maxFamilyChromaticNumber r ℱ H.maxDegree := by
  rw [maxFamilyChromaticNumber_def]
  exact le_csSup (bddAbove_maxFamilyChromaticNumber_set hr hℱ H.maxDegree) ⟨n, H, hsub, rfl, rfl⟩
/-- Attainment of `maxFamilyChromaticNumber r ℱ d` for `2 ≤ r` and connected `F ∈ ℱ` of order at
least `3`. -/
theorem exists_maxFamilyChromaticNumber_eq {U : Type*} {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order) (d : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ familyChromaticNumber H ℱ = maxFamilyChromaticNumber r ℱ d := by
  rw [maxFamilyChromaticNumber_def]
  exact Nat.sSup_mem (nonempty_maxFamilyChromaticNumber_set hr ℱ d)
    (bddAbove_maxFamilyChromaticNumber_set hr hℱ d)

/-- The set defining `maxStarChromaticNumber r d` is nonempty for `2 ≤ r`. -/
theorem nonempty_maxStarChromaticNumber_set {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ starChromaticNumber H = k}.Nonempty :=
  let ⟨n, H, hsub, hdeg⟩ := exists_isSubhypergraph_completeUniform_maxDegree_eq hr d
  ⟨starChromaticNumber H, n, H, hsub, hdeg, rfl⟩
/-- The set defining `maxStarChromaticNumber r d` is bounded above for `2 ≤ r`. -/
theorem bddAbove_maxStarChromaticNumber_set {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ starChromaticNumber H = k} :=
  ⟨(r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1, fun _ ⟨_, _, hsub, hdeg, hk⟩ ↦
    hk ▸ starChromaticNumber_le
      (isKStarColorable_of_isSubhypergraph_completeUniform hr hsub hdeg.le)⟩
/-- For `2 ≤ r`, `starChromaticNumber H ≤ maxStarChromaticNumber r H.maxDegree`. -/
theorem starChromaticNumber_le_maxStarChromaticNumber {r n : ℕ} {H : Hypergraph (Fin n)}
    (hr : 2 ≤ r) (hsub : H.IsSubhypergraph (completeUniform r n)) :
    starChromaticNumber H ≤ maxStarChromaticNumber r H.maxDegree := by
  rw [maxStarChromaticNumber_def]
  exact le_csSup (bddAbove_maxStarChromaticNumber_set hr H.maxDegree) ⟨n, H, hsub, rfl, rfl⟩
/-- Attainment of `maxStarChromaticNumber r d` for `2 ≤ r`. -/
theorem exists_maxStarChromaticNumber_eq {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ starChromaticNumber H = maxStarChromaticNumber r d := by
  rw [maxStarChromaticNumber_def]
  exact Nat.sSup_mem (nonempty_maxStarChromaticNumber_set hr d)
    (bddAbove_maxStarChromaticNumber_set hr d)

/-- The set defining `maxAcyclicChromaticNumber r d` is nonempty for `2 ≤ r`. -/
theorem nonempty_maxAcyclicChromaticNumber_set {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ acyclicChromaticNumber H = k}.Nonempty :=
  let ⟨n, H, hsub, hdeg⟩ := exists_isSubhypergraph_completeUniform_maxDegree_eq hr d
  ⟨acyclicChromaticNumber H, n, H, hsub, hdeg, rfl⟩
/-- The set defining `maxAcyclicChromaticNumber r d` is bounded above for `2 ≤ r`. -/
theorem bddAbove_maxAcyclicChromaticNumber_set {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ acyclicChromaticNumber H = k} :=
  ⟨(r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1, fun _ ⟨_, _, hsub, hdeg, hk⟩ ↦
    hk ▸ acyclicChromaticNumber_le
      (isKAcyclicColorable_of_isSubhypergraph_completeUniform hr hsub hdeg.le)⟩
/-- For `2 ≤ r`, `acyclicChromaticNumber H ≤ maxAcyclicChromaticNumber r H.maxDegree`. -/
theorem acyclicChromaticNumber_le_maxAcyclicChromaticNumber {r n : ℕ} {H : Hypergraph (Fin n)}
    (hr : 2 ≤ r) (hsub : H.IsSubhypergraph (completeUniform r n)) :
    acyclicChromaticNumber H ≤ maxAcyclicChromaticNumber r H.maxDegree := by
  rw [maxAcyclicChromaticNumber_def]
  exact le_csSup (bddAbove_maxAcyclicChromaticNumber_set hr H.maxDegree) ⟨n, H, hsub, rfl, rfl⟩
/-- Attainment of `maxAcyclicChromaticNumber r d` for `2 ≤ r`. -/
theorem exists_maxAcyclicChromaticNumber_eq {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)), H.IsSubhypergraph (completeUniform r n) ∧
      H.maxDegree = d ∧ acyclicChromaticNumber H = maxAcyclicChromaticNumber r d := by
  rw [maxAcyclicChromaticNumber_def]
  exact Nat.sSup_mem (nonempty_maxAcyclicChromaticNumber_set hr d)
    (bddAbove_maxAcyclicChromaticNumber_set hr d)

/-- For any finite `r`-uniform hypergraph `H` with `2 ≤ r`,
`acyclicChromaticNumber H ≤ starChromaticNumber H`. -/
theorem acyclicChromaticNumber_le_starChromaticNumber {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hu : H.IsUniform r) :
    acyclicChromaticNumber H ≤ starChromaticNumber H := by
  classical
  have hstar_ne : ∃ k, IsKStarColorable H k := by
    let e := hV.equivFin
    let c : V → ℕ := fun v ↦ if hv : v ∈ V(H) then (e ⟨v, hv⟩).val else 0
    have hinj : Set.InjOn c V(H) := fun u hu' v hv' heq ↦ by
      simp only [c, hu', hv', ↓reduceDIte] at heq
      exact congrArg Subtype.val (e.injective (Fin.ext heq))
    refine ⟨H.order, (isKStarColorable_def _ _).mpr ⟨c, fun v hv ↦ ?_,
      (isStarColoring_def _ _).mpr ⟨fun f hf ↦ ?_, fun H' hH' _ hsize hbi ↦ ?_⟩⟩⟩
    · simp only [c, hv, ↓reduceDIte]
      have hcard : Nat.card V(H) = H.order := by rw [Nat.card_coe_set_eq, order_def]
      exact hcard ▸ (e ⟨v, hv⟩).2
    · obtain ⟨u, hu', v, hv', huv⟩ :=
        (Set.one_lt_ncard (hu.finite_of_mem hf)).mp (by rw [hu.ncard_eq hf]; omega)
      exact ⟨u, hu', v, hv', fun heq ↦ huv (hinj (H.mem_vertexSet_of_mem_edgeSet hf hu')
        (H.mem_vertexSet_of_mem_edgeSet hf hv') heq)⟩
    · have hV' : V(H').Finite := hV.subset (isSubhypergraph_iff.mp hH').1
      have hE' : E(H').Finite := H'.finite_edgeSet_of_finite_vertexSet hV'
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hE').mp (by rw [← size_def]; omega)
      have hcardV' : V(H').ncard = 2 := by
        rw [← (hinj.mono (isSubhypergraph_iff.mp hH').1).ncard_image, (isBicolored_iff.mp hbi).2]
      have h12 := (isSubhypergraph_iff.mp hH').2
      have hsub₁ := Set.eq_of_subset_of_ncard_le (H'.subset_vertexSet_of_mem_edgeSet he₁)
        (by rw [hu.ncard_eq (h12 he₁), hcardV']; omega) hV'
      have hsub₂ := Set.eq_of_subset_of_ncard_le (H'.subset_vertexSet_of_mem_edgeSet he₂)
        (by rw [hu.ncard_eq (h12 he₂), hcardV']; omega) hV'
      exact (hne (hsub₁.trans hsub₂.symm)).elim
  obtain ⟨c, hlt, hc⟩ :=
    (isKStarColorable_def _ _).mp (isKStarColorable_starChromaticNumber hstar_ne)
  exact acyclicChromaticNumber_le ((isKAcyclicColorable_def _ _).mpr ⟨c, hlt, hc.isAcyclicColoring⟩)

/-- For `2 ≤ r` and any `d : ℕ`, `maxAcyclicChromaticNumber r d ≤ maxStarChromaticNumber r d`. -/
theorem maxAcyclicChromaticNumber_le_maxStarChromaticNumber {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    maxAcyclicChromaticNumber r d ≤ maxStarChromaticNumber r d := by
  obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxAcyclicChromaticNumber_eq hr d
  rw [← heq]
  exact (acyclicChromaticNumber_le_starChromaticNumber hr (Set.toFinite _)
    (isUniform_of_isSubhypergraph_completeUniform hsub)).trans
    (hdeg ▸ starChromaticNumber_le_maxStarChromaticNumber hr hsub)

private lemma castAdd_inj {n₁ n₂ : ℕ} : Function.Injective (Fin.castAdd n₂ : Fin n₁ → Fin _) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma natAdd_inj {n₁ n₂ : ℕ} : Function.Injective (Fin.natAdd n₁ : Fin n₂ → Fin _) := by
  intro _ _ h
  exact Fin.ext (by simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using congrArg Fin.val h)

private lemma castAdd_ne_natAdd {n₁ n₂ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := fun h ↦ by
  have hval : i.val = n₁ + j.val := by
    simpa only [Fin.val_castAdd, Fin.val_natAdd] using congrArg Fin.val h
  omega

private noncomputable def disjointUnion {n₁ n₂ : ℕ} (H₁ : Hypergraph (Fin n₁))
    (H₂ : Hypergraph (Fin n₂)) : Hypergraph (Fin (n₁ + n₂)) where
  vertexSet := (Fin.castAdd n₂ '' V(H₁)) ∪ (Fin.natAdd n₁ '' V(H₂))
  edgeSet := (Set.image (Fin.castAdd n₂) '' E(H₁)) ∪ (Set.image (Fin.natAdd n₁) '' E(H₂))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact (Set.image_mono (H₁.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_left
    · exact (Set.image_mono (H₂.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_right

private lemma disjointUnion_padding_data {r n₁ d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {H₁ : Hypergraph (Fin n₁)} (hsub₁ : H₁.IsSubhypergraph (completeUniform r n₁))
    (hdeg₁ : H₁.maxDegree ≤ d) :
    ∃ (n₂ : ℕ) (U : Hypergraph (Fin (n₁ + n₂))),
      U.IsSubhypergraph (completeUniform r (n₁ + n₂)) ∧ U.maxDegree = d ∧
      ∀ (k : ℕ) (c : Fin (n₁ + n₂) → ℕ), (∀ v ∈ V(U), c v < k) →
        ((U.IsProperColoring c → H₁.IsProperColoring (c ∘ Fin.castAdd n₂)) ∧
          ∀ v ∈ V(H₁), (c ∘ Fin.castAdd n₂) v < k) ∧
        ∀ (G₁ : Hypergraph (Fin n₁)), G₁.IsSubhypergraph H₁ →
          ∃ (G : Hypergraph (Fin (n₁ + n₂))) (θ : G₁.Iso G),
            G.IsSubhypergraph U ∧
              ∀ v : V(G₁), (c ∘ Fin.castAdd n₂) v.1 = c (θ.toEquiv v).1 := by
  classical
  obtain ⟨n₂, H₂, hsub₂, hdeg₂⟩ := exists_isSubhypergraph_completeUniform_maxDegree_eq hr d
  let U := disjointUnion H₁ H₂
  have hsubU : U.IsSubhypergraph (completeUniform r (n₁ + n₂)) := by
    rw [isSubhypergraph_iff, completeUniform_vertexSet]
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rw [mem_completeUniform_edgeSet_iff, Set.ncard_image_of_injective e castAdd_inj,
        (isUniform_of_isSubhypergraph_completeUniform hsub₁).ncard_eq he]
    · rw [mem_completeUniform_edgeSet_iff, Set.ncard_image_of_injective e natAdd_inj,
        (isUniform_of_isSubhypergraph_completeUniform hsub₂).ncard_eq he]
  have hdeg_cast : ∀ u : Fin n₁, U.degree (Fin.castAdd n₂ u) = H₁.degree u := fun u ↦ by
    have himg : Set.image (Fin.castAdd n₂) '' H₁.incEdges u = U.incEdges (Fin.castAdd n₂ u) := by
      ext f; simp only [Set.mem_image, mem_incEdges_iff, U, disjointUnion, Set.mem_union]
      refine ⟨fun ⟨e, ⟨he, hue⟩, hfe⟩ ↦ ⟨Or.inl ⟨e, he, hfe⟩, hfe ▸ ⟨u, hue, rfl⟩⟩, ?_⟩
      rintro ⟨⟨e, he, rfl⟩ | ⟨e, -, rfl⟩, ⟨x, hxe, hxu⟩⟩
      · exact ⟨e, ⟨he, (castAdd_inj hxu) ▸ hxe⟩, rfl⟩
      · exact (castAdd_ne_natAdd u x hxu.symm).elim
    rw [degree_def, degree_def, ← himg,
      Set.ncard_image_of_injective _ castAdd_inj.image_injective]
  have hdeg_nat : ∀ w : Fin n₂, U.degree (Fin.natAdd n₁ w) = H₂.degree w := fun w ↦ by
    have himg : Set.image (Fin.natAdd n₁) '' H₂.incEdges w = U.incEdges (Fin.natAdd n₁ w) := by
      ext f; simp only [Set.mem_image, mem_incEdges_iff, U, disjointUnion, Set.mem_union]
      refine ⟨fun ⟨e, ⟨he, hwe⟩, hfe⟩ ↦ ⟨Or.inr ⟨e, he, hfe⟩, hfe ▸ ⟨w, hwe, rfl⟩⟩, ?_⟩
      rintro ⟨⟨e, -, rfl⟩ | ⟨e, he, rfl⟩, ⟨x, hxe, hxw⟩⟩
      · exact (castAdd_ne_natAdd x w hxw).elim
      · exact ⟨e, ⟨he, (natAdd_inj hxw) ▸ hxe⟩, rfl⟩
    rw [degree_def, degree_def, ← himg,
      Set.ncard_image_of_injective _ natAdd_inj.image_injective]
  have hne₂ : (H₂.degree '' V(H₂)).Nonempty := by
    by_contra! hemp
    rw [maxDegree_def, hemp, csSup_empty, Nat.bot_eq_zero] at hdeg₂
    omega
  obtain ⟨w₀, hw₀V, hw₀⟩ : ∃ w ∈ V(H₂), H₂.degree w = d := by
    have hmem := Nat.sSup_mem hne₂ (Set.toFinite _).bddAbove
    rw [← maxDegree_def, hdeg₂] at hmem
    exact hmem
  have hw₀U : Fin.natAdd n₁ w₀ ∈ V(U) := Or.inr ⟨w₀, hw₀V, rfl⟩
  have hU_max : U.maxDegree = d := by
    apply le_antisymm
    · rw [maxDegree_def]
      refine csSup_le ⟨U.degree (Fin.natAdd n₁ w₀), ⟨Fin.natAdd n₁ w₀, hw₀U, rfl⟩⟩ ?_
      rintro _ ⟨v, hvU, rfl⟩
      rcases hvU with ⟨u, huV, rfl⟩ | ⟨w, hwV, rfl⟩
      · rw [hdeg_cast]; exact (H₁.degree_le_maxDegree (Set.toFinite _) huV).trans hdeg₁
      · rw [hdeg_nat]; exact (H₂.degree_le_maxDegree (Set.toFinite _) hwV).trans hdeg₂.le
    · rw [← hw₀, ← hdeg_nat w₀]
      exact U.degree_le_maxDegree (Set.toFinite _) hw₀U
  refine ⟨n₂, U, hsubU, hU_max, fun k c hck ↦ ⟨⟨fun hprop ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩⟩
  · rw [isProperColoring_def]
    intro e he
    have heU : Fin.castAdd n₂ '' e ∈ E(U) := Or.inl ⟨e, he, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := (isProperColoring_def U c).mp hprop _ heU
    exact ⟨u, hu, v, hv, huv⟩
  · exact hck _ (Or.inl ⟨v, hv, rfl⟩)
  · intro G₁ hG₁
    let G : Hypergraph (Fin (n₁ + n₂)) :=
      { vertexSet := Fin.castAdd n₂ '' V(G₁)
        edgeSet := Set.image (Fin.castAdd n₂) '' E(G₁)
        subset_vertexSet_of_mem_edgeSet' := by
          rintro _ ⟨e, he, rfl⟩; exact Set.image_mono (G₁.subset_vertexSet_of_mem_edgeSet he) }
    let eqv : V(G₁) ≃ V(G) :=
      { toFun := fun x ↦ ⟨Fin.castAdd n₂ x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext
          (castAdd_inj (⟨x.1, x.2, rfl⟩ : Fin.castAdd n₂ x.1 ∈ V(G)).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2 }
    have hmap : ∀ s : Set (Fin n₁), s ⊆ V(G₁) → mapSet eqv s = Fin.castAdd n₂ '' s := fun s hs ↦ by
      ext z; simp only [mem_mapSet_iff, Set.mem_image, eqv, Equiv.coe_fn_mk]
      exact ⟨fun ⟨x, hxs, hzx⟩ ↦ ⟨x.1, hxs, hzx⟩, fun ⟨x, hxs, hzx⟩ ↦ ⟨⟨x, hs hxs⟩, hxs, hzx⟩⟩
    let θ : G₁.Iso G :=
      { toEquiv := eqv
        map_edgeSet' := Set.image_congr fun e he ↦ hmap e (G₁.subset_vertexSet_of_mem_edgeSet he) }
    have hGsub : G.IsSubhypergraph U := isSubhypergraph_iff.mpr
      ⟨(Set.image_mono (isSubhypergraph_iff.mp hG₁).1).trans Set.subset_union_left,
       (Set.image_mono (isSubhypergraph_iff.mp hG₁).2).trans Set.subset_union_left⟩
    exact ⟨G, θ, hGsub, fun v ↦ rfl⟩

private lemma iso_isCycleOfLength {α β : Type*} {G : Hypergraph α} {H : Hypergraph β}
    (φ : G.Iso H) {m : ℕ} (hcyc : IsCycleOfLength G m) : IsCycleOfLength H m := by
  obtain ⟨hm, E, hinj, hV, hE, hcond⟩ := isCycleOfLength_iff.mp hcyc
  have hsubE : ∀ i : ZMod m, E i ⊆ V(G) := fun i ↦
    G.subset_vertexSet_of_mem_edgeSet (hE ▸ Set.mem_range_self i)
  have hmap_inter : ∀ A B : Set α, A ⊆ V(G) → B ⊆ V(G) →
      mapSet φ.toEquiv (A ∩ B) = mapSet φ.toEquiv A ∩ mapSet φ.toEquiv B := fun A B _ _ ↦ by
    ext y; simp only [mem_mapSet_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx.1, hy⟩, ⟨x, hx.2, hy⟩⟩, ?_⟩
    rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, h₂⟩⟩
    exact ⟨x₁, ⟨hx₁, φ.toEquiv.injective (Subtype.ext h₂) ▸ hx₂⟩, rfl⟩
  refine isCycleOfLength_iff.mpr ⟨hm, fun i ↦ mapSet φ.toEquiv (E i), fun i j hij ↦ ?_,
    ?_, ?_, fun i ↦ ?_⟩
  · have hcongr := congrArg (mapSet φ.toEquiv.symm) hij
    dsimp only at hcongr
    rw [mapSet_symm_mapSet φ.toEquiv (hsubE i), mapSet_symm_mapSet φ.toEquiv (hsubE j)] at hcongr
    exact hinj hcongr
  · ext y; simp only [Set.mem_iUnion, mem_mapSet_iff]
    refine ⟨fun hy ↦ ?_, fun ⟨i, x, _, hx⟩ ↦ hx ▸ (φ.toEquiv x).2⟩
    let x := φ.toEquiv.symm ⟨y, hy⟩
    have hxV : x.1 ∈ ⋃ i, E i := hV ▸ x.2
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxV
    exact ⟨i, x, hi, congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩
  · rw [← φ.map_edgeSet, hE, ← Set.range_comp]; rfl
  · rw [← hmap_inter (E i) (E (i + 1)) (hsubE i) (hsubE (i + 1))]
    obtain ⟨z, hz⟩ := (hcond i).1
    refine ⟨⟨(φ.toEquiv ⟨z, hsubE i hz.1⟩).1,
      (val_mem_mapSet_iff φ.toEquiv ⟨z, hsubE i hz.1⟩).mpr hz⟩, ?_⟩
    rw [← hmap_inter (E (i - 1)) (E i) (hsubE (i - 1)) (hsubE i),
      ← hmap_inter (E (i - 1) ∩ E i) (E (i + 1))
        (Set.inter_subset_left.trans (hsubE (i - 1))) (hsubE (i + 1)),
      (hcond i).2]
    ext y; simp [mem_mapSet_iff]

/-- For `2 ≤ r`, connected `F ∈ ℱ` of order at least `3`, and any subhypergraph
`H ⊆ completeUniform r n` with `H.maxDegree ≤ d`,
`familyChromaticNumber H ℱ ≤ maxFamilyChromaticNumber r ℱ d`. -/
theorem familyChromaticNumber_le_maxFamilyChromaticNumber_of_maxDegree_le {U : Type*} {r n d : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph (Fin n)} (hr : 2 ≤ r)
    (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order) (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    familyChromaticNumber H ℱ ≤ maxFamilyChromaticNumber r ℱ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : H.maxDegree = 0 := by omega
    exact h0 ▸ familyChromaticNumber_le_maxFamilyChromaticNumber hr hℱ hsub
  · obtain ⟨n₂, U', hUsub, hUdeg, hpad⟩ := disjointUnion_padding_data hr hd hsub hdeg
    have hneU : ∃ k, IsKFamilyColorable U' ℱ k :=
      ⟨_, isKFamilyColorable_of_isSubhypergraph_completeUniform hr hℱ hUsub le_rfl⟩
    obtain ⟨c, hlt, hc⟩ :=
      (isKFamilyColorable_def U' ℱ _).mp (isKFamilyColorable_familyChromaticNumber hneU)
    obtain ⟨⟨hprop, hlt₁⟩, htrans⟩ := hpad (familyChromaticNumber U' ℱ) c hlt
    have hk₁ : IsKFamilyColorable H ℱ (familyChromaticNumber U' ℱ) := by
      refine (isKFamilyColorable_def H ℱ _).mpr ⟨c ∘ Fin.castAdd n₂, hlt₁,
        (isFamilyColoring_def _ _ _).mpr ⟨hprop ((isFamilyColoring_def _ _ _).mp hc).1,
          fun G₁ hG₁ ⟨F, hF, ⟨ψ⟩⟩ hbi ↦ ?_⟩⟩
      obtain ⟨G, θ, hGsub, hcompat⟩ := htrans G₁ hG₁
      exact ((isFamilyColoring_def _ _ _).mp hc).2 hGsub ⟨F, hF, ⟨θ.symm.trans ψ⟩⟩
        ((Iso.isBicolored_iff θ hcompat).mp hbi)
    exact (familyChromaticNumber_le hk₁).trans
      (hUdeg ▸ familyChromaticNumber_le_maxFamilyChromaticNumber hr hℱ hUsub)

/-- For `2 ≤ r` and any subhypergraph `H ⊆ completeUniform r n` with `H.maxDegree ≤ d`,
`starChromaticNumber H ≤ maxStarChromaticNumber r d`. -/
theorem starChromaticNumber_le_maxStarChromaticNumber_of_maxDegree_le {r n d : ℕ}
    {H : Hypergraph (Fin n)} (hr : 2 ≤ r) (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    starChromaticNumber H ≤ maxStarChromaticNumber r d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : H.maxDegree = 0 := by omega
    exact h0 ▸ starChromaticNumber_le_maxStarChromaticNumber hr hsub
  · obtain ⟨n₂, U', hUsub, hUdeg, hpad⟩ := disjointUnion_padding_data hr hd hsub hdeg
    have hneU : ∃ k, IsKStarColorable U' k :=
      ⟨_, isKStarColorable_of_isSubhypergraph_completeUniform hr hUsub le_rfl⟩
    obtain ⟨c, hlt, hc⟩ :=
      (isKStarColorable_def U' _).mp (isKStarColorable_starChromaticNumber hneU)
    obtain ⟨⟨hprop, hlt₁⟩, htrans⟩ := hpad (starChromaticNumber U') c hlt
    have hk₁ : IsKStarColorable H (starChromaticNumber U') := by
      refine (isKStarColorable_def H _).mpr ⟨c ∘ Fin.castAdd n₂, hlt₁,
        (isStarColoring_def _ _).mpr ⟨hprop ((isStarColoring_def _ _).mp hc).1,
          fun G₁ hG₁ hconn hsize hbi ↦ ?_⟩⟩
      obtain ⟨G, θ, hGsub, hcompat⟩ := htrans G₁ hG₁
      obtain ⟨hs2, hfin, hVG, x, hx⟩ := isStar_iff.mp (((isStarColoring_def _ _).mp hc).2 hGsub
        (θ.isConnected_iff.mp hconn) (θ.size_eq ▸ hsize) ((Iso.isBicolored_iff θ hcompat).mp hbi))
      refine isStar_iff.mpr ⟨θ.size_eq.symm ▸ hs2, ?_, ?_, ?_⟩
      · rw [← θ.map_edgeSet] at hfin
        exact hfin.of_finite_image (fun e₁ he₁ e₂ he₂ heq ↦ by
          rw [← mapSet_symm_mapSet θ.toEquiv (G₁.subset_vertexSet_of_mem_edgeSet he₁),
            ← mapSet_symm_mapSet θ.toEquiv (G₁.subset_vertexSet_of_mem_edgeSet he₂), heq])
      · ext v; simp only [Set.mem_sUnion]; constructor
        · intro hv
          have hvG : (θ.toEquiv ⟨v, hv⟩).1 ∈ ⋃₀ E(G) := hVG ▸ (θ.toEquiv ⟨v, hv⟩).2
          obtain ⟨e', he', hve'⟩ := hvG
          rw [← θ.map_edgeSet] at he'; obtain ⟨e, he, rfl⟩ := he'
          exact ⟨e, he, (val_mem_mapSet_iff θ.toEquiv ⟨v, hv⟩).mp hve'⟩
        · rintro ⟨e, he, hve⟩; exact G₁.mem_vertexSet_of_mem_edgeSet he hve
      · obtain ⟨x', hx'map⟩ : ∃ x' : V(G₁), (θ.toEquiv x').1 = x := by
          have hxG : x ∈ V(G) := by
            obtain ⟨e₀, he₀⟩ := (Set.ncard_pos hfin).mp (by rw [← size_def]; omega)
            exact G.mem_vertexSet_of_mem_edgeSet he₀ (Set.mem_iInter₂.mp hx e₀ he₀)
          exact ⟨θ.toEquiv.symm ⟨x, hxG⟩,
            congrArg Subtype.val (θ.toEquiv.apply_symm_apply ⟨x, hxG⟩)⟩
        refine ⟨x'.1, Set.mem_iInter₂.mpr fun e he ↦ ?_⟩
        have hxe := Set.mem_iInter₂.mp hx (mapSet θ.toEquiv e)
          (θ.map_edgeSet ▸ Set.mem_image_of_mem _ he)
        rw [← hx'map] at hxe
        exact (val_mem_mapSet_iff θ.toEquiv x').mp hxe
    exact (starChromaticNumber_le hk₁).trans
      (hUdeg ▸ starChromaticNumber_le_maxStarChromaticNumber hr hUsub)

/-- For `2 ≤ r` and any subhypergraph `H ⊆ completeUniform r n` with `H.maxDegree ≤ d`,
`acyclicChromaticNumber H ≤ maxAcyclicChromaticNumber r d`. -/
theorem acyclicChromaticNumber_le_maxAcyclicChromaticNumber_of_maxDegree_le {r n d : ℕ}
    {H : Hypergraph (Fin n)} (hr : 2 ≤ r) (hsub : H.IsSubhypergraph (completeUniform r n))
    (hdeg : H.maxDegree ≤ d) :
    acyclicChromaticNumber H ≤ maxAcyclicChromaticNumber r d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : H.maxDegree = 0 := by omega
    exact h0 ▸ acyclicChromaticNumber_le_maxAcyclicChromaticNumber hr hsub
  · obtain ⟨n₂, U', hUsub, hUdeg, hpad⟩ := disjointUnion_padding_data hr hd hsub hdeg
    have hneU : ∃ k, IsKAcyclicColorable U' k :=
      ⟨_, isKAcyclicColorable_of_isSubhypergraph_completeUniform hr hUsub le_rfl⟩
    obtain ⟨c, hlt, hc⟩ :=
      (isKAcyclicColorable_def U' _).mp (isKAcyclicColorable_acyclicChromaticNumber hneU)
    obtain ⟨⟨hprop, hlt₁⟩, htrans⟩ := hpad (acyclicChromaticNumber U') c hlt
    have hk₁ : IsKAcyclicColorable H (acyclicChromaticNumber U') := by
      refine (isKAcyclicColorable_def H _).mpr ⟨c ∘ Fin.castAdd n₂, hlt₁,
        (isAcyclicColoring_def _ _).mpr ⟨hprop ((isAcyclicColoring_def _ _).mp hc).1,
          fun G₁ k hG₁ hk hcyc hbi ↦ ?_⟩⟩
      obtain ⟨G, θ, hGsub, hcompat⟩ := htrans G₁ hG₁
      exact ((isAcyclicColoring_def _ _).mp hc).2 hGsub hk (iso_isCycleOfLength θ hcyc)
        ((Iso.isBicolored_iff θ hcompat).mp hbi)
    exact (acyclicChromaticNumber_le hk₁).trans
      (hUdeg ▸ acyclicChromaticNumber_le_maxAcyclicChromaticNumber hr hUsub)

end BoundednessAttainmentAndLowerBound

end Papers.arxiv_2607_06082
