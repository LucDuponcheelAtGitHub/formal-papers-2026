module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.RingTheory.GradedResolution.BettiSplitting
import PaperLib.RingTheory.GradedResolution.DisjointSum
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import Papers.arxiv_2607_04231.CoverSymbolicPowers

/-!
# Castelnuovo–Mumford Regularity and Cover Ideal Powers of Forests

This module formalizes two foundational theorems for edge ideals and vertex cover ideals of forests
used in Hang–Tam–Vu (*Ordered alternating paths and the depth of symbolic powers of cover ideals of
graphs*, `arXiv:2607.04231v1`), proved in Lean with standard Lean axioms (building on the cover
ideal symbolic power decomposition in `Papers.arxiv_2607_04231.CoverSymbolicPowers`):

1. **Zheng's regularity theorem for forests**: for any finite acyclic graph (forest) `H` over a
   field `k`, `polyReg (S / H.edgeIdeal k) = ν(H)` and (when `H.edgeSet.Nonempty`)
   `polyReg (H.edgeIdeal k) = 1 + ν(H)`, where `ν(H) = inducedMatchingNumber H`.
2. **Herzog–Hibi–Trung theorem for forests**: for any finite forest `T` over an integral domain
   `k` and every `t : ℕ`, `(T.coverIdeal k).minimalSymbolicPow t = (T.coverIdeal k) ^ t`.

## Main declarations

* `Papers.arxiv_2607_04231.inducedMatchingNumber`,
  `Papers.arxiv_2607_04231.inducedMatchingNumber_def`,
  `Papers.arxiv_2607_04231.card_le_inducedMatchingNumber`,
  `Papers.arxiv_2607_04231.inducedMatchingNumber_le_iff`,
  `Papers.arxiv_2607_04231.exists_isInducedMatching_card_eq_inducedMatchingNumber`,
  `Papers.arxiv_2607_04231.inducedMatchingNumber_bot`,
  `Papers.arxiv_2607_04231.inducedMatchingNumber_edge_eq_one`.
* `Papers.arxiv_2607_04231.isMonomialIdeal_edgeIdeal`,
  `Papers.arxiv_2607_04231.isHomogeneous_edgeIdeal`,
  `Papers.arxiv_2607_04231.polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic`,
  `Papers.arxiv_2607_04231.polyReg_ofIdealObj_edgeIdeal_of_isAcyclic`.
* `Papers.arxiv_2607_04231.coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic`.
* `Papers.arxiv_2607_04231.inducedMatchingNumber_pathGraph_four`,
  `Papers.arxiv_2607_04231.polyReg_quotientIdealObj_edgeIdeal_pathGraph_four`,
  `Papers.arxiv_2607_04231.polyReg_ofIdealObj_edgeIdeal_pathGraph_four`,
  `Papers.arxiv_2607_04231.inducedMatchingNumber_pathGraph_five`,
  `Papers.arxiv_2607_04231.polyReg_quotientIdealObj_edgeIdeal_pathGraph_five`,
  `Papers.arxiv_2607_04231.polyReg_ofIdealObj_edgeIdeal_pathGraph_five`,
  `Papers.arxiv_2607_04231.coverIdeal_minimalSymbolicPow_pathGraph_four`,
  `Papers.arxiv_2607_04231.coverIdeal_minimalSymbolicPow_sq_ne_pow_completeGraph_three`.

## Source correspondence

Formalizes the cited external forest theorems required by Hang–Tam–Vu (`arXiv:2607.04231v1`,
Section 2.5):
- Zheng's theorem (`reg(I(H)) = 1 + ν(H)` for forests `H`, cited from Zheng 2004, Theorem 2.18):
  `polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic`, `polyReg_ofIdealObj_edgeIdeal_of_isAcyclic`.
- Herzog–Hibi–Trung theorem (`J(T)^{(t)} = J(T)^t` for forests `T`, cited from
  Herzog–Hibi–Trung 2007, Theorem 5.1):
  `coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04231

open scoped BigOperators DirectSum

private lemma support_monomial_one {V R : Type*} [CommSemiring R] [Nontrivial R] (α : V →₀ ℕ) :
    (MvPolynomial.monomial α (1 : R)).support = {α} := by
  classical
  rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]

private lemma finsupp_finset_sum_apply {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (w : V) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-! ### 2. Induced matching number and combinatorial leaf reduction -/

section InducedMatchingNumber

/-- The **induced matching number** `ν(G)` of a finite simple graph `G`, defined as the maximum
cardinality of an induced matching `M : Finset (Sym2 V)` of `G`. -/
@[expose] noncomputable def inducedMatchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun M : Finset (Sym2 V) ↦
    G.IsInducedMatching (M : Set (Sym2 V)))
  (Finset.univ.filter fun M : Finset (Sym2 V) ↦
    G.IsInducedMatching (M : Set (Sym2 V))).sup Finset.card

/-- Definitional expansion of `inducedMatchingNumber`. -/
theorem inducedMatchingNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    inducedMatchingNumber G =
      let _ := Classical.decEq V
      let _ := Classical.decPred (fun M : Finset (Sym2 V) ↦
        G.IsInducedMatching (M : Set (Sym2 V)))
      (Finset.univ.filter fun M : Finset (Sym2 V) ↦
        G.IsInducedMatching (M : Set (Sym2 V))).sup Finset.card :=
  rfl

/-- Every finite induced matching of `G` has cardinality at most `inducedMatchingNumber G`. -/
theorem card_le_inducedMatchingNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    M.card ≤ inducedMatchingNumber G := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun N : Finset (Sym2 V) ↦
    G.IsInducedMatching (N : Set (Sym2 V))) := Classical.decPred _
  change M.card ≤ (Finset.univ.filter _).sup Finset.card
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)

/-- Upper bound characterization: `inducedMatchingNumber G ≤ n` iff every finite induced matching
of `G` has cardinality at most `n`. -/
theorem inducedMatchingNumber_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} :
    inducedMatchingNumber G ≤ n ↔
      ∀ M : Finset (Sym2 V), G.IsInducedMatching (M : Set (Sym2 V)) → M.card ≤ n := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun N : Finset (Sym2 V) ↦
    G.IsInducedMatching (N : Set (Sym2 V))) := Classical.decPred _
  change (Finset.univ.filter _).sup Finset.card ≤ n ↔ _
  rw [Finset.sup_le_iff]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every finite graph `G` admits an induced matching attaining `inducedMatchingNumber G`. -/
theorem exists_isInducedMatching_card_eq_inducedMatchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V),
      G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = inducedMatchingNumber G := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun N : Finset (Sym2 V) ↦
    G.IsInducedMatching (N : Set (Sym2 V))) := Classical.decPred _
  have hne : (Finset.univ.filter fun N : Finset (Sym2 V) ↦
      G.IsInducedMatching (N : Set (Sym2 V))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨M, (Finset.mem_filter.mp hM_mem).2, hM_eq.symm⟩

/-- The induced matching number of the empty graph `⊥` is `0`. -/
@[simp]
theorem inducedMatchingNumber_bot {V : Type*} [Fintype V] :
    inducedMatchingNumber (⊥ : SimpleGraph V) = 0 := by
  refine le_antisymm (inducedMatchingNumber_le_iff.mpr fun M hM ↦ ?_) (Nat.zero_le _)
  have hsub : (M : Set (Sym2 V)) = ∅ := Set.subset_empty_iff.mp (by
    simpa only [SimpleGraph.edgeSet_bot] using hM.subset_edgeSet)
  rw [Finset.coe_eq_empty.mp hsub, Finset.card_empty]

/-- If `G.edgeSet.Nonempty`, then `1 ≤ inducedMatchingNumber G`. -/
theorem one_le_inducedMatchingNumber_of_edgeSet_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hedge : G.edgeSet.Nonempty) :
    1 ≤ inducedMatchingNumber G := by
  obtain ⟨e, he⟩ := hedge
  simpa using card_le_inducedMatchingNumber (M := {e})
    (by simpa [SimpleGraph.isInducedMatching_singleton_iff] using he)

/-- A single-edge graph `SimpleGraph.fromEdgeSet {s(u, v)}` (`u ≠ v`) has induced matching number
`1`. -/
theorem inducedMatchingNumber_edge_eq_one {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    inducedMatchingNumber (SimpleGraph.fromEdgeSet {s(u, v)}) = 1 := by
  classical
  refine le_antisymm (inducedMatchingNumber_le_iff.mpr fun M hM ↦ ?_) ?_
  · have hsub : M ⊆ {s(u, v)} := fun e he ↦ by
      have he' := hM.subset_edgeSet (Finset.mem_coe.mpr he)
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff] at he'
      exact Finset.mem_singleton.mpr he'.1
    exact (Finset.card_le_card hsub).trans (by simp)
  · apply one_le_inducedMatchingNumber_of_edgeSet_nonempty
    refine ⟨s(u, v), ?_⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, huv⟩

private lemma exists_leaf_of_isAcyclic {V : Type*} [Finite V]
    {H : SimpleGraph V} (hacyc : H.IsAcyclic) (hedge : H.edgeSet.Nonempty) :
    ∃ u v : V, H.Adj u v ∧ ∀ w : V, H.Adj u w → w = v := by
  classical
  obtain ⟨e, he⟩ := hedge
  induction e using Sym2.ind with
  | _ x y =>
      have hxy : H.Adj x y := he
      let c := H.connectedComponentMk x
      have : Fintype c := Fintype.ofFinite c
      have hyc : y ∈ c := SimpleGraph.ConnectedComponent.sound hxy.reachable.symm
      have : Nontrivial c := ⟨⟨⟨x, rfl⟩, ⟨y, hyc⟩, fun h ↦ hxy.ne (congrArg Subtype.val h)⟩⟩
      obtain ⟨u, hu⟩ := (hacyc.isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
      obtain ⟨v, huv_c, hv_uniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := c.toSimpleGraph)).mp hu
      refine ⟨u.1, v.1, huv_c, fun w huw ↦ ?_⟩
      have hwc : w ∈ c := (u.2.symm ▸ SimpleGraph.ConnectedComponent.sound huw.reachable.symm :
        H.connectedComponentMk w = c)
      exact congrArg Subtype.val (hv_uniq ⟨w, hwc⟩ huw)

private lemma deleteEdges_leaf_ncard_lt {V : Type*} [Finite V]
    {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) :
    (H.deleteEdges {s(u, v)}).edgeSet.ncard < H.edgeSet.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
    (Set.toFinite _)
  · induction e using Sym2.ind with | _ a b => exact H.deleteEdges_le {s(u, v)} he
  · have he_mem : s(u, v) ∈ (H.deleteEdges {s(u, v)}).edgeSet := heq ▸ huv
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at he_mem
    exact he_mem.2 rfl

private lemma leaf_deleteEdges_ne_left {V : Type*} {H : SimpleGraph V} {u v a b : V}
    (hleaf : ∀ w : V, H.Adj u w → w = v) (hab : (H.deleteEdges {s(u, v)}).Adj a b) :
    a ≠ u := by
  rintro rfl
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
  have hb : b = v := hleaf b hab.1; subst hb; exact hab.2 rfl

private def removeClosedNeighbor {V : Type*} (H : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ a ≠ v ∧ b ≠ v ∧ ¬ H.Adj a v ∧ ¬ H.Adj b v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun a ha ↦ H.loopless.irrefl a ha.1⟩

private lemma removeClosedNeighbor_le {V : Type*} (H : SimpleGraph V) (v : V) :
    removeClosedNeighbor H v ≤ H := fun _ _ h ↦ h.1

private lemma removeClosedNeighbor_le_deleteEdges {V : Type*} (H : SimpleGraph V) (u v : V) :
    removeClosedNeighbor H v ≤ H.deleteEdges {s(u, v)} := by
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hab.1, fun heq ↦ ?_⟩
  rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right u v) with rfl | rfl
  · exact hab.2.1 rfl
  · exact hab.2.2.1 rfl

private lemma isInducedMatching_mono_subset_edgeSet {V : Type*} {G H : SimpleGraph V}
    (hle : G ≤ H) {M : Set (Sym2 V)} (hsub : M ⊆ G.edgeSet) (hH : H.IsInducedMatching M) :
    G.IsInducedMatching M :=
  ⟨hsub, fun _ he₁ _ he₂ hne _ hu _ hv ↦
    ⟨(hH.2 he₁ he₂ hne hu hv).1, fun hadj ↦ (hH.2 he₁ he₂ hne hu hv).2 (hle hadj)⟩⟩

private lemma inducedMatchingNumber_leaf_eq {V : Type*} [Fintype V]
    {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) (hleaf : ∀ w : V, H.Adj u w → w = v) :
    inducedMatchingNumber H =
      max (inducedMatchingNumber (H.deleteEdges {s(u, v)}))
        (1 + inducedMatchingNumber (removeClosedNeighbor H v)) := by
  classical
  let H₁ := H.deleteEdges {s(u, v)}
  let H₂ := removeClosedNeighbor H v
  have h1_le : inducedMatchingNumber H₁ ≤ inducedMatchingNumber H := by
    refine inducedMatchingNumber_le_iff.mpr fun M hM ↦ card_le_inducedMatchingNumber ?_
    have hnot_u : ∀ e ∈ (M : Set (Sym2 V)), ∀ x ∈ e, x ≠ u := by
      intro e he x hx
      induction e using Sym2.ind with
      | _ p q =>
          have hpq : H₁.Adj p q := hM.1 s(p, q) he
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact leaf_deleteEdges_ne_left hleaf hpq
          · exact leaf_deleteEdges_ne_left hleaf hpq.symm
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne a ha b hb ↦ ?_⟩
    · induction e using Sym2.ind with
      | _ p q => exact H.deleteEdges_le {s(u, v)} (hM.1 s(p, q) he)
    · obtain ⟨hne_ab, hnadj_1⟩ := hM.2 he₁ he₂ hne ha hb
      refine ⟨hne_ab, fun hadj ↦ hnadj_1 ?_⟩
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hadj, fun heq ↦ ?_⟩
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v) with ha_eq | hb_eq
      · exact hnot_u e₁ he₁ a ha ha_eq.symm
      · exact hnot_u e₂ he₂ b hb hb_eq.symm
  have h2_le : 1 + inducedMatchingNumber H₂ ≤ inducedMatchingNumber H := by
    obtain ⟨M₂, hM₂, hM₂_card⟩ := exists_isInducedMatching_card_eq_inducedMatchingNumber H₂
    have huv_not : s(u, v) ∉ M₂ := fun hmem ↦ (hM₂.1 s(u, v) hmem).2.2.1 rfl
    have hM_ind : H.IsInducedMatching ((insert s(u, v) M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [Finset.coe_insert]
      refine ⟨fun e he ↦ (Set.mem_insert_iff.mp he).elim (fun h ↦ h ▸ huv) fun h ↦ ?_,
        fun e₁ he₁ e₂ he₂ hne a ha b hb ↦ ?_⟩
      · induction e using Sym2.ind with
        | _ p q => exact (removeClosedNeighbor_le H v) (hM₂.1 s(p, q) h)
      · have hH₂_vert : ∀ e ∈ M₂, ∀ x ∈ e, x ≠ v ∧ x ≠ u ∧ ¬ H.Adj x v ∧ ¬ H.Adj u x := by
          intro e he x hx
          induction e using Sym2.ind with
          | _ p q =>
              have hpq : H₂.Adj p q := hM₂.1 s(p, q) he
              rcases Sym2.mem_iff.mp hx with hxp | hxq
              · rw [hxp]; exact ⟨hpq.2.1, fun h ↦ hpq.2.2.1 (hleaf q (h ▸ hpq.1)),
                  hpq.2.2.2.1, fun hux ↦ hpq.2.1 (hleaf p hux)⟩
              · rw [hxq]; exact ⟨hpq.2.2.1, fun h ↦ hpq.2.1 (hleaf p (h ▸ hpq.1.symm)),
                  hpq.2.2.2.2, fun hux ↦ hpq.2.2.1 (hleaf q hux)⟩
        rcases Set.mem_insert_iff.mp he₁ with rfl | he₁' <;>
          rcases Set.mem_insert_iff.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · obtain ⟨hbv, hbu, hnbv, hnub⟩ := hH₂_vert e₂ he₂' b hb
          rcases Sym2.mem_iff.mp ha with rfl | rfl
          · exact ⟨hbu.symm, hnub⟩
          · exact ⟨hbv.symm, fun hvb ↦ hnbv hvb.symm⟩
        · obtain ⟨hav, hau, hnav, hnua⟩ := hH₂_vert e₁ he₁' a ha
          rcases Sym2.mem_iff.mp hb with rfl | rfl
          · exact ⟨hau, fun hau' ↦ hnua hau'.symm⟩
          · exact ⟨hav, hnav⟩
        · obtain ⟨hne_ab, hnadj_2⟩ := hM₂.2 he₁' he₂' hne ha hb
          obtain ⟨hav, _, hnav, _⟩ := hH₂_vert e₁ he₁' a ha
          obtain ⟨hbv, _, hnbv, _⟩ := hH₂_vert e₂ he₂' b hb
          exact ⟨hne_ab, fun hadj ↦ hnadj_2 ⟨hadj, hav, hbv, hnav, hnbv⟩⟩
    have hcard := card_le_inducedMatchingNumber hM_ind
    rw [Finset.card_insert_of_notMem huv_not, hM₂_card] at hcard; omega
  refine le_antisymm ?_ (max_le h1_le h2_le)
  obtain ⟨M, hM, hM_card⟩ := exists_isInducedMatching_card_eq_inducedMatchingNumber H
  rw [← hM_card]
  by_cases huv_mem : s(u, v) ∈ M
  · refine le_max_of_le_right ?_
    let M₂ := M.erase s(u, v)
    have hM₂_sub : (M₂ : Set (Sym2 V)) ⊆ H₂.edgeSet := fun e he ↦ by
      have heM : e ∈ M := (Finset.mem_erase.mp (Finset.mem_coe.mp he)).2
      have he_ne : e ≠ s(u, v) := (Finset.mem_erase.mp (Finset.mem_coe.mp he)).1
      induction e using Sym2.ind with
      | _ a b =>
          have ha_prop := hM.2 (Finset.mem_coe.mpr heM) (Finset.mem_coe.mpr huv_mem)
            he_ne (Sym2.mem_mk_left a b) (Sym2.mem_mk_right u v)
          have hb_prop := hM.2 (Finset.mem_coe.mpr heM) (Finset.mem_coe.mpr huv_mem)
            he_ne (Sym2.mem_mk_right a b) (Sym2.mem_mk_right u v)
          exact ⟨hM.1 s(a, b) heM, ha_prop.1, hb_prop.1, ha_prop.2, hb_prop.2⟩
    have hM₂_ind : H₂.IsInducedMatching (M₂ : Set (Sym2 V)) :=
      isInducedMatching_mono_subset_edgeSet (removeClosedNeighbor_le H v) hM₂_sub
        (hM.mono_subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have hcard_le : M₂.card ≤ inducedMatchingNumber H₂ := card_le_inducedMatchingNumber hM₂_ind
    have hcard_eq : M.card = 1 + M₂.card := by
      dsimp only [M₂]; have := Finset.card_erase_add_one huv_mem; omega
    exact hcard_eq ▸ Nat.add_le_add_left hcard_le 1
  · refine le_max_of_le_left (card_le_inducedMatchingNumber ?_)
    refine isInducedMatching_mono_subset_edgeSet (H.deleteEdges_le {s(u, v)}) (fun e he ↦ ?_) hM
    induction e using Sym2.ind with
    | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hM.1 s(a, b) he, fun heq ↦ huv_mem (heq ▸ Finset.mem_coe.mp he)⟩

end InducedMatchingNumber

/-! ### 3. Zheng's regularity theorem for forests -/

section ZhengForestRegularity

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- For every simple graph `G` and commutative semiring `k`, `G.edgeIdeal k` is a monomial
ideal. -/
theorem isMonomialIdeal_edgeIdeal {V : Type*} (k : Type*) [CommSemiring k] (G : SimpleGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal k) := by
  rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k]
  exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k G.indepLowerSet

/-- For every simple graph `G` and commutative ring `k`, `G.edgeIdeal k` is homogeneous for
`TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_edgeIdeal {V : Type*} (k : Type*) [CommRing k] (G : SimpleGraph V) :
    (G.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_edgeIdeal k G)

private noncomputable def quotientIdealObjEqToIso {V k : Type u} [Field k]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (heq : I₁ = I₂) :
    TauCeti.quotientIdealObj V k I₁ h₁ ≅ TauCeti.quotientIdealObj V k I₂ h₂ := by
  subst heq; exact CategoryTheory.eqToIso rfl

private noncomputable def ofIdealObjEqToIso {V k : Type u} [Field k]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (heq : I₁ = I₂) :
    TauCeti.ofIdealObj V k I₁ h₁ ≅ TauCeti.ofIdealObj V k I₂ h₂ := by
  subst heq; exact CategoryTheory.eqToIso rfl

private lemma edgeIdeal_eq_span_monomial {V k : Type*} [CommSemiring k] (G : SimpleGraph V) :
    G.edgeIdeal k =
      Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
        {β : V →₀ ℕ | ∃ a b : V, G.Adj a b ∧ β = Finsupp.single a 1 + Finsupp.single b 1}) := by
  rw [SimpleGraph.edgeIdeal_def]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨a, b, hab, hp⟩ ↦ ⟨_, ⟨a, b, hab, rfl⟩, hp ▸ ?_⟩,
    fun ⟨_, ⟨a, b, hab, rfl⟩, hp⟩ ↦ ⟨a, b, hab, hp ▸ ?_⟩⟩ <;>
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma mem_edgeIdeal_monomial_iff {V k : Type*} [CommSemiring k] [Nontrivial k]
    (G : SimpleGraph V) (δ : V →₀ ℕ) :
    MvPolynomial.monomial δ (1 : k) ∈ G.edgeIdeal k ↔
      ∃ a b : V, G.Adj a b ∧ 1 ≤ δ a ∧ 1 ≤ δ b := by
  classical
  rw [edgeIdeal_eq_span_monomial G, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h
    obtain ⟨_, ⟨a, b, hab, rfl⟩, hle⟩ :=
      h δ (by rw [support_monomial_one]; exact Finset.mem_singleton_self _)
    refine ⟨a, b, hab, ?_, ?_⟩
    · have ha := hle a
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.ne,
        add_zero] at ha
      exact ha
    · have hb := hle b
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hab.ne.symm, Finsupp.single_eq_same,
        zero_add] at hb
      exact hb
  · rintro ⟨a, b, hab, ha, hb⟩ m hm
    have hm' : m = δ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm'
    refine ⟨Finsupp.single a 1 + Finsupp.single b 1, ⟨a, b, hab, rfl⟩, fun w ↦ ?_⟩
    rw [Finsupp.add_apply]
    by_cases hwa : w = a <;> by_cases hwb : w = b
    · exact absurd (hwa.symm.trans hwb) hab.ne
    · subst hwa; simp [hwb, ha]
    · subst hwb; simp [hwa, hb]
    · simp [hwa, hwb]

private def complSumEquiv {V : Type*} (S : Set V) [DecidablePred (· ∈ S)] :
    {x : V // x ∈ S} ⊕ {x : V // x ∉ S} ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  left_inv
    | Sum.inl ⟨_, hx⟩ => by simp [hx]
    | Sum.inr ⟨_, hx⟩ => by simp [hx]
  right_inv x := by by_cases hx : x ∈ S <;> simp [hx]

private lemma map_rename_complSumEquiv_inr {V k : Type*} [CommSemiring k] (S : Set V)
    [DecidablePred (· ∈ S)] (I' : Ideal (MvPolynomial {x : V // x ∉ S} k)) :
    Ideal.map (MvPolynomial.rename (complSumEquiv S)).toRingHom
        (Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I') =
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' := by
  rw [Ideal.map_map]; congr 1
  exact MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun x ↦ by simp [complSumEquiv])

private theorem polyReg_quotientIdealObj_bot {V k : Type u} [Field k] [Finite V]
    (hbot : (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k ⊥ hbot) = 0 := by
  let e := RingEquiv.quotientBot (MvPolynomial V k)
  let iso : TauCeti.quotientIdealObj V k ⊥ hbot ≅
      TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V k) :=
    TauCeti.GradedModuleCat.isoMk
      { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
        right_inv := e.apply_symm_apply, map_add' := e.map_add,
        map_smul' := fun r x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
          exact map_mul e (Ideal.Quotient.mk ⊥ r) (Ideal.Quotient.mk ⊥ a) } fun p x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
      change Ideal.Quotient.mk ⊥ a ∈ (TauCeti.quotientIdealObj V k ⊥ hbot).grading.piece p ↔
        a ∈ (TauCeti.GradedModuleCat.regular
          (𝒜 := TauCeti.mvPolynomialGrade V k)).grading.piece p
      rw [TauCeti.mem_quotientIdealGrading_piece_iff, TauCeti.InternalGrading.ofDecomposition_piece]
      exact ⟨fun ⟨b, hb, hmk⟩ ↦ (sub_eq_zero.mp (Ideal.Quotient.eq.mp hmk)) ▸ hb,
        fun ha ↦ ⟨a, ha, rfl⟩⟩
  rw [TauCeti.polyReg_of_iso iso, TauCeti.polyReg_regular]

private theorem polyReg_mvPolynomialResidueObj_aux {k : Type u} [Field k] :
    ∀ (n : ℕ) {W : Type u} [Fintype W], Fintype.card W = n →
      TauCeti.polyReg (TauCeti.mvPolynomialResidueObj W k) = 0
  | 0, W, _, hn => by
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      have hbot : TauCeti.idealOfVars W k = ⊥ := by
        change MvPolynomial.idealOfVars W k = ⊥
        rw [MvPolynomial.idealOfVars, Set.range_eq_empty, Ideal.span_empty]
      have hbot_hom : (⊥ : Ideal (MvPolynomial W k)).IsHomogeneous
          (TauCeti.mvPolynomialGrade W k) := fun _ _ hx ↦ by
        rw [Submodule.mem_bot] at hx; subst hx; simp
      rw [TauCeti.polyReg_of_iso (quotientIdealObjEqToIso _ hbot_hom hbot)]
      exact polyReg_quotientIdealObj_bot _
  | n + 1, W, _, hn => by
      let _ := Classical.decEq W
      obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      let W' := {u : W // u ≠ w}
      have hcard' : Fintype.card W' = n := by
        have h := Fintype.card_subtype_compl (fun u : W ↦ u = w)
        simp only [Fintype.card_subtype_eq] at h
        have hcongr : Fintype.card W' = Fintype.card {u : W // ¬ (u = w)} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      have hmap : TauCeti.idealOfVars W k =
          Ideal.map (MvPolynomial.rename (Subtype.val : W' → W)).toRingHom
            (TauCeti.idealOfVars W' k) ⊔ Ideal.span {(MvPolynomial.X w : MvPolynomial W k)} := by
        change MvPolynomial.idealOfVars W k =
          Ideal.map (MvPolynomial.rename (Subtype.val : W' → W)).toRingHom
            (MvPolynomial.idealOfVars W' k) ⊔ Ideal.span {MvPolynomial.X w}
        rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span, ← Ideal.span_union]
        congr 1; ext p
        simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, rfl⟩
          by_cases hxw : x = w
          · exact Or.inr (hxw ▸ rfl)
          · exact Or.inl ⟨MvPolynomial.X ⟨x, hxw⟩, ⟨⟨x, hxw⟩, rfl⟩, by simp⟩
        · rintro (⟨_, ⟨u, rfl⟩, rfl⟩ | rfl)
          · exact ⟨u.1, by simp⟩
          · exact ⟨w, rfl⟩
      have hstep := TauCeti.polyReg_quotientIdealObj_rename_subtype_val_sup_X w
        (TauCeti.idealOfVars W' k) (TauCeti.isHomogeneous_idealOfVars W' k)
      have hiso := quotientIdealObjEqToIso (TauCeti.isHomogeneous_idealOfVars W k)
        ((TauCeti.isHomogeneous_map_rename Subtype.val
            (TauCeti.isHomogeneous_idealOfVars W' k)).sup
          (TauCeti.isHomogeneous_span_X w)) hmap
      rw [TauCeti.polyReg_of_iso hiso, hstep]
      exact polyReg_mvPolynomialResidueObj_aux n hcard'

private theorem polyReg_quotientIdealObj_coordVarIdeal_sup_map_subtype_val
    {V k : Type u} [Field k] [Finite V] (S : Set V)
    (I' : Ideal (MvPolynomial {x : V // x ∉ S} k))
    (hI' : I'.IsHomogeneous (TauCeti.mvPolynomialGrade {x : V // x ∉ S} k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k
        (MvPolynomial.coordVarIdeal k S ⊔
          Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        ((TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
            (MvPolynomial.isMonomialIdeal_coordVarIdeal k S)).sup
          (TauCeti.isHomogeneous_map_rename Subtype.val hI'))) =
      TauCeti.polyReg (TauCeti.quotientIdealObj {x : V // x ∉ S} k I' hI') := by
  classical
  let V₁ : Type u := {x : V // x ∈ S}
  let V₂ : Type u := {x : V // x ∉ S}
  let e : V₁ ⊕ V₂ ≃ V := complSumEquiv S
  have hmap_inl : Ideal.map (MvPolynomial.rename e).toRingHom
      (Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
        (TauCeti.idealOfVars V₁ k)) = MvPolynomial.coordVarIdeal k S := by
    change Ideal.map _ (Ideal.map _ (MvPolynomial.idealOfVars V₁ k)) = _
    rw [Ideal.map_map, MvPolynomial.idealOfVars, Ideal.map_span, MvPolynomial.coordVarIdeal_def]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_range, RingHom.coe_comp, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [e, complSumEquiv]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨MvPolynomial.X ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, by simp [e, complSumEquiv]⟩
  have hmap : MvPolynomial.coordVarIdeal k S ⊔
        Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I' =
      Ideal.map (MvPolynomial.rename e).toRingHom
        (Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
            (TauCeti.idealOfVars V₁ k) ⊔
          Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom I') := by
    rw [Ideal.map_sup, hmap_inl, map_rename_complSumEquiv_inr S I']
  have hhom_sum := (TauCeti.isHomogeneous_map_rename Sum.inl
      (TauCeti.isHomogeneous_idealOfVars V₁ k)).sup (TauCeti.isHomogeneous_map_rename Sum.inr hI')
  have hiso := quotientIdealObjEqToIso
    ((TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_coordVarIdeal k S)).sup
      (TauCeti.isHomogeneous_map_rename Subtype.val hI'))
    (TauCeti.isHomogeneous_map_rename e hhom_sum) hmap
  rw [TauCeti.polyReg_of_iso hiso,
    TauCeti.polyReg_quotientIdealObj_renameEquiv (k := k) e _ hhom_sum,
    TauCeti.polyReg_quotientIdealObj_disjointSum (TauCeti.idealOfVars V₁ k)
      (TauCeti.isHomogeneous_idealOfVars V₁ k) I' hI']
  have : Fintype V₁ := Fintype.ofFinite V₁
  rw [polyReg_mvPolynomialResidueObj_aux (Fintype.card V₁) rfl, zero_add]

private theorem polyReg_quotientIdealObj_map_subtype_val
    {V k : Type u} [Field k] [Finite V] (S : Set V)
    (I' : Ideal (MvPolynomial {x : V // x ∉ S} k))
    (hI' : I'.IsHomogeneous (TauCeti.mvPolynomialGrade {x : V // x ∉ S} k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I')
        (TauCeti.isHomogeneous_map_rename Subtype.val hI')) =
      TauCeti.polyReg (TauCeti.quotientIdealObj {x : V // x ∉ S} k I' hI') := by
  classical
  let V₁ : Type u := {x : V // x ∈ S}
  let V₂ : Type u := {x : V // x ∉ S}
  let e : V₁ ⊕ V₂ ≃ V := complSumEquiv S
  have hiso := quotientIdealObjEqToIso (TauCeti.isHomogeneous_map_rename Subtype.val hI')
    (TauCeti.isHomogeneous_map_rename e (TauCeti.isHomogeneous_map_rename Sum.inr hI'))
    (map_rename_complSumEquiv_inr S I').symm
  have hbot : (⊥ : Ideal (MvPolynomial V₁ k)).IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k) :=
    fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx; subst hx; simp
  have hiso2 := quotientIdealObjEqToIso (TauCeti.isHomogeneous_map_rename Sum.inr hI')
    ((TauCeti.isHomogeneous_map_rename Sum.inl hbot).sup
      (TauCeti.isHomogeneous_map_rename Sum.inr hI')) (by simp)
  rw [TauCeti.polyReg_of_iso hiso,
    TauCeti.polyReg_quotientIdealObj_renameEquiv e _ (TauCeti.isHomogeneous_map_rename Sum.inr hI'),
    TauCeti.polyReg_of_iso hiso2,
    TauCeti.polyReg_quotientIdealObj_disjointSum ⊥ hbot I' hI',
    polyReg_quotientIdealObj_bot, zero_add]

private lemma leaf_neighbor_mem_S {V : Type*} {H : SimpleGraph V} {u v x : V}
    (huv : H.Adj u v) (hxu : x ≠ u) (hxv : H.Adj x v) :
    x ∈ (H.deleteEdges {s(u, v)}).neighborSet v := by
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hxv.symm, fun heq ↦ ?_⟩
  rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v) with rfl | rfl
  · exact huv.ne rfl
  · exact hxu rfl

private lemma leaf_edgeIdeal_inf_eq {V k : Type*} [Field k]
    {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) (hleaf : ∀ w : V, H.Adj u w → w = v) :
    let H₁ := H.deleteEdges {s(u, v)}
    let H₂ := removeClosedNeighbor H v
    let α : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    let J : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.monomial α (1 : k)}
    let K : Ideal (MvPolynomial V k) := H₁.edgeIdeal k
    let L : Ideal (MvPolynomial V k) :=
      MvPolynomial.coordVarIdeal k (H₁.neighborSet v) ⊔ H₂.edgeIdeal k
    J ⊓ K = J * L := by
  classical
  intro H₁ H₂ α J K L
  have hJ_mon : MvPolynomial.IsMonomialIdeal J := by
    have hsp : J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' {α}) := by
      simp [J, Set.image_singleton]
    exact hsp ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) {α}
  have hK_mon := isMonomialIdeal_edgeIdeal k H₁
  have hL_mon : MvPolynomial.IsMonomialIdeal L :=
    (MvPolynomial.isMonomialIdeal_coordVarIdeal k _).sup (isMonomialIdeal_edgeIdeal k H₂)
  refine ((hJ_mon.inf hK_mon).ext_iff (hJ_mon.mul hL_mon)).mpr fun γ ↦ ?_
  rw [Submodule.mem_inf, ← MvPolynomial.mem_monomialUpperSet_iff,
    ← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
    hJ_mon.mem_monomialUpperSet_mul_iff hL_mon]
  have hmemJ : ∀ δ : V →₀ ℕ, δ ∈ MvPolynomial.monomialUpperSet J ↔ α ≤ δ := fun δ ↦ by
    change MvPolynomial.monomial δ (1 : k) ∈ Ideal.span {MvPolynomial.monomial α (1 : k)} ↔ _
    rw [← Set.image_singleton (f := fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)),
      MvPolynomial.mem_ideal_span_monomial_image]
    exact ⟨fun h ↦ let ⟨β, hβ, hle⟩ := h δ (by rw [support_monomial_one]; simp)
        (Set.mem_singleton_iff.mp hβ) ▸ hle,
      fun hδ m hm ↦ ⟨α, Set.mem_singleton α,
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ hδ⟩⟩
  have hmemK : ∀ δ : V →₀ ℕ, δ ∈ MvPolynomial.monomialUpperSet K ↔
      ∃ a b : V, H₁.Adj a b ∧ 1 ≤ δ a ∧ 1 ≤ δ b := fun δ ↦ mem_edgeIdeal_monomial_iff H₁ δ
  have hmemL : ∀ δ : V →₀ ℕ, δ ∈ MvPolynomial.monomialUpperSet L ↔
      (∃ w ∈ H₁.neighborSet v, 1 ≤ δ w) ∨ ∃ a b : V, H₂.Adj a b ∧ 1 ≤ δ a ∧ 1 ≤ δ b := fun δ ↦ by
    rw [MvPolynomial.mem_monomialUpperSet_iff]
    change MvPolynomial.monomial δ (1 : k) ∈
      MvPolynomial.coordVarIdeal k (H₁.neighborSet v) ⊔ H₂.edgeIdeal k ↔ _
    rw [(MvPolynomial.isMonomialIdeal_coordVarIdeal k _).monomial_mem_sup_iff
        (isMonomialIdeal_edgeIdeal k H₂),
      MvPolynomial.mem_coordVarIdeal_iff, mem_edgeIdeal_monomial_iff]
    exact or_congr_left ⟨fun h ↦ let ⟨w, hwS, hw0⟩ := h δ (by rw [support_monomial_one]; simp)
        ⟨w, hwS, Nat.one_le_iff_ne_zero.mpr hw0⟩,
      fun ⟨w, hwS, hw1⟩ m hm ↦ ⟨w, hwS,
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ Nat.ne_of_gt hw1⟩⟩
  rw [hmemJ, hmemK]
  have add_single_le : ∀ {x : V}, x ≠ u → x ≠ v → α ≤ γ → 1 ≤ γ x →
      α + Finsupp.single x 1 ≤ γ := fun {x} hxu hxv hαγ hxγ w ↦ by
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with hwx
    · subst hwx
      dsimp only [α]
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxu,
        Finsupp.single_eq_of_ne hxv, zero_add, zero_add]
      exact hxγ
    · rw [add_zero]; exact hαγ w
  constructor
  · rintro ⟨hαγ, a, b, hab1, haγ, hbγ⟩
    have hau : a ≠ u := leaf_deleteEdges_ne_left hleaf hab1
    have hbu : b ≠ u := leaf_deleteEdges_ne_left hleaf hab1.symm
    refine ⟨α, (hmemJ α).mpr le_rfl, ?_⟩
    by_cases hav : a = v
    · exact ⟨Finsupp.single b 1, (hmemL _).mpr (Or.inl ⟨b, hav ▸ hab1, by simp⟩),
        add_single_le hbu (hav ▸ hab1.ne.symm) hαγ hbγ⟩
    · by_cases hbv : b = v
      · exact ⟨Finsupp.single a 1, (hmemL _).mpr (Or.inl ⟨a, hbv ▸ hab1.symm, by simp⟩),
          add_single_le hau (hbv ▸ hab1.ne) hαγ haγ⟩
      · by_cases ha_adj_v : H.Adj a v
        · exact ⟨Finsupp.single a 1,
            (hmemL _).mpr (Or.inl ⟨a, leaf_neighbor_mem_S huv hau ha_adj_v, by simp⟩),
            add_single_le hau hav hαγ haγ⟩
        · by_cases hb_adj_v : H.Adj b v
          · exact ⟨Finsupp.single b 1,
              (hmemL _).mpr (Or.inl ⟨b, leaf_neighbor_mem_S huv hbu hb_adj_v, by simp⟩),
              add_single_le hbu hbv hαγ hbγ⟩
          · refine ⟨Finsupp.single a 1 + Finsupp.single b 1,
              (hmemL _).mpr (Or.inr ⟨a, b, ⟨hab1.1, hav, hbv, ha_adj_v, hb_adj_v⟩,
                by simp [hab1.ne], by simp [hab1.ne.symm]⟩), fun w ↦ ?_⟩
            dsimp only [α]
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
            by_cases hwa : w = a
            · subst hwa
              simp only [Finsupp.single_eq_of_ne hau, Finsupp.single_eq_of_ne hav,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab1.ne]
              omega
            · by_cases hwb : w = b
              · subst hwb
                simp only [Finsupp.single_eq_of_ne hbu,
                  Finsupp.single_eq_of_ne hbv, Finsupp.single_eq_of_ne hab1.ne.symm,
                  Finsupp.single_eq_same]
                omega
              · simp only [Finsupp.single_eq_of_ne hwa,
                  Finsupp.single_eq_of_ne hwb, add_zero]
                exact hαγ w
  · rintro ⟨β₁, hβ₁, β₂, hβ₂, hle⟩
    rw [hmemJ] at hβ₁; rw [hmemL] at hβ₂
    have hαγ : α ≤ γ := hβ₁.trans (le_self_add.trans hle)
    have hγv : 1 ≤ γ v := by
      have := hαγ v; simp only [α, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
    refine ⟨hαγ, ?_⟩
    rcases hβ₂ with ⟨w, hwS, hwβ⟩ | ⟨a, b, hab2, haβ, hbβ⟩
    · exact ⟨v, w, hwS, hγv, hwβ.trans ((le_add_self.trans hle) w)⟩
    · exact ⟨a, b, (removeClosedNeighbor_le_deleteEdges H u v) hab2,
        haβ.trans ((le_add_self.trans hle) a), hbβ.trans ((le_add_self.trans hle) b)⟩

private lemma leaf_L_ne_bot {V k : Type*} [Field k]
    {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) (hleaf : ∀ w : V, H.Adj u w → w = v)
    (hH₁_ne : (H.deleteEdges {s(u, v)}).edgeSet.Nonempty) :
    MvPolynomial.coordVarIdeal k ((H.deleteEdges {s(u, v)}).neighborSet v) ⊔
        (removeClosedNeighbor H v).edgeIdeal k ≠ ⊥ := by
  let H₁ := H.deleteEdges {s(u, v)}; let H₂ := removeClosedNeighbor H v
  obtain ⟨e, he⟩ := hH₁_ne
  induction e using Sym2.ind with
  | _ a b =>
      have hab1 : H₁.Adj a b := he
      have hau : a ≠ u := leaf_deleteEdges_ne_left hleaf hab1
      have hbu : b ≠ u := leaf_deleteEdges_ne_left hleaf hab1.symm
      intro hbot; have hzero := (Submodule.eq_bot_iff _).mp hbot
      have mem_S_X : ∀ x : V, x ∈ H₁.neighborSet v →
          (MvPolynomial.X x : MvPolynomial V k) ∈
            MvPolynomial.coordVarIdeal k (H₁.neighborSet v) := fun x hx ↦ by
        rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨x, hx, rfl⟩
      by_cases hav : a = v
      · exact MvPolynomial.X_ne_zero b (hzero _ (Ideal.mem_sup_left (mem_S_X b (hav ▸ hab1))))
      · by_cases hbv : b = v
        · exact MvPolynomial.X_ne_zero a
            (hzero _ (Ideal.mem_sup_left (mem_S_X a (hbv ▸ hab1.symm))))
        · by_cases ha_adj_v : H.Adj a v
          · exact MvPolynomial.X_ne_zero a (hzero _ (Ideal.mem_sup_left
              (mem_S_X a (leaf_neighbor_mem_S huv hau ha_adj_v))))
          · by_cases hb_adj_v : H.Adj b v
            · exact MvPolynomial.X_ne_zero b (hzero _ (Ideal.mem_sup_left
                (mem_S_X b (leaf_neighbor_mem_S huv hbu hb_adj_v))))
            · have hab2 : H₂.Adj a b := ⟨hab1.1, hav, hbv, ha_adj_v, hb_adj_v⟩
              exact mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
                (hzero _ (Ideal.mem_sup_right (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k hab2)))

private lemma leaf_L_ne_top {V k : Type*} [Field k] (S : Set V) (H₂ : SimpleGraph V) :
    MvPolynomial.coordVarIdeal k S ⊔ H₂.edgeIdeal k ≠ ⊤ := fun htop ↦ by
  have hle : MvPolynomial.coordVarIdeal k S ⊔ H₂.edgeIdeal k ≤ TauCeti.idealOfVars V k := by
    refine sup_le ?_ ?_
    · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨w, _, rfl⟩; exact Ideal.subset_span ⟨w, rfl⟩
    · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨a, _, _, rfl⟩; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩)
  exact (TauCeti.idealOfVars_isMaximal V k).ne_top (top_unique (htop ▸ hle))

private lemma leaf_removeClosedNeighbor_edgeIdeal_map {V k : Type*} [CommSemiring k]
    (H : SimpleGraph V) (u v : V) :
    let S : Set V := (H.deleteEdges {s(u, v)}).neighborSet v
    (removeClosedNeighbor H v).edgeIdeal k =
      Ideal.map (MvPolynomial.rename (Subtype.val : {x : V // x ∉ S} → V)).toRingHom
        (((removeClosedNeighbor H v).induce {x : V | x ∉ S}).edgeIdeal k) := by
  intro S
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hab2, rfl⟩
    have haS : a ∉ S := fun h ↦ hab2.2.2.2.1 (H.deleteEdges_le _ h).symm
    have hbS : b ∉ S := fun h ↦ hab2.2.2.2.2 (H.deleteEdges_le _ h).symm
    have hmem := SimpleGraph.mul_X_mem_edgeIdeal_of_adj k
      (G := (removeClosedNeighbor H v).induce {x : V | x ∉ S})
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab2
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename (Subtype.val : {x : V // x ∉ S} → V)).toRingHom hmem
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hab_ind, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, MvPolynomial.rename_X]
    exact SimpleGraph.mul_X_mem_edgeIdeal_of_adj k hab_ind

private lemma polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic_aux
    {V k : Type u} [Fintype V] [Field k] :
    ∀ (m : ℕ) (H : SimpleGraph V), H.IsAcyclic → H.edgeSet.ncard = m →
      TauCeti.polyReg (TauCeti.quotientIdealObj V k (H.edgeIdeal k)
        (isHomogeneous_edgeIdeal k H)) = (inducedMatchingNumber H : WithBot ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro H hacyc hm; classical
      by_cases hedge : H.edgeSet.Nonempty
      · obtain ⟨u, v, huv, hleaf⟩ := exists_leaf_of_isAcyclic hacyc hedge
        let H₁ := H.deleteEdges {s(u, v)}; let H₂ := removeClosedNeighbor H v
        have hH₁_lt : H₁.edgeSet.ncard < m := hm ▸ deleteEdges_leaf_ncard_lt huv
        have hH₂_lt : H₂.edgeSet.ncard < m :=
          lt_of_le_of_lt (Set.ncard_le_ncard (fun e he ↦ by
            induction e using Sym2.ind with
            | _ a b => exact removeClosedNeighbor_le_deleteEdges H u v he)
            (Set.toFinite _)) hH₁_lt
        have ih₁ := ih H₁.edgeSet.ncard hH₁_lt H₁ (hacyc.anti (H.deleteEdges_le {s(u, v)})) rfl
        have ih₂ := ih H₂.edgeSet.ncard hH₂_lt H₂ (hacyc.anti (removeClosedNeighbor_le H v)) rfl
        by_cases hH₁_bot : H₁ = ⊥
        · have hH_eq : H.edgeIdeal k =
              Ideal.span {(MvPolynomial.X u : MvPolynomial V k) * MvPolynomial.X v} := by
            refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
            · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
              rintro _ ⟨a, b, hab, rfl⟩
              by_cases heq : s(a, b) = s(u, v)
              · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Ideal.subset_span rfl
                · rw [mul_comm]; exact Ideal.subset_span rfl
              · have hadj1 : H₁.Adj a b := by
                  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hab, heq⟩
                rw [hH₁_bot] at hadj1; exact False.elim ((SimpleGraph.bot_adj a b).mp hadj1)
            · rintro _ rfl; exact SimpleGraph.mul_X_mem_edgeIdeal_of_adj k huv
          let f : MvPolynomial V k := MvPolynomial.X u * MvPolynomial.X v
          have hf_deg : f ∈ TauCeti.mvPolynomialGrade V k 2 := by
            simpa [f, show (2 : ℤ) = 1 + 1 from rfl] using SetLike.mul_mem_graded
              (TauCeti.X_mem_mvPolynomialGrade_one V k u)
              (TauCeti.X_mem_mvPolynomialGrade_one V k v)
          have hf_ne : f ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero u) (MvPolynomial.X_ne_zero v)
          have hIbot : H.edgeIdeal k ≠ ⊥ := fun hbot ↦
            hf_ne ((Submodule.eq_bot_iff _).mp hbot _
              (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k huv))
          have hadd := TauCeti.polyReg_quotientIdealObj_add_one
            (isHomogeneous_edgeIdeal k H) hIbot (H.edgeIdeal_ne_top k)
          have hiso := ofIdealObjEqToIso (isHomogeneous_edgeIdeal k H)
            (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨2, hf_deg⟩)) hH_eq
          rw [TauCeti.polyReg_of_iso hiso,
            TauCeti.polyReg_ofIdealObj_span_singleton hf_deg hf_ne _] at hadd
          have hregQ : TauCeti.polyReg
              (TauCeti.quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) = 1 := by
            cases hq : TauCeti.polyReg
                (TauCeti.quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) with
            | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
            | coe a =>
                rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
                exact WithBot.coe_eq_coe.mpr (by omega)
          have hH₂_bot : H₂ = ⊥ :=
            le_bot_iff.mp (hH₁_bot ▸ removeClosedNeighbor_le_deleteEdges H u v)
          have hν : inducedMatchingNumber H = 1 := by
            have hH₁_bot' : H.deleteEdges {s(u, v)} = ⊥ := hH₁_bot
            have hH₂_bot' : removeClosedNeighbor H v = ⊥ := hH₂_bot
            rw [inducedMatchingNumber_leaf_eq huv hleaf, hH₁_bot', hH₂_bot',
              inducedMatchingNumber_bot]
            rfl
          rw [hregQ, hν]; rfl
        · have hH₁_ne : H₁.edgeSet.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty, SimpleGraph.edgeSet_eq_empty] at hemp
            exact hH₁_bot hemp
          let α : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
          let J : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.monomial α (1 : k)}
          let K : Ideal (MvPolynomial V k) := H₁.edgeIdeal k
          have hα_eq : MvPolynomial.monomial α (1 : k) = MvPolynomial.X u * MvPolynomial.X v := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          have hα_deg : α.degree = 2 := by
            rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
          have hα_ne : MvPolynomial.monomial α (1 : k) ≠ 0 :=
            MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
          have hJ_mon : MvPolynomial.IsMonomialIdeal J := by
            have hsp : J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
                {α}) := by simp [J, Set.image_singleton]
            exact hsp ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) {α}
          have hK_mon := isMonomialIdeal_edgeIdeal k H₁
          have hJ_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJ_mon
          have hK_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hK_mon
          have hH_eq : H.edgeIdeal k = J ⊔ K := by
            refine le_antisymm ?_ (sup_le (Ideal.span_le.mpr ?_) ?_)
            · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]; rintro _ ⟨a, b, hab, rfl⟩
              by_cases heq : s(a, b) = s(u, v)
              · refine Ideal.mem_sup_left ?_
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [← hα_eq]; exact Ideal.subset_span rfl
                · rw [mul_comm, ← hα_eq]; exact Ideal.subset_span rfl
              · exact Ideal.mem_sup_right (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k
                  (by rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hab, heq⟩))
            · rintro _ rfl; rw [hα_eq]; exact SimpleGraph.mul_X_mem_edgeIdeal_of_adj k huv
            · exact SimpleGraph.edgeIdeal_mono k (H.deleteEdges_le {s(u, v)})
          have hαK : MvPolynomial.monomial α (1 : k) ∉ K := by
            rw [hα_eq, SimpleGraph.mul_X_mem_edgeIdeal_iff, SimpleGraph.deleteEdges_adj,
              Set.mem_singleton_iff]
            intro hadj; exact hadj.2 rfl
          have hKu : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β u = 0 := fun β hβ ↦ by
            obtain ⟨a, b, hab, rfl⟩ :=
              MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
                (edgeIdeal_eq_span_monomial H₁) hβ
            have hau := leaf_deleteEdges_ne_left hleaf hab
            have hbu := leaf_deleteEdges_ne_left hleaf hab.symm
            simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hau.symm,
              Finsupp.single_eq_of_ne hbu.symm]
          have hsplit0 := TauCeti.isBettiSplitting_of_principal_monomial_var hK_mon hαK
            (by simp [α, Finsupp.single_eq_same]) hKu
          have hJK_split : TauCeti.IsBettiSplitting (H.edgeIdeal k) J K
              (isHomogeneous_edgeIdeal k H) hJ_hom hK_hom :=
            ⟨hH_eq, fun i j ↦ by simpa only [hH_eq] using hsplit0.2 i j⟩
          let S : Set V := H₁.neighborSet v
          let L : Ideal (MvPolynomial V k) := MvPolynomial.coordVarIdeal k S ⊔ H₂.edgeIdeal k
          have hL_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
            ((MvPolynomial.isMonomialIdeal_coordVarIdeal k S).sup (isMonomialIdeal_edgeIdeal k H₂))
          have hJK_eq : J ⊓ K = J * L := leaf_edgeIdeal_inf_eq huv hleaf
          have hregQ_L : TauCeti.polyReg (TauCeti.quotientIdealObj V k L hL_hom) =
              (inducedMatchingNumber H₂ : WithBot ℤ) := by
            let I₂' := (H₂.induce {x : V | x ∉ S}).edgeIdeal k
            have hI₂' := isHomogeneous_edgeIdeal k (H₂.induce {x : V | x ∉ S})
            have hH₂_map : H₂.edgeIdeal k =
                Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂' :=
              leaf_removeClosedNeighbor_edgeIdeal_map (k := k) H u v
            have hL_eq : L = MvPolynomial.coordVarIdeal k S ⊔
                Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂' := by
              dsimp only [L]; rw [hH₂_map]
            have hiso1 := quotientIdealObjEqToIso hL_hom
              ((TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
                  (MvPolynomial.isMonomialIdeal_coordVarIdeal k S)).sup
                (TauCeti.isHomogeneous_map_rename Subtype.val hI₂')) hL_eq
            have hiso2 := quotientIdealObjEqToIso
              (TauCeti.isHomogeneous_map_rename Subtype.val hI₂')
              (isHomogeneous_edgeIdeal k H₂) hH₂_map.symm
            exact (TauCeti.polyReg_of_iso hiso1).trans
              ((polyReg_quotientIdealObj_coordVarIdeal_sup_map_subtype_val S I₂' hI₂').trans
                ((polyReg_quotientIdealObj_map_subtype_val S I₂' hI₂').symm.trans
                  ((TauCeti.polyReg_of_iso hiso2).trans ih₂)))
          have hregI_L : TauCeti.polyReg (TauCeti.ofIdealObj V k L hL_hom) =
              ((1 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) := by
            rw [← TauCeti.polyReg_quotientIdealObj_add_one hL_hom
                (leaf_L_ne_bot huv hleaf hH₁_ne) (leaf_L_ne_top S H₂), hregQ_L]
            exact mod_cast add_comm (inducedMatchingNumber H₂) 1
          have hreg_JK : TauCeti.polyReg
              (TauCeti.ofIdealObj V k (J ⊓ K) (hJ_hom.inf hK_hom)) =
              ((3 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) := by
            have hmul := TauCeti.polyReg_ofIdealObj_mul_singleton
              (TauCeti.monomial_mem_mvPolynomialGrade V k α 1) hα_ne hL_hom
              (hJK_eq ▸ (hJ_hom.inf hK_hom))
            rw [TauCeti.polyReg_of_iso
                (ofIdealObjEqToIso (hJ_hom.inf hK_hom) (hJK_eq ▸ (hJ_hom.inf hK_hom)) hJK_eq),
              hmul, hregI_L, hα_deg]
            exact congrArg ((↑) : ℤ → WithBot ℤ) (by omega :
              ((1 + inducedMatchingNumber H₂ : ℕ) : ℤ) + (2 : ℕ) =
                ((3 + inducedMatchingNumber H₂ : ℕ) : ℤ))
          have hreg_J : TauCeti.polyReg (TauCeti.ofIdealObj V k J hJ_hom) = 2 := by
            rw [TauCeti.polyReg_ofIdealObj_span_singleton
              (TauCeti.monomial_mem_mvPolynomialGrade V k α 1) hα_ne hJ_hom, hα_deg]; rfl
          have hK_ne_bot : K ≠ ⊥ := by
            obtain ⟨e, he⟩ := hH₁_ne
            refine Sym2.ind (fun a b (hab : H₁.Adj a b) hbot ↦ ?_) e he
            exact mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
              ((Submodule.eq_bot_iff _).mp hbot _ (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k hab))
          have hreg_K : TauCeti.polyReg (TauCeti.ofIdealObj V k K hK_hom) =
              ((1 + inducedMatchingNumber H₁ : ℕ) : WithBot ℤ) := by
            rw [← TauCeti.polyReg_quotientIdealObj_add_one hK_hom hK_ne_bot (H₁.edgeIdeal_ne_top k),
              TauCeti.polyReg_of_iso
                (quotientIdealObjEqToIso hK_hom (isHomogeneous_edgeIdeal k H₁) rfl),
              ih₁]
            exact mod_cast add_comm (inducedMatchingNumber H₁) 1
          have h1_le_ν1 := one_le_inducedMatchingNumber_of_edgeSet_nonempty hH₁_ne
          have hreg_H_ideal : TauCeti.polyReg
              (TauCeti.ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
              ((1 + inducedMatchingNumber H : ℕ) : WithBot ℤ) := by
            rw [hJK_split.polyReg_eq, hreg_J, hreg_K, hreg_JK,
              inducedMatchingNumber_leaf_eq huv hleaf]
            have hshift : ((3 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) + (-1 : ℤ) =
                ((2 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) :=
              congrArg ((↑) : ℤ → WithBot ℤ) (by omega :
                ((3 + inducedMatchingNumber H₂ : ℕ) : ℤ) + (-1 : ℤ) =
                  ((2 + inducedMatchingNumber H₂ : ℕ) : ℤ))
            have h2le : (2 : WithBot ℤ) ≤ ((1 + inducedMatchingNumber H₁ : ℕ) : WithBot ℤ) :=
              mod_cast (by omega : (2 : ℕ) ≤ 1 + inducedMatchingNumber H₁)
            rw [hshift, max_eq_right h2le]
            rcases le_total (inducedMatchingNumber H₁) (1 + inducedMatchingNumber H₂) with hle | hle
            · have hle' : ((1 + inducedMatchingNumber H₁ : ℕ) : WithBot ℤ) ≤
                  ((2 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) :=
                mod_cast (by omega : 1 + inducedMatchingNumber H₁ ≤ 2 + inducedMatchingNumber H₂)
              rw [max_eq_right hle, max_eq_right hle']
              exact mod_cast (by omega :
                2 + inducedMatchingNumber H₂ = 1 + (1 + inducedMatchingNumber H₂))
            · have hle' : ((2 + inducedMatchingNumber H₂ : ℕ) : WithBot ℤ) ≤
                  ((1 + inducedMatchingNumber H₁ : ℕ) : WithBot ℤ) :=
                mod_cast (by omega : 2 + inducedMatchingNumber H₂ ≤ 1 + inducedMatchingNumber H₁)
              rw [max_eq_left hle, max_eq_left hle']
          have hH_ne_bot : H.edgeIdeal k ≠ ⊥ := fun hbot ↦
            mul_ne_zero (MvPolynomial.X_ne_zero u) (MvPolynomial.X_ne_zero v)
              ((Submodule.eq_bot_iff _).mp hbot _ (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k huv))
          have hadd := TauCeti.polyReg_quotientIdealObj_add_one
            (isHomogeneous_edgeIdeal k H) hH_ne_bot (H.edgeIdeal_ne_top k)
          rw [hreg_H_ideal] at hadd
          cases hq : TauCeti.polyReg
              (TauCeti.quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) with
          | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
          | coe a =>
              rw [hq] at hadd
              have ha : a + 1 = ((1 + inducedMatchingNumber H : ℕ) : ℤ) := mod_cast hadd
              exact mod_cast (by omega : a = ((inducedMatchingNumber H : ℕ) : ℤ))
      · rw [Set.not_nonempty_iff_eq_empty, SimpleGraph.edgeSet_eq_empty] at hedge; subst hedge
        have hbot_hom : (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous
            (TauCeti.mvPolynomialGrade V k) := fun _ _ hx ↦ by
          rw [Submodule.mem_bot] at hx; subst hx; simp
        have hiso := quotientIdealObjEqToIso (isHomogeneous_edgeIdeal k (V := V) ⊥) hbot_hom
          (SimpleGraph.edgeIdeal_bot k)
        rw [TauCeti.polyReg_of_iso hiso, polyReg_quotientIdealObj_bot, inducedMatchingNumber_bot]
        rfl

/-- **Zheng's theorem (quotient regularity of a forest)**: for any finite acyclic graph `H` over
a field `k`, `polyReg (S / H.edgeIdeal k) = ν(H)`, where `ν(H) = inducedMatchingNumber H`. -/
theorem polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic
    {V k : Type u} [Fintype V] [Field k] {H : SimpleGraph V}
    (hH : (H.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hacyc : H.IsAcyclic) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hH) =
      (inducedMatchingNumber H : WithBot ℤ) := by
  rw [TauCeti.polyReg_of_iso (quotientIdealObjEqToIso hH (isHomogeneous_edgeIdeal k H) rfl)]
  exact polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic_aux H.edgeSet.ncard H hacyc rfl

/-- **Zheng's theorem (ideal regularity of a forest with at least one edge)**: for any finite
acyclic graph `H` with `H.edgeSet.Nonempty` over a field `k`,
`polyReg (H.edgeIdeal k) = 1 + ν(H)`. -/
theorem polyReg_ofIdealObj_edgeIdeal_of_isAcyclic
    {V k : Type u} [Fintype V] [Field k] {H : SimpleGraph V}
    (hH : (H.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hacyc : H.IsAcyclic) (hedge : H.edgeSet.Nonempty) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (H.edgeIdeal k) hH) =
      1 + (inducedMatchingNumber H : WithBot ℤ) := by
  have hH_ne_bot : H.edgeIdeal k ≠ ⊥ := by
    obtain ⟨e, he⟩ := hedge
    refine Sym2.ind (fun u v (huv : H.Adj u v) hbot ↦ ?_) e he
    exact mul_ne_zero (MvPolynomial.X_ne_zero u) (MvPolynomial.X_ne_zero v)
      ((Submodule.eq_bot_iff _).mp hbot _ (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k huv))
  rw [← TauCeti.polyReg_quotientIdealObj_add_one hH hH_ne_bot (H.edgeIdeal_ne_top k),
    polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic hH hacyc, add_comm]

end ZhengForestRegularity

/-! ### 4. Herzog–Hibi–Trung theorem for cover ideals of forests -/

section HerzogHibiTrung

private lemma exists_fin_isVertexCover_count_le_of_isAcyclic
    {V : Type*} [Finite V] [DecidableEq V] :
    ∀ (n : ℕ) (T : SimpleGraph V), T.IsAcyclic → T.edgeSet.ncard = n →
      ∀ {t : ℕ} {m : V →₀ ℕ}, (∀ u v : V, T.Adj u v → t ≤ m u + m v) →
      ∃ C : Fin t → Finset V,
        (∀ s : Fin t, T.IsVertexCover (C s : Set V)) ∧
        (∀ w : V, (Finset.univ.filter fun s : Fin t ↦ w ∈ C s).card ≤ m w) := by
  intro n
  have : Fintype V := Fintype.ofFinite V
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T hacyc hn t m hm; classical
      by_cases hedge : T.edgeSet.Nonempty
      · obtain ⟨u, v, huv, hleaf⟩ := exists_leaf_of_isAcyclic hacyc hedge
        let T₁ := T.deleteEdges {s(u, v)}
        have hT₁_lt : T₁.edgeSet.ncard < n := hn ▸ deleteEdges_leaf_ncard_lt huv
        obtain ⟨C₁, hC₁_cov, hC₁_cnt⟩ := ih T₁.edgeSet.ncard hT₁_lt T₁
          (hacyc.anti (T.deleteEdges_le {s(u, v)})) rfl fun a b hab ↦ hm a b hab.1
        let C₀ : Fin t → Finset V := fun s ↦ (C₁ s).erase u
        have hC₀_cov : ∀ s : Fin t, T₁.IsVertexCover (C₀ s : Set V) := fun s a b hab ↦ by
          have hau : a ≠ u := leaf_deleteEdges_ne_left hleaf hab
          have hbu : b ≠ u := leaf_deleteEdges_ne_left hleaf hab.symm
          exact (hC₁_cov s hab).imp
            (fun ha ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hau, ha⟩))
            (fun hb ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbu, hb⟩))
        have hC₀_cnt : ∀ w : V, (Finset.univ.filter fun s : Fin t ↦ w ∈ C₀ s).card ≤ m w :=
          fun w ↦ (Finset.card_le_card fun s hs ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact Finset.erase_subset u (C₁ s) hs).trans (hC₁_cnt w)
        let Scov : Finset (Fin t) := Finset.univ.filter fun s ↦ v ∈ C₀ s
        let Suncov : Finset (Fin t) := Finset.univ.filter fun s ↦ v ∉ C₀ s
        have hdisj_S : Disjoint Scov Suncov := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
          (Finset.mem_filter.mp hs₂).2 (Finset.mem_filter.mp hs₁).2
        have hcard_S : Scov.card + Suncov.card = t := by
          have hunion : Scov ∪ Suncov = Finset.univ := by
            ext s; simp only [Scov, Suncov, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hdisj_S, hunion, Finset.card_univ, Fintype.card_fin]
        have hScov_le : Scov.card ≤ m v := hC₀_cnt v
        have huv_t : t ≤ m u + m v := hm u v huv
        obtain ⟨Sv, hSv_sub, hSv_card⟩ :=
          Finset.exists_subset_card_eq (min_le_left Suncov.card (m v - Scov.card))
        let C : Fin t → Finset V := fun s ↦
          if s ∈ Sv then insert v (C₀ s) else if s ∈ Suncov then insert u (C₀ s) else C₀ s
        refine ⟨C, fun s a b hab ↦ ?_, fun w ↦ ?_⟩
        · by_cases heq : s(a, b) = s(u, v)
          · have huv_cov : u ∈ C s ∨ v ∈ C s := by
              by_cases hs1 : s ∈ Sv
              · exact Or.inr (by simp [C, hs1])
              · by_cases hs2 : s ∈ Suncov
                · exact Or.inl (by simp [C, hs1, hs2])
                · have hv_mem : v ∈ C₀ s := by_contra fun hnot ↦
                    hs2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
                  exact Or.inr (by simp [C, hs1, hs2, hv_mem])
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using huv_cov
            · simpa using huv_cov.symm
          · have hsub : C₀ s ⊆ C s := fun x hx ↦ by dsimp only [C]; split_ifs <;> simp [hx]
            have hab1 : T₁.Adj a b := by
              rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hab, heq⟩
            exact (hC₀_cov s hab1).imp (fun ha ↦ hsub ha) (fun hb ↦ hsub hb)
        · by_cases hwu : w = u
          · subst hwu
            have hfilter : (Finset.univ.filter fun s : Fin t ↦ w ∈ C s) = Suncov \ Sv := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, C]
              have hw_not_C₀ : w ∉ C₀ s := Finset.notMem_erase w (C₁ s)
              split_ifs with hs1 hs2
              · constructor
                · intro hm_ins; rcases Finset.mem_insert.mp hm_ins with h_eq | hm_C₀
                  · exact (huv.ne h_eq).elim
                  · exact (hw_not_C₀ hm_C₀).elim
                · rintro ⟨_, hnot⟩; exact (hnot hs1).elim
              · simp [hs1, hs2]
              · simp [hw_not_C₀, hs2]
            rw [hfilter, Finset.card_sdiff_of_subset hSv_sub, hSv_card]; omega
          · by_cases hwv : w = v
            · subst hwv
              have hfilter : (Finset.univ.filter fun s : Fin t ↦ w ∈ C s) = Scov ∪ Sv := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, Scov, C]
                split_ifs with hs1 hs2
                · simp [hs1]
                · have hnot : w ∉ C₀ s := (Finset.mem_filter.mp hs2).2; simp [hnot, hs1, hwu]
                · have hw_C₀ : w ∈ C₀ s := by_contra fun hnot ↦
                    hs2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
                  simp [hw_C₀]
              rw [hfilter, Finset.card_union_of_disjoint (hdisj_S.mono_right hSv_sub), hSv_card]
              omega
            · have hfilter : (Finset.univ.filter fun s : Fin t ↦ w ∈ C s) =
                  Finset.univ.filter fun s : Fin t ↦ w ∈ C₀ s := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
                split_ifs <;> simp [hwu, hwv]
              rw [hfilter]; exact hC₀_cnt w
      · rw [Set.not_nonempty_iff_eq_empty, SimpleGraph.edgeSet_eq_empty] at hedge; subst hedge
        exact ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun w ↦ by simp⟩

/-- **Herzog–Hibi–Trung theorem for cover ideals of forests**: for every finite forest
(acyclic simple graph) `T`, integral domain `k`, and `t : ℕ`,
`(T.coverIdeal k).minimalSymbolicPow t = (T.coverIdeal k) ^ t`. -/
theorem coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic
    {V k : Type*} [Finite V] [CommRing k] [IsDomain k]
    {T : SimpleGraph V} (hT : T.IsAcyclic) (t : ℕ) :
    (T.coverIdeal k).minimalSymbolicPow t = (T.coverIdeal k) ^ t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (Ideal.pow_le_minimalSymbolicPow (T.coverIdeal k) t)
  rw [(isMonomialIdeal_coverIdeal_minimalSymbolicPow T t).eq_span_monomial, Ideal.span_le]
  rintro _ ⟨m, hm_mem, rfl⟩
  have hm : ∀ u v : V, T.Adj u v → t ≤ m u + m v := fun u v hadj ↦
    mem_coverIdeal_minimalSymbolicPow_iff.mp hm_mem m
      (by rw [support_monomial_one]; exact Finset.mem_singleton_self m) u v hadj
  obtain ⟨C, hC_cov, hC_cnt⟩ :=
    exists_fin_isVertexCover_count_le_of_isAcyclic T.edgeSet.ncard T hT rfl hm
  let α : V →₀ ℕ := ∑ s : Fin t, ∑ w ∈ C s, Finsupp.single w 1
  have hle : α ≤ m := fun w ↦ by
    rw [finsupp_finset_sum_apply]
    have hterm : ∀ s : Fin t, (∑ x ∈ C s, (Finsupp.single x 1 : V →₀ ℕ)) w =
        if w ∈ C s then 1 else 0 := fun s ↦ by
      rw [finsupp_finset_sum_apply]
      split_ifs with hw
      · rw [Finset.sum_eq_single w (fun _ _ hxw ↦ Finsupp.single_eq_of_ne hxw.symm)
          fun hnot ↦ (hnot hw).elim]; exact Finsupp.single_eq_same
      · exact Finset.sum_eq_zero fun _ hx ↦ Finsupp.single_eq_of_ne fun hxw ↦ hw (hxw ▸ hx)
    simp_rw [hterm]; rw [Finset.sum_boole, Nat.cast_id]; exact hC_cnt w
  have hprod_eq : ∏ s : Fin t, MvPolynomial.squarefreeMonomial k (C s) =
      MvPolynomial.monomial α (1 : k) := by
    simp_rw [MvPolynomial.squarefreeMonomial_eq_monomial]
    have hprod_gen : ∀ S : Finset (Fin t),
        ∏ s ∈ S, MvPolynomial.monomial (∑ x ∈ C s, Finsupp.single x 1) (1 : k) =
          MvPolynomial.monomial (∑ s ∈ S, ∑ x ∈ C s, Finsupp.single x 1) (1 : k) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a S' ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, one_mul]
    exact hprod_gen Finset.univ
  have hprod_mem : ∏ s : Fin t, MvPolynomial.squarefreeMonomial k (C s) ∈ (T.coverIdeal k) ^ t := by
    have hgen : ∀ (n : ℕ) (f : Fin n → MvPolynomial V k),
        (∀ s, f s ∈ T.coverIdeal k) → ∏ s : Fin n, f s ∈ (T.coverIdeal k) ^ n := by
      intro n; induction n with
      | zero => intro _ _; simp
      | succ n ih =>
          intro f hf; rw [Fin.prod_univ_succ, pow_succ']
          exact Ideal.mul_mem_mul (r := f 0) (s := ∏ s : Fin n, f s.succ)
            (hf 0) (ih (fun s ↦ f s.succ) fun s ↦ hf s.succ)
    exact hgen t (fun s ↦ MvPolynomial.squarefreeMonomial k (C s)) fun s ↦
      (T.squarefreeMonomial_mem_coverIdeal_iff k).mpr (hC_cov s)
  rw [hprod_eq] at hprod_mem; exact MvPolynomial.monomial_one_mem_of_le hle hprod_mem

end HerzogHibiTrung

/-! ### 5. Concrete witnesses on `P₄`, `P₅`, and `K₃` -/

section ConcreteWitnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- The path graph `P₄` (`SimpleGraph.pathGraph 4`) has induced matching number `1`. -/
theorem inducedMatchingNumber_pathGraph_four :
    inducedMatchingNumber (SimpleGraph.pathGraph 4) = 1 := by
  refine le_antisymm (inducedMatchingNumber_le_iff.mpr fun M hM ↦ ?_) ?_
  · by_contra hgt
    obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ M.card)
    exact SimpleGraph.not_exists_isInducedMatching_card_two_pathGraph_four
      (SimpleGraph.exists_finset_isInducedMatching_card_two_iff.mp
        ⟨S, hScard, hM.mono_subset (Finset.coe_subset.mpr hSM)⟩)
  · exact card_le_inducedMatchingNumber (M := {s((0 : Fin 4), (1 : Fin 4))})
      (by simpa using SimpleGraph.isInducedMatching_singleton_pathGraph_four)

/-- Regularity of `ℚ[x₀, x₁, x₂, x₃] ⧸ I(P₄)` equals `1`. -/
theorem polyReg_quotientIdealObj_edgeIdeal_pathGraph_four :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 4) ℚ
        ((SimpleGraph.pathGraph 4).edgeIdeal ℚ)
        (isHomogeneous_edgeIdeal ℚ (SimpleGraph.pathGraph 4))) = 1 := by
  rw [polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic _ (SimpleGraph.isAcyclic_pathGraph 4),
    inducedMatchingNumber_pathGraph_four]; rfl

/-- Regularity of `I(P₄)` over `ℚ` equals `2`. -/
theorem polyReg_ofIdealObj_edgeIdeal_pathGraph_four :
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 4) ℚ
        ((SimpleGraph.pathGraph 4).edgeIdeal ℚ)
        (isHomogeneous_edgeIdeal ℚ (SimpleGraph.pathGraph 4))) = 2 := by
  have hedge : (SimpleGraph.pathGraph 4).edgeSet.Nonempty :=
    ⟨s((0 : Fin 4), (1 : Fin 4)), by simp [SimpleGraph.pathGraph_adj]⟩
  rw [polyReg_ofIdealObj_edgeIdeal_of_isAcyclic _ (SimpleGraph.isAcyclic_pathGraph 4) hedge,
    inducedMatchingNumber_pathGraph_four]; rfl

/-- The path graph `P₅` (`SimpleGraph.pathGraph 5`) has induced matching number `2`. -/
theorem inducedMatchingNumber_pathGraph_five :
    inducedMatchingNumber (SimpleGraph.pathGraph 5) = 2 := by
  classical
  refine le_antisymm (inducedMatchingNumber_le_iff.mpr fun M hM ↦ ?_) ?_
  · let pick : M → Fin 5 × Fin 5 := fun e ↦
      if e.1.out.1 < e.1.out.2 then (e.1.out.1, e.1.out.2) else (e.1.out.2, e.1.out.1)
    have hmem_e : ∀ e : M, (pick e).1 ∈ e.1 ∧ (pick e).2 ∈ e.1 ∧ (pick e).1 ≠ (pick e).2 := by
      intro e
      have hmk : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      have hadj : (SimpleGraph.pathGraph 5).Adj e.1.out.1 e.1.out.2 := by
        have := hM.1 e.1 e.2; rwa [← hmk] at this
      dsimp only [pick]; split_ifs
      · exact ⟨Sym2.out_fst_mem e.1, Sym2.out_snd_mem e.1, hadj.ne⟩
      · exact ⟨Sym2.out_snd_mem e.1, Sym2.out_fst_mem e.1, hadj.ne.symm⟩
    let emb : M ⊕ M → Fin 5 := Sum.elim (fun e ↦ (pick e).1) (fun e ↦ (pick e).2)
    have hinj : Function.Injective emb := by
      have step : ∀ {e₁ e₂ : M} {v₁ v₂ : Fin 5},
          v₁ ∈ e₁.1 → v₂ ∈ e₂.1 → v₁ = v₂ → (e₁ = e₂ → v₁ ≠ v₂) → False := by
        intro e₁ e₂ v₁ v₂ hv₁ hv₂ heq hsame
        by_cases h : e₁ = e₂
        · exact hsame h heq
        · exact hM.not_mem_of_ne e₁.2 e₂.2 (fun he ↦ h (Subtype.ext he)) hv₁ (heq ▸ hv₂)
      rintro (e₁ | e₁) (e₂ | e₂) heq
      · by_contra hne
        exact False.elim (step (hmem_e e₁).1 (hmem_e e₂).1 heq
          fun h ↦ absurd (congrArg Sum.inl h) hne)
      · exact False.elim (step (hmem_e e₁).1 (hmem_e e₂).2.1 heq fun h ↦ h ▸ (hmem_e e₁).2.2)
      · exact False.elim (step (hmem_e e₁).2.1 (hmem_e e₂).1 heq fun h ↦ h ▸ (hmem_e e₁).2.2.symm)
      · by_contra hne
        exact False.elim (step (hmem_e e₁).2.1 (hmem_e e₂).2.1 heq
          fun h ↦ absurd (congrArg Sum.inr h) hne)
    have hle := Fintype.card_le_of_injective emb hinj
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hle; omega
  · exact card_le_inducedMatchingNumber
      (M := {s((0 : Fin 5), (1 : Fin 5)), s((3 : Fin 5), (4 : Fin 5))})
      (by simpa using SimpleGraph.isInducedMatching_pair_pathGraph_five)

/-- Regularity of `ℚ[x₀, ..., x₄] ⧸ I(P₅)` equals `2`. -/
theorem polyReg_quotientIdealObj_edgeIdeal_pathGraph_five :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ
        ((SimpleGraph.pathGraph 5).edgeIdeal ℚ)
        (isHomogeneous_edgeIdeal ℚ (SimpleGraph.pathGraph 5))) = 2 := by
  rw [polyReg_quotientIdealObj_edgeIdeal_of_isAcyclic _ (SimpleGraph.isAcyclic_pathGraph 5),
    inducedMatchingNumber_pathGraph_five]; rfl

/-- Regularity of `I(P₅)` over `ℚ` equals `3`. -/
theorem polyReg_ofIdealObj_edgeIdeal_pathGraph_five :
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ
        ((SimpleGraph.pathGraph 5).edgeIdeal ℚ)
        (isHomogeneous_edgeIdeal ℚ (SimpleGraph.pathGraph 5))) = 3 := by
  have hedge : (SimpleGraph.pathGraph 5).edgeSet.Nonempty :=
    ⟨s((0 : Fin 5), (1 : Fin 5)), by simp [SimpleGraph.pathGraph_adj]⟩
  rw [polyReg_ofIdealObj_edgeIdeal_of_isAcyclic _ (SimpleGraph.isAcyclic_pathGraph 5) hedge,
    inducedMatchingNumber_pathGraph_five]; rfl

/-- All symbolic powers of the cover ideal of `P₄` agree with ordinary powers over `ℚ`. -/
theorem coverIdeal_minimalSymbolicPow_pathGraph_four (t : ℕ) :
    ((SimpleGraph.pathGraph 4).coverIdeal ℚ).minimalSymbolicPow t =
      ((SimpleGraph.pathGraph 4).coverIdeal ℚ) ^ t :=
  coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic (SimpleGraph.isAcyclic_pathGraph 4) t

/-- Sharpness witness for `coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic`: on the triangle
`K₃ = (⊤ : SimpleGraph (Fin 3))` (not acyclic), `X 0 * X 1 * X 2` lies in `J(K₃)^{(2)}`
but not in `J(K₃)^2`. -/
theorem coverIdeal_minimalSymbolicPow_sq_ne_pow_completeGraph_three :
    ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ).minimalSymbolicPow 2 ≠
      ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ) ^ 2 := by
  intro heq
  let f : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hf_eq : f = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1) (1 : ℚ) := by
    simp [f, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hf_in_pow : f ∈ ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ) ^ 2 := by
    rw [← heq, mem_coverIdeal_minimalSymbolicPow_iff]
    intro m hm u v huv; rw [hf_eq] at hm
    have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm'; have hne : u ≠ v := huv.ne; fin_cases u <;> fin_cases v <;> simp_all
  have h1 : ∀ g ∈ ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ), ∀ m ∈ g.support, 2 ≤ m.degree := by
    let U2 : UpperSet (Fin 3 →₀ ℕ) :=
      ⟨{m : Fin 3 →₀ ℕ | 2 ≤ m.degree}, fun m₁ m₂ hle hm ↦ by
        change 2 ≤ m₂.degree; have hm' : 2 ≤ m₁.degree := hm
        rw [Finsupp.degree_eq_sum] at hm' ⊢
        exact hm'.trans (Finset.sum_le_sum fun i _ ↦ hle i)⟩
    have hsub : ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ) ≤ MvPolynomial.idealOfUpperSet ℚ U2 := by
      have pair_mem : ∀ a b : Fin 3, a ≠ b →
          (MvPolynomial.X a : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X b ∈
            MvPolynomial.idealOfUpperSet ℚ U2 := fun a b hab ↦
        MvPolynomial.mem_idealOfUpperSet_iff.mpr fun m hm ↦ by
          have hmul : (MvPolynomial.X a : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X b =
              MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℚ) := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmul] at hm
          have hm' : m = Finsupp.single a 1 + Finsupp.single b 1 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hm'
          change 2 ≤ (Finsupp.single a 1 + Finsupp.single b 1).degree
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      rw [SimpleGraph.coverIdeal_top_fin_three ℚ, Ideal.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact pair_mem 0 1 (by decide)
      · exact pair_mem 0 2 (by decide)
      · exact pair_mem 1 2 (by decide)
    exact fun g hg ↦ MvPolynomial.mem_idealOfUpperSet_iff.mp (hsub hg)
  let U4 : UpperSet (Fin 3 →₀ ℕ) :=
    ⟨{m : Fin 3 →₀ ℕ | 4 ≤ m.degree}, fun m₁ m₂ hle hm ↦ by
      change 4 ≤ m₂.degree; have hm' : 4 ≤ m₁.degree := hm
      rw [Finsupp.degree_eq_sum] at hm' ⊢
      exact hm'.trans (Finset.sum_le_sum fun i _ ↦ hle i)⟩
  have hmul : ((⊤ : SimpleGraph (Fin 3)).coverIdeal ℚ) ^ 2 ≤ MvPolynomial.idealOfUpperSet ℚ U4 := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ MvPolynomial.mem_idealOfUpperSet_iff.mpr fun c hc ↦ ?_
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hc)
    have := h1 a ha m₁ hm₁; have := h1 b hb m₂ hm₂
    change 4 ≤ (m₁ + m₂).degree; rw [map_add]; omega
  let m0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hmemU4 : m0 ∈ U4 :=
    MvPolynomial.mem_idealOfUpperSet_iff.mp (hmul hf_in_pow) _
      (by rw [hf_eq, support_monomial_one]; exact Finset.mem_singleton_self _)
  have hdeg : 4 ≤ m0.degree := hmemU4
  dsimp only [m0] at hdeg
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single,
    Finsupp.degree_single] at hdeg; omega

end ConcreteWitnesses

end Papers.arxiv_2607_04231

end
