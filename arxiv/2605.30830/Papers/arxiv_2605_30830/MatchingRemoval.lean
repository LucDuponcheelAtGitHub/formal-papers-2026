module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yui Asai, Taiki Yamada, "Ollivier Ricci
   curvature on graphs obtained by removing edges from complete graphs", arXiv:2605.30830 (v2),
   https://arxiv.org/abs/2605.30830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2605_30830.Curvature

/-!
# Ollivier–Ricci Curvature After Removing Matching Edges from Complete Graphs

This module formalizes Definition 2.6, Lemma 4.1, Proposition 4.2, and Corollary 4.3 of Asai and
Yamada (`arXiv:2605.30830v2`, Sections 2 and 4.1), determining the Ollivier–Ricci curvature of
graphs `K_n - {m e}` obtained by deleting an `m`-matching from a complete graph on canonical
`SimpleGraph.IsMatchingSet`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.deleteEdges`,
`SimpleGraph.commonNeighborCount`, and `SimpleGraph.ollivierRicci` carriers:

1. **Matching structure (`Definition 2.6`)**:
   vertex classification in `(⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))` into unmatched
   vertices (`v_i`, `¬ ∃ e ∈ F, v ∈ e`, degree `n - 1`) and matched vertices (`u_i`,
   `∃ e ∈ F, u ∈ e`, degree `n - 2`), together with connectedness when `3 ≤ |V|`.
2. **Common-neighbor / triangle counts (`Lemma 4.1`)**:
   `commonNeighborCount_matching_unmatched_unmatched` (`#(v_i, v_j) = n - 2`),
   `commonNeighborCount_matching_unmatched_matched` (`#(v_i, u_j) = n - 3`), and
   `commonNeighborCount_matching_matched_matched` (`#(u_i, u_j) = n - 4`).
3. **Ollivier–Ricci curvature (`Proposition 4.2` and `Corollary 4.3`)**:
   `ollivierRicci_matching_unmatched_unmatched` (`(n - 2) / (n - 1)`),
   `ollivierRicci_matching_unmatched_matched` (`(n - 3) / (n - 1)`),
   `ollivierRicci_matching_matched_matched` (`(n - 4) / (n - 2)`),
   the unified piecewise formula `ollivierRicci_completeGraph_delete_matching`,
   nonnegativity `ollivierRicci_completeGraph_delete_matching_nonneg`, and the perfect-matching
   specialization `ollivierRicci_completeGraph_delete_perfectMatching` (`(2m - 4) / (2m - 2)` on
   `K_{2m} - M`), together with a concrete witness on `K_6 - {2e}`.

## Main declarations

- `Papers.arxiv_2605_30830.degree_completeGraph_delete_matching_unmatched`,
  `Papers.arxiv_2605_30830.degree_completeGraph_delete_matching_matched`,
  `Papers.arxiv_2605_30830.connected_completeGraph_delete_matching`.
- `Papers.arxiv_2605_30830.commonNeighborCount_matching_unmatched_unmatched`,
  `Papers.arxiv_2605_30830.commonNeighborCount_matching_unmatched_matched`,
  `Papers.arxiv_2605_30830.commonNeighborCount_matching_matched_matched`.
- `Papers.arxiv_2605_30830.ollivierRicci_matching_unmatched_unmatched`,
  `Papers.arxiv_2605_30830.ollivierRicci_matching_unmatched_matched`,
  `Papers.arxiv_2605_30830.ollivierRicci_matching_matched_matched`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_matching`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_matching_nonneg`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_perfectMatching`,
  `Papers.arxiv_2605_30830.witness_k6_delete_two_matching`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Sections 2 and 4.1):
  - Definition 2.6: `SimpleGraph.IsMatchingSet`, `SimpleGraph.Subgraph.IsPerfectMatching`.
  - Lemma 4.1:
    `commonNeighborCount_matching_unmatched_unmatched`,
    `commonNeighborCount_matching_unmatched_matched`,
    `commonNeighborCount_matching_matched_matched`.
  - Proposition 4.2: `ollivierRicci_matching_unmatched_unmatched`,
    `ollivierRicci_matching_unmatched_matched`,
    `ollivierRicci_matching_matched_matched`,
    `ollivierRicci_completeGraph_delete_matching`.
  - Corollary 4.3: `ollivierRicci_completeGraph_delete_perfectMatching`.
  - Figure 1 (`m-edges.png`, `K_6 - {2e}`): `witness_k6_delete_two_matching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30830

section MatchingStructure

variable {V : Type*}

private lemma existsUnique_partner_of_matched {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) :
    ∃! u' : V, u' ≠ u ∧ s(u, u') ∈ F := by
  obtain ⟨e, heF, hue⟩ := hu
  have he_edge : e ∈ (⊤ : SimpleGraph V).edgeSet := hF.1 heF
  obtain ⟨a, b⟩ := e
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he_edge
  simp only [Sym2.mem_iff] at hue
  have hpartner : ∃ u' : V, u' ≠ u ∧ s(u, u') ∈ F := by
    rcases hue with rfl | rfl
    · exact ⟨b, he_edge.symm, heF⟩
    · refine ⟨a, he_edge, ?_⟩
      rwa [Sym2.eq_swap]
  obtain ⟨u', hu'_ne, hu'_mem⟩ := hpartner
  refine ⟨u', ⟨hu'_ne, hu'_mem⟩, fun w ⟨hw_ne, hw_mem⟩ ↦ ?_⟩
  by_contra hne
  have he_ne : s(u, w) ≠ s(u, u') := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hne h
    · exact hu'_ne h1.symm
  have hdisj := hF.2 hw_mem hu'_mem he_ne
  exact Set.disjoint_left.1 hdisj (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u u')

private noncomputable def matchingPartner {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) : V :=
  (existsUnique_partner_of_matched hF hu).choose

private lemma matchingPartner_spec {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) :
    matchingPartner hF hu ≠ u ∧ s(u, matchingPartner hF hu) ∈ F :=
  (existsUnique_partner_of_matched hF hu).choose_spec.1

private lemma mem_matching_iff_eq_matchingPartner {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) (w : V) :
    s(u, w) ∈ F ↔ w = matchingPartner hF hu := by
  constructor
  · intro hw
    have hw_ne : w ≠ u := by
      rintro rfl
      have hdiag := hF.1 hw
      simp at hdiag
    exact (existsUnique_partner_of_matched hF hu).choose_spec.2 w ⟨hw_ne, hw⟩
  · rintro rfl
    exact (matchingPartner_spec hF hu).2

private lemma matchingPartner_matched {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) :
    ∃ e ∈ F, matchingPartner hF hu ∈ e :=
  ⟨s(u, matchingPartner hF hu), (matchingPartner_spec hF hu).2, Sym2.mem_mk_right u _⟩

variable [Fintype V]

private lemma two_mul_le_card_of_isMatchingSet {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) :
    2 * F.card ≤ Fintype.card V := by
  classical
  let S : Finset V := F.biUnion fun e ↦ e.toFinset
  have hScard : S.card = 2 * F.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ e ∈ F, e.toFinset.card = 2 := by
        intro e he
        have hedge := hF.1 he
        induction e with
        | h a b =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hedge
          simp [Sym2.toFinset_mk_eq, Finset.card_pair hedge]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint e₁.toFinset e₂.toFinset
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Sym2.mem_toFinset] at hv₁ hv₂
      exact Set.disjoint_left.1 (hF.2 he₁ he₂ hne) hv₁ hv₂
  rw [← hScard]
  exact Finset.card_le_univ S

/-- In `K_n - {m e}`, every unmatched vertex `v_i` has degree `n - 1`. -/
theorem degree_completeGraph_delete_matching_unmatched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    {v : V} (hv : ¬ ∃ e ∈ F, v ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree v = Fintype.card V - 1 := by
  classical
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).neighborFinset v =
      Finset.univ.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.1.symm, fun hne ↦
      ⟨hne.symm, fun hmem ↦ hv ⟨s(v, w), hmem, Sym2.mem_mk_left v w⟩⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- In `K_n - {m e}`, every matched vertex `u_i` has degree `n - 2`. -/
theorem degree_completeGraph_delete_matching_matched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    {u : V} (hu : ∃ e ∈ F, u ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u = Fintype.card V - 2 := by
  classical
  let u' := matchingPartner hF hu
  have hu'_ne : u' ≠ u := (matchingPartner_spec hF hu).1
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).neighborFinset u =
      (Finset.univ.erase u).erase u' := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_matching_iff_eq_matchingPartner hF hu]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hu'_ne, Finset.mem_univ u'⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- For `3 ≤ |V|`, deleting any matching edge set `F` from `K_n` leaves a connected graph. -/
theorem connected_completeGraph_delete_matching {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) (hn : 3 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Connected := by
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl x
  · by_cases hedge : s(x, y) ∈ F
    · have hex : ∃ z : V, z ∉ ({x, y} : Finset V) := by
        by_contra hall
        push Not at hall
        have huniv : (Finset.univ : Finset V) ⊆ {x, y} := fun z _ ↦ hall z
        have hle := (Finset.card_le_card huniv).trans Finset.card_le_two
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨z, hz⟩ := hex
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hxz_not : s(x, z) ∉ F := by
        intro hmem
        have hne_e : s(x, z) ≠ s(x, y) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
          · exact hz.2 h
          · exact hz.1 h2
        exact Set.disjoint_left.1 (hF.2 hmem hedge hne_e)
          (Sym2.mem_mk_left x z) (Sym2.mem_mk_left x y)
      have hzy_not : s(z, y) ∉ F := by
        intro hmem
        have hne_e : s(z, y) ≠ s(x, y) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hz.1 h1
          · exact hz.2 h1
        exact Set.disjoint_left.1 (hF.2 hmem hedge hne_e)
          (Sym2.mem_mk_right z y) (Sym2.mem_mk_right x y)
      have hadj1 : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x z := by
        simp [SimpleGraph.deleteEdges_adj, Ne.symm hz.1, hxz_not]
      have hadj2 : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj z y := by
        simp [SimpleGraph.deleteEdges_adj, hz.2, hzy_not]
      exact hadj1.reachable.trans hadj2.reachable
    · have hadj : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y := by
        simp [SimpleGraph.deleteEdges_adj, hxy, hedge]
      exact hadj.reachable

private lemma three_le_card_of_matching_adj {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) (hFpos : 1 ≤ F.card) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    3 ≤ Fintype.card V := by
  classical
  have h2m := two_mul_le_card_of_isMatchingSet hF
  by_contra hlt
  have hcard2 : Fintype.card V = 2 := by omega
  have hF1 : F.card = 1 := by omega
  obtain ⟨e, heF⟩ := Finset.card_eq_one.1 hF1
  have hedge := hF.1 (heF ▸ Finset.mem_singleton_self e)
  induction e with
  | h a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hedge
    have huniv : (Finset.univ : Finset V) = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ {a, b}) ?_).symm
      rw [Finset.card_pair hedge, Finset.card_univ, hcard2]
    have hxab : x = a ∨ x = b := by
      have : x ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ x
      simpa using this
    have hyab : y = a ∨ y = b := by
      have : y ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ y
      simpa using this
    have hxy_ne : x ≠ y := (SimpleGraph.deleteEdges_adj.1 hxy).1
    have hxy_not : s(x, y) ∉ F := (SimpleGraph.deleteEdges_adj.1 hxy).2
    have hsxy : s(x, y) = s(a, b) := by
      rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
      · exact absurd rfl hxy_ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy_ne
    exact hxy_not (by rw [hsxy, heF]; exact Finset.mem_singleton_self _)

private lemma four_le_card_of_matching_adj_matched {F : Finset (Sym2 V)}
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ∃ e ∈ F, x ∈ e) (hy : ∃ e ∈ F, y ∈ e) :
    4 ≤ Fintype.card V := by
  classical
  have h2m := two_mul_le_card_of_isMatchingSet hF
  have hxy_not : s(x, y) ∉ F := (SimpleGraph.deleteEdges_adj.1 hxy).2
  have hx_mem : s(x, matchingPartner hF hx) ∈ F := (matchingPartner_spec hF hx).2
  have hy_mem : s(y, matchingPartner hF hy) ∈ F := (matchingPartner_spec hF hy).2
  have he_ne : s(x, matchingPartner hF hx) ≠ s(y, matchingPartner hF hy) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (SimpleGraph.deleteEdges_adj.1 hxy).1 h1
    · exact hxy_not (h2 ▸ hx_mem)
  have hsub :
      ({s(x, matchingPartner hF hx), s(y, matchingPartner hF hy)} : Finset (Sym2 V)) ⊆ F := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hx_mem
    · exact hy_mem
  have hcard : 2 ≤ F.card := by
    simpa [Finset.card_pair he_ne] using Finset.card_le_card hsub
  omega

/-- After deleting an edge set `F` from `K_n`, any two neighboring unmatched vertices `v_i, v_j`
have `#(v_i, v_j) = n - 2` common neighbors. -/
theorem commonNeighborCount_matching_unmatched_unmatched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj] {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ¬ ∃ e ∈ F, x ∈ e) (hy : ¬ ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 2 := by
  classical
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      (Finset.univ.erase x).erase y := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ ⟨h.2.1.symm, h.1.1.symm⟩, fun ⟨hzy, hzx⟩ ↦ ?_⟩
    exact ⟨⟨hzx.symm, fun hm ↦ hx ⟨s(x, z), hm, Sym2.mem_mk_left x z⟩⟩,
      ⟨hzy.symm, fun hm ↦ hy ⟨s(y, z), hm, Sym2.mem_mk_left y z⟩⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - {m e}`, an unmatched vertex `v_i` and a neighboring matched vertex `u_j` have
`#(v_i, u_j) = n - 3` common neighbors. -/
theorem commonNeighborCount_matching_unmatched_matched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ¬ ∃ e ∈ F, x ∈ e) (hy : ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 3 := by
  classical
  let y' := matchingPartner hF hy
  have hy'_ne_y : y' ≠ y := (matchingPartner_spec hF hy).1
  have hy'_matched : ∃ e ∈ F, y' ∈ e := matchingPartner_matched hF hy
  have hy'_ne_x : y' ≠ x := fun h ↦ hx (h ▸ hy'_matched)
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      ((Finset.univ.erase x).erase y).erase y' := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_matching_iff_eq_matchingPartner hF hy]
    refine ⟨fun h ↦ ⟨h.2.2, h.2.1.symm, h.1.1.symm⟩, fun ⟨hzy', hzy, hzx⟩ ↦ ?_⟩
    exact ⟨⟨hzx.symm, fun hm ↦ hx ⟨s(x, z), hm, Sym2.mem_mk_left x z⟩⟩, ⟨hzy.symm, hzy'⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy'_ne_y,
      Finset.mem_erase.2 ⟨hy'_ne_x, Finset.mem_univ y'⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - {m e}`, any two neighboring matched vertices `u_i, u_j` have `#(u_i, u_j) = n - 4`
common neighbors. -/
theorem commonNeighborCount_matching_matched_matched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ∃ e ∈ F, x ∈ e) (hy : ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 4 := by
  classical
  let x' := matchingPartner hF hx
  let y' := matchingPartner hF hy
  have hx'_ne_x : x' ≠ x := (matchingPartner_spec hF hx).1
  have hy'_ne_y : y' ≠ y := (matchingPartner_spec hF hy).1
  have hxy_ne : x ≠ y := (SimpleGraph.deleteEdges_adj.1 hxy).1
  have hxy_not : s(x, y) ∉ F := (SimpleGraph.deleteEdges_adj.1 hxy).2
  have hx'_ne_y : x' ≠ y := by
    rintro rfl
    exact hxy_not (matchingPartner_spec hF hx).2
  have hy'_ne_x : y' ≠ x := by
    intro heq
    exact hxy_not (by rw [← heq, Sym2.eq_swap]; exact (matchingPartner_spec hF hy).2)
  have hy'_ne_x' : y' ≠ x' := by
    intro heq
    have hs1 : s(x, x') ∈ F := (matchingPartner_spec hF hx).2
    have hs2 : s(y, y') ∈ F := (matchingPartner_spec hF hy).2
    have he_ne : s(x, x') ≠ s(y, y') := by
      intro hsame
      rw [Sym2.eq_iff] at hsame
      rcases hsame with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy_ne h1
      · exact hy'_ne_x h1.symm
    have hmem1 : y' ∈ (s(x, x') : Set V) := heq ▸ Sym2.mem_mk_right x x'
    have hmem2 : y' ∈ (s(y, y') : Set V) := Sym2.mem_mk_right y y'
    exact Set.disjoint_left.1 (hF.2 hs1 hs2 he_ne) hmem1 hmem2
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      (((Finset.univ.erase x).erase y).erase x').erase y' := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_matching_iff_eq_matchingPartner hF hx,
      mem_matching_iff_eq_matchingPartner hF hy]
    refine ⟨fun h ↦ ⟨h.2.2, h.1.2, h.2.1.symm, h.1.1.symm⟩, fun ⟨hzy', hzx', hzy, hzx⟩ ↦ ?_⟩
    exact ⟨⟨hzx.symm, hzx'⟩, ⟨hzy.symm, hzy'⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy'_ne_x', Finset.mem_erase.2 ⟨hy'_ne_y,
      Finset.mem_erase.2 ⟨hy'_ne_x, Finset.mem_univ y'⟩⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx'_ne_y,
      Finset.mem_erase.2 ⟨hx'_ne_x, Finset.mem_univ x'⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - {m e}` (`1 ≤ m`), any two neighboring unmatched vertices `v_i, v_j` have
Ollivier–Ricci curvature `(n - 2) / (n - 1)`. -/
theorem ollivierRicci_matching_unmatched_unmatched {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    (hFm : F.card = m) (hm : 1 ≤ m) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ¬ ∃ e ∈ F, x ∈ e) (hy : ¬ ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
  have hn := three_le_card_of_matching_adj hF (hFm ▸ hm) hxy
  have hdx := degree_completeGraph_delete_matching_unmatched (F := F) hx
  have hdy := degree_completeGraph_delete_matching_unmatched (F := F) hy
  have hT := commonNeighborCount_matching_unmatched_unmatched hxy hx hy
  have hnR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 2 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) =
        (-1) / ((Fintype.card V : ℝ) - 1) := by
      field_simp [hpos.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

/-- In `K_n - {m e}` (`1 ≤ m`), an unmatched vertex `v_i` and a neighboring matched vertex `u_j`
have Ollivier–Ricci curvature `(n - 3) / (n - 1)`. -/
theorem ollivierRicci_matching_unmatched_matched {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    (hFm : F.card = m) (hm : 1 ≤ m) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ¬ ∃ e ∈ F, x ∈ e) (hy : ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) := by
  have hn := three_le_card_of_matching_adj hF (hFm ▸ hm) hxy
  have hdx := degree_completeGraph_delete_matching_unmatched (F := F) hx
  have hdy := degree_completeGraph_delete_matching_matched hF hy
  have hT := commonNeighborCount_matching_unmatched_matched hF hxy hx hy
  have hnR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 3 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have hmin : min ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
      (Fintype.card V : ℝ) - 2 := min_eq_right (by linarith)
  have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
      (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
  have h1 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) =
        (2 - (Fintype.card V : ℝ)) /
          (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hp1.le hp2.le)
  have h2 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) =
        (-1) / (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hp1.le hp2.le)
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR, hmin] using h1) (by simpa [hdxR, hdyR, hTR, hmax] using h2)
  simpa [hdxR, hdyR, hTR, hmax] using heq

/-- In `K_n - {m e}`, any two neighboring matched vertices `u_i, u_j` have Ollivier–Ricci
curvature `(n - 4) / (n - 2)`. -/
theorem ollivierRicci_matching_matched_matched {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V))) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx : ∃ e ∈ F, x ∈ e) (hy : ∃ e ∈ F, y ∈ e) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 2) := by
  have hn := four_le_card_of_matching_adj_matched hF hxy hx hy
  have hdx := degree_completeGraph_delete_matching_matched hF hx
  have hdy := degree_completeGraph_delete_matching_matched hF hy
  have hT := commonNeighborCount_matching_matched_matched hF hxy hx hy
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 4 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 2)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 2) ≤ 0 := by
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 2)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 2) = 0 := by
      field_simp [hpos.ne']
      ring
    linarith
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

/-- In `K_n - {m e}` (`1 ≤ m`), for every pair of neighboring vertices `x, y`,
`κ(x, y) = #(x, y) / max(d_x, d_y)` and takes the exact piecewise value determined by whether `x`
and `y` are matched or unmatched. -/
theorem ollivierRicci_completeGraph_delete_matching [DecidableEq V] {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    (hFm : F.card = m) (hm : 1 ≤ m) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) ∧
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      if (¬ ∃ e ∈ F, x ∈ e) ∧ (¬ ∃ e ∈ F, y ∈ e) then
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)
      else if (¬ ∃ e ∈ F, x ∈ e) ∨ (¬ ∃ e ∈ F, y ∈ e) then
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1)
      else
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 2) := by
  have hn := three_le_card_of_matching_adj hF (hFm ▸ hm) hxy
  have hnR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  by_cases hx : ∃ e ∈ F, x ∈ e <;> by_cases hy : ∃ e ∈ F, y ∈ e
  · have hn4 := four_le_card_of_matching_adj_matched hF hxy hx hy
    have hcurv := ollivierRicci_matching_matched_matched hF hxy hx hy
    have hdx := degree_completeGraph_delete_matching_matched hF hx
    have hdy := degree_completeGraph_delete_matching_matched hF hy
    have hT := commonNeighborCount_matching_matched_matched hF hxy hx hy
    rw [hdx, hdy, hT]
    simp only [hx, hy, not_true_eq_false, and_self, ↓reduceIte, or_self, hcurv,
      Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 4 ≤ Fintype.card V by omega), Nat.cast_ofNat, max_self, and_self]
  · have hcurv : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) := by
      rw [SimpleGraph.ollivierRicci_comm]
      exact ollivierRicci_matching_unmatched_matched hF hFm hm hxy.symm hy hx
    have hdx := degree_completeGraph_delete_matching_matched hF hx
    have hdy := degree_completeGraph_delete_matching_unmatched (F := F) hy
    have hT : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
        Fintype.card V - 3 := by
      rw [SimpleGraph.commonNeighborCount_symm]
      exact commonNeighborCount_matching_unmatched_matched hF hxy.symm hy hx
    have hmax : max ((Fintype.card V : ℝ) - 2) ((Fintype.card V : ℝ) - 1) =
        (Fintype.card V : ℝ) - 1 := max_eq_right (by linarith)
    rw [hdx, hdy, hT]
    simp only [hx, hy, not_true_eq_false, not_false_eq_true, and_true, ↓reduceIte, or_true,
      hcurv, Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_ofNat, Nat.cast_one, hmax,
      and_self]
  · have hcurv := ollivierRicci_matching_unmatched_matched hF hFm hm hxy hx hy
    have hdx := degree_completeGraph_delete_matching_unmatched (F := F) hx
    have hdy := degree_completeGraph_delete_matching_matched hF hy
    have hT := commonNeighborCount_matching_unmatched_matched hF hxy hx hy
    have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
        (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
    rw [hdx, hdy, hT]
    simp only [hx, hy, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte, true_or,
      hcurv, Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_ofNat, Nat.cast_one, hmax,
      and_self]
  · have hcurv := ollivierRicci_matching_unmatched_unmatched hF hFm hm hxy hx hy
    have hdx := degree_completeGraph_delete_matching_unmatched (F := F) hx
    have hdy := degree_completeGraph_delete_matching_unmatched (F := F) hy
    have hT := commonNeighborCount_matching_unmatched_unmatched hxy hx hy
    rw [hdx, hdy, hT]
    simp only [hx, hy, not_false_eq_true, and_self, ↓reduceIte, hcurv,
      Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
      Nat.cast_sub (show 2 ≤ Fintype.card V by omega), Nat.cast_ofNat, Nat.cast_one, max_self,
      and_self]

/-- Nonnegativity of Ollivier–Ricci curvature on `K_n - {m e}` (`1 ≤ m ≤ ⌊n/2⌋`). -/
theorem ollivierRicci_completeGraph_delete_matching_nonneg {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)))
    (hFm : F.card = m) (hm : 1 ≤ m) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    0 ≤ ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y := by
  classical
  rw [(ollivierRicci_completeGraph_delete_matching hF hFm hm hxy).1]
  exact div_nonneg (Nat.cast_nonneg _) (le_max_of_le_left (Nat.cast_nonneg _))

private lemma graph_eq_transport {G₁ G₂ : SimpleGraph V}
    [d1 : DecidableRel G₁.Adj] [d2 : DecidableRel G₂.Adj] (h : G₁ = G₂) (x y : V) :
    G₁.ollivierRicci x y = G₂.ollivierRicci x y ∧
      G₁.degree x = G₂.degree x ∧
      G₁.degree y = G₂.degree y ∧
      G₁.commonNeighborCount x y = G₂.commonNeighborCount x y := by
  subst h
  obtain rfl : d1 = d2 := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d1 a b) (d2 a b)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- For a complete graph `K_{2m}` with a perfect matching `M` removed, every pair of neighboring
vertices `x, y` has Ollivier–Ricci curvature
`κ(x, y) = #(x, y) / max(d_x, d_y) = (2m - 4) / (2m - 2)` (existence of an edge `hxy`
automatically forces `2 ≤ m`). -/
theorem ollivierRicci_completeGraph_delete_perfectMatching {m : ℕ}
    {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges M.edgeSet).Adj]
    (hM : M.IsPerfectMatching) (hcard : Fintype.card V = 2 * m) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges M.edgeSet).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges M.edgeSet).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges M.edgeSet).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges M.edgeSet).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges M.edgeSet).degree y : ℝ) ∧
    ((⊤ : SimpleGraph V).deleteEdges M.edgeSet).ollivierRicci x y =
      (2 * (m : ℝ) - 4) / (2 * (m : ℝ) - 2) := by
  classical
  let F : Finset (Sym2 V) := M.edgeSet.toFinset
  have hF_coe : (F : Set (Sym2 V)) = M.edgeSet := Set.coe_toFinset M.edgeSet
  have hF_match : (⊤ : SimpleGraph V).IsMatchingSet (F : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hF_coe] at he
      exact M.edgeSet_subset he
    · intro e₁ he₁ e₂ he₂ hne
      rw [hF_coe] at he₁ he₂
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      induction e₁ with
      | h a b =>
        induction e₂ with
        | h c d =>
          change M.Adj a b at he₁
          change M.Adj c d at he₂
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
          · exact hne (by rw [hM.1.eq_of_adj_left he₁ he₂])
          · exact hne (by rw [hM.1.eq_of_adj_left he₁ he₂.symm, Sym2.eq_swap])
          · exact hne (by rw [hM.1.eq_of_adj_left he₁.symm he₂, Sym2.eq_swap])
          · exact hne (by rw [hM.1.eq_of_adj_left he₁.symm he₂.symm])
  have hcov : ∀ v : V, ∃ e ∈ F, v ∈ e := fun v ↦ by
    obtain ⟨w, hw, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM) v
    exact ⟨s(v, w), Set.mem_toFinset.2 hw, Sym2.mem_mk_left v w⟩
  have hGeq : (⊤ : SimpleGraph V).deleteEdges M.edgeSet =
      (⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V)) := by
    rw [hF_coe]
  have hxyF : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y := by
    rwa [← hGeq]
  have hx := hcov x
  have hy := hcov y
  have hn4 := four_le_card_of_matching_adj_matched hF_match hxyF hx hy
  have hcurv := ollivierRicci_matching_matched_matched hF_match hxyF hx hy
  have hdx := degree_completeGraph_delete_matching_matched hF_match hx
  have hdy := degree_completeGraph_delete_matching_matched hF_match hy
  have hT := commonNeighborCount_matching_matched_matched hF_match hxyF hx hy
  obtain ⟨hR, hDx, hDy, hC⟩ := graph_eq_transport hGeq x y
  rw [hR, hDx, hDy, hC, hcurv, hdx, hdy, hT,
    Nat.cast_sub (show 4 ≤ Fintype.card V by omega),
    Nat.cast_sub (show 2 ≤ Fintype.card V by omega), hcard]
  simp [max_self]

/-- Concrete witness on `K_6 - {2e}`: deleting the two disjoint edges `{0, 1}` and `{2, 3}` from
`K_6` yields a connected graph on `Fin 6` where `κ(4, 5) = 4/5`, `κ(4, 0) = 3/5`, and
`κ(0, 2) = 2/4 = 1/2`. -/
theorem witness_k6_delete_two_matching :
    let F : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3)}
    (⊤ : SimpleGraph (Fin 6)).IsMatchingSet (F : Set (Sym2 (Fin 6))) ∧ F.card = 2 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Connected ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 4 5 =
        4 / 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 4 0 =
        3 / 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 0 2 =
        1 / 2 := by
  intro F
  have hF : (⊤ : SimpleGraph (Fin 6)).IsMatchingSet (F : Set (Sym2 (Fin 6))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e₁ he₁ e₂ he₂ hne
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · simp only [Set.disjoint_left, SetLike.mem_coe]; decide
      · simp only [Set.disjoint_left, SetLike.mem_coe]; decide
      · exact absurd rfl hne
  have hFm : F.card = 2 := by decide
  have hconn : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Connected :=
    connected_completeGraph_delete_matching hF (by norm_num)
  have h4 : ¬ ∃ e ∈ F, (4 : Fin 6) ∈ e := by
    rintro ⟨e, he, hmem⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> revert hmem <;> decide
  have h5 : ¬ ∃ e ∈ F, (5 : Fin 6) ∈ e := by
    rintro ⟨e, he, hmem⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> revert hmem <;> decide
  have h0 : ∃ e ∈ F, (0 : Fin 6) ∈ e := ⟨s(0, 1), by simp [F], by decide⟩
  have h2 : ∃ e ∈ F, (2 : Fin 6) ∈ e := ⟨s(2, 3), by simp [F], by decide⟩
  have hadj45 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 4 5 := by
    decide
  have hadj40 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 4 0 := by
    decide
  have hadj02 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 0 2 := by
    decide
  refine ⟨hF, hFm, hconn, ?_, ?_, ?_⟩
  · have h := ollivierRicci_matching_unmatched_unmatched hF hFm (by norm_num) hadj45 h4 h5
    norm_num at h
    exact h
  · have h := ollivierRicci_matching_unmatched_matched hF hFm (by norm_num) hadj40 h4 h0
    norm_num at h
    exact h
  · have h := ollivierRicci_matching_matched_matched hF hadj02 h0 h2
    norm_num at h
    exact h

end MatchingStructure

end Papers.arxiv_2605_30830
