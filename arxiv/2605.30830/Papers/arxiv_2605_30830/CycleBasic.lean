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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2605_30830.Curvature

/-!
# Cycle Edge Removal: Structure, Triangle Counts, and Jost–Liu Tight Cases

This module formalizes the structural preliminaries, Lemma 4.7, and the Jost–Liu-tight cases of
Proposition 4.8 of Asai and Yamada (`arXiv:2605.30830v2`, Section 4.3) for graphs `K_n - C_m`
obtained by deleting the edges of an `m`-cycle subgraph `C` (`m ≥ 3`) from a complete graph `K_n`,
stated directly on canonical `SimpleGraph.cycleGraph`, `SimpleGraph.Subgraph`,
`SimpleGraph.deleteEdges`, `SimpleGraph.commonNeighborCount`, and `SimpleGraph.ollivierRicci`
carriers:

1. **Cycle subgraph structure**:
   cyclic `ZMod m` parameterization `exists_zmod_param_of_iso_cycleGraph` for any subgraph `C` of
   `⊤ : SimpleGraph V` with `Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)`, vertex degrees in
   `(⊤ : SimpleGraph V).deleteEdges C.edgeSet` (`n - 1` off `C.verts`, `n - 3` on `C.verts`), and
   connectedness (for `3 ≤ m ≤ n - 1`, and for `m = n ≥ 6`).
2. **Common-neighbor / triangle counts (`Lemma 4.7`)**:
   - `commonNeighborCount_cycle_off_off` (`#(v_i, v_j) = n - 2`),
   - `commonNeighborCount_cycle_off_on` (`#(v_i, u_j) = n - 4`),
   - `commonNeighborCount_cycle_on_on_four` (`#(u_i, u_j) = n - 4` when `m = 4`),
   - `commonNeighborCount_cycle_on_on_shared` (`#(u_i, u_j) = n - 5` when `m ≥ 5` and `u_i, u_j`
     share a common non-neighbor),
   - `commonNeighborCount_cycle_on_on_disjoint` (`#(u'_i, u'_j) = n - 6` when `m ≥ 6` and
     `u'_i, u'_j` have disjoint non-neighbor sets).
3. **Jost–Liu-tight Ollivier–Ricci curvatures (`Proposition 4.8`, tight cases)**:
   - `ollivierRicci_cycle_off_off` (`(n - 2) / (n - 1)`),
   - `ollivierRicci_cycle_off_on_small` (`(n - 4) / (n - 1)` when `n ≤ 5`),
   - `ollivierRicci_cycle_on_on_four` (`(n - 4) / (n - 3)` when `m = 4`),
   - `ollivierRicci_cycle_on_on_shared` (`(n - 5) / (n - 3)` when `m ≥ 5` and `u_i, u_j` share a
     common non-neighbor).

## Main declarations

- `Papers.arxiv_2605_30830.zmod_natCast_ne_zero`,
  `Papers.arxiv_2605_30830.zmod_cycle_three_distinct`,
  `Papers.arxiv_2605_30830.exists_zmod_param_of_iso_cycleGraph`,
  `Papers.arxiv_2605_30830.degree_completeGraph_delete_cycle_off`,
  `Papers.arxiv_2605_30830.degree_completeGraph_delete_cycle_on`,
  `Papers.arxiv_2605_30830.connected_completeGraph_delete_cycle`.
- `Papers.arxiv_2605_30830.commonNeighborCount_cycle_off_off`,
  `Papers.arxiv_2605_30830.commonNeighborCount_cycle_off_on`,
  `Papers.arxiv_2605_30830.commonNeighborCount_cycle_on_on_four`,
  `Papers.arxiv_2605_30830.commonNeighborCount_cycle_on_on_shared`,
  `Papers.arxiv_2605_30830.commonNeighborCount_cycle_on_on_disjoint`.
- `Papers.arxiv_2605_30830.ollivierRicci_cycle_off_off`,
  `Papers.arxiv_2605_30830.ollivierRicci_cycle_off_on_small`,
  `Papers.arxiv_2605_30830.ollivierRicci_cycle_on_on_four`,
  `Papers.arxiv_2605_30830.ollivierRicci_cycle_on_on_shared`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Section 4.3):
  - Lemma 4.7:
    `commonNeighborCount_cycle_off_off`,
    `commonNeighborCount_cycle_off_on`,
    `commonNeighborCount_cycle_on_on_four`,
    `commonNeighborCount_cycle_on_on_shared`,
    `commonNeighborCount_cycle_on_on_disjoint`.
  - Proposition 4.8 (Jost–Liu-tight cases):
    `ollivierRicci_cycle_off_off`,
    `ollivierRicci_cycle_off_on_small`,
    `ollivierRicci_cycle_on_on_four`,
    `ollivierRicci_cycle_on_on_shared`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_30830

section CycleStructure

variable {V : Type*}

/-- For `1 ≤ k < m`, the natural-number cast `(k : ZMod m)` is nonzero. -/
theorem zmod_natCast_ne_zero {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < m) :
    ((k : ℕ) : ZMod m) ≠ 0 := by
  have _ : NeZero m := ⟨by omega⟩
  intro h0
  have hval : ((k : ℕ) : ZMod m).val = 0 := by
    rw [h0, ZMod.val_zero]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk2] at hval
  omega

/-- For `m ≥ 3`, the elements `i`, `i + 1`, and `i - 1` of `ZMod m` are pairwise distinct. -/
theorem zmod_cycle_three_distinct {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    i ≠ i + 1 ∧ i ≠ i - 1 ∧ i + 1 ≠ i - 1 := by
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
  refine ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h1 (by linear_combination h),
    fun h ↦ h2 (by linear_combination h)⟩

private lemma zmod4_adj_eq {i j : ZMod 4} (hij : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1) :
    j = i + 2 := by
  revert i j
  decide

private noncomputable def cycleEdgeSet (m : ℕ) [NeZero m] (c : ZMod m ↪ V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.image fun i : ZMod m ↦ s(c i, c (i + 1))

private noncomputable abbrev completeGraphDeleteCycle (V : Type*) (m : ℕ) [NeZero m]
    (c : ZMod m ↪ V) : SimpleGraph V :=
  (⊤ : SimpleGraph V).deleteEdges (cycleEdgeSet m c : Set (Sym2 V))

private lemma mem_cycleEdgeSet_iff {m : ℕ} [NeZero m] {c : ZMod m ↪ V} {x y : V} :
    s(x, y) ∈ cycleEdgeSet m c ↔
      ∃ i : ZMod m, (x = c i ∧ y = c (i + 1)) ∨ (x = c (i + 1) ∧ y = c i) := by
  classical
  simp only [cycleEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rw [Sym2.eq_iff] at hi
    exact ⟨i, hi.imp (fun h ↦ ⟨h.1.symm, h.2.symm⟩) (fun h ↦ ⟨h.2.symm, h.1.symm⟩)⟩
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    rw [Sym2.eq_iff]
    exact h.imp (fun h' ↦ ⟨h'.1.symm, h'.2.symm⟩) (fun h' ↦ ⟨h'.2.symm, h'.1.symm⟩)

private lemma mem_cycleEdgeSet_cycle_iff {m : ℕ} [NeZero m] (c : ZMod m ↪ V) (i j : ZMod m) :
    s(c i, c j) ∈ cycleEdgeSet m c ↔ j = i + 1 ∨ j = i - 1 := by
  rw [mem_cycleEdgeSet_iff]
  constructor
  · rintro ⟨k, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · have hk := c.injective hi
      have hj' := c.injective hj
      exact Or.inl (by linear_combination hj' - hk)
    · have hk := c.injective hi
      have hj' := c.injective hj
      exact Or.inr (by linear_combination hj' - hk)
  · rintro (rfl | rfl)
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨i - 1, Or.inr ⟨?_, rfl⟩⟩
      congr 1
      ring

private lemma notMem_cycleEdgeSet_of_notMem_range {m : ℕ} [NeZero m] (c : ZMod m ↪ V) {x : V}
    (hx : x ∉ Set.range c) (y : V) :
    s(x, y) ∉ cycleEdgeSet m c := by
  rw [mem_cycleEdgeSet_iff]
  rintro ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact hx ⟨_, rfl⟩

private lemma completeGraphDeleteCycle_adj_cycle_iff {m : ℕ} [NeZero m]
    (c : ZMod m ↪ V) (i j : ZMod m) :
    (completeGraphDeleteCycle V m c).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 := by
  simp only [completeGraphDeleteCycle, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
    Finset.mem_coe, mem_cycleEdgeSet_cycle_iff, c.injective.ne_iff]
  tauto

private lemma fin_val_eq_one_iff {m : ℕ} (hm : 3 ≤ m) [NeZero m] (u : Fin m) :
    u.val = 1 ↔ u = 1 := by
  have h1 : (1 : Fin m).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun hu ↦ Fin.ext (hu.trans h1.symm), fun hu ↦ hu ▸ h1⟩

private lemma exists_zmod_embedding_of_iso_cycleGraph {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {C : (⊤ : SimpleGraph V).Subgraph} (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) :
    ∃ c : ZMod m ↪ V, Set.range c = C.verts ∧
      (cycleEdgeSet m c : Set (Sym2 V)) = C.edgeSet ∧
      (⊤ : SimpleGraph V).deleteEdges C.edgeSet = completeGraphDeleteCycle V m c := by
  obtain ⟨e⟩ := hC
  let φ : ZMod m ≃+* Fin m := (ZMod.finEquiv m).symm
  let c : ZMod m ↪ V :=
    ⟨fun i ↦ (e (φ i)).1, fun i j h ↦ φ.injective (e.injective (Subtype.ext h))⟩
  have hc_apply : ∀ i : ZMod m, c i = (e (φ i)).1 := fun _ ↦ rfl
  have hverts : Set.range c = C.verts := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e (φ i)).2
    · intro hx
      refine ⟨φ.symm (e.symm ⟨x, hx⟩), ?_⟩
      simp [hc_apply]
  have hadj_iff : ∀ i j : ZMod m,
      (SimpleGraph.cycleGraph m).Adj (φ i) (φ j) ↔ j = i + 1 ∨ j = i - 1 := by
    intro i j
    rw [SimpleGraph.cycleGraph_adj', fin_val_eq_one_iff hm, fin_val_eq_one_iff hm]
    have h1 : φ i - φ j = 1 ↔ j = i - 1 := by
      rw [← map_sub, ← map_one φ, φ.injective.eq_iff]
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    have h2 : φ j - φ i = 1 ↔ j = i + 1 := by
      rw [← map_sub, ← map_one φ, φ.injective.eq_iff]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [h1, h2, or_comm]
  have hedges : (cycleEdgeSet m c : Set (Sym2 V)) = C.edgeSet := by
    ext d
    induction d with
    | h x y =>
      simp only [Finset.mem_coe, SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · intro hmem
        rw [mem_cycleEdgeSet_iff] at hmem
        rcases hmem with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hcyc : (SimpleGraph.cycleGraph m).Adj (φ i) (φ (i + 1)) :=
            (hadj_iff i (i + 1)).2 (Or.inl rfl)
          have hcoe : C.coe.Adj (e (φ i)) (e (φ (i + 1))) := e.map_adj_iff.2 hcyc
          rwa [SimpleGraph.Subgraph.coe_adj] at hcoe
        · have hcyc : (SimpleGraph.cycleGraph m).Adj (φ i) (φ (i + 1)) :=
            (hadj_iff i (i + 1)).2 (Or.inl rfl)
          have hcoe : C.coe.Adj (e (φ i)) (e (φ (i + 1))) := e.map_adj_iff.2 hcyc
          rw [SimpleGraph.Subgraph.coe_adj] at hcoe
          exact hcoe.symm
      · intro hadj
        have hx : x ∈ C.verts := C.edge_vert hadj
        have hy : y ∈ C.verts := C.edge_vert hadj.symm
        let i : ZMod m := φ.symm (e.symm ⟨x, hx⟩)
        let j : ZMod m := φ.symm (e.symm ⟨y, hy⟩)
        have hci : c i = x := by simp [hc_apply, i]
        have hcj : c j = y := by simp [hc_apply, j]
        have hcoe : C.coe.Adj (e (φ i)) (e (φ j)) := by
          simp only [i, j, RingEquiv.apply_symm_apply, RelIso.apply_symm_apply,
            SimpleGraph.Subgraph.coe_adj, hadj]
        have hcyc : (SimpleGraph.cycleGraph m).Adj (φ i) (φ j) := e.map_adj_iff.1 hcoe
        rw [← hci, ← hcj, mem_cycleEdgeSet_cycle_iff]
        exact (hadj_iff i j).1 hcyc
  refine ⟨c, hverts, hedges, ?_⟩
  rw [completeGraphDeleteCycle, hedges]

/-- Cyclic `ZMod m` parameterization of any subgraph `C` of `K_n` isomorphic to `C_m` (`m ≥ 3`):
`C.verts = Set.range c`, an edge `{x, y}` is present in `K_n - C_m` iff `x ≠ y` and `{x, y}` is
not a consecutive cycle pair `{c k, c (k + 1)}`, and two cycle vertices `c i, c j` are adjacent in
`K_n - C_m` iff `j ∉ {i, i + 1, i - 1}`. -/
theorem exists_zmod_param_of_iso_cycleGraph {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {C : (⊤ : SimpleGraph V).Subgraph} (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) :
    ∃ c : ZMod m ↪ V, Set.range c = C.verts ∧
      (∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
        x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k)) ∧
      (∀ i j : ZMod m, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
        j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1) := by
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  refine ⟨c, hverts, fun x y ↦ ?_, fun i j ↦ ?_⟩
  · rw [hG, completeGraphDeleteCycle, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, mem_cycleEdgeSet_iff]
  · rw [hG, completeGraphDeleteCycle_adj_cycle_iff c i j]

variable [Fintype V]

private lemma card_le_of_iso_cycleGraph {m : ℕ} (hm : 3 ≤ m)
    {C : (⊤ : SimpleGraph V).Subgraph} (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) :
    m ≤ Fintype.card V := by
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, _, _, _⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  simpa [ZMod.card] using Fintype.card_le_of_injective c c.injective

private lemma graph_eq_transport {G₁ G₂ : SimpleGraph V}
    [d1 : DecidableRel G₁.Adj] [d2 : DecidableRel G₂.Adj] (h : G₁ = G₂) (x y : V) :
    G₁.ollivierRicci x y = G₂.ollivierRicci x y ∧
      G₁.degree x = G₂.degree x ∧
      G₁.degree y = G₂.degree y ∧
      G₁.commonNeighborCount x y = G₂.commonNeighborCount x y := by
  subst h
  obtain rfl : d1 = d2 := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d1 a b) (d2 a b)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- In `K_n - C_m`, every off-cycle vertex `v_i ∉ C.verts` has degree `n - 1`. -/
theorem degree_completeGraph_delete_cycle_off {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] {v : V} (hv : v ∉ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree v = Fintype.card V - 1 := by
  classical
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).neighborFinset v =
      Finset.univ.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      SimpleGraph.Subgraph.mem_edgeSet, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.1.symm, fun hwv ↦ ⟨hwv.symm, fun hadj ↦ hv (C.edge_vert hadj)⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma degree_completeGraphDeleteCycle_on_zmod {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    (c : ZMod m ↪ V) [DecidableRel (completeGraphDeleteCycle V m c).Adj] (i : ZMod m) :
    (completeGraphDeleteCycle V m c).degree (c i) = Fintype.card V - 3 := by
  classical
  let S : Finset (ZMod m) := insert i (insert (i + 1) {i - 1})
  obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct hm i
  have hS_card : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hnbr : (completeGraphDeleteCycle V m c).neighborFinset (c i) = Finset.univ \ S.map c := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, completeGraphDeleteCycle,
      SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_map, S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwi, hnot⟩ ⟨k, rfl | rfl | rfl, rfl⟩
      · exact hwi rfl
      · exact hnot ((mem_cycleEdgeSet_cycle_iff c i (i + 1)).2 (Or.inl rfl))
      · exact hnot ((mem_cycleEdgeSet_cycle_iff c i (i - 1)).2 (Or.inr rfl))
    · intro hw
      refine ⟨fun h ↦ hw ⟨i, Or.inl rfl, h⟩, fun hmem ↦ ?_⟩
      rw [mem_cycleEdgeSet_iff] at hmem
      rcases hmem with ⟨k, ⟨hi, hwk⟩ | ⟨hi, hwk⟩⟩
      · obtain rfl := c.injective hi
        exact hw ⟨i + 1, Or.inr (Or.inl rfl), hwk.symm⟩
      · have hki : k = i - 1 := by linear_combination -(c.injective hi)
        exact hw ⟨i - 1, Or.inr (Or.inr rfl), by rw [← hki, hwk]⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map, hS_card]

/-- In `K_n - C_m` (`m ≥ 3`), every cycle vertex `u_i ∈ C.verts` has degree `n - 3`. -/
theorem degree_completeGraph_delete_cycle_on {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {u : V} (hu : u ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree u = Fintype.card V - 3 := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  rw [← hverts] at hu
  obtain ⟨i, rfl⟩ := hu
  rw [(graph_eq_transport hG (c i) (c i)).2.1]
  exact degree_completeGraphDeleteCycle_on_zmod hm c i

/-- Connectedness of `K_n - C_m`: connected whenever `3 ≤ m ≤ n - 1`, and also when `m = n ≥ 6`. -/
theorem connected_completeGraph_delete_cycle {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    (hm : 3 ≤ m) (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe))
    (hn6 : m = Fintype.card V → 6 ≤ m) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Connected := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  have hn := card_le_of_iso_cycleGraph hm hC
  obtain ⟨c, _, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  rw [hG]
  have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  by_cases hlt : m < Fintype.card V
  · have hex : ∃ v₁ : V, v₁ ∉ Set.range c := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ : Finset V) ⊆ Finset.univ.image c := fun z _ ↦ by
        obtain ⟨i, rfl⟩ := hall z
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hcard := Finset.card_le_card huniv
      rw [Finset.card_univ, Finset.card_image_of_injective _ c.injective, Finset.card_univ,
        ZMod.card] at hcard
      omega
    obtain ⟨v₁, hv₁⟩ := hex
    have hv₁_adj : ∀ w : V, w ≠ v₁ → (completeGraphDeleteCycle V m c).Adj v₁ w :=
      fun w hw ↦ SimpleGraph.deleteEdges_adj.2
        ⟨hw.symm, notMem_cycleEdgeSet_of_notMem_range c hv₁ w⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hx : (completeGraphDeleteCycle V m c).Reachable v₁ x := by
      by_cases hxv : x = v₁
      · subst hxv; exact SimpleGraph.Reachable.refl _
      · exact (hv₁_adj x hxv).reachable
    have hy : (completeGraphDeleteCycle V m c).Reachable v₁ y := by
      by_cases hyv : y = v₁
      · subst hyv; exact SimpleGraph.Reachable.refl _
      · exact (hv₁_adj y hyv).reachable
    exact hx.symm.trans hy
  · have heq : m = Fintype.card V := by omega
    have hm6 : 6 ≤ m := hn6 heq
    have hsurj : Function.Surjective c := by
      have hcard : Fintype.card (ZMod m) = Fintype.card V := by rw [ZMod.card, heq]
      exact (Fintype.bijective_iff_injective_and_card c).2 ⟨c.injective, hcard⟩ |>.2
    have h1 := zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
    have h2 := zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
    have h3 := zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
    have h4 := zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
    have hadj2 : ∀ i : ZMod m, (completeGraphDeleteCycle V m c).Adj (c i) (c (i + 2)) := by
      intro i
      rw [completeGraphDeleteCycle_adj_cycle_iff]
      exact ⟨fun h ↦ h2 (by simpa using (show (2 : ZMod m) = 0 by linear_combination h)),
        fun h ↦ h1 (by simpa using (show (1 : ZMod m) = 0 by linear_combination h)),
        fun h ↦ h3 (by simpa using (show (3 : ZMod m) = 0 by linear_combination h))⟩
    have hadj3 : ∀ i : ZMod m, (completeGraphDeleteCycle V m c).Adj (c i) (c (i + 3)) := by
      intro i
      rw [completeGraphDeleteCycle_adj_cycle_iff]
      exact ⟨fun h ↦ h3 (by simpa using (show (3 : ZMod m) = 0 by linear_combination h)),
        fun h ↦ h2 (by simpa using (show (2 : ZMod m) = 0 by linear_combination h)),
        fun h ↦ h4 (by simpa using (show (4 : ZMod m) = 0 by linear_combination h))⟩
    have hstep : ∀ i : ZMod m, (completeGraphDeleteCycle V m c).Reachable (c i) (c (i + 1)) := by
      intro i
      have hp1 := (hadj3 i).reachable
      have hp2 := (hadj2 (i + 1)).symm.reachable
      have hp3 : i + 1 + 2 = i + 3 := by ring
      rw [hp3] at hp2
      exact hp1.trans hp2
    have hzero : ∀ k : ℕ, (completeGraphDeleteCycle V m c).Reachable (c 0) (c (k : ZMod m)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : ((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1 := Nat.cast_succ k
        rw [hk]
        exact ih.trans (hstep _)
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    obtain ⟨i, rfl⟩ := hsurj x
    obtain ⟨j, rfl⟩ := hsurj y
    have hi : (completeGraphDeleteCycle V m c).Reachable (c 0) (c i) := by
      simpa [ZMod.natCast_zmod_val] using hzero i.val
    have hj : (completeGraphDeleteCycle V m c).Reachable (c 0) (c j) := by
      simpa [ZMod.natCast_zmod_val] using hzero j.val
    exact hi.symm.trans hj

/-- In `K_n - C_m`, any two neighboring off-cycle vertices `v_i, v_j` have `#(v_i, v_j) = n - 2`
common neighbors. -/
theorem commonNeighborCount_cycle_off_off {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∉ C.verts) (hy : y ∉ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y = Fintype.card V - 2 := by
  classical
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset x y =
      (Finset.univ.erase x).erase y := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, SimpleGraph.Subgraph.mem_edgeSet, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h ↦ ⟨h.2.1.symm, h.1.1.symm⟩, fun ⟨hzy, hzx⟩ ↦
      ⟨⟨hzx.symm, fun h ↦ hx (C.edge_vert h)⟩, ⟨hzy.symm, fun h ↦ hy (C.edge_vert h)⟩⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

private lemma commonNeighborCount_cycle_off_on_zmod {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    (c : ZMod m ↪ V) [DecidableRel (completeGraphDeleteCycle V m c).Adj] {v : V}
    (hv : v ∉ Set.range c) (j : ZMod m) :
    (completeGraphDeleteCycle V m c).commonNeighborCount v (c j) = Fintype.card V - 4 := by
  classical
  let S : Finset (ZMod m) := insert j (insert (j + 1) {j - 1})
  obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct hm j
  have hS_card : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hv_not_S : v ∉ S.map c := by
    simp only [Finset.mem_map]
    rintro ⟨k, _, rfl⟩
    exact hv ⟨k, rfl⟩
  have hset : (completeGraphDeleteCycle V m c).commonNeighborFinset v (c j) =
      Finset.univ \ insert v (S.map c) := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, completeGraphDeleteCycle,
      SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map, S, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hzv, _⟩, ⟨hzj, hnot⟩⟩ (rfl | ⟨k, rfl | rfl | rfl, rfl⟩)
      · exact hzv rfl
      · exact hzj rfl
      · exact hnot ((mem_cycleEdgeSet_cycle_iff c j (j + 1)).2 (Or.inl rfl))
      · exact hnot ((mem_cycleEdgeSet_cycle_iff c j (j - 1)).2 (Or.inr rfl))
    · intro hz
      push Not at hz
      refine ⟨⟨hz.1.symm, notMem_cycleEdgeSet_of_notMem_range c hv z⟩,
        ⟨fun h ↦ hz.2 j (Or.inl rfl) h, fun hmem ↦ ?_⟩⟩
      rw [mem_cycleEdgeSet_iff] at hmem
      rcases hmem with ⟨k, ⟨hj, hzk⟩ | ⟨hj, hzk⟩⟩
      · obtain rfl := c.injective hj
        exact hz.2 (j + 1) (Or.inr (Or.inl rfl)) hzk.symm
      · have hkj : k = j - 1 := by linear_combination -(c.injective hj)
        exact hz.2 (j - 1) (Or.inr (Or.inr rfl)) (by rw [← hkj, hzk])
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_insert_of_notMem hv_not_S, Finset.card_map, hS_card]

/-- In `K_n - C_m` (`m ≥ 3`), an off-cycle vertex `v_i ∉ C.verts` and a cycle vertex
`u_j ∈ C.verts` have `#(v_i, u_j) = n - 4` common neighbors. -/
theorem commonNeighborCount_cycle_off_on {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {v u : V}
    (hv : v ∉ C.verts) (hu : u ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount v u = Fintype.card V - 4 := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  rw [← hverts] at hv hu
  obtain ⟨j, rfl⟩ := hu
  rw [(graph_eq_transport hG v (c j)).2.2.2]
  exact commonNeighborCount_cycle_off_on_zmod hm c hv j

private lemma commonNeighborCount_cycle_on_on_four_zmod (c : ZMod 4 ↪ V)
    [DecidableRel (completeGraphDeleteCycle V 4 c).Adj] {i j : ZMod 4}
    (hij : (completeGraphDeleteCycle V 4 c).Adj (c i) (c j)) :
    (completeGraphDeleteCycle V 4 c).commonNeighborCount (c i) (c j) = Fintype.card V - 4 := by
  rw [completeGraphDeleteCycle_adj_cycle_iff] at hij
  obtain rfl : j = i + 2 := zmod4_adj_eq hij
  classical
  have hset : (completeGraphDeleteCycle V 4 c).commonNeighborFinset (c i) (c (i + 2)) =
      Finset.univ \ (Finset.univ : Finset (ZMod 4)).map c := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, completeGraphDeleteCycle,
      SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨⟨hzi, hnoti⟩, ⟨hzj, _⟩⟩ ⟨k, rfl⟩
      have hk_cases : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i - 1 := by
        have h4 : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = -1 := by decide
        rcases h4 (k - i) with h | h | h | h
        · exact Or.inl (by linear_combination h)
        · exact Or.inr (Or.inl (by linear_combination h))
        · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
        · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact hzi rfl
      · exact hnoti ((mem_cycleEdgeSet_cycle_iff c i (i + 1)).2 (Or.inl rfl))
      · exact hzj rfl
      · exact hnoti ((mem_cycleEdgeSet_cycle_iff c i (i - 1)).2 (Or.inr rfl))
    · intro hz
      have hnot_range : z ∉ Set.range c := fun ⟨k, hk⟩ ↦ hz ⟨k, hk⟩
      have hnot_symm : ∀ a : ZMod 4, s(c a, z) ∉ cycleEdgeSet 4 c := fun a hm ↦
        notMem_cycleEdgeSet_of_notMem_range c hnot_range (c a) (Sym2.eq_swap ▸ hm)
      exact ⟨⟨fun h ↦ hnot_range ⟨i, h⟩, hnot_symm i⟩,
        ⟨fun h ↦ hnot_range ⟨i + 2, h⟩, hnot_symm (i + 2)⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
    Finset.card_univ, ZMod.card]

/-- In `K_n - C_4`, any two neighboring cycle vertices `x, y ∈ C.verts` have `#(x, y) = n - 4`
common neighbors. -/
theorem commonNeighborCount_cycle_on_on_four {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 4 ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y = Fintype.card V - 4 := by
  classical
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph (by norm_num) hC
  rw [← hverts] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : (completeGraphDeleteCycle V 4 c).Adj (c i) (c j) := hG ▸ hxy
  rw [(graph_eq_transport hG (c i) (c j)).2.2.2]
  exact commonNeighborCount_cycle_on_on_four_zmod c hij

private lemma commonNeighborCount_cycle_on_on_shared_zmod {m : ℕ} (hm : 5 ≤ m) [NeZero m]
    (c : ZMod m ↪ V) [DecidableRel (completeGraphDeleteCycle V m c).Adj] {i j : ZMod m}
    (hij : (completeGraphDeleteCycle V m c).Adj (c i) (c j))
    (hshared : ∃ w : V, ¬ (completeGraphDeleteCycle V m c).Adj (c i) w ∧
      ¬ (completeGraphDeleteCycle V m c).Adj (c j) w) :
    (completeGraphDeleteCycle V m c).commonNeighborCount (c i) (c j) = Fintype.card V - 5 := by
  classical
  rw [completeGraphDeleteCycle_adj_cycle_iff] at hij
  obtain ⟨w, hni, hnj⟩ := hshared
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
  have h3 : (3 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
  have h4 : (4 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
  have hj_cases : j = i + 2 ∨ j = i - 2 := by
    by_cases hwi : w = c i
    · subst hwi
      exfalso
      exact hnj ((completeGraphDeleteCycle_adj_cycle_iff c j i).2
        ⟨hij.1.symm, fun h ↦ hij.2.2 (by linear_combination -h),
         fun h ↦ hij.2.1 (by linear_combination -h)⟩)
    · by_cases hwj : w = c j
      · subst hwj
        exfalso
        exact hni ((completeGraphDeleteCycle_adj_cycle_iff c i j).2 hij)
      · have hwi_mem : s(c i, w) ∈ cycleEdgeSet m c := by
          by_contra hnot
          exact hni (SimpleGraph.deleteEdges_adj.2 ⟨Ne.symm hwi, hnot⟩)
        have hwj_mem : s(c j, w) ∈ cycleEdgeSet m c := by
          by_contra hnot
          exact hnj (SimpleGraph.deleteEdges_adj.2 ⟨Ne.symm hwj, hnot⟩)
        rw [mem_cycleEdgeSet_iff] at hwi_mem hwj_mem
        have hwi_eq : w = c (i + 1) ∨ w = c (i - 1) := by
          rcases hwi_mem with ⟨ki, ⟨hi1, hw1⟩ | ⟨hi1, hw1⟩⟩
          · obtain rfl := c.injective hi1
            exact Or.inl hw1
          · have hki : ki = i - 1 := by linear_combination -(c.injective hi1)
            exact Or.inr (hw1.trans (congrArg c hki))
        have hwj_eq : w = c (j + 1) ∨ w = c (j - 1) := by
          rcases hwj_mem with ⟨kj, ⟨hj1, hw2⟩ | ⟨hj1, hw2⟩⟩
          · obtain rfl := c.injective hj1
            exact Or.inl hw2
          · have hkj : kj = j - 1 := by linear_combination -(c.injective hj1)
            exact Or.inr (hw2.trans (congrArg c hkj))
        rcases hwi_eq with hwi1 | hwi1 <;> rcases hwj_eq with hwj1 | hwj1
        · exfalso
          exact hij.1 (by linear_combination c.injective (hwj1.symm.trans hwi1))
        · exact Or.inl (by linear_combination c.injective (hwj1.symm.trans hwi1))
        · exact Or.inr (by linear_combination c.injective (hwj1.symm.trans hwi1))
        · exfalso
          exact hij.1 (by linear_combination c.injective (hwj1.symm.trans hwi1))
  have hstep2 : ∀ k : ZMod m,
      (completeGraphDeleteCycle V m c).commonNeighborCount (c k) (c (k + 2)) =
        Fintype.card V - 5 := by
    intro k
    let S : Finset (ZMod m) :=
      insert (k - 1) (insert k (insert (k + 1) (insert (k + 2) {k + 3})))
    have hS_card : S.card = 5 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; exact h1 (by linear_combination -h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h2 (by linear_combination -h)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h2 (by linear_combination -h),
          fun h ↦ h3 (by linear_combination -h)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h2 (by linear_combination -h),
          fun h ↦ h3 (by linear_combination -h), fun h ↦ h4 (by linear_combination -h)⟩
    have hset : (completeGraphDeleteCycle V m c).commonNeighborFinset (c k) (c (k + 2)) =
        Finset.univ \ S.map c := by
      ext z
      simp only [SimpleGraph.mem_commonNeighborFinset, completeGraphDeleteCycle,
        SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_map, S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzk, hnotk⟩, ⟨hzk2, hnotk2⟩⟩ ⟨a, rfl | rfl | rfl | rfl | rfl, rfl⟩
        · exact hnotk ((mem_cycleEdgeSet_cycle_iff c k (k - 1)).2 (Or.inr rfl))
        · exact hzk rfl
        · exact hnotk ((mem_cycleEdgeSet_cycle_iff c k (k + 1)).2 (Or.inl rfl))
        · exact hzk2 rfl
        · exact hnotk2 ((mem_cycleEdgeSet_cycle_iff c (k + 2) (k + 3)).2 (Or.inl (by ring)))
      · intro hz
        refine ⟨⟨fun h ↦ hz ⟨k, by simp, h⟩, fun hm ↦ ?_⟩,
          ⟨fun h ↦ hz ⟨k + 2, by simp, h⟩, fun hm ↦ ?_⟩⟩
        · rw [mem_cycleEdgeSet_iff] at hm
          rcases hm with ⟨a, ⟨hka, hza⟩ | ⟨hka, hza⟩⟩
          · obtain rfl := c.injective hka
            exact hz ⟨k + 1, by simp, hza.symm⟩
          · have ha : a = k - 1 := by linear_combination -(c.injective hka)
            exact hz ⟨k - 1, by simp, by rw [← ha, hza]⟩
        · rw [mem_cycleEdgeSet_iff] at hm
          rcases hm with ⟨a, ⟨hka, hza⟩ | ⟨hka, hza⟩⟩
          · have ha : a + 1 = k + 3 := by linear_combination -(c.injective hka)
            exact hz ⟨k + 3, by simp, by rw [← ha, hza]⟩
          · have ha : a = k + 1 := by linear_combination -(c.injective hka)
            exact hz ⟨k + 1, by simp, by rw [← ha, hza]⟩
    rw [SimpleGraph.commonNeighborCount_def, hset,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      hS_card]
  rcases hj_cases with rfl | rfl
  · exact hstep2 i
  · rw [SimpleGraph.commonNeighborCount_symm]
    have heq : c i = c (i - 2 + 2) := congrArg c (by ring)
    rw [heq]
    exact hstep2 (i - 2)

/-- In `K_n - C_m` (`m ≥ 5`), two neighboring cycle vertices `x, y ∈ C.verts` that share at least
one common non-neighbor have `#(x, y) = n - 5` common neighbors. -/
theorem commonNeighborCount_cycle_on_on_shared {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 5 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hshared : ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
      ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y = Fintype.card V - 5 := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph (by omega) hC
  rw [← hverts] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : (completeGraphDeleteCycle V m c).Adj (c i) (c j) := hG ▸ hxy
  have hsh : ∃ w : V, ¬ (completeGraphDeleteCycle V m c).Adj (c i) w ∧
      ¬ (completeGraphDeleteCycle V m c).Adj (c j) w := hG ▸ hshared
  rw [(graph_eq_transport hG (c i) (c j)).2.2.2]
  exact commonNeighborCount_cycle_on_on_shared_zmod hm c hij hsh

private lemma commonNeighborCount_cycle_on_on_disjoint_zmod {m : ℕ} (hm : 6 ≤ m) [NeZero m]
    (c : ZMod m ↪ V) [DecidableRel (completeGraphDeleteCycle V m c).Adj] {i j : ZMod m}
    (hij : (completeGraphDeleteCycle V m c).Adj (c i) (c j))
    (hdisj : ∀ w : V, (completeGraphDeleteCycle V m c).Adj (c i) w ∨
      (completeGraphDeleteCycle V m c).Adj (c j) w) :
    (completeGraphDeleteCycle V m c).commonNeighborCount (c i) (c j) = Fintype.card V - 6 := by
  classical
  rw [completeGraphDeleteCycle_adj_cycle_iff] at hij
  have hj_not2 : j ≠ i + 2 ∧ j ≠ i - 2 := by
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases hdisj (c (i + 1)) with h1 | h2
      · rw [completeGraphDeleteCycle_adj_cycle_iff] at h1; exact h1.2.1 rfl
      · rw [completeGraphDeleteCycle_adj_cycle_iff] at h2; exact h2.2.2 (by ring)
    · rintro rfl
      rcases hdisj (c (i - 1)) with h1 | h2
      · rw [completeGraphDeleteCycle_adj_cycle_iff] at h1; exact h1.2.2 rfl
      · rw [completeGraphDeleteCycle_adj_cycle_iff] at h2; exact h2.2.1 (by ring)
  let Si : Finset (ZMod m) := insert i (insert (i + 1) {i - 1})
  let Sj : Finset (ZMod m) := insert j (insert (j + 1) {j - 1})
  have hSi_card : Si.card = 3 := by
    obtain ⟨d1, d2, d3⟩ := zmod_cycle_three_distinct (by omega) i
    dsimp only [Si]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [d3]
    · simp [d1, d2]
  have hSj_card : Sj.card = 3 := by
    obtain ⟨d1, d2, d3⟩ := zmod_cycle_three_distinct (by omega) j
    dsimp only [Sj]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [d3]
    · simp [d1, d2]
  have hSi_Sj_disj : Disjoint Si Sj := by
    rw [Finset.disjoint_left]
    intro a haSi haSj
    simp only [Si, Finset.mem_insert, Finset.mem_singleton] at haSi
    simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at haSj
    rcases haSi with rfl | rfl | rfl <;> rcases haSj with h | h | h
    · exact hij.1 h.symm
    · exact hij.2.2 (by linear_combination -h)
    · exact hij.2.1 (by linear_combination -h)
    · exact hij.2.1 h.symm
    · exact hij.1 (by linear_combination -h)
    · exact hj_not2.1 (by linear_combination -h)
    · exact hij.2.2 h.symm
    · exact hj_not2.2 (by linear_combination -h)
    · exact hij.1 (by linear_combination -h)
  have hset : (completeGraphDeleteCycle V m c).commonNeighborFinset (c i) (c j) =
      Finset.univ \ (Si ∪ Sj).map c := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, completeGraphDeleteCycle,
      SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_union, Si, Sj, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hzi, hnoti⟩, ⟨hzj, hnotj⟩⟩ ⟨a, (rfl | rfl | rfl) | (rfl | rfl | rfl), rfl⟩
      · exact hzi rfl
      · exact hnoti ((mem_cycleEdgeSet_cycle_iff c i (i + 1)).2 (Or.inl rfl))
      · exact hnoti ((mem_cycleEdgeSet_cycle_iff c i (i - 1)).2 (Or.inr rfl))
      · exact hzj rfl
      · exact hnotj ((mem_cycleEdgeSet_cycle_iff c j (j + 1)).2 (Or.inl rfl))
      · exact hnotj ((mem_cycleEdgeSet_cycle_iff c j (j - 1)).2 (Or.inr rfl))
    · intro hz
      refine ⟨⟨fun h ↦ hz ⟨i, Or.inl (Or.inl rfl), h⟩, fun hm ↦ ?_⟩,
        ⟨fun h ↦ hz ⟨j, Or.inr (Or.inl rfl), h⟩, fun hm ↦ ?_⟩⟩
      · rw [mem_cycleEdgeSet_iff] at hm
        rcases hm with ⟨k, ⟨hik, hzk⟩ | ⟨hik, hzk⟩⟩
        · obtain rfl := c.injective hik
          exact hz ⟨i + 1, Or.inl (Or.inr (Or.inl rfl)), hzk.symm⟩
        · have hk : k = i - 1 := by linear_combination -(c.injective hik)
          exact hz ⟨i - 1, Or.inl (Or.inr (Or.inr rfl)), by rw [← hk, hzk]⟩
      · rw [mem_cycleEdgeSet_iff] at hm
        rcases hm with ⟨k, ⟨hjk, hzk⟩ | ⟨hjk, hzk⟩⟩
        · obtain rfl := c.injective hjk
          exact hz ⟨j + 1, Or.inr (Or.inr (Or.inl rfl)), hzk.symm⟩
        · have hk : k = j - 1 := by linear_combination -(c.injective hjk)
          exact hz ⟨j - 1, Or.inr (Or.inr (Or.inr rfl)), by rw [← hk, hzk]⟩
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
    Finset.card_union_of_disjoint hSi_Sj_disj, hSi_card, hSj_card]

/-- In `K_n - C_m` (`m ≥ 6`), two neighboring cycle vertices `x, y ∈ C.verts` with no common
non-neighbor have `#(x, y) = n - 6` common neighbors. -/
theorem commonNeighborCount_cycle_on_on_disjoint {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 6 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y = Fintype.card V - 6 := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, hG⟩ := exists_zmod_embedding_of_iso_cycleGraph (by omega) hC
  rw [← hverts] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : (completeGraphDeleteCycle V m c).Adj (c i) (c j) := hG ▸ hxy
  have hdj : ∀ w : V, (completeGraphDeleteCycle V m c).Adj (c i) w ∨
      (completeGraphDeleteCycle V m c).Adj (c j) w := hG ▸ hdisj
  rw [(graph_eq_transport hG (c i) (c j)).2.2.2]
  exact commonNeighborCount_cycle_on_on_disjoint_zmod hm c hij hdj

/-- In `K_n - C_m` (`m ≥ 3`), any two neighboring off-cycle vertices `x, y ∉ C.verts` have
Ollivier–Ricci curvature `(n - 2) / (n - 1)`. -/
theorem ollivierRicci_cycle_off_off {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∉ C.verts) (hy : y ∉ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
  have hn3 : 3 ≤ Fintype.card V := hm.trans (card_le_of_iso_cycleGraph hm hC)
  have hdx := degree_completeGraph_delete_cycle_off hx
  have hdy := degree_completeGraph_delete_cycle_off hy
  have hT := commonNeighborCount_cycle_off_off hxy hx hy
  have hnR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) =
        (-1) / ((Fintype.card V : ℝ) - 1) := by
      field_simp [hp.ne']; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  have heq := ollivierRicci_eq_of_jost_liu_tight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

/-- In `K_n - C_m` (`m ≥ 3`, `n ≤ 5`), an off-cycle vertex `v ∉ C.verts` and a cycle vertex
`u ∈ C.verts` have Ollivier–Ricci curvature `(n - 4) / (n - 1)`. -/
theorem ollivierRicci_cycle_off_on_small {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) (hn5 : Fintype.card V ≤ 5) {v u : V}
    (hv : v ∉ C.verts) (hu : u ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v u =
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, _⟩ := exists_zmod_embedding_of_iso_cycleGraph hm hC
  have hn4 : 4 ≤ Fintype.card V := by
    have hsub : insert v (Finset.univ.map c) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Finset.card_univ,
      ZMod.card] at hle
    · omega
    · simp only [Finset.mem_map, Finset.mem_univ, true_and]
      intro hmem
      exact hv (hverts ▸ hmem)
  have hvu : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj v u :=
    SimpleGraph.deleteEdges_adj.2
      ⟨fun h ↦ hv (h ▸ hu), fun hadj ↦ hv (C.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.1 hadj))⟩
  have hdx := degree_completeGraph_delete_cycle_off hv
  have hdy := degree_completeGraph_delete_cycle_on hm hC hu
  have hT := commonNeighborCount_cycle_off_on hm hC hv hu
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn4
  have hn5R : (Fintype.card V : ℝ) ≤ 5 := by exact_mod_cast hn5
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree v : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree u : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount v u : ℝ) =
      (Fintype.card V : ℝ) - 4 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have hmin : min ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 3) =
      (Fintype.card V : ℝ) - 3 := min_eq_right (by linarith)
  have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 3) =
      (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
  have h1 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp3 : (0 : ℝ) < (Fintype.card V : ℝ) - 3 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3) =
        (-1) / ((Fintype.card V : ℝ) - 1) := by
      field_simp [hp1.ne', hp3.ne']; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1.le
  have h2 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp3 : (0 : ℝ) < (Fintype.card V : ℝ) - 3 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) =
        ((Fintype.card V : ℝ) - 5) / (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 3)) := by
      field_simp [hp1.ne', hp3.ne']; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hp1.le hp3.le)
  have heq := ollivierRicci_eq_of_jost_liu_tight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hvu
    (by simpa [hdxR, hdyR, hTR, hmin] using h1) (by simpa [hdxR, hdyR, hTR, hmax] using h2)
  simpa [hdxR, hdyR, hTR, hmax] using heq

/-- In `K_n - C_4`, any two neighboring cycle vertices `x, y ∈ C.verts` have Ollivier–Ricci
curvature `(n - 4) / (n - 3)`. -/
theorem ollivierRicci_cycle_on_on_four {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 4 ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3) := by
  have hn4 : 4 ≤ Fintype.card V := card_le_of_iso_cycleGraph (by norm_num) hC
  have hdx := degree_completeGraph_delete_cycle_on (by norm_num) hC hx
  have hdy := degree_completeGraph_delete_cycle_on (by norm_num) hC hy
  have hT := commonNeighborCount_cycle_on_on_four hC hxy hx hy
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn4
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) =
      (Fintype.card V : ℝ) - 4 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 3)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3) ≤ 0 := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) - 3 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 3)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3) =
        (-1) / ((Fintype.card V : ℝ) - 3) := by
      field_simp [hp.ne']; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  have heq := ollivierRicci_eq_of_jost_liu_tight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

/-- In `K_n - C_m` (`m ≥ 5`), two neighboring cycle vertices `x, y ∈ C.verts` that share at least
one common non-neighbor have Ollivier–Ricci curvature `(n - 5) / (n - 3)`. -/
theorem ollivierRicci_cycle_on_on_shared {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 5 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hshared : ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
      ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 5) / ((Fintype.card V : ℝ) - 3) := by
  have hn5 : 5 ≤ Fintype.card V := hm.trans (card_le_of_iso_cycleGraph (by omega) hC)
  have hdx := degree_completeGraph_delete_cycle_on (by omega) hC hx
  have hdy := degree_completeGraph_delete_cycle_on (by omega) hC hy
  have hT := commonNeighborCount_cycle_on_on_shared hm hC hxy hx hy hshared
  have hnR : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn5
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) =
      (Fintype.card V : ℝ) - 5 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 3)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
      ((Fintype.card V : ℝ) - 5) / ((Fintype.card V : ℝ) - 3) ≤ 0 := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) - 3 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 3)⁻¹ - ((Fintype.card V : ℝ) - 3)⁻¹ -
        ((Fintype.card V : ℝ) - 5) / ((Fintype.card V : ℝ) - 3) = 0 := by
      field_simp [hp.ne']; ring
    rw [heq]
  have heq := ollivierRicci_eq_of_jost_liu_tight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

end CycleStructure

end Papers.arxiv_2605_30830
