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

public import Papers.arxiv_2605_30830.CycleBasic

/-!
# Cycle Edge Removal: Off-Cycle to On-Cycle Optimal Transport Couplings

This module formalizes the off-cycle to on-cycle Ollivier–Ricci curvature calculation in
Proposition 4.8 of Asai and Yamada (`arXiv:2605.30830v2`, Section 4.3) on canonical
`SimpleGraph.cycleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.deleteEdges`, and
`SimpleGraph.ollivierRicci` carriers, proving `κ(v, u) = (n - 4) / (n - 1)` in `K_n - C_m`
(`m ≥ 3`, `v ∉ C.verts`, `u ∈ C.verts`) via the Jost–Liu small-`n` regime (`n ≤ 5`) together with
the four explicit optimal transport couplings (`m = 3`, `m = 4`, `m = 5 ∧ n = 6`, and
`m ≥ 5 ∧ n ≥ 7`).

## Main declarations

- `Papers.arxiv_2605_30830.ollivierRicci_cycle_off_on`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Section 4.3,
  Proposition 4.8, off-cycle to on-cycle case): `ollivierRicci_cycle_off_on`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_30830

section CycleOffOn

variable {V : Type*}

private noncomputable def rwWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x u : V) : ℝ :=
  if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0

private lemma rwWeight_of_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x u : V} (h : G.Adj x u) : rwWeight G x u = (G.degree x : ℝ)⁻¹ := by
  simp [rwWeight, h]

private lemma rwWeight_of_not_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x u : V} (h : ¬ G.Adj x u) : rwWeight G x u = 0 := by
  simp [rwWeight, h]

private lemma adj_deleteEdges_of_notMem_verts {C : (⊤ : SimpleGraph V).Subgraph} {x y : V}
    (hx : x ∉ C.verts) (hxy : x ≠ y) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y :=
  SimpleGraph.deleteEdges_adj.2
    ⟨hxy, fun hadj ↦ hx (C.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.1 hadj))⟩

private lemma adj_cycle_left_iff {m : ℕ} {G : SimpleGraph V} {c : ZMod m ↪ V}
    (hadj_all : ∀ x y : V, G.Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (i : ZMod m) (x : V) :
    G.Adj (c i) x ↔ x ≠ c i ∧ x ≠ c (i + 1) ∧ x ≠ c (i - 1) := by
  rw [hadj_all]
  constructor
  · rintro ⟨hne, hnot⟩
    refine ⟨hne.symm, fun h ↦ hnot ⟨i, Or.inl ⟨rfl, h⟩⟩, fun h ↦ ?_⟩
    refine hnot ⟨i - 1, Or.inr ⟨?_, h⟩⟩
    congr 1
    ring
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne.symm, ?_⟩
    rintro ⟨k, ⟨hik, rfl⟩ | ⟨hik, rfl⟩⟩
    · obtain rfl := c.injective hik
      exact h1 rfl
    · have hk : k = i - 1 := by linear_combination -(c.injective hik)
      exact h2 (congrArg c hk)

variable [Fintype V]

private lemma card_add_one_le_of_notMem_verts {m : ℕ} [NeZero m] {c : ZMod m ↪ V}
    {C : (⊤ : SimpleGraph V).Subgraph} (hverts : Set.range c = C.verts)
    {v : V} (hv : v ∉ C.verts) :
    m + 1 ≤ Fintype.card V := by
  classical
  have hsub : insert v (Finset.univ.map c) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Finset.card_univ,
    ZMod.card] at hle
  · omega
  · simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact fun hmem ↦ hv (hverts ▸ hmem)

private lemma off_on_card_casts {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) (hn : 4 ≤ Fintype.card V)
    {v u : V} (hv : v ∉ C.verts) (hu : u ∈ C.verts) :
    (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree v : ℝ) = (Fintype.card V : ℝ) - 1 ∧
      (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree u : ℝ) = (Fintype.card V : ℝ) - 3 ∧
      ((((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v u).card : ℝ) =
        (Fintype.card V : ℝ) - 4 := by
  have hdx := degree_completeGraph_delete_cycle_off hv
  have hdy := degree_completeGraph_delete_cycle_on hm hC hu
  have hT := commonNeighborCount_cycle_off_on hm hC hv hu
  rw [SimpleGraph.commonNeighborCount_def] at hT
  refine ⟨?_, ?_, ?_⟩
  · rw [hdx, Nat.cast_sub (by omega)]; simp
  · rw [hdy, Nat.cast_sub (by omega)]; simp
  · rw [hT, Nat.cast_sub (by omega)]; simp

private lemma not_adj_cycle_of_notMem_common {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] {v u y : V}
    (hv : v ∉ C.verts) (hyv : y ≠ v)
    (hyN : y ∉ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v u) :
    ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj u y := by
  intro huy
  exact hyN (SimpleGraph.mem_commonNeighborFinset.2
    ⟨adj_deleteEdges_of_notMem_verts hv hyv.symm, huy⟩)

private lemma row_sum_of_diag_common [DecidableEq V] {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] {v u x : V}
    (hv : v ∉ C.verts)
    (hxN : x ∈ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v u)
    (B : V → V → ℝ) (hB : ∀ y : V, B x y = 0) :
    (∑ y : V,
      if x = y ∧ x ∈ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v u then
        ((Fintype.card V : ℝ) - 1)⁻¹
      else B x y) = rwWeight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) v x := by
  have hvx : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj v x :=
    (SimpleGraph.mem_commonNeighborFinset.1 hxN).1
  have hdx : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree v : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [degree_completeGraph_delete_cycle_off hv, Nat.cast_sub (by
      have hpos := Fintype.card_pos_iff.2 ⟨v⟩; omega)]
    simp
  have hterm : ∀ y : V,
      (if x = y ∧ x ∈ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v u then
        ((Fintype.card V : ℝ) - 1)⁻¹
      else B x y) = if y = x then ((Fintype.card V : ℝ) - 1)⁻¹ else 0 := by
    intro y
    by_cases hyx : y = x
    · subst y; simp [hxN]
    · simp [Ne.symm hyx, hyx, hB y]
  simp_rw [hterm]
  simp [rwWeight_of_adj _ hvx, hdx]

private lemma not_adj_off_of_notMem_common_and_triple {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] {c : ZMod m ↪ V}
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    {v x : V} {j : ZMod m}
    (hxCN : x ∉ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j))
    (hx0 : x ≠ c j) (hx1 : x ≠ c (j + 1)) (hx2 : x ≠ c (j - 1)) :
    ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj v x := by
  intro hvx
  have hujx : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c j) x :=
    (adj_cycle_left_iff hadj_all j x).2 ⟨hx0, hx1, hx2⟩
  exact hxCN (SimpleGraph.mem_commonNeighborFinset.2 ⟨hvx, hujx⟩)

private lemma cycle_adj_pair_props [DecidableEq V] {m : ℕ} (hm : 3 ≤ m)
    {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    {c : ZMod m ↪ V} (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    {v : V} (hv : v ∉ C.verts) (j : ZMod m) :
    let S0 : Finset V := insert (c (j + 1)) {c (j - 1)}
    let CN := ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j)
    (S0.card : ℝ) = 2 ∧ c j ∉ S0 ∧ v ∉ S0 ∧ c j ∉ CN ∧ v ∉ CN ∧ Disjoint S0 CN ∧
      ((insert (c j) S0).card : ℝ) = 3 := by
  obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct hm j
  let S0 : Finset V := insert (c (j + 1)) {c (j - 1)}
  let CN := ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j)
  have hS0_card : (S0.card : ℝ) = 2 := by
    dsimp only [S0]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp [c.injective.ne h12]
  have hu_not_S0 : c j ∉ S0 := by simp [S0, c.injective.ne h01, c.injective.ne h02]
  have hv_not_S0 : v ∉ S0 := by
    simp only [S0, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> exact hv (hverts ▸ ⟨_, rfl⟩)
  have hu_not_CN : c j ∉ CN := fun h ↦
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ne_of_adj
      (SimpleGraph.mem_commonNeighborFinset.1 h).2 rfl
  have hv_not_CN : v ∉ CN := fun h ↦
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ne_of_adj
      (SimpleGraph.mem_commonNeighborFinset.1 h).1 rfl
  have hS0_disj_CN : Disjoint S0 CN := by
    rw [Finset.disjoint_left]
    intro w hwS hwCN
    have hwj := (SimpleGraph.mem_commonNeighborFinset.1 hwCN).2
    rw [adj_cycle_left_iff hadj_all j w] at hwj
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl
    · exact hwj.2.1 rfl
    · exact hwj.2.2 rfl
  have hR_card : ((insert (c j) S0).card : ℝ) = 3 := by
    rw [Finset.card_insert_of_notMem hu_not_S0]
    push_cast
    rw [hS0_card]
    ring
  exact ⟨hS0_card, hu_not_S0, hv_not_S0, hu_not_CN, hv_not_CN, hS0_disj_CN, hR_card⟩

private lemma ollivierRicci_ge_of_three_row_coupling {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hn : 6 ≤ Fintype.card V) {v u : V} (hv : v ∉ C.verts) (hu : u ∈ C.verts)
    {A : V → V → ℝ}
    (hA : MeasureTheory.IsDiscreteCoupling
      (rwWeight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) v)
      (rwWeight ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) u) A)
    {R : Finset V} (hR_card : (R.card : ℝ) = 3) (hv_not_R : v ∉ R)
    (hsupp : ∀ x ∉ R, ∀ y : V, x ≠ y → A x y = 0)
    (hadj_supp : ∀ x ∈ R, ∀ y : V, A x y ≠ 0 →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v u := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn6 : (6 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn1_pos : 0 < nR - 1 := by linarith
  have hvu : G.Adj v u := adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (h ▸ hu))
  have hdx_eq : (G.degree v : ℝ) = nR - 1 := by
    rw [degree_completeGraph_delete_cycle_off hv, Nat.cast_sub (by omega)]
    simp [nR]
  have hcost_le : ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤ 3 / (nR - 1) := by
    have hterm : ∀ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤
        if x ∈ R then (nR - 1)⁻¹ else 0 := by
      intro x
      by_cases hxR : x ∈ R
      · have hvx : G.Adj v x :=
          adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv_not_R (h ▸ hxR))
        have hpair : ∀ y : V, (G.dist x y : ℝ) * A x y ≤ A x y := by
          intro y
          by_cases hA0 : A x y = 0
          · simp [hA0]
          · rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj_supp x hxR y hA0)]
            simp
        refine (Finset.sum_le_sum fun y _ ↦ hpair y).trans_eq ?_
        rw [hA.sum_snd x, rwWeight_of_adj G hvx, hdx_eq]
        simp [hxR]
      · have hzero : ∀ y : V, (G.dist x y : ℝ) * A x y = 0 := by
          intro y
          by_cases hxy : x = y
          · subst x; simp
          · simp [hsupp x hxR y hxy]
        simp_rw [hzero]
        simp [hxR]
    refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hR_card]
    ring
  have hcurv : 1 - 3 / (nR - 1) ≤ G.ollivierRicci v u :=
    (sub_le_sub_left hcost_le 1).trans (ollivierRicci_ge_of_isDiscreteCoupling G hvu hA)
  have hrew : 1 - 3 / (nR - 1) = (nR - 4) / (nR - 1) := by field_simp [hn1_pos.ne']; ring
  dsimp only [nR] at hrew hcurv
  linarith

private lemma ollivierRicci_cycle_off_on_m3 {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 3 ≃g C.coe)) (hn : 6 ≤ Fintype.card V)
    {c : ZMod 3 ↪ V} (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod 3, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    {v : V} (hv : v ∉ C.verts) (j : ZMod 3) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  have hu : c j ∈ C.verts := hverts ▸ ⟨j, rfl⟩
  have hvj : G.Adj v (c j) := adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (h ▸ hu))
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn6 : (6 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn1_pos : 0 < nR - 1 := by linarith
  have hn3_pos : 0 < nR - 3 := by linarith
  let CN : Finset V := G.commonNeighborFinset v (c j)
  let S0 : Finset V := insert (c (j + 1)) {c (j - 1)}
  let S : Finset V := insert (c j) S0
  obtain ⟨_, _, hv_not_S0, hu_not_CN, hv_not_CN, hS0_disj_CN, hS_card⟩ :=
    cycle_adj_pair_props (by norm_num) hverts hadj_all hv j
  change v ∉ S0 at hv_not_S0
  change c j ∉ CN at hu_not_CN
  change v ∉ CN at hv_not_CN
  change Disjoint S0 CN at hS0_disj_CN
  change (S.card : ℝ) = 3 at hS_card
  obtain ⟨hdx_eq, hdu_eq, hCN_card⟩ :=
    off_on_card_casts (by norm_num) hC (by omega) hv hu
  change (G.degree v : ℝ) = nR - 1 at hdx_eq
  change (G.degree (c j) : ℝ) = nR - 3 at hdu_eq
  change (CN.card : ℝ) = nR - 4 at hCN_card
  have hv_not_S : v ∉ S := by
    simp only [S, Finset.mem_insert]
    rintro (rfl | hvS0)
    · exact hv hu
    · exact hv_not_S0 hvS0
  have hS_disj_CN : Disjoint S CN :=
    Finset.disjoint_insert_left.2 ⟨hu_not_CN, hS0_disj_CN⟩
  have hall_S : ∀ a : ZMod 3, c a ∈ S := by
    intro a
    have ha : a = j ∨ a = j + 1 ∨ a = j - 1 :=
      (show ∀ j a : ZMod 3, a = j ∨ a = j + 1 ∨ a = j - 1 by decide) j a
    rcases ha with rfl | rfl | rfl <;> simp [S, S0]
  let wv : ℝ := (3 * (nR - 1))⁻¹ + 2 / (3 * (nR - 1) * (nR - 3))
  let wC : ℝ := 2 / (3 * (nR - 1) * (nR - 3))
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ x ∈ CN then (nR - 1)⁻¹
    else if x ∈ S ∧ y = v then wv
    else if x ∈ S ∧ y ∈ CN then wC
    else 0
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by
    intro x y; dsimp only [A, wv, wC]; split_ifs <;> positivity
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G v x := by
    intro x
    by_cases hxCN : x ∈ CN
    · have hxS : x ∉ S := Finset.disjoint_right.1 hS_disj_CN hxCN
      exact row_sum_of_diag_common hv hxCN
        (fun a b ↦ if a ∈ S ∧ b = v then wv else if a ∈ S ∧ b ∈ CN then wC else 0)
        (fun y ↦ by simp [hxS])
    · by_cases hxS : x ∈ S
      · have hvx : G.Adj v x :=
          adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv_not_S (h.symm ▸ hxS))
        have hterm : ∀ y : V, A x y = (if y = v then wv else 0) + (if y ∈ CN then wC else 0) := by
          intro y; dsimp only [A]
          by_cases hyv : y = v
          · subst y; simp [hxCN, hxS, hv_not_CN]
          · by_cases hyCN : y ∈ CN <;> simp [hxCN, hxS, hyv, hyCN]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hCN_card, rwWeight_of_adj G hvx,
          hdx_eq]
        dsimp only [wv, wC]
        field_simp [hn1_pos.ne', hn3_pos.ne']
        ring
      · have hnvx : ¬ G.Adj v x :=
          not_adj_off_of_notMem_common_and_triple hadj_all hxCN
            (fun h ↦ hxS (by simp [h, S])) (fun h ↦ hxS (by simp [h, S, S0]))
            (fun h ↦ hxS (by simp [h, S, S0]))
        have hzero : ∀ y : V, A x y = 0 := fun y ↦ by simp [A, hxCN, hxS]
        simp_rw [hzero]
        simp [rwWeight_of_not_adj G hnvx]
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c j) y := by
    intro y
    by_cases hyv : y = v
    · subst y
      have hterm : ∀ x : V, A x v = if x ∈ S then wv else 0 := by
        intro x; dsimp only [A]
        by_cases hxS : x ∈ S
        · have hxv : x ≠ v := fun h ↦ hv_not_S (h ▸ hxS)
          simp [hxv, hxS]
        · by_cases hxv : x = v
          · subst x; simp [hv_not_CN, hv_not_S]
          · simp [hxv, hxS]
      simp_rw [hterm]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS_card,
        rwWeight_of_adj G hvj.symm, hdu_eq]
      dsimp only [wv]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
    · by_cases hyCN : y ∈ CN
      · have hyS : y ∉ S := Finset.disjoint_right.1 hS_disj_CN hyCN
        have hujy : G.Adj (c j) y := (SimpleGraph.mem_commonNeighborFinset.1 hyCN).2
        have hterm : ∀ x : V, A x y =
            (if x = y then (nR - 1)⁻¹ else 0) + (if x ∈ S then wC else 0) := by
          intro x; dsimp only [A]
          by_cases hxy : x = y
          · subst x; simp [hyCN, hyS]
          · by_cases hxS : x ∈ S <;> simp [hxy, hxS, hyv, hyCN]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS_card,
          rwWeight_of_adj G hujy, hdu_eq]
        dsimp only [wC]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
      · have hnujy : ¬ G.Adj (c j) y := not_adj_cycle_of_notMem_common hv hyv hyCN
        rw [Finset.sum_eq_zero (fun x _ ↦ by
          dsimp only [A]; by_cases hxy : x = y <;> simp [hxy, hyCN, hyv]),
          rwWeight_of_not_adj G hnujy]
  refine ollivierRicci_ge_of_three_row_coupling hn hv hu ⟨hA_nonneg, hA_row, hA_col⟩
    hS_card hv_not_S (fun x hxS y hxy ↦ by simp [A, hxy, hxS]) (fun x hxS y hA0 ↦ ?_)
  change x ∈ S at hxS
  have hxCN : x ∉ CN := Finset.disjoint_left.1 hS_disj_CN hxS
  dsimp only [A] at hA0
  split_ifs at hA0 with h1 h2 h3
  · exact absurd h1.2 hxCN
  · rw [h2.2]
    exact (adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv_not_S (h ▸ hxS))).symm
  · have hyCN := h3.2
    have hy_not_S : y ∉ S := Finset.disjoint_right.1 hS_disj_CN hyCN
    have hy_not_verts : y ∉ C.verts := by
      rw [← hverts]
      rintro ⟨a, rfl⟩
      exact hy_not_S (hall_S a)
    exact (adj_deleteEdges_of_notMem_verts hy_not_verts (by rintro rfl; exact hxCN hyCN)).symm
  · exact absurd rfl hA0

private lemma ollivierRicci_cycle_off_on_subset_coupling {m : ℕ}
    {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 4 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) (hn : 6 ≤ Fintype.card V)
    {c : ZMod m ↪ V} (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    {v : V} (hv : v ∉ C.verts) (j : ZMod m)
    (K : Finset V)
    (hK_sub : K ⊆ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j))
    (hK_bound : 2 * K.card + 3 ≤ Fintype.card V)
    (hS0_adj : ∀ x, (x = c (j + 1) ∨ x = c (j - 1)) →
      ∀ y ∈ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j),
        y ∉ K → ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  have hu : c j ∈ C.verts := hverts ▸ ⟨j, rfl⟩
  have hvj : G.Adj v (c j) := adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (h ▸ hu))
  let nR : ℝ := (Fintype.card V : ℝ)
  let kR : ℝ := (K.card : ℝ)
  have hn6 : (6 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hk_bound : 2 * kR + 3 ≤ nR := by dsimp only [kR, nR]; exact_mod_cast hK_bound
  have hn1_pos : 0 < nR - 1 := by linarith
  have hn3_pos : 0 < nR - 3 := by linarith
  let CN : Finset V := G.commonNeighborFinset v (c j)
  let CN' : Finset V := CN \ K
  let S0 : Finset V := insert (c (j + 1)) {c (j - 1)}
  obtain ⟨hS0_card, hu_not_S0, hv_not_S0, hu_not_CN, hv_not_CN, hS0_disj_CN, hR_card⟩ :=
    cycle_adj_pair_props (by omega) hverts hadj_all hv j
  change (S0.card : ℝ) = 2 at hS0_card
  change c j ∉ S0 at hu_not_S0
  change v ∉ S0 at hv_not_S0
  change c j ∉ CN at hu_not_CN
  change v ∉ CN at hv_not_CN
  change Disjoint S0 CN at hS0_disj_CN
  obtain ⟨hdx_eq, hdu_eq, hCN_card⟩ :=
    off_on_card_casts (by omega) hC (by omega) hv hu
  change (G.degree v : ℝ) = nR - 1 at hdx_eq
  change (G.degree (c j) : ℝ) = nR - 3 at hdu_eq
  change (CN.card : ℝ) = nR - 4 at hCN_card
  have hCN'_card : (CN'.card : ℝ) = nR - 4 - kR := by
    dsimp only [CN', kR]
    rw [Finset.card_sdiff_of_subset hK_sub, Nat.cast_sub (Finset.card_le_card hK_sub), hCN_card]
  let d : ℝ := (nR - 1) * (nR - 3)
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ x ∈ CN then (nR - 1)⁻¹
    else if x = c j ∧ y ∈ K then 2 / d
    else if x = c j ∧ y = v then (nR - 3 - 2 * kR) / d
    else if x ∈ S0 ∧ y ∈ CN' then 1 / d
    else if x ∈ S0 ∧ y = v then (kR + 1) / d
    else 0
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by
    intro x y; dsimp only [A, d]
    split_ifs
    · positivity
    · positivity
    · exact div_nonneg (by linarith) (mul_nonneg hn1_pos.le hn3_pos.le)
    · positivity
    · have hk0 : 0 ≤ kR := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (mul_nonneg hn1_pos.le hn3_pos.le)
    · exact le_rfl
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G v x := by
    intro x
    by_cases hxCN : x ∈ CN
    · have hxS : x ∉ S0 := Finset.disjoint_right.1 hS0_disj_CN hxCN
      have hxu : x ≠ c j := fun h ↦ hu_not_CN (h ▸ hxCN)
      exact row_sum_of_diag_common hv hxCN
        (fun a b ↦
          if a = c j ∧ b ∈ K then 2 / d
          else if a = c j ∧ b = v then (nR - 3 - 2 * kR) / d
          else if a ∈ S0 ∧ b ∈ CN' then 1 / d
          else if a ∈ S0 ∧ b = v then (kR + 1) / d
          else 0)
        (fun y ↦ by simp [hxu, hxS])
    · by_cases hxu : x = c j
      · subst x
        have hv_not_K : v ∉ K := fun h ↦ hv_not_CN (hK_sub h)
        have hterm : ∀ y : V, A (c j) y =
            (if y ∈ K then 2 / d else 0) + (if y = v then (nR - 3 - 2 * kR) / d else 0) := by
          intro y; dsimp only [A]
          by_cases hyv : y = v
          · subst y; simp [hxCN, hv_not_K]
          · by_cases hyK : y ∈ K
            · simp [hxCN, hyK, hyv]
            · simp [hxCN, hyK, hyv, hu_not_S0]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rwWeight_of_adj G hvj, hdx_eq]
        change kR * (2 / d) + (nR - 3 - 2 * kR) / d = (nR - 1)⁻¹
        dsimp only [d]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
      · by_cases hxS : x ∈ S0
        · have hvx : G.Adj v x :=
            adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv_not_S0 (h.symm ▸ hxS))
          have hterm : ∀ y : V, A x y =
              (if y ∈ CN' then 1 / d else 0) + (if y = v then (kR + 1) / d else 0) := by
            intro y; dsimp only [A]
            by_cases hyv : y = v
            · subst y
              have hvCN' : v ∉ CN' := fun h ↦ hv_not_CN (Finset.mem_sdiff.1 h).1
              simp [hxCN, hxu, hxS, hvCN']
            · by_cases hyCN' : y ∈ CN' <;> simp [hxCN, hxu, hxS, hyv, hyCN']
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            hCN'_card, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            rwWeight_of_adj G hvx, hdx_eq]
          dsimp only [d]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
        · have hnvx : ¬ G.Adj v x :=
            not_adj_off_of_notMem_common_and_triple hadj_all hxCN hxu
              (fun h ↦ hxS (by simp [S0, h])) (fun h ↦ hxS (by simp [S0, h]))
          have hzero : ∀ y : V, A x y = 0 := fun y ↦ by simp [A, hxCN, hxu, hxS]
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnvx]
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c j) y := by
    intro y
    by_cases hyv : y = v
    · subst y
      have hv_not_K : v ∉ K := fun h ↦ hv_not_CN (hK_sub h)
      have hvCN' : v ∉ CN' := fun h ↦ hv_not_CN (Finset.mem_sdiff.1 h).1
      have hterm : ∀ x : V, A x v =
          (if x = c j then (nR - 3 - 2 * kR) / d else 0) +
            (if x ∈ S0 then (kR + 1) / d else 0) := by
        intro x; dsimp only [A]
        by_cases hxu : x = c j
        · subst x; simp [hu_not_CN, hv_not_K, hu_not_S0]
        · by_cases hxS : x ∈ S0
          · have hxv : x ≠ v := fun h ↦ hv_not_S0 (h ▸ hxS)
            simp [hxv, hxu, hxS, hvCN']
          · by_cases hxv : x = v
            · subst x; simp [hv_not_CN, hxu, hxS]
            · simp [hxv, hxu, hxS]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS0_card,
        rwWeight_of_adj G hvj.symm, hdu_eq]
      dsimp only [d]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
    · by_cases hyK : y ∈ K
      · have hyCN : y ∈ CN := hK_sub hyK
        have hujy : G.Adj (c j) y := (SimpleGraph.mem_commonNeighborFinset.1 hyCN).2
        have hy_not_CN' : y ∉ CN' := fun h ↦ (Finset.mem_sdiff.1 h).2 hyK
        have hterm : ∀ x : V, A x y =
            (if x = y then (nR - 1)⁻¹ else 0) + (if x = c j then 2 / d else 0) := by
          intro x; dsimp only [A]
          by_cases hxy : x = y
          · subst x
            have hy_ne_u : y ≠ c j := fun h ↦ hu_not_CN (h ▸ hyCN)
            simp [hyCN, hy_ne_u]
          · by_cases hxu : x = c j
            · subst x; simp [hxy, hyK]
            · simp [hxy, hxu, hy_not_CN', hyv]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          rwWeight_of_adj G hujy, hdu_eq]
        dsimp only [d]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
      · by_cases hyCN' : y ∈ CN'
        · have hyCN : y ∈ CN := (Finset.mem_sdiff.1 hyCN').1
          have hujy : G.Adj (c j) y := (SimpleGraph.mem_commonNeighborFinset.1 hyCN).2
          have hterm : ∀ x : V, A x y =
              (if x = y then (nR - 1)⁻¹ else 0) + (if x ∈ S0 then 1 / d else 0) := by
            intro x; dsimp only [A]
            by_cases hxy : x = y
            · subst x
              have hyS : y ∉ S0 := Finset.disjoint_right.1 hS0_disj_CN hyCN
              simp [hyCN, hyS]
            · by_cases hxS : x ∈ S0 <;> simp [hxy, hxS, hyK, hyCN', hyv]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS0_card,
            rwWeight_of_adj G hujy, hdu_eq]
          dsimp only [d]; field_simp [hn1_pos.ne', hn3_pos.ne']; ring
        · have hy_not_CN : y ∉ CN := fun hyCN ↦ hyCN' (Finset.mem_sdiff.2 ⟨hyCN, hyK⟩)
          have hnujy : ¬ G.Adj (c j) y := not_adj_cycle_of_notMem_common hv hyv hy_not_CN
          have hzero : ∀ x : V, A x y = 0 := by
            intro x; dsimp only [A]
            by_cases hxy : x = y
            · subst x; simp [hy_not_CN, hyK, hyv, hyCN']
            · simp [hxy, hyK, hyv, hyCN']
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnujy]
  let R : Finset V := insert (c j) S0
  have hv_not_R : v ∉ R := by
    simp only [R, Finset.mem_insert]
    rintro (rfl | hvS0)
    · exact hv hu
    · exact hv_not_S0 hvS0
  refine ollivierRicci_ge_of_three_row_coupling hn hv hu ⟨hA_nonneg, hA_row, hA_col⟩
    hR_card hv_not_R (fun x hxR y hxy ↦ ?_) (fun x hxR y hA0 ↦ ?_)
  · have hxu : x ≠ c j := fun h ↦ hxR (h ▸ Finset.mem_insert_self _ _)
    have hxS0 : x ∉ S0 := fun h ↦ hxR (Finset.mem_insert_of_mem h)
    simp [A, hxy, hxu, hxS0]
  · have hx_not_CN : x ∉ CN := by
      rw [Finset.mem_insert] at hxR
      rcases hxR with rfl | hxS
      · exact hu_not_CN
      · exact Finset.disjoint_left.1 hS0_disj_CN hxS
    have hvx : G.Adj v x :=
      adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv_not_R (h ▸ hxR))
    dsimp only [A] at hA0
    split_ifs at hA0 with h1 h2 h3 h4 h5
    · exact absurd h1.2 hx_not_CN
    · rcases h2 with ⟨rfl, hyK⟩
      exact (SimpleGraph.mem_commonNeighborFinset.1 (hK_sub hyK)).2
    · rw [h3.2]; exact hvx.symm
    · have hx_or : x = c (j + 1) ∨ x = c (j - 1) := by
        simpa [S0] using h4.1
      exact hS0_adj x hx_or y (Finset.mem_sdiff.1 h4.2).1 (Finset.mem_sdiff.1 h4.2).2
    · rw [h5.2]; exact hvx.symm
    · exact absurd rfl hA0

private lemma ollivierRicci_cycle_off_on_m4 {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 4 ≃g C.coe)) (hn : 6 ≤ Fintype.card V)
    {c : ZMod 4 ↪ V} (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod 4, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (hadj_cyc : ∀ i j : ZMod 4, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    {v : V} (hv : v ∉ C.verts) (j : ZMod 4) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
  classical
  have huhat_mem : c (j + 2) ∈
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    refine ⟨adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (hverts ▸ ⟨j + 2, h.symm⟩)), ?_⟩
    rw [hadj_cyc j (j + 2)]
    exact (show ∀ k : ZMod 4, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 2 ≠ k - 1 by decide) j
  refine ollivierRicci_cycle_off_on_subset_coupling (by norm_num) hC hn hverts hadj_all hv j
    {c (j + 2)} (Finset.singleton_subset_iff.2 huhat_mem) (by rw [Finset.card_singleton]; omega)
    ?_
  intro x hxS0 y hyCN hy_not_K
  obtain ⟨_, _, _, hu_not_CN, _, hS0_disj_CN, _⟩ :=
    cycle_adj_pair_props (by norm_num) hverts hadj_all hv j
  have hy_not_S0 := Finset.disjoint_right.1 hS0_disj_CN hyCN
  have hxS0_mem : x ∈ (insert (c (j + 1)) {c (j - 1)} : Finset V) := by
    rcases hxS0 with rfl | rfl <;> simp
  have hy_not_verts : y ∉ C.verts := by
    rw [← hverts]
    rintro ⟨a, rfl⟩
    have ha : a = j ∨ a = j + 1 ∨ a = j + 2 ∨ a = j - 1 :=
      (show ∀ j a : ZMod 4, a = j ∨ a = j + 1 ∨ a = j + 2 ∨ a = j - 1 by decide) j a
    rcases ha with rfl | rfl | rfl | rfl
    · exact hu_not_CN hyCN
    · exact hy_not_S0 (by simp)
    · exact hy_not_K (Finset.mem_singleton_self _)
    · exact hy_not_S0 (by simp)
  exact (adj_deleteEdges_of_notMem_verts hy_not_verts
    (fun h ↦ hy_not_S0 (h ▸ hxS0_mem))).symm

private lemma ollivierRicci_cycle_off_on_m5_n6 {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 5 ≃g C.coe)) (hn : Fintype.card V = 6)
    {c : ZMod 5 ↪ V} (hverts : Set.range c = C.verts)
    (hadj_cyc : ∀ i j : ZMod 5, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    {v : V} (hv : v ∉ C.verts) (j : ZMod 5) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  have hu : c j ∈ C.verts := hverts ▸ ⟨j, rfl⟩
  have hv_ne : ∀ a : ZMod 5, v ≠ c a := fun a h ↦ hv (hverts ▸ ⟨a, h.symm⟩)
  have hv_adj : ∀ a : ZMod 5, G.Adj v (c a) := fun a ↦ adj_deleteEdges_of_notMem_verts hv (hv_ne a)
  have hvj : G.Adj v (c j) := hv_adj j
  let c' : ZMod 5 ↪ V :=
    ⟨fun k ↦ c (j + k), fun a b hab ↦ add_left_cancel (c.injective hab)⟩
  have hc'_apply : ∀ k : ZMod 5, c' k = c (j + k) := fun _ ↦ rfl
  have hv_adj' : ∀ a : ZMod 5, G.Adj v (c' a) := fun a ↦ hv_adj (j + a)
  have hv_not_map : v ∉ (Finset.univ : Finset (ZMod 5)).map c' := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨k, hk⟩
    exact hv_ne (j + k) hk.symm
  have huniv : insert v ((Finset.univ : Finset (ZMod 5)).map c') = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_insert_of_notMem hv_not_map, Finset.card_map, Finset.card_univ,
      Finset.card_univ, ZMod.card, hn]
  have hz5_eq : ∀ a b : ZMod 5, (a = b) ↔ ZMod.val a = ZMod.val b :=
    fun a b ↦ ⟨congrArg ZMod.val, fun h ↦ ZMod.val_injective 5 h⟩
  have hval : ZMod.val (0 : ZMod 5) = 0 ∧ ZMod.val (1 : ZMod 5) = 1 ∧
      ZMod.val (2 : ZMod 5) = 2 ∧ ZMod.val (3 : ZMod 5) = 3 ∧ ZMod.val (4 : ZMod 5) = 4 := by
    decide
  have hsum_V : ∀ f : V → ℝ,
      ∑ w : V, f w = f v + f (c' 0) + f (c' 1) + f (c' 2) + f (c' 3) + f (c' 4) := by
    intro f
    have hu5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    conv_lhs => rw [← huniv]
    rw [Finset.sum_insert hv_not_map, Finset.sum_map, hu5]
    have d0 : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
    have d1 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
    have d2 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
    have d3 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
    rw [Finset.sum_insert d0, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3,
      Finset.sum_singleton]
    ring
  have hc0 : c' 0 = c j := congrArg c (add_zero j)
  have hdx_eq : (G.degree v : ℝ) = 5 := by
    rw [degree_completeGraph_delete_cycle_off hv, hn]; norm_num
  have hdu_eq : (G.degree (c j) : ℝ) = 3 := by
    rw [degree_completeGraph_delete_cycle_on (by norm_num) hC hu, hn]; norm_num
  have hdu_c'0 : (G.degree (c' 0) : ℝ) = 3 := hc0.symm ▸ hdu_eq
  have hc'_adj : ∀ a b : ZMod 5, G.Adj (c' a) (c' b) ↔ b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1 := by
    intro a b
    rw [hc'_apply, hc'_apply]
    dsimp only [G]
    rw [hadj_cyc (j + a) (j + b)]
    have h0 : j + b = j + a ↔ b = a := ⟨add_left_cancel, congrArg (j + ·)⟩
    have h1 : j + b = j + a + 1 ↔ b = a + 1 := by
      rw [add_assoc]; exact ⟨add_left_cancel, congrArg (j + ·)⟩
    have h2 : j + b = j + a - 1 ↔ b = a - 1 := by
      rw [add_sub_assoc]; exact ⟨add_left_cancel, congrArg (j + ·)⟩
    simp only [ne_eq, h0, h1, h2]
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ (x = c' 2 ∨ x = c' 3) then 1 / 5
    else if x = c' 0 ∧ (y = v ∨ y = c' 2 ∨ y = c' 3) then 1 / 15
    else if (x = c' 1 ∨ x = c' 4) ∧ y = v then 2 / 15
    else if (x = c' 1 ∧ y = c' 3) ∨ (x = c' 4 ∧ y = c' 2) then 1 / 15
    else 0
  have hvc' : ∀ a : ZMod 5, v ≠ c' a := fun a ↦ hv_ne (j + a)
  have hc'v : ∀ a : ZMod 5, c' a ≠ v := fun a ↦ (hv_ne (j + a)).symm
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by
    intro x y; dsimp only [A]; split_ifs <;> positivity
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G v x := by
    intro x
    have hx_mem : x ∈ insert v ((Finset.univ : Finset (ZMod 5)).map c') :=
      huniv.symm ▸ Finset.mem_univ x
    rw [Finset.mem_insert, Finset.mem_map] at hx_mem
    rw [hsum_V]
    rcases hx_mem with hxv | ⟨k, _, rfl⟩
    · subst x
      have hnv : ¬ G.Adj v v := fun h ↦ G.ne_of_adj h rfl
      rw [rwWeight_of_not_adj G hnv]
      simp [A, hvc']
    · have hvx : G.Adj v (c' k) := hv_adj' k
      rw [rwWeight_of_adj G hvx, hdx_eq]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
        (show ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by decide) k
      rcases hk with rfl | rfl | rfl | rfl | rfl <;>
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc'] <;>
        norm_num
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c j) y := by
    intro y
    have hy_mem : y ∈ insert v ((Finset.univ : Finset (ZMod 5)).map c') :=
      huniv.symm ▸ Finset.mem_univ y
    rw [Finset.mem_insert, Finset.mem_map] at hy_mem
    rw [hsum_V]
    rcases hy_mem with hyv | ⟨k, _, rfl⟩
    · subst y
      rw [rwWeight_of_adj G hvj.symm, hdu_eq]
      simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
      norm_num
    · rw [← hc0]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
        (show ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by decide) k
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · have hnadj : ¬ G.Adj (c' 0) (c' 0) := fun h ↦ G.ne_of_adj h rfl
        rw [rwWeight_of_not_adj G hnadj]
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
        norm_num
      · have hnadj : ¬ G.Adj (c' 0) (c' 1) := by rw [hc'_adj]; decide
        rw [rwWeight_of_not_adj G hnadj]
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
        norm_num
      · have hadj : G.Adj (c' 0) (c' 2) := by rw [hc'_adj]; decide
        rw [rwWeight_of_adj G hadj, hdu_c'0]
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
        norm_num
      · have hadj : G.Adj (c' 0) (c' 3) := by rw [hc'_adj]; decide
        rw [rwWeight_of_adj G hadj, hdu_c'0]
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
        norm_num
      · have hnadj : ¬ G.Adj (c' 0) (c' 4) := by rw [hc'_adj]; decide
        rw [rwWeight_of_not_adj G hnadj]
        simp only [A, c'.injective.eq_iff, hz5_eq, hval, hc'v, hvc']
        norm_num
  let R : Finset V := ({0, 1, 4} : Finset (ZMod 5)).map c'
  have hR_card : (R.card : ℝ) = 3 := by
    dsimp only [R]
    rw [Finset.card_map]
    have hc3 : ({0, 1, 4} : Finset (ZMod 5)).card = 3 := by decide
    rw [hc3]; norm_num
  have hv_not_R : v ∉ R := by
    simp only [R, Finset.mem_map]
    rintro ⟨a, _, ha⟩
    exact hvc' a ha.symm
  refine ollivierRicci_ge_of_three_row_coupling (by omega) hv hu ⟨hA_nonneg, hA_row, hA_col⟩
    hR_card hv_not_R (fun x hxR y hxy ↦ ?_) (fun x hxR y hA0 ↦ ?_)
  · have hx0 : x ≠ c' 0 := fun h ↦ hxR (Finset.mem_map.2 ⟨0, by decide, h.symm⟩)
    have hx1 : x ≠ c' 1 := fun h ↦ hxR (Finset.mem_map.2 ⟨1, by decide, h.symm⟩)
    have hx4 : x ≠ c' 4 := fun h ↦ hxR (Finset.mem_map.2 ⟨4, by decide, h.symm⟩)
    simp [A, hxy, hx0, hx1, hx4]
  · simp only [R, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton] at hxR
    obtain ⟨a, ha, rfl⟩ := hxR
    have hx23 : ¬ (c' a = c' 2 ∨ c' a = c' 3) := by
      rcases ha with rfl | rfl | rfl <;>
        simp only [EmbeddingLike.apply_eq_iff_eq, not_or] <;> decide
    dsimp only [A] at hA0
    split_ifs at hA0 with h1 h2 h3 h4
    · exact absurd h1.2 hx23
    · rcases h2 with ⟨ha0, rfl | rfl | rfl⟩
      · exact (hv_adj' a).symm
      · obtain rfl := c'.injective ha0
        exact (hc'_adj 0 2).2 (by decide)
      · obtain rfl := c'.injective ha0
        exact (hc'_adj 0 3).2 (by decide)
    · rcases h3 with ⟨_, rfl⟩
      exact (hv_adj' a).symm
    · rcases h4 with ⟨ha1, rfl⟩ | ⟨ha4, rfl⟩
      · obtain rfl := c'.injective ha1
        exact (hc'_adj 1 3).2 (by decide)
      · obtain rfl := c'.injective ha4
        exact (hc'_adj 4 2).2 (by decide)
    · exact absurd rfl hA0

private lemma ollivierRicci_cycle_off_on_m5_n7 {m : ℕ}
    {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 5 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) (hn : 7 ≤ Fintype.card V)
    {c : ZMod m ↪ V} (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (hadj_cyc : ∀ i j : ZMod m, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    {v : V} (hv : v ∉ C.verts) (j : ZMod m) :
    ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
  classical
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
  have h3 : (3 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
  have h4 : (4 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
  let K : Finset V := insert (c (j + 2)) {c (j - 2)}
  have hK_sub : K ⊆ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborFinset v (c j) := by
    intro w hw
    rw [SimpleGraph.mem_commonNeighborFinset]
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (hverts ▸ ⟨j + 2, h.symm⟩)), ?_⟩
      rw [hadj_cyc]
      exact ⟨fun h ↦ h2 (by linear_combination h), fun h ↦ h1 (by linear_combination h),
        fun h ↦ h3 (by linear_combination h)⟩
    · refine ⟨adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (hverts ▸ ⟨j - 2, h.symm⟩)), ?_⟩
      rw [hadj_cyc]
      exact ⟨fun h ↦ h2 (by linear_combination -h), fun h ↦ h3 (by linear_combination -h),
        fun h ↦ h1 (by linear_combination -h)⟩
  have hK_card : K.card = 2 := by
    dsimp only [K]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, c.injective.eq_iff]
    exact fun h ↦ h4 (by linear_combination h)
  refine ollivierRicci_cycle_off_on_subset_coupling (by omega) hC (by omega) hverts hadj_all hv j
    K hK_sub (by omega) ?_
  intro x hxS0 y hyCN hyK
  obtain ⟨_, _, _, hu_not_CN, _, hS0_disj_CN, _⟩ :=
    cycle_adj_pair_props (by omega) hverts hadj_all hv j
  have hy_not_S0 := Finset.disjoint_right.1 hS0_disj_CN hyCN
  have hxS0_mem : x ∈ (insert (c (j + 1)) {c (j - 1)} : Finset V) := by
    rcases hxS0 with rfl | rfl <;> simp
  rw [hadj_all]
  refine ⟨fun h ↦ hy_not_S0 (h ▸ hxS0_mem), ?_⟩
  rintro ⟨k, ⟨hxk, rfl⟩ | ⟨hxk, rfl⟩⟩
  · rcases hxS0 with rfl | rfl
    · obtain rfl := c.injective hxk
      exact hyK (by simp only [K, Finset.mem_insert, c.injective.eq_iff]; left; ring)
    · have hk : k + 1 = j := by linear_combination -(c.injective hxk)
      exact hu_not_CN (congrArg c hk ▸ hyCN)
  · rcases hxS0 with rfl | rfl
    · have hk : k = j := by linear_combination -(c.injective hxk)
      exact hu_not_CN (congrArg c hk ▸ hyCN)
    · have hk : k = j - 2 := by linear_combination -(c.injective hxk)
      exact hyK (by simp [K, hk])

/-- In `K_n - C_m` (`m ≥ 3`), an off-cycle vertex `v ∉ C.verts` and a cycle vertex
`u ∈ C.verts` have Ollivier–Ricci curvature `(n - 4) / (n - 1)`. -/
theorem ollivierRicci_cycle_off_on {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 3 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {v u : V}
    (hv : v ∉ C.verts) (hu : u ∈ C.verts) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v u =
      ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) := by
  by_cases hn5 : Fintype.card V ≤ 5
  · exact ollivierRicci_cycle_off_on_small hm hC hn5 hv hu
  · have hn6 : 6 ≤ Fintype.card V := by omega
    have _ : NeZero m := ⟨by omega⟩
    obtain ⟨c, hverts, hadj_all, hadj_cyc⟩ := exists_zmod_param_of_iso_cycleGraph hm hC
    have hmn : m + 1 ≤ Fintype.card V := card_add_one_le_of_notMem_verts hverts hv
    have hvu : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj v u :=
      adj_deleteEdges_of_notMem_verts hv (fun h ↦ hv (h ▸ hu))
    obtain ⟨hdxR, hdyR, hTR'⟩ := off_on_card_casts hm hC (by omega) hv hu
    have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount v u : ℝ) =
        (Fintype.card V : ℝ) - 4 := by
      rwa [SimpleGraph.commonNeighborCount_def]
    have hnR : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn6
    have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 3) =
        (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
    have hup := ollivierRicci_le_commonNeighborCount_div_max
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hvu
    rw [hdxR, hdyR, hTR, hmax] at hup
    have hu_range : u ∈ Set.range c := hverts.symm ▸ hu
    obtain ⟨j, rfl⟩ := hu_range
    have hlow : ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) ≤
        ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci v (c j) := by
      rcases lt_trichotomy m 4 with hm3 | rfl | hm5
      · have hm_eq : m = 3 := by omega
        subst hm_eq
        exact ollivierRicci_cycle_off_on_m3 hC hn6 hverts hadj_all hv j
      · exact ollivierRicci_cycle_off_on_m4 hC hn6 hverts hadj_all hadj_cyc hv j
      · by_cases hn6_eq : Fintype.card V = 6
        · have hm_eq : m = 5 := by omega
          subst hm_eq
          exact ollivierRicci_cycle_off_on_m5_n6 hC hn6_eq hverts hadj_cyc hv j
        · exact ollivierRicci_cycle_off_on_m5_n7 (by omega) hC (by omega)
            hverts hadj_all hadj_cyc hv j
    linarith

end CycleOffOn

end Papers.arxiv_2605_30830
