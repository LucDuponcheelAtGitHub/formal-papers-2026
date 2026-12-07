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
# Cycle Edge Removal: Disjoint-Non-Neighbor Optimal Transport Couplings

This module formalizes the disjoint-non-neighbor on-cycle curvature calculation in Proposition 4.8
of Asai and Yamada (`arXiv:2605.30830v2`, Section 4.3), proving under standard Lean axioms that
for any `m`-cycle subgraph `C` (`m ≥ 6`) of a complete graph `K_n`, two neighboring cycle vertices
`x, y ∈ C.verts` with no common non-neighbor satisfy `κ(x, y) = (n - 6) / (n - 3)` directly on
`SimpleGraph.cycleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.deleteEdges`, and
`SimpleGraph.ollivierRicci`.

The proof combines the Jost–Liu upper bound `ollivierRicci_le_commonNeighborCount_div_max` with
three explicit discrete optimal transport couplings `A : V → V → ℝ` of total transport cost at
most `3 / (n - 3)`:
1. `m = 6` (`j = i + 3` in `ZMod 6`, pairing non-neighbors via a distance-`1` bijection `φ`),
2. `m ≥ 7` with two non-adjacent non-neighbors (`j = i + 3` or `j = i - 3` in `ZMod m`), and
3. `m ≥ 8` with all non-neighbors pairwise adjacent (`j ≠ i + 3` and `j ≠ i - 3` in `ZMod m`).

## Main declarations

- `Papers.arxiv_2605_30830.ollivierRicci_cycle_on_on_disjoint`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Section 4.3,
  Proposition 4.8, fourth proof group / fifth formula case `u'_i, u'_j`):
  `ollivierRicci_cycle_on_on_disjoint`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_30830

section CycleDisjointCouplings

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

private lemma adj_cycle_vertex_iff {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    {c : ZMod m ↪ V}
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (i : ZMod m) (w : V) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) w ↔
      w ≠ c i ∧ w ≠ c (i + 1) ∧ w ≠ c (i - 1) := by
  rw [hadj_all]
  constructor
  · rintro ⟨hne, hnot⟩
    refine ⟨hne.symm, fun h ↦ hnot ⟨i, Or.inl ⟨rfl, h⟩⟩,
      fun h ↦ hnot ⟨i - 1, Or.inr ⟨congrArg c (by ring), h⟩⟩⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0.symm, ?_⟩
    rintro ⟨k, ⟨hik, hwk⟩ | ⟨hik, hwk⟩⟩
    · obtain rfl := c.injective hik
      exact h1 hwk
    · have hk : k = i - 1 := by linear_combination -(c.injective hik)
      exact h2 (hwk.trans (congrArg c hk))

private lemma zmod6_adj_disjoint_eq {i j : ZMod 6}
    (hij : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1) (hnot2 : j ≠ i + 2 ∧ j ≠ i - 2) :
    j = i + 3 := by
  revert i j; decide

private lemma zmod6_ne_of_diff {a b : ZMod 6}
    (h : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = -1 ∨ b - a = -2) :
    a ≠ b := by
  revert a b; decide

private lemma zmod6_adj_of_diff {a b : ZMod 6}
    (h : b - a = 2 ∨ b - a = 3 ∨ b - a = 4 ∨ b - a = -2 ∨ b - a = -3 ∨ b - a = -4) :
    b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1 := by
  revert a b; decide

private lemma zmod7_no_disjoint_far {i j : ZMod 7}
    (hij : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1) (hnot2 : j ≠ i + 2 ∧ j ≠ i - 2)
    (hnot3 : j ≠ i + 3 ∧ j ≠ i - 3) : False := by
  revert i j; decide

variable [Fintype V]

private lemma ollivierRicci_cycle_on_on_disjoint_m6 {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph 6 ≃g C.coe))
    (c : ZMod 6 ↪ V) (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod 6, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (hadj_cyc : ∀ i j : ZMod 6, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    (hn : 6 ≤ Fintype.card V) {i j : ZMod 6}
    (hij : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j))
    (hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) w ∨
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c j) w) :
    ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci (c i) (c j) := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  have hij_cyc : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 := (hadj_cyc i j).1 hij
  have hj_eq : j = i + 3 := by
    refine zmod6_adj_disjoint_eq hij_cyc ⟨?_, ?_⟩
    · rintro rfl; rcases hdisj (c (i + 1)) with h1 | h2
      · exact ((hadj_cyc i (i + 1)).1 h1).2.1 rfl
      · exact ((hadj_cyc (i + 2) (i + 1)).1 h2).2.2 (by ring)
    · rintro rfl; rcases hdisj (c (i - 1)) with h1 | h2
      · exact ((hadj_cyc i (i - 1)).1 h1).2.2 rfl
      · exact ((hadj_cyc (i - 2) (i - 1)).1 h2).2.1 (by ring)
  subst hj_eq
  have hadj_ij : G.Adj (c i) (c (i + 3)) := hij
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn3_pos : 0 < nR - 3 := by linarith [show (6 : ℝ) ≤ nR from Nat.cast_le.2 hn]
  let CN : Finset V := G.commonNeighborFinset (c i) (c (i + 3))
  let S0 : Finset V := insert (c (i + 4)) {c (i + 2)}
  let Sj : Finset V := insert (c i) (insert (c (i + 1)) {c (i - 1)})
  let phi : V → V := fun x ↦ if x = c (i + 4) then c (i + 1) else c (i - 1)
  have hphi_ne : c (i + 4) ≠ c (i + 2) :=
    c.injective.ne (zmod6_ne_of_diff (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
  have hS0_cardN : S0.card = 2 := by
    dsimp only [S0]; rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hphi_ne]
  have hS0_card : (S0.card : ℝ) = 2 := by exact_mod_cast hS0_cardN
  have hSj_card : (Sj.card : ℝ) = 3 := by
    obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct (m := 6) (by norm_num) i
    dsimp only [Sj]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp [c.injective.ne h12]
    · simp [c.injective.ne h01, c.injective.ne h02]
  have huj_not_S0 : c (i + 3) ∉ S0 := by
    simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c.injective.ne (zmod6_ne_of_diff (Or.inl (by ring))),
      c.injective.ne (zmod6_ne_of_diff (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))⟩
  have hS0_disj_CN : Disjoint S0 CN := by
    rw [Finset.disjoint_left]; intro u huS huC
    have huju : G.Adj (c (i + 3)) u := (SimpleGraph.mem_commonNeighborFinset.1 huC).2
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl
    · exact ((hadj_cyc (i + 3) (i + 4)).1 huju).2.1 (by ring)
    · exact ((hadj_cyc (i + 3) (i + 2)).1 huju).2.2 (by ring)
  have hSj_disj_CN : Disjoint Sj CN := by
    rw [Finset.disjoint_left]; intro u huS huC
    have huiu : G.Adj (c i) u := (SimpleGraph.mem_commonNeighborFinset.1 huC).1
    simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl | rfl
    · exact ((hadj_cyc i i).1 huiu).1 rfl
    · exact ((hadj_cyc i (i + 1)).1 huiu).2.1 rfl
    · exact ((hadj_cyc i (i - 1)).1 huiu).2.2 rfl
  have hphi_eq1 : phi (c (i + 4)) = c (i + 1) := by simp [phi]
  have hphi_eq2 : phi (c (i + 2)) = c (i - 1) := by simp [phi, hphi_ne.symm]
  let d : ℝ := 3 * (nR - 3)
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ x ∈ CN then (nR - 3)⁻¹
    else if x = c (i + 3) ∧ y ∈ Sj then 1 / d
    else if x ∈ S0 ∧ y = c i then 1 / d
    else if x ∈ S0 ∧ y = phi x then 2 / d
    else 0
  have hmem_verts : ∀ k : ZMod 6, c k ∈ C.verts := fun k ↦ hverts ▸ Set.mem_range_self k
  have hdx_eq : (G.degree (c i) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by norm_num) hC (hmem_verts i),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hdy_eq : (G.degree (c (i + 3)) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by norm_num) hC (hmem_verts (i + 3)),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hS0_adj_i : ∀ x ∈ S0, G.Adj (c i) x := by
    intro x hxS0; simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
    rcases hxS0 with rfl | rfl
    · exact (hadj_cyc i (i + 4)).2 (zmod6_adj_of_diff (Or.inr (Or.inr (Or.inl (by ring)))))
    · exact (hadj_cyc i (i + 2)).2 (zmod6_adj_of_diff (Or.inl (by ring)))
  have hSj_adj_j : ∀ y ∈ Sj, G.Adj (c (i + 3)) y := by
    intro y hySj; simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at hySj
    rcases hySj with rfl | rfl | rfl
    · exact hadj_ij.symm
    · exact (hadj_cyc (i + 3) (i + 1)).2
        (zmod6_adj_of_diff (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
    · exact (hadj_cyc (i + 3) (i - 1)).2
        (zmod6_adj_of_diff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring)))))))
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by intro x y; dsimp only [A, d]; split_ifs <;> positivity
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G (c i) x := by
    intro x
    by_cases hxC : x ∈ CN
    · have hxS0 : x ∉ S0 := Finset.disjoint_right.1 hS0_disj_CN hxC
      have hxj : x ≠ c (i + 3) :=
        fun h ↦ G.ne_of_adj (SimpleGraph.mem_commonNeighborFinset.1 hxC).2 h.symm
      have huiu : G.Adj (c i) x := (SimpleGraph.mem_commonNeighborFinset.1 hxC).1
      have hterm : ∀ y : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := fun y ↦ by
        simp only [A, eq_true hxC, eq_false hxj, eq_false hxS0, and_true, false_and, ↓reduceIte]
      simp_rw [hterm]; simp [rwWeight_of_adj G huiu, hdx_eq]
    · by_cases hxj : x = c (i + 3)
      · subst hxj
        have hterm : ∀ y : V, A (c (i + 3)) y = if y ∈ Sj then 1 / d else 0 := fun y ↦ by
          simp only [A, eq_false hxC, eq_self, eq_false huj_not_S0, and_false, true_and,
            false_and, ↓reduceIte]
        simp_rw [hterm]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hSj_card, rwWeight_of_adj G hadj_ij, hdx_eq]
        dsimp only [d]; field_simp [hn3_pos.ne']
      · by_cases hxS0 : x ∈ S0
        · have hphi_ne_i : phi x ≠ c i := by
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
            rcases hxS0 with rfl | rfl
            · rw [hphi_eq1]
              exact c.injective.ne (zmod6_ne_of_diff (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
            · rw [hphi_eq2]
              exact c.injective.ne (zmod6_ne_of_diff (Or.inl (by ring)))
          have huiu : G.Adj (c i) x := hS0_adj_i x hxS0
          have hterm : ∀ y : V, A x y =
              (if y = c i then 1 / d else 0) + (if y = phi x then 2 / d else 0) := by
            intro y
            simp only [A, eq_false hxC, eq_false hxj, eq_true hxS0, and_false, false_and,
              true_and, ↓reduceIte]
            by_cases hyi : y = c i
            · subst hyi; simp only [eq_self, eq_false hphi_ne_i.symm, ↓reduceIte, add_zero]
            · simp only [eq_false hyi, ↓reduceIte, zero_add]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            rwWeight_of_adj G huiu, hdx_eq]
          dsimp only [d]; field_simp [hn3_pos.ne']; ring
        · have hnuiu : ¬ G.Adj (c i) x := by
            intro huiu
            have huju : G.Adj (c (i + 3)) x := by
              rw [adj_cycle_vertex_iff hadj_all]
              refine ⟨hxj, fun h ↦ hxS0 ?_, fun h ↦ hxS0 ?_⟩
              · simp [S0, h.trans (congrArg c (show i + 3 + 1 = i + 4 by ring))]
              · simp [S0, h.trans (congrArg c (show i + 3 - 1 = i + 2 by ring))]
            exact hxC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
          have hzero : ∀ y : V, A x y = 0 := fun y ↦ by
            simp only [A, eq_false hxC, eq_false hxj, eq_false hxS0, and_false, false_and,
              ↓reduceIte]
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuiu]
  have huj_not_CN : c (i + 3) ∉ CN :=
    fun h ↦ G.ne_of_adj (SimpleGraph.mem_commonNeighborFinset.1 h).2 rfl
  have h1_ne_m1 : c (i + 1) ≠ c (i - 1) :=
    c.injective.ne (zmod6_ne_of_diff (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c (i + 3)) y := by
    intro y
    by_cases hyi : y = c i
    · subst hyi
      have hy_not_CN : c i ∉ CN :=
        fun h ↦ G.ne_of_adj (SimpleGraph.mem_commonNeighborFinset.1 h).1 rfl
      have hy_mem_Sj : c i ∈ Sj := Finset.mem_insert_self _ _
      have hterm : ∀ x : V, A x (c i) =
          (if x = c (i + 3) then 1 / d else 0) + (if x ∈ S0 then 1 / d else 0) := by
        intro x
        have h1 : ¬ (x = c i ∧ x ∈ CN) := fun h ↦ hy_not_CN (h.1 ▸ h.2)
        simp only [A, eq_false h1, eq_true hy_mem_Sj, eq_self, and_true, ↓reduceIte]
        by_cases hxj : x = c (i + 3)
        · subst hxj; simp only [eq_self, eq_false huj_not_S0, ↓reduceIte, add_zero]
        · by_cases hxS0 : x ∈ S0
          · simp only [eq_false hxj, eq_true hxS0, ↓reduceIte, zero_add]
          · simp only [eq_false hxj, eq_false hxS0, false_and, ↓reduceIte, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS0_card,
        rwWeight_of_adj G hadj_ij.symm, hdy_eq]
      dsimp only [d]; field_simp [hn3_pos.ne']; ring
    · by_cases hySj : y ∈ Sj
      · have hy_not_CN : y ∉ CN := Finset.disjoint_left.1 hSj_disj_CN hySj
        have huju : G.Adj (c (i + 3)) y := hSj_adj_j y hySj
        have hy_cases : y = c (i + 1) ∨ y = c (i - 1) := by
          simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at hySj
          rcases hySj with rfl | rfl | rfl
          · exact absurd rfl hyi
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hy_cases with rfl | rfl
        · have h34 : c (i + 3) ≠ c (i + 4) :=
            c.injective.ne (zmod6_ne_of_diff (Or.inl (by ring)))
          have h4_mem : c (i + 4) ∈ S0 := Finset.mem_insert_self _ _
          have h4_iff : ∀ x : V, (x ∈ S0 ∧ c (i + 1) = phi x) ↔ x = c (i + 4) := by
            intro x; refine ⟨fun ⟨hxS0, hphi⟩ ↦ ?_, fun h ↦ ⟨h ▸ h4_mem, h ▸ hphi_eq1.symm⟩⟩
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
            rcases hxS0 with rfl | rfl
            · rfl
            · rw [hphi_eq2] at hphi; exact absurd hphi h1_ne_m1
          have hterm : ∀ x : V, A x (c (i + 1)) =
              (if x = c (i + 3) then 1 / d else 0) + (if x = c (i + 4) then 2 / d else 0) := by
            intro x
            have h1 : ¬ (x = c (i + 1) ∧ x ∈ CN) := fun h ↦ hy_not_CN (h.1 ▸ h.2)
            simp only [A, eq_false h1, eq_true hySj, eq_false hyi, h4_iff x, and_true, and_false,
              ↓reduceIte]
            by_cases hxj : x = c (i + 3)
            · subst hxj; simp only [eq_self, eq_false h34, ↓reduceIte, add_zero]
            · simp only [eq_false hxj, ↓reduceIte, zero_add]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            rwWeight_of_adj G huju, hdy_eq]
          dsimp only [d]; field_simp [hn3_pos.ne']; ring
        · have h32 : c (i + 3) ≠ c (i + 2) :=
            c.injective.ne (zmod6_ne_of_diff (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
          have h2_mem : c (i + 2) ∈ S0 := by simp [S0]
          have h2_iff : ∀ x : V, (x ∈ S0 ∧ c (i - 1) = phi x) ↔ x = c (i + 2) := by
            intro x; refine ⟨fun ⟨hxS0, hphi⟩ ↦ ?_, fun h ↦ ⟨h ▸ h2_mem, h ▸ hphi_eq2.symm⟩⟩
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
            rcases hxS0 with rfl | rfl
            · rw [hphi_eq1] at hphi; exact absurd hphi.symm h1_ne_m1
            · rfl
          have hterm : ∀ x : V, A x (c (i - 1)) =
              (if x = c (i + 3) then 1 / d else 0) + (if x = c (i + 2) then 2 / d else 0) := by
            intro x
            have h1 : ¬ (x = c (i - 1) ∧ x ∈ CN) := fun h ↦ hy_not_CN (h.1 ▸ h.2)
            simp only [A, eq_false h1, eq_true hySj, eq_false hyi, h2_iff x, and_true, and_false,
              ↓reduceIte]
            by_cases hxj : x = c (i + 3)
            · subst hxj; simp only [eq_self, eq_false h32, ↓reduceIte, add_zero]
            · simp only [eq_false hxj, ↓reduceIte, zero_add]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            rwWeight_of_adj G huju, hdy_eq]
          dsimp only [d]; field_simp [hn3_pos.ne']; ring
      · have hnot_phi : ∀ x : V, x ∈ S0 → y ≠ phi x := by
          intro x hxS0 hphi; apply hySj
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
          rcases hxS0 with rfl | rfl
          · rw [hphi, hphi_eq1]; simp [Sj]
          · rw [hphi, hphi_eq2]; simp [Sj]
        by_cases hyC : y ∈ CN
        · have huju : G.Adj (c (i + 3)) y := (SimpleGraph.mem_commonNeighborFinset.1 hyC).2
          have hterm : ∀ x : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := by
            intro x
            by_cases hxy : x = y
            · subst hxy; simp only [A, eq_self, eq_true hyC, and_self, ↓reduceIte]
            · have h4 : ¬ (x ∈ S0 ∧ y = phi x) := fun h ↦ hnot_phi x h.1 h.2
              simp only [A, eq_false hxy, eq_false hySj, eq_false hyi, eq_false h4, false_and,
                and_false, ↓reduceIte]
          simp_rw [hterm]; simp [rwWeight_of_adj G huju, hdy_eq]
        · have hnuju : ¬ G.Adj (c (i + 3)) y := by
            intro huju
            have huiu : G.Adj (c i) y := by
              rw [adj_cycle_vertex_iff hadj_all]
              exact ⟨fun h ↦ hySj (by simp [Sj, h]), fun h ↦ hySj (by simp [Sj, h]),
                fun h ↦ hySj (by simp [Sj, h])⟩
            exact hyC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
          have hzero : ∀ x : V, A x y = 0 := fun x ↦ by
            have h1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hyC (h.1 ▸ h.2)
            have h4 : ¬ (x ∈ S0 ∧ y = phi x) := fun h ↦ hnot_phi x h.1 h.2
            simp only [A, eq_false h1, eq_false hySj, eq_false hyi, eq_false h4, and_false,
              ↓reduceIte]
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuju]
  have hA_coup : MeasureTheory.IsDiscreteCoupling (rwWeight G (c i))
      (rwWeight G (c (i + 3))) A := ⟨hA_nonneg, hA_row, hA_col⟩
  let Si : Finset V := insert (c (i + 3)) S0
  have hSi_card : (Si.card : ℝ) = 3 := by
    have hcardN : Si.card = 3 := by
      dsimp only [Si]; rw [Finset.card_insert_of_notMem huj_not_S0, hS0_cardN]
    exact_mod_cast hcardN
  have hcost_le : ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤ 3 / (nR - 3) := by
    have hterm : ∀ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤
        if x ∈ Si then (nR - 3)⁻¹ else 0 := by
      intro x
      by_cases hxSi : x ∈ Si
      · have hx_not_CN : x ∉ CN := by
          simp only [Si, Finset.mem_insert] at hxSi
          rcases hxSi with rfl | hxS0
          · exact huj_not_CN
          · exact Finset.disjoint_left.1 hS0_disj_CN hxS0
        have hpair : ∀ y : V, (G.dist x y : ℝ) * A x y ≤ A x y := by
          intro y
          by_cases hxj : x = c (i + 3)
          · subst hxj
            by_cases hySj : y ∈ Sj
            · rw [SimpleGraph.dist_eq_one_iff_adj.2 (hSj_adj_j y hySj)]; simp
            · have hnot1 : ¬ (c (i + 3) = y ∧ c (i + 3) ∈ CN) := fun h ↦ hx_not_CN h.2
              have hA0 : A (c (i + 3)) y = 0 := by simp [A, hnot1, hySj, huj_not_S0]
              simp [hA0]
          · have hxS0 : x ∈ S0 := (Finset.mem_insert.1 hxSi).resolve_left hxj
            by_cases hyi : y = c i
            · subst hyi
              rw [SimpleGraph.dist_eq_one_iff_adj.2 (hS0_adj_i x hxS0).symm]; simp
            · by_cases hyphi : y = phi x
              · subst hyphi
                have hadj : G.Adj x (phi x) := by
                  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
                  rcases hxS0 with rfl | rfl
                  · rw [hphi_eq1]
                    exact (hadj_cyc (i + 4) (i + 1)).2
                      (zmod6_adj_of_diff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))))
                  · rw [hphi_eq2]
                    exact (hadj_cyc (i + 2) (i - 1)).2
                      (zmod6_adj_of_diff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))))
                rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]; simp
              · have hnot1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hx_not_CN h.2
                have hA0 : A x y = 0 := by simp [A, hnot1, hxj, hyi, hyphi]
                simp [hA0]
        refine (Finset.sum_le_sum fun y _ ↦ hpair y).trans_eq ?_
        have huiu : G.Adj (c i) x := by
          simp only [Si, Finset.mem_insert] at hxSi
          rcases hxSi with rfl | hxS0
          · exact hadj_ij
          · exact hS0_adj_i x hxS0
        rw [hA_row x, rwWeight_of_adj G huiu, hdx_eq]; simp [hxSi]
      · have hxj : x ≠ c (i + 3) := fun h ↦ hxSi (h ▸ Finset.mem_insert_self _ _)
        have hxS0 : x ∉ S0 := fun h ↦ hxSi (Finset.mem_insert_of_mem h)
        have hzero : ∀ y : V, (G.dist x y : ℝ) * A x y = 0 := by
          intro y; dsimp only [A]
          split_ifs with h1 h2 h3 h4
          · rcases h1 with ⟨rfl, _⟩; simp
          · exfalso; exact hxj h2.1
          · exfalso; exact hxS0 h3.1
          · exfalso; exact hxS0 h4.1
          · simp
        simp_rw [hzero]; simp [hxSi]
    refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hSi_card]
    ring
  have hcurv : 1 - 3 / (nR - 3) ≤ G.ollivierRicci (c i) (c (i + 3)) :=
    (sub_le_sub_left hcost_le 1).trans
      (ollivierRicci_ge_of_isDiscreteCoupling G hadj_ij hA_coup)
  have hrew : 1 - 3 / (nR - 3) = (nR - 6) / (nR - 3) := by field_simp [hn3_pos.ne']; ring
  dsimp only [nR, G] at hrew hcurv
  linarith

private lemma ollivierRicci_cycle_on_on_disjoint_step3 [DecidableEq V]
    {m : ℕ} (hm : 7 ≤ m) {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe))
    (c : ZMod m ↪ V) (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (hadj_cyc : ∀ i j : ZMod m, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    (hn : m ≤ Fintype.card V) {i j : ZMod m}
    (hij : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j))
    (hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) w ∨
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c j) w)
    (uhat : V) (P Q : Finset V) (hP_card : P.card = 2) (hQ_card : Q.card = 2)
    (huhat_not_P : uhat ∉ P) (hui_not_Q : c i ∉ Q)
    (hSi_eq : insert uhat P = insert (c j) (insert (c (j + 1)) {c (j - 1)}))
    (hSj_eq : insert (c i) Q = insert (c i) (insert (c (i + 1)) {c (i - 1)}))
    (hadj_uhat : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj uhat (c i))
    (hadj_PQ : ∀ x ∈ P, ∀ y ∈ Q, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci (c i) (c j) := by
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn3_pos : 0 < nR - 3 := by linarith [show (7 : ℝ) ≤ nR from Nat.cast_le.2 (hm.trans hn)]
  let CN : Finset V := G.commonNeighborFinset (c i) (c j)
  let Si : Finset V := insert uhat P
  let Sj : Finset V := insert (c i) Q
  have hSi_def : Si = insert (c j) (insert (c (j + 1)) {c (j - 1)}) := hSi_eq
  have hSj_def : Sj = insert (c i) (insert (c (i + 1)) {c (i - 1)}) := hSj_eq
  have hP_cardR : (P.card : ℝ) = 2 := by exact_mod_cast hP_card
  have hQ_cardR : (Q.card : ℝ) = 2 := by exact_mod_cast hQ_card
  have hSi_card : (Si.card : ℝ) = 3 := by
    dsimp only [Si]; rw [Finset.card_insert_of_notMem huhat_not_P, hP_card]; norm_num
  have hSi_sub_Ni : ∀ x ∈ Si, G.Adj (c i) x := by
    intro x hx; rw [hSi_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hij
    · exact (hdisj (c (j + 1))).resolve_right fun h ↦ ((hadj_cyc j (j + 1)).1 h).2.1 rfl
    · exact (hdisj (c (j - 1))).resolve_right fun h ↦ ((hadj_cyc j (j - 1)).1 h).2.2 rfl
  have hSj_sub_Nj : ∀ y ∈ Sj, G.Adj (c j) y := by
    intro y hy; rw [hSj_def] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hij.symm
    · exact (hdisj (c (i + 1))).resolve_left fun h ↦ ((hadj_cyc i (i + 1)).1 h).2.1 rfl
    · exact (hdisj (c (i - 1))).resolve_left fun h ↦ ((hadj_cyc i (i - 1)).1 h).2.2 rfl
  have hSi_disj_CN : Disjoint Si CN := by
    rw [Finset.disjoint_left]; intro x hxS huC
    have huju : G.Adj (c j) x := (SimpleGraph.mem_commonNeighborFinset.1 huC).2
    rw [hSi_def] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact ((hadj_cyc j j).1 huju).1 rfl
    · exact ((hadj_cyc j (j + 1)).1 huju).2.1 rfl
    · exact ((hadj_cyc j (j - 1)).1 huju).2.2 rfl
  have hSj_disj_CN : Disjoint Sj CN := by
    rw [Finset.disjoint_left]; intro y hyS huC
    have huiu : G.Adj (c i) y := (SimpleGraph.mem_commonNeighborFinset.1 huC).1
    rw [hSj_def] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
    rcases hyS with rfl | rfl | rfl
    · exact ((hadj_cyc i i).1 huiu).1 rfl
    · exact ((hadj_cyc i (i + 1)).1 huiu).2.1 rfl
    · exact ((hadj_cyc i (i - 1)).1 huiu).2.2 rfl
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ x ∈ CN then (nR - 3)⁻¹
    else if x = uhat ∧ y = c i then (nR - 3)⁻¹
    else if x ∈ P ∧ y ∈ Q then 1 / (2 * (nR - 3))
    else 0
  have hmem_verts : ∀ k : ZMod m, c k ∈ C.verts := fun k ↦ hverts ▸ Set.mem_range_self k
  have hdx_eq : (G.degree (c i) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by omega) hC (hmem_verts i),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hdy_eq : (G.degree (c j) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by omega) hC (hmem_verts j),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by intro x y; dsimp only [A]; split_ifs <;> positivity
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G (c i) x := by
    intro x
    by_cases hxC : x ∈ CN
    · have hxSi : x ∉ Si := Finset.disjoint_right.1 hSi_disj_CN hxC
      have hxuhat : x ≠ uhat := fun h ↦ hxSi (h ▸ Finset.mem_insert_self _ _)
      have hxP : x ∉ P := fun h ↦ hxSi (Finset.mem_insert_of_mem h)
      have huiu : G.Adj (c i) x := (SimpleGraph.mem_commonNeighborFinset.1 hxC).1
      have hterm : ∀ y : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := fun y ↦ by
        simp only [A, eq_true hxC, eq_false hxuhat, eq_false hxP, and_true, false_and, ↓reduceIte]
      simp_rw [hterm]; simp [rwWeight_of_adj G huiu, hdx_eq]
    · by_cases hxuhat : x = uhat
      · subst hxuhat
        have huiu := hSi_sub_Ni x (Finset.mem_insert_self _ _)
        have hterm : ∀ y : V, A x y = if y = c i then (nR - 3)⁻¹ else 0 := fun y ↦ by
          simp only [A, eq_false hxC, eq_self, eq_false huhat_not_P, and_false, true_and,
            false_and, ↓reduceIte]
        simp_rw [hterm]; simp [rwWeight_of_adj G huiu, hdx_eq]
      · by_cases hxP : x ∈ P
        · have huiu := hSi_sub_Ni x (Finset.mem_insert_of_mem hxP)
          have hterm : ∀ y : V, A x y = if y ∈ Q then 1 / (2 * (nR - 3)) else 0 := fun y ↦ by
            simp only [A, eq_false hxC, eq_false hxuhat, eq_true hxP, and_false, false_and,
              true_and, ↓reduceIte]
          simp_rw [hterm]
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            hQ_cardR, rwWeight_of_adj G huiu, hdx_eq]
          field_simp [hn3_pos.ne']
        · have hnuiu : ¬ G.Adj (c i) x := by
            intro huiu
            have hx_not_Si : x ∉ Si := by
              rw [Finset.mem_insert, not_or]; exact ⟨hxuhat, hxP⟩
            rw [hSi_def] at hx_not_Si
            have huju : G.Adj (c j) x := by
              rw [adj_cycle_vertex_iff hadj_all]
              exact ⟨fun h ↦ hx_not_Si (by simp [h]), fun h ↦ hx_not_Si (by simp [h]),
                fun h ↦ hx_not_Si (by simp [h])⟩
            exact hxC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
          have hzero : ∀ y : V, A x y = 0 := fun y ↦ by
            simp only [A, eq_false hxC, eq_false hxuhat, eq_false hxP, and_false, false_and,
              ↓reduceIte]
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuiu]
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c j) y := by
    intro y
    by_cases hyi : y = c i
    · subst hyi
      have hy_not_CN : c i ∉ CN :=
        fun h ↦ G.ne_of_adj (SimpleGraph.mem_commonNeighborFinset.1 h).1 rfl
      have hterm : ∀ x : V, A x (c i) = if x = uhat then (nR - 3)⁻¹ else 0 := fun x ↦ by
        have h1 : ¬ (x = c i ∧ x ∈ CN) := fun h ↦ hy_not_CN (h.1 ▸ h.2)
        simp only [A, eq_false h1, eq_self, eq_false hui_not_Q, and_true, and_false, ↓reduceIte]
      simp_rw [hterm]; simp [rwWeight_of_adj G hij.symm, hdy_eq]
    · by_cases hyQ : y ∈ Q
      · have hySj : y ∈ Sj := Finset.mem_insert_of_mem hyQ
        have hy_not_CN : y ∉ CN := Finset.disjoint_left.1 hSj_disj_CN hySj
        have huju := hSj_sub_Nj y hySj
        have hterm : ∀ x : V, A x y = if x ∈ P then 1 / (2 * (nR - 3)) else 0 := fun x ↦ by
          have h1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hy_not_CN (h.1 ▸ h.2)
          simp only [A, eq_false h1, eq_false hyi, eq_true hyQ, and_false, and_true, ↓reduceIte]
        simp_rw [hterm]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hP_cardR, rwWeight_of_adj G huju, hdy_eq]
        field_simp [hn3_pos.ne']
      · by_cases hyC : y ∈ CN
        · have huju : G.Adj (c j) y := (SimpleGraph.mem_commonNeighborFinset.1 hyC).2
          have hterm : ∀ x : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := by
            intro x
            by_cases hxy : x = y
            · subst hxy; simp only [A, eq_self, eq_true hyC, and_self, ↓reduceIte]
            · simp only [A, eq_false hxy, eq_false hyi, eq_false hyQ, false_and, and_false,
                ↓reduceIte]
          simp_rw [hterm]; simp [rwWeight_of_adj G huju, hdy_eq]
        · have hnuju : ¬ G.Adj (c j) y := by
            intro huju
            have hy_not_Sj : y ∉ Sj := by
              rw [Finset.mem_insert, not_or]; exact ⟨hyi, hyQ⟩
            rw [hSj_def] at hy_not_Sj
            have huiu : G.Adj (c i) y := by
              rw [adj_cycle_vertex_iff hadj_all]
              exact ⟨fun h ↦ hy_not_Sj (by simp [h]), fun h ↦ hy_not_Sj (by simp [h]),
                fun h ↦ hy_not_Sj (by simp [h])⟩
            exact hyC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
          have hzero : ∀ x : V, A x y = 0 := fun x ↦ by
            have h1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hyC (h.1 ▸ h.2)
            simp only [A, eq_false h1, eq_false hyi, eq_false hyQ, and_false, ↓reduceIte]
          simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuju]
  have hA_coup : MeasureTheory.IsDiscreteCoupling (rwWeight G (c i))
      (rwWeight G (c j)) A := ⟨hA_nonneg, hA_row, hA_col⟩
  have hcost_le : ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤ 3 / (nR - 3) := by
    have hterm : ∀ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤
        if x ∈ Si then (nR - 3)⁻¹ else 0 := by
      intro x
      by_cases hxSi : x ∈ Si
      · have hx_not_CN : x ∉ CN := Finset.disjoint_left.1 hSi_disj_CN hxSi
        have hpair : ∀ y : V, (G.dist x y : ℝ) * A x y ≤ A x y := by
          intro y
          by_cases hxuhat : x = uhat
          · subst hxuhat
            by_cases hyi : y = c i
            · subst hyi; rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj_uhat]; simp
            · have hA0 : A x y = 0 := by
                simp only [A, eq_false hx_not_CN, eq_false hyi, eq_false huhat_not_P, and_false,
                  false_and, ↓reduceIte]
              simp [hA0]
          · have hxP : x ∈ P := (Finset.mem_insert.1 hxSi).resolve_left hxuhat
            by_cases hyQ : y ∈ Q
            · rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj_PQ x hxP y hyQ)]; simp
            · have hA0 : A x y = 0 := by
                simp only [A, eq_false hx_not_CN, eq_false hxuhat, eq_false hyQ, and_false,
                  false_and, ↓reduceIte]
              simp [hA0]
        refine (Finset.sum_le_sum fun y _ ↦ hpair y).trans_eq ?_
        rw [hA_row x, rwWeight_of_adj G (hSi_sub_Ni x hxSi), hdx_eq]; simp [hxSi]
      · have hxuhat : x ≠ uhat := fun h ↦ hxSi (h ▸ Finset.mem_insert_self _ _)
        have hxP : x ∉ P := fun h ↦ hxSi (Finset.mem_insert_of_mem h)
        have hzero : ∀ y : V, (G.dist x y : ℝ) * A x y = 0 := by
          intro y; dsimp only [A]
          split_ifs with h1 h2 h3
          · rcases h1 with ⟨rfl, _⟩; simp
          · exfalso; exact hxuhat h2.1
          · exfalso; exact hxP h3.1
          · simp
        simp_rw [hzero]; simp [hxSi]
    refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hSi_card]
    ring
  have hcurv : 1 - 3 / (nR - 3) ≤ G.ollivierRicci (c i) (c j) :=
    (sub_le_sub_left hcost_le 1).trans
      (ollivierRicci_ge_of_isDiscreteCoupling G hij hA_coup)
  have hrew : 1 - 3 / (nR - 3) = (nR - 6) / (nR - 3) := by field_simp [hn3_pos.ne']; ring
  dsimp only [nR, G] at hrew hcurv
  linarith

private lemma ollivierRicci_cycle_on_on_disjoint_far {m : ℕ} (hm : 8 ≤ m)
    {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe))
    (c : ZMod m ↪ V) (hverts : Set.range c = C.verts)
    (hadj_all : ∀ x y : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y ↔
      x ≠ y ∧ ¬ ∃ k : ZMod m, (x = c k ∧ y = c (k + 1)) ∨ (x = c (k + 1) ∧ y = c k))
    (hadj_cyc : ∀ i j : ZMod m, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j) ↔
      j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    (hn : m ≤ Fintype.card V) {i j : ZMod m}
    (hij : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) (c j))
    (hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c i) w ∨
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj (c j) w)
    (hnot3 : j ≠ i + 3 ∧ j ≠ i - 3) :
    ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci (c i) (c j) := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges C.edgeSet
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn3_pos : 0 < nR - 3 := by linarith [show (8 : ℝ) ≤ nR from Nat.cast_le.2 (hm.trans hn)]
  let CN : Finset V := G.commonNeighborFinset (c i) (c j)
  let Si : Finset V := insert (c j) (insert (c (j + 1)) {c (j - 1)})
  let Sj : Finset V := insert (c i) (insert (c (i + 1)) {c (i - 1)})
  have hSi_card : (Si.card : ℝ) = 3 := by
    obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct (by omega) j
    dsimp only [Si]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp [c.injective.ne h12]
    · simp [c.injective.ne h01, c.injective.ne h02]
  have hSj_card : (Sj.card : ℝ) = 3 := by
    obtain ⟨h01, h02, h12⟩ := zmod_cycle_three_distinct (by omega) i
    dsimp only [Sj]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp [c.injective.ne h12]
    · simp [c.injective.ne h01, c.injective.ne h02]
  have hSi_disj_CN : Disjoint Si CN := by
    rw [Finset.disjoint_left]; intro x hxS huC
    have huju : G.Adj (c j) x := (SimpleGraph.mem_commonNeighborFinset.1 huC).2
    simp only [Si, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact ((hadj_cyc j j).1 huju).1 rfl
    · exact ((hadj_cyc j (j + 1)).1 huju).2.1 rfl
    · exact ((hadj_cyc j (j - 1)).1 huju).2.2 rfl
  have hSj_disj_CN : Disjoint Sj CN := by
    rw [Finset.disjoint_left]; intro y hyS huC
    have huiu : G.Adj (c i) y := (SimpleGraph.mem_commonNeighborFinset.1 huC).1
    simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at hyS
    rcases hyS with rfl | rfl | rfl
    · exact ((hadj_cyc i i).1 huiu).1 rfl
    · exact ((hadj_cyc i (i + 1)).1 huiu).2.1 rfl
    · exact ((hadj_cyc i (i - 1)).1 huiu).2.2 rfl
  have hadj_Si_Sj : ∀ x ∈ Si, ∀ y ∈ Sj, G.Adj x y := by
    have hij_cyc := (hadj_cyc i j).1 hij
    have hj_not2 : j ≠ i + 2 ∧ j ≠ i - 2 := by
      refine ⟨?_, ?_⟩
      · rintro rfl; rcases hdisj (c (i + 1)) with h1 | h2
        · exact ((hadj_cyc i (i + 1)).1 h1).2.1 rfl
        · exact ((hadj_cyc (i + 2) (i + 1)).1 h2).2.2 (by ring)
      · rintro rfl; rcases hdisj (c (i - 1)) with h1 | h2
        · exact ((hadj_cyc i (i - 1)).1 h1).2.2 rfl
        · exact ((hadj_cyc (i - 2) (i - 1)).1 h2).2.1 (by ring)
    have h_step : ∀ a b : ZMod m, a ∈ ({j, j + 1, j - 1} : Finset (ZMod m)) →
        b ∈ ({i, i + 1, i - 1} : Finset (ZMod m)) → G.Adj (c a) (c b) := by
      intro a b ha hb
      rw [hadj_cyc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
        first
          | exact hij_cyc.1 (by linear_combination -h)
          | exact hij_cyc.2.1 (by linear_combination -h)
          | exact hij_cyc.2.2 (by linear_combination -h)
          | exact hj_not2.1 (by linear_combination -h)
          | exact hj_not2.2 (by linear_combination -h)
          | exact hnot3.1 (by linear_combination -h)
          | exact hnot3.2 (by linear_combination -h)
    intro x hx y hy
    simp only [Si, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Sj, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      exact h_step _ _ (by simp) (by simp)
  let A : V → V → ℝ := fun x y ↦
    if x = y ∧ x ∈ CN then (nR - 3)⁻¹
    else if x ∈ Si ∧ y ∈ Sj then 1 / (3 * (nR - 3))
    else 0
  have hmem_verts : ∀ k : ZMod m, c k ∈ C.verts := fun k ↦ hverts ▸ Set.mem_range_self k
  have hdx_eq : (G.degree (c i) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by omega) hC (hmem_verts i),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hdy_eq : (G.degree (c j) : ℝ) = nR - 3 := by
    rw [degree_completeGraph_delete_cycle_on (by omega) hC (hmem_verts j),
      Nat.cast_sub (by omega)]
    simp [nR]
  have hA_nonneg : ∀ x y : V, 0 ≤ A x y := by intro x y; dsimp only [A]; split_ifs <;> positivity
  have hA_row : ∀ x : V, ∑ y : V, A x y = rwWeight G (c i) x := by
    intro x
    by_cases hxC : x ∈ CN
    · have hxS : x ∉ Si := Finset.disjoint_right.1 hSi_disj_CN hxC
      have huiu : G.Adj (c i) x := (SimpleGraph.mem_commonNeighborFinset.1 hxC).1
      have hterm : ∀ y : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := fun y ↦ by
        simp only [A, eq_true hxC, eq_false hxS, and_true, false_and, ↓reduceIte]
      simp_rw [hterm]; simp [rwWeight_of_adj G huiu, hdx_eq]
    · by_cases hxS : x ∈ Si
      · have huiu : G.Adj (c i) x := (hadj_Si_Sj x hxS (c i) (Finset.mem_insert_self _ _)).symm
        have hterm : ∀ y : V, A x y = if y ∈ Sj then 1 / (3 * (nR - 3)) else 0 := fun y ↦ by
          simp only [A, eq_false hxC, eq_true hxS, and_false, true_and, ↓reduceIte]
        simp_rw [hterm]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hSj_card, rwWeight_of_adj G huiu, hdx_eq]
        field_simp [hn3_pos.ne']
      · have hnuiu : ¬ G.Adj (c i) x := by
          intro huiu
          have huju : G.Adj (c j) x := by
            rw [adj_cycle_vertex_iff hadj_all]
            exact ⟨fun h ↦ hxS (by simp [Si, h]), fun h ↦ hxS (by simp [Si, h]),
              fun h ↦ hxS (by simp [Si, h])⟩
          exact hxC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
        have hzero : ∀ y : V, A x y = 0 := fun y ↦ by
          simp only [A, eq_false hxC, eq_false hxS, and_false, false_and, ↓reduceIte]
        simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuiu]
  have hA_col : ∀ y : V, ∑ x : V, A x y = rwWeight G (c j) y := by
    intro y
    by_cases hyC : y ∈ CN
    · have hyS : y ∉ Sj := Finset.disjoint_right.1 hSj_disj_CN hyC
      have huju : G.Adj (c j) y := (SimpleGraph.mem_commonNeighborFinset.1 hyC).2
      have hterm : ∀ x : V, A x y = if x = y then (nR - 3)⁻¹ else 0 := by
        intro x
        by_cases hxy : x = y
        · subst hxy; simp only [A, eq_self, eq_true hyC, and_self, ↓reduceIte]
        · simp only [A, eq_false hxy, eq_false hyS, false_and, and_false, ↓reduceIte]
      simp_rw [hterm]; simp [rwWeight_of_adj G huju, hdy_eq]
    · by_cases hyS : y ∈ Sj
      · have huju : G.Adj (c j) y := hadj_Si_Sj (c j) (Finset.mem_insert_self _ _) y hyS
        have hterm : ∀ x : V, A x y = if x ∈ Si then 1 / (3 * (nR - 3)) else 0 := fun x ↦ by
          have h1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hyC (h.1 ▸ h.2)
          simp only [A, eq_false h1, eq_true hyS, and_true, ↓reduceIte]
        simp_rw [hterm]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hSi_card, rwWeight_of_adj G huju, hdy_eq]
        field_simp [hn3_pos.ne']
      · have hnuju : ¬ G.Adj (c j) y := by
          intro huju
          have huiu : G.Adj (c i) y := by
            rw [adj_cycle_vertex_iff hadj_all]
            exact ⟨fun h ↦ hyS (by simp [Sj, h]), fun h ↦ hyS (by simp [Sj, h]),
              fun h ↦ hyS (by simp [Sj, h])⟩
          exact hyC (SimpleGraph.mem_commonNeighborFinset.2 ⟨huiu, huju⟩)
        have hzero : ∀ x : V, A x y = 0 := fun x ↦ by
          have h1 : ¬ (x = y ∧ x ∈ CN) := fun h ↦ hyC (h.1 ▸ h.2)
          simp only [A, eq_false h1, eq_false hyS, and_false, ↓reduceIte]
        simp_rw [hzero]; simp [rwWeight_of_not_adj G hnuju]
  have hA_coup : MeasureTheory.IsDiscreteCoupling (rwWeight G (c i))
      (rwWeight G (c j)) A := ⟨hA_nonneg, hA_row, hA_col⟩
  have hcost_le : ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤ 3 / (nR - 3) := by
    have hterm : ∀ x : V, ∑ y : V, (G.dist x y : ℝ) * A x y ≤
        if x ∈ Si then (nR - 3)⁻¹ else 0 := by
      intro x
      by_cases hxS : x ∈ Si
      · have hx_not_CN : x ∉ CN := Finset.disjoint_left.1 hSi_disj_CN hxS
        have hpair : ∀ y : V, (G.dist x y : ℝ) * A x y ≤ A x y := by
          intro y
          by_cases hyS : y ∈ Sj
          · rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj_Si_Sj x hxS y hyS)]; simp
          · have hA0 : A x y = 0 := by
              simp only [A, eq_false hx_not_CN, eq_false hyS, and_false, ↓reduceIte]
            simp [hA0]
        refine (Finset.sum_le_sum fun y _ ↦ hpair y).trans_eq ?_
        have huiu : G.Adj (c i) x := (hadj_Si_Sj x hxS (c i) (Finset.mem_insert_self _ _)).symm
        rw [hA_row x, rwWeight_of_adj G huiu, hdx_eq]; simp [hxS]
      · have hzero : ∀ y : V, (G.dist x y : ℝ) * A x y = 0 := by
          intro y; dsimp only [A]
          split_ifs with h1 h2
          · rcases h1 with ⟨rfl, _⟩; simp
          · exfalso; exact hxS h2.1
          · simp
        simp_rw [hzero]; simp [hxS]
    refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hSi_card]
    ring
  have hcurv : 1 - 3 / (nR - 3) ≤ G.ollivierRicci (c i) (c j) :=
    (sub_le_sub_left hcost_le 1).trans
      (ollivierRicci_ge_of_isDiscreteCoupling G hij hA_coup)
  have hrew : 1 - 3 / (nR - 3) = (nR - 6) / (nR - 3) := by field_simp [hn3_pos.ne']; ring
  dsimp only [nR, G] at hrew hcurv
  linarith

/-- In `K_n - C_m` (`m ≥ 6`), two neighboring cycle vertices `x, y ∈ C.verts` with no common
non-neighbor have Ollivier–Ricci curvature `(n - 6) / (n - 3)`. -/
theorem ollivierRicci_cycle_on_on_disjoint {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj] (hm : 6 ≤ m)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y)
    (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3) := by
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, hadj_all, hadj_cyc⟩ := exists_zmod_param_of_iso_cycleGraph (by omega) hC
  have hn : m ≤ Fintype.card V := by
    simpa [ZMod.card] using Fintype.card_le_of_injective c c.injective
  have hn6 : 6 ≤ Fintype.card V := hm.trans hn
  have hdx := degree_completeGraph_delete_cycle_on (by omega) hC hx
  have hdy := degree_completeGraph_delete_cycle_on (by omega) hC hy
  have hT := commonNeighborCount_cycle_on_on_disjoint hm hC hxy hx hy hdisj
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) =
      (Fintype.card V : ℝ) - 3 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR : (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) =
      (Fintype.card V : ℝ) - 6 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have hup := ollivierRicci_le_commonNeighborCount_div_max
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet) hxy
  rw [hdxR, hdyR, hTR, max_self] at hup
  rw [← hverts] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hlow : ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3) ≤
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci (c i) (c j) := by
    classical
    by_cases hm6 : m = 6
    · subst hm6
      exact ollivierRicci_cycle_on_on_disjoint_m6 hC c hverts hadj_all hadj_cyc hn hxy hdisj
    · have hm7 : 7 ≤ m := by omega
      by_cases hstep3 : j = i + 3 ∨ j = i - 3
      · have h1 : (1 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
        have h2 : (2 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
        have h3 : (3 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
        have h4 : (4 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
        have h5 : (5 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 5) (by omega) (by omega)
        have h6 : (6 : ZMod m) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (m := m) (k := 6) (by omega) (by omega)
        rcases hstep3 with rfl | rfl
        · refine ollivierRicci_cycle_on_on_disjoint_step3 hm7 hC c hverts hadj_all hadj_cyc
            hn hxy hdisj (c (i + 2)) (insert (c (i + 3)) {c (i + 4)})
            (insert (c (i + 1)) {c (i - 1)}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton, c.injective.eq_iff]
            exact fun h ↦ h1 (by linear_combination -h)
          · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton, c.injective.eq_iff]
            exact fun h ↦ h2 (by linear_combination h)
          · simp only [Finset.mem_insert, Finset.mem_singleton, c.injective.eq_iff, not_or]
            exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h2 (by linear_combination -h)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, c.injective.eq_iff, not_or]
            exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h1 (by linear_combination h)⟩
          · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
            · rintro (rfl | rfl | rfl) <;>
                simp [show i + 3 + 1 = i + 4 by ring, show i + 3 - 1 = i + 2 by ring]
            · rintro (rfl | rfl | rfl) <;>
                simp [show i + 3 + 1 = i + 4 by ring, show i + 3 - 1 = i + 2 by ring]
          · rfl
          · rw [hadj_cyc]
            exact ⟨fun h ↦ h2 (by linear_combination -h),
              fun h ↦ h3 (by linear_combination -h),
              fun h ↦ h1 (by linear_combination -h)⟩
          · intro u hu v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              rw [hadj_cyc] <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
              first
                | exact h1 (by linear_combination -h)
                | exact h2 (by linear_combination -h)
                | exact h3 (by linear_combination -h)
                | exact h4 (by linear_combination -h)
                | exact h5 (by linear_combination -h)
                | exact h6 (by linear_combination -h)
        · refine ollivierRicci_cycle_on_on_disjoint_step3 hm7 hC c hverts hadj_all hadj_cyc
            hn hxy hdisj (c (i - 2)) (insert (c (i - 3)) {c (i - 4)})
            (insert (c (i + 1)) {c (i - 1)}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton, c.injective.eq_iff]
            exact fun h ↦ h1 (by linear_combination h)
          · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton, c.injective.eq_iff]
            exact fun h ↦ h2 (by linear_combination h)
          · simp only [Finset.mem_insert, Finset.mem_singleton, c.injective.eq_iff, not_or]
            exact ⟨fun h ↦ h1 (by linear_combination h), fun h ↦ h2 (by linear_combination h)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, c.injective.eq_iff, not_or]
            exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h1 (by linear_combination h)⟩
          · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
            · rintro (rfl | rfl | rfl) <;>
                simp [show i - 3 - 1 = i - 4 by ring, show i - 3 + 1 = i - 2 by ring]
            · rintro (rfl | rfl | rfl) <;>
                simp [show i - 3 - 1 = i - 4 by ring, show i - 3 + 1 = i - 2 by ring]
          · rfl
          · rw [hadj_cyc]
            exact ⟨fun h ↦ h2 (by linear_combination h),
              fun h ↦ h1 (by linear_combination h),
              fun h ↦ h3 (by linear_combination h)⟩
          · intro u hu v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              rw [hadj_cyc] <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
              first
                | exact h1 (by linear_combination h)
                | exact h2 (by linear_combination h)
                | exact h3 (by linear_combination h)
                | exact h4 (by linear_combination h)
                | exact h5 (by linear_combination h)
                | exact h6 (by linear_combination h)
      · push Not at hstep3
        have hm8 : 8 ≤ m := by
          by_contra hm_lt
          have hm7_eq : m = 7 := by omega
          subst hm7_eq
          refine zmod7_no_disjoint_far ((hadj_cyc i j).1 hxy) ⟨?_, ?_⟩ hstep3
          · rintro rfl; rcases hdisj (c (i + 1)) with h1 | h2
            · exact ((hadj_cyc i (i + 1)).1 h1).2.1 rfl
            · exact ((hadj_cyc (i + 2) (i + 1)).1 h2).2.2 (by ring)
          · rintro rfl; rcases hdisj (c (i - 1)) with h1 | h2
            · exact ((hadj_cyc i (i - 1)).1 h1).2.2 rfl
            · exact ((hadj_cyc (i - 2) (i - 1)).1 h2).2.1 (by ring)
        exact ollivierRicci_cycle_on_on_disjoint_far hm8 hC c hverts hadj_all hadj_cyc
          hn hxy hdisj hstep3
  linarith

end CycleDisjointCouplings

end Papers.arxiv_2605_30830
