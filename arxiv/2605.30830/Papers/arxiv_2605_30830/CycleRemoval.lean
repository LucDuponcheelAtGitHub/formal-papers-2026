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

public import Papers.arxiv_2605_30830.CycleOffOnCoupling
public import Papers.arxiv_2605_30830.CycleDisjointCoupling

/-!
# Ollivier–Ricci Curvature on Complete Graphs Minus a Cycle (`K_n - C_m`)

This module completes Section 4.3 of Asai and Yamada (`arXiv:2605.30830v2`), assembling the unified
piecewise curvature formula of Proposition 4.8, nonnegativity and positivity consequences, the
Hamiltonian-cycle specialization `K_n - C_n` of Corollary 4.9, and concrete witnesses on
`K_{10} - C_6`, `K_{10} - C_7`, and `K_{10} - C_8` directly on canonical
`SimpleGraph.cycleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.deleteEdges`,
`SimpleGraph.commonNeighborCount`, and `SimpleGraph.ollivierRicci` carriers:

1. **Unified curvature formula (`Proposition 4.8`)**:
   - `ollivierRicci_completeGraph_delete_cycle`: for `3 ≤ m < |V|`, every adjacent vertex pair
     `x, y` in `K_n - C_m` satisfies `κ(x, y) = #(x, y) / max(d_x, d_y)` and takes the exact
     five-branch piecewise value across off-cycle and cycle vertex pairs.
   - `ollivierRicci_completeGraph_delete_cycle_nonneg` and
     `ollivierRicci_completeGraph_delete_cycle_pos`: nonnegativity (`0 ≤ κ(x, y)`) for all
     `3 ≤ m < |V|` and strict positivity (`0 < κ(x, y)`) when `7 ≤ |V|`.
2. **Full-cycle specialization (`Corollary 4.9`) & concrete witnesses (`Figures 3–5`)**:
   - `ollivierRicci_completeGraph_delete_cycle_self`: exact two-branch formula on `K_n - C_n`
     (`n ≥ 6`).
   - `witness_k10_delete_cycles`: concrete intended-domain witnesses on `Fin 10` for
     `K_{10} - C_6`, `K_{10} - C_7`, and `K_{10} - C_8`.

## Main declarations

- `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_cycle`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_cycle_nonneg`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_cycle_pos`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_cycle_self`,
  `Papers.arxiv_2605_30830.witness_k10_delete_cycles`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Section 4.3):
  - Proposition 4.8: `ollivierRicci_completeGraph_delete_cycle`,
    `ollivierRicci_completeGraph_delete_cycle_nonneg`,
    `ollivierRicci_completeGraph_delete_cycle_pos`.
  - Corollary 4.9: `ollivierRicci_completeGraph_delete_cycle_self`.
  - Figures 3–5 (`c-edges_six.png`, `c-edges_seven.png`, `c-edges_eight.png`):
    `witness_k10_delete_cycles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30830

section CycleUnified

private lemma false_of_zmod3_nonadj {i j : ZMod 3}
    (h : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1) : False := by
  revert i j
  decide

private lemma false_of_zmod5_disj {i j : ZMod 5}
    (hxy : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1)
    (h1 : (i + 1 ≠ i ∧ i + 1 ≠ i + 1 ∧ i + 1 ≠ i - 1) ∨
      (i + 1 ≠ j ∧ i + 1 ≠ j + 1 ∧ i + 1 ≠ j - 1))
    (h2 : (i - 1 ≠ i ∧ i - 1 ≠ i + 1 ∧ i - 1 ≠ i - 1) ∨
      (i - 1 ≠ j ∧ i - 1 ≠ j + 1 ∧ i - 1 ≠ j - 1)) : False := by
  revert i j
  decide

variable {V : Type*} [Fintype V]

/-- In `K_n - C_m` (`3 ≤ m < n`), for every pair of neighboring vertices `x, y`,
`κ(x, y) = #(x, y) / max(d_x, d_y)` and takes the exact five-branch value across the exhaustive
partition of off-cycle and cycle vertex pairs. -/
theorem ollivierRicci_completeGraph_delete_cycle {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hm : 3 ≤ m) (hmn : m < Fintype.card V)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) ∧
    (x ∉ C.verts ∧ y ∉ C.verts →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)) ∧
    ((x ∉ C.verts ∧ y ∈ C.verts) ∨ (x ∈ C.verts ∧ y ∉ C.verts) →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1)) ∧
    (x ∈ C.verts ∧ y ∈ C.verts ∧ m = 4 →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 3)) ∧
    (x ∈ C.verts ∧ y ∈ C.verts ∧ m ≠ 4 ∧
        (∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
          ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 5) / ((Fintype.card V : ℝ) - 3)) ∧
    (x ∈ C.verts ∧ y ∈ C.verts ∧ m ≠ 4 ∧
        (∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
          ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) →
      ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
        ((Fintype.card V : ℝ) - 6) / ((Fintype.card V : ℝ) - 3)) := by
  have hn4 : 4 ≤ Fintype.card V := by omega
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn4
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨c, hverts, _, hadj_cyc⟩ := exists_zmod_param_of_iso_cycleGraph hm hC
  have hm5_of_shared : x ∈ C.verts → y ∈ C.verts → m ≠ 4 →
      (∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
        ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) → 5 ≤ m := by
    intro hx hy hm4 _
    by_contra hm_lt
    have hm3 : m = 3 := by omega
    subst hm3
    obtain ⟨i, rfl⟩ : x ∈ Set.range c := hverts.symm ▸ hx
    obtain ⟨j, rfl⟩ : y ∈ Set.range c := hverts.symm ▸ hy
    rw [hadj_cyc] at hxy
    exact false_of_zmod3_nonadj hxy
  have hm6_of_disj : x ∈ C.verts → y ∈ C.verts → m ≠ 4 →
      (∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
        ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w) → 6 ≤ m := by
    intro hx hy hm4 hdisj
    by_contra hm_lt
    obtain ⟨i, rfl⟩ : x ∈ Set.range c := hverts.symm ▸ hx
    obtain ⟨j, rfl⟩ : y ∈ Set.range c := hverts.symm ▸ hy
    rcases (show m = 3 ∨ m = 5 by omega) with rfl | rfl
    · rw [hadj_cyc] at hxy
      exact false_of_zmod3_nonadj hxy
    · have h1 := hdisj (c (i + 1))
      have h2 := hdisj (c (i - 1))
      rw [hadj_cyc] at hxy
      rw [hadj_cyc, hadj_cyc] at h1
      rw [hadj_cyc, hadj_cyc] at h2
      exact false_of_zmod5_disj hxy h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ C.verts <;> by_cases hy : y ∈ C.verts
    · have hdx := degree_completeGraph_delete_cycle_on hm hC hx
      have hdy := degree_completeGraph_delete_cycle_on hm hC hy
      by_cases hm4 : m = 4
      · subst hm4
        rw [ollivierRicci_cycle_on_on_four hC hxy hx hy,
          commonNeighborCount_cycle_on_on_four hC hxy hx hy, hdx, hdy]
        simp [Nat.cast_sub (show 3 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 4 ≤ Fintype.card V by omega)]
      · by_cases hshared : ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
            ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w
        · have hm5 := hm5_of_shared hx hy hm4 hshared
          rw [ollivierRicci_cycle_on_on_shared hm5 hC hxy hx hy hshared,
            commonNeighborCount_cycle_on_on_shared hm5 hC hxy hx hy hshared, hdx, hdy]
          simp [Nat.cast_sub (show 3 ≤ Fintype.card V by omega),
            Nat.cast_sub (show 5 ≤ Fintype.card V by omega)]
        · have hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
              ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w := fun w ↦ by
            by_contra hnot; push Not at hnot; exact hshared ⟨w, hnot⟩
          have hm6 := hm6_of_disj hx hy hm4 hdisj
          rw [ollivierRicci_cycle_on_on_disjoint hm6 hC hxy hx hy hdisj,
            commonNeighborCount_cycle_on_on_disjoint hm6 hC hxy hx hy hdisj, hdx, hdy]
          simp [Nat.cast_sub (show 3 ≤ Fintype.card V by omega),
            Nat.cast_sub (show 6 ≤ Fintype.card V by omega)]
    · have hcurv : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
          ((Fintype.card V : ℝ) - 4) / ((Fintype.card V : ℝ) - 1) := by
        rw [SimpleGraph.ollivierRicci_comm]
        exact ollivierRicci_cycle_off_on hm hC hy hx
      have hT : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y =
          Fintype.card V - 4 := by
        rw [SimpleGraph.commonNeighborCount_symm]
        exact commonNeighborCount_cycle_off_on hm hC hy hx
      have hmax : max ((Fintype.card V : ℝ) - 3) ((Fintype.card V : ℝ) - 1) =
          (Fintype.card V : ℝ) - 1 := max_eq_right (by linarith)
      rw [hcurv, hT, degree_completeGraph_delete_cycle_on hm hC hx,
        degree_completeGraph_delete_cycle_off hy]
      simp [Nat.cast_sub (show 3 ≤ Fintype.card V by omega),
        Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
        Nat.cast_sub (show 4 ≤ Fintype.card V by omega), hmax]
    · have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 3) =
          (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
      rw [ollivierRicci_cycle_off_on hm hC hx hy,
        commonNeighborCount_cycle_off_on hm hC hx hy,
        degree_completeGraph_delete_cycle_off hx,
        degree_completeGraph_delete_cycle_on hm hC hy]
      simp [Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
        Nat.cast_sub (show 3 ≤ Fintype.card V by omega),
        Nat.cast_sub (show 4 ≤ Fintype.card V by omega), hmax]
    · rw [ollivierRicci_cycle_off_off hm hC hxy hx hy,
        commonNeighborCount_cycle_off_off hxy hx hy,
        degree_completeGraph_delete_cycle_off hx,
        degree_completeGraph_delete_cycle_off hy]
      simp [Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
        Nat.cast_sub (show 2 ≤ Fintype.card V by omega)]
  · rintro ⟨hx, hy⟩
    exact ollivierRicci_cycle_off_off hm hC hxy hx hy
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ollivierRicci_cycle_off_on hm hC hx hy
    · rw [SimpleGraph.ollivierRicci_comm]
      exact ollivierRicci_cycle_off_on hm hC hy hx
  · rintro ⟨hx, hy, rfl⟩
    exact ollivierRicci_cycle_on_on_four hC hxy hx hy
  · rintro ⟨hx, hy, hm4, hshared⟩
    exact ollivierRicci_cycle_on_on_shared (hm5_of_shared hx hy hm4 hshared) hC hxy hx hy hshared
  · rintro ⟨hx, hy, hm4, hdisj⟩
    exact ollivierRicci_cycle_on_on_disjoint (hm6_of_disj hx hy hm4 hdisj) hC hxy hx hy hdisj

/-- Nonnegativity of Ollivier–Ricci curvature on `K_n - C_m` (`3 ≤ m < n`). -/
theorem ollivierRicci_completeGraph_delete_cycle_nonneg {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hm : 3 ≤ m) (hmn : m < Fintype.card V)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    0 ≤ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y := by
  rw [(ollivierRicci_completeGraph_delete_cycle hm hmn hC hxy).1]
  exact div_nonneg (Nat.cast_nonneg _) (le_max_of_le_left (Nat.cast_nonneg _))

/-- Strict positivity of Ollivier–Ricci curvature on `K_n - C_m` (`n ≥ 7`, `3 ≤ m < n`). -/
theorem ollivierRicci_completeGraph_delete_cycle_pos {m : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hm : 3 ≤ m) (hn : 7 ≤ Fintype.card V) (hmn : m < Fintype.card V)
    (hC : Nonempty (SimpleGraph.cycleGraph m ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    0 < ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y := by
  have hnR : (7 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := ollivierRicci_completeGraph_delete_cycle hm hmn hC hxy
  by_cases hx : x ∈ C.verts <;> by_cases hy : y ∈ C.verts
  · by_cases hm4 : m = 4
    · rw [h3 ⟨hx, hy, hm4⟩]; exact div_pos (by linarith) (by linarith)
    · by_cases hshared : ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
          ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w
      · rw [h4 ⟨hx, hy, hm4, hshared⟩]; exact div_pos (by linarith) (by linarith)
      · have hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
            ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w := fun w ↦ by
          by_contra hnot; push Not at hnot; exact hshared ⟨w, hnot⟩
        rw [h5 ⟨hx, hy, hm4, hdisj⟩]; exact div_pos (by linarith) (by linarith)
  · rw [h2 (Or.inr ⟨hx, hy⟩)]; exact div_pos (by linarith) (by linarith)
  · rw [h2 (Or.inl ⟨hx, hy⟩)]; exact div_pos (by linarith) (by linarith)
  · rw [h1 ⟨hx, hy⟩]; exact div_pos (by linarith) (by linarith)

/-- In `K_n - C_n` (`n ≥ 6`), for every pair of neighboring vertices `x, y`,
`κ(x, y) = #(x, y) / max(d_x, d_y)` equals `(n - 5) / (n - 3)` if `x` and `y` share a common
non-neighbor, and `(n - 6) / (n - 3)` if `x` and `y` have disjoint non-neighbor sets. -/
theorem ollivierRicci_completeGraph_delete_cycle_self {n : ℕ} {C : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj]
    (hn : 6 ≤ n) (hcard : Fintype.card V = n)
    (hC : Nonempty (SimpleGraph.cycleGraph n ≃g C.coe)) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges C.edgeSet).degree y : ℝ) ∧
    ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).ollivierRicci x y =
      if ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
          ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w then
        ((n : ℝ) - 5) / ((n : ℝ) - 3)
      else
        ((n : ℝ) - 6) / ((n : ℝ) - 3) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨c, hverts, _, _⟩ := exists_zmod_param_of_iso_cycleGraph (by omega) hC
  have hsurj : Function.Surjective c :=
    (Fintype.bijective_iff_injective_and_card c).2 ⟨c.injective, by rw [ZMod.card, hcard]⟩ |>.2
  have hx : x ∈ C.verts := hverts ▸ hsurj x
  have hy : y ∈ C.verts := hverts ▸ hsurj y
  have hdx := degree_completeGraph_delete_cycle_on (by omega) hC hx
  have hdy := degree_completeGraph_delete_cycle_on (by omega) hC hy
  by_cases hshared : ∃ w : V, ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∧
      ¬ ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w
  · have hcurv := ollivierRicci_cycle_on_on_shared (by omega) hC hxy hx hy hshared
    have hT := commonNeighborCount_cycle_on_on_shared (by omega) hC hxy hx hy hshared
    rw [hdx, hdy, hT]
    simp only [hshared, ↓reduceIte, hcurv, hcard,
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_ofNat,
      max_self, and_self]
  · have hdisj : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj x w ∨
        ((⊤ : SimpleGraph V).deleteEdges C.edgeSet).Adj y w := by
      intro w
      by_contra hnot
      push Not at hnot
      exact hshared ⟨w, hnot⟩
    have hcurv := ollivierRicci_cycle_on_on_disjoint hn hC hxy hx hy hdisj
    have hT := commonNeighborCount_cycle_on_on_disjoint hn hC hxy hx hy hdisj
    rw [hdx, hdy, hT]
    simp only [hshared, ↓reduceIte, hcurv, hcard,
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega), Nat.cast_ofNat,
      max_self, and_self]

end CycleUnified

section CycleWitness

private def finPrefixCycleSubgraph (m n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := {v : Fin n | v.val < m}
  Adj a b := ∃ (ha : a.val < m) (hb : b.val < m),
    (SimpleGraph.cycleGraph m).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
  adj_sub := by
    rintro a b ⟨ha, _, hadj⟩
    change a ≠ b
    rintro rfl
    exact (SimpleGraph.cycleGraph m).ne_of_adj hadj rfl
  edge_vert := by rintro a b ⟨ha, _, _⟩; exact ha
  symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩

private instance instDecidableRelFinPrefixCycleAdj (m n : ℕ) :
    DecidableRel (finPrefixCycleSubgraph m n).Adj := fun a b ↦ by
  dsimp only [finPrefixCycleSubgraph]
  exact inferInstance

private instance instDecidableRelDeleteFinPrefixCycle (m n : ℕ) :
    DecidableRel ((⊤ : SimpleGraph (Fin n)).deleteEdges
      (finPrefixCycleSubgraph m n).edgeSet).Adj := fun a b ↦
  decidable_of_iff (a ≠ b ∧ ¬ (finPrefixCycleSubgraph m n).Adj a b)
    (by rw [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.Subgraph.mem_edgeSet])

private lemma iso_finPrefixCycleSubgraph (m n : ℕ) (hmn : m ≤ n) :
    Nonempty (SimpleGraph.cycleGraph m ≃g (finPrefixCycleSubgraph m n).coe) :=
  ⟨{ toFun := fun u ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hmn⟩, u.isLt⟩
     invFun := fun v ↦ ⟨v.1.val, v.2⟩
     left_inv := fun _ ↦ Fin.ext rfl
     right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
     map_rel_iff' := ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨_, _, hadj⟩⟩ }⟩

/-- Concrete witnesses on `K_{10} - C_6`, `K_{10} - C_7`, and `K_{10} - C_8`: on `Fin 10` there
exist cycle subgraphs `C6, C7, C8` supported on `{0, ..., m - 1}` (`m = 6, 7, 8`) such that each
`K_{10} - C_m` is connected and attains all branch curvatures `8/9` (off-off), `2/3` (off-on),
`5/7` (on-on with shared non-neighbor), and `4/7` (on-on with disjoint non-neighbors, both at
cycle step `3` and at cycle step `4`). -/
theorem witness_k10_delete_cycles :
    ∃ (C6 C7 C8 : (⊤ : SimpleGraph (Fin 10)).Subgraph)
      (_ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).Adj)
      (_ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C7.edgeSet).Adj)
      (_ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C8.edgeSet).Adj),
      (∀ v : Fin 10, v ∈ C6.verts ↔ v.val < 6) ∧
      (∀ v : Fin 10, v ∈ C7.verts ↔ v.val < 7) ∧
      (∀ v : Fin 10, v ∈ C8.verts ↔ v.val < 8) ∧
      Nonempty (SimpleGraph.cycleGraph 6 ≃g C6.coe) ∧
      Nonempty (SimpleGraph.cycleGraph 7 ≃g C7.coe) ∧
      Nonempty (SimpleGraph.cycleGraph 8 ≃g C8.coe) ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).Connected ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C7.edgeSet).Connected ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C8.edgeSet).Connected ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).ollivierRicci 8 9 = 8 / 9 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).ollivierRicci 8 0 = 2 / 3 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).ollivierRicci 0 2 = 5 / 7 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).ollivierRicci 0 3 = 4 / 7 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C7.edgeSet).ollivierRicci 0 2 = 5 / 7 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C7.edgeSet).ollivierRicci 0 3 = 4 / 7 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C8.edgeSet).ollivierRicci 0 3 = 4 / 7 ∧
      ((⊤ : SimpleGraph (Fin 10)).deleteEdges C8.edgeSet).ollivierRicci 0 4 = 4 / 7 := by
  let C6 := finPrefixCycleSubgraph 6 10
  let C7 := finPrefixCycleSubgraph 7 10
  let C8 := finPrefixCycleSubgraph 8 10
  let _ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C6.edgeSet).Adj :=
    instDecidableRelDeleteFinPrefixCycle 6 10
  let _ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C7.edgeSet).Adj :=
    instDecidableRelDeleteFinPrefixCycle 7 10
  let _ : DecidableRel ((⊤ : SimpleGraph (Fin 10)).deleteEdges C8.edgeSet).Adj :=
    instDecidableRelDeleteFinPrefixCycle 8 10
  have hC6 := iso_finPrefixCycleSubgraph 6 10 (by norm_num)
  have hC7 := iso_finPrefixCycleSubgraph 7 10 (by norm_num)
  have hC8 := iso_finPrefixCycleSubgraph 8 10 (by norm_num)
  refine ⟨C6, C7, C8, inferInstance, inferInstance, inferInstance,
    fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, hC6, hC7, hC8,
    connected_completeGraph_delete_cycle (by norm_num) hC6 (by simp),
    connected_completeGraph_delete_cycle (by norm_num) hC7 (by simp),
    connected_completeGraph_delete_cycle (by norm_num) hC8 (by simp),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ollivierRicci_cycle_off_off (m := 6) (C := C6) (by norm_num) hC6
      (x := 8) (y := 9) (by decide) (by change ¬ (8 : Fin 10).val < 6; decide)
      (by change ¬ (9 : Fin 10).val < 6; decide)
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_off_on (m := 6) (C := C6) (by norm_num) hC6
      (v := 8) (u := 0) (by change ¬ (8 : Fin 10).val < 6; decide)
      (by change (0 : Fin 10).val < 6; decide)
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_shared (m := 6) (C := C6) (by norm_num) hC6
      (x := 0) (y := 2) (by decide) (by change (0 : Fin 10).val < 6; decide)
      (by change (2 : Fin 10).val < 6; decide) ⟨1, by decide⟩
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_disjoint (m := 6) (C := C6) (by norm_num) hC6
      (x := 0) (y := 3) (by decide) (by change (0 : Fin 10).val < 6; decide)
      (by change (3 : Fin 10).val < 6; decide) (by decide)
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_shared (m := 7) (C := C7) (by norm_num) hC7
      (x := 0) (y := 2) (by decide) (by change (0 : Fin 10).val < 7; decide)
      (by change (2 : Fin 10).val < 7; decide) ⟨1, by decide⟩
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_disjoint (m := 7) (C := C7) (by norm_num) hC7
      (x := 0) (y := 3) (by decide) (by change (0 : Fin 10).val < 7; decide)
      (by change (3 : Fin 10).val < 7; decide) (by decide)
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_disjoint (m := 8) (C := C8) (by norm_num) hC8
      (x := 0) (y := 3) (by decide) (by change (0 : Fin 10).val < 8; decide)
      (by change (3 : Fin 10).val < 8; decide) (by decide)
    norm_num at h
    exact h
  · have h := ollivierRicci_cycle_on_on_disjoint (m := 8) (C := C8) (by norm_num) hC8
      (x := 0) (y := 4) (by decide) (by change (0 : Fin 10).val < 8; decide)
      (by change (4 : Fin 10).val < 8; decide) (by decide)
    norm_num at h
    exact h

end CycleWitness

end Papers.arxiv_2605_30830
