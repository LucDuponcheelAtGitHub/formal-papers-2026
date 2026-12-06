module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.Divisions
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal Grid Exploration

This module defines the $m \times n$ grid graph as the Cartesian (box) product of `pathGraph m` and
`pathGraph n`, constructs strict $(\ell m, 2 m)$-divisions of grids for every $1 \le \ell \le n$,
and proves the single-agent exploration bounds for temporal $m \times n$ grids (`main.tex:447-459`).

## Main definitions

* `Papers.arxiv_2602_19657.gridGraph`: the $m \times n$ grid graph
  `SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n)`.

## Main results

* `Papers.arxiv_2602_19657.exists_strictDivision_gridGraph`: every $m \times n$ grid admits a
  strict $(\ell m, 2 m)$-division with strictness constant `2` for every `1 ≤ ℓ ≤ n`.
* `Papers.arxiv_2602_19657.grid_exploration`: Theorem (`main.tex:449-455`) — any always-connected
  temporal $m \times n$ grid can be explored by a single agent in
  $O(n^{4/3} m^{16/3} \Delta^{3/2} \log^{5/2}(nm))$ snapshots.
* `Papers.arxiv_2602_19657.grid_exploration_const_m`: Corollary (`main.tex:457-459`) — for fixed
  `m ≥ 1`, any always-connected temporal $m \times n$ grid can be explored by a single agent in
  $O(n^{4/3} \log^{3/2} n)$ snapshots.
-/

public section

namespace Papers.arxiv_2602_19657

section GridGraphDefs

/-- The $m \times n$ grid graph on `Fin m × Fin n`, defined as the Cartesian product
`pathGraph m □ pathGraph n`. -/
@[nolint defsWithUnderscore]
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n)

/-- Adjacency characterization of `gridGraph m n`. -/
theorem gridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (gridGraph m n).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by
  simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

/-- Every vertex in `gridGraph m n` has degree at most `4`. -/
theorem degree_gridGraph_le_four (m n : ℕ) [DecidableRel (gridGraph m n).Adj]
    (u : Fin m × Fin n) :
    (gridGraph m n).degree u ≤ 4 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (Fin m × Fin n) :=
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1.val + 1 = u.1.val ∧ v.2 = u.2) ∪
    (Finset.univ.filter fun v : Fin m × Fin n ↦ u.1.val + 1 = v.1.val ∧ v.2 = u.2) ∪
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ v.2.val + 1 = u.2.val) ∪
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ u.2.val + 1 = v.2.val)
  have hsub : (gridGraph m n).neighborFinset u ⊆ S := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, gridGraph_adj] at hv
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with ⟨h1 | h2, heq⟩ | ⟨heq, h1 | h2⟩
    · exact Or.inl (Or.inl (Or.inr ⟨h1, heq.symm⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨h2, heq.symm⟩))
    · exact Or.inr ⟨heq.symm, h1⟩
    · exact Or.inl (Or.inr ⟨heq.symm, h2⟩)
  have hc1 : (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1.val + 1 = u.1.val ∧ v.2 = u.2).card
      ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hc2 : (Finset.univ.filter fun v : Fin m × Fin n ↦ u.1.val + 1 = v.1.val ∧ v.2 = u.2).card
      ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hc3 : (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ v.2.val + 1 = u.2.val).card
      ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))
  have hc4 : (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ u.2.val + 1 = v.2.val).card
      ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.univ.filter fun v : Fin m × Fin n ↦ v.1.val + 1 = u.1.val ∧ v.2 = u.2) ∪
     (Finset.univ.filter fun v : Fin m × Fin n ↦ u.1.val + 1 = v.1.val ∧ v.2 = u.2) ∪
     (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ v.2.val + 1 = u.2.val))
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ u.2.val + 1 = v.2.val)
  have h3 := Finset.card_union_le
    ((Finset.univ.filter fun v : Fin m × Fin n ↦ v.1.val + 1 = u.1.val ∧ v.2 = u.2) ∪
     (Finset.univ.filter fun v : Fin m × Fin n ↦ u.1.val + 1 = v.1.val ∧ v.2 = u.2))
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1 = u.1 ∧ v.2.val + 1 = u.2.val)
  have h4 := Finset.card_union_le
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v.1.val + 1 = u.1.val ∧ v.2 = u.2)
    (Finset.univ.filter fun v : Fin m × Fin n ↦ u.1.val + 1 = v.1.val ∧ v.2 = u.2)
  dsimp only [S] at h1
  omega

/-- Any temporal subgraph of a nonempty $m \times n$ grid has average degree at most `4`. -/
theorem avgDegree_le_four_of_le_gridGraph {m n T : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (G : TemporalGraph (Fin m × Fin n) T) (hle : G.underlying ≤ gridGraph m n) :
    G.avgDegree ≤ 4 := by
  classical
  have : Nonempty (Fin m × Fin n) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hsum_eq := TemporalGraph.sum_degree_underlying_eq G
  have hsum_le : (∑ v : Fin m × Fin n, (G.underlying.degree v : ℝ)) ≤
      4 * (Fintype.card (Fin m × Fin n) : ℝ) := by
    have hnat : ∑ v : Fin m × Fin n, G.underlying.degree v ≤ 4 * Fintype.card (Fin m × Fin n) := by
      calc ∑ v : Fin m × Fin n, G.underlying.degree v
          ≤ ∑ _v : Fin m × Fin n, 4 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hdeg_le : G.underlying.degree v ≤ (gridGraph m n).degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun w hw ↦
                (SimpleGraph.mem_neighborFinset ..).mpr
                  (hle ((SimpleGraph.mem_neighborFinset ..).mp hw))
            exact hdeg_le.trans (degree_gridGraph_le_four m n v)
        _ = 4 * Fintype.card (Fin m × Fin n) := by simp [mul_comm]
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (Fintype.card (Fin m × Fin n) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  nlinarith

/-- Every always-connected temporal graph on `N ≥ 1` vertices can be explored by a single agent
within `N^2` snapshots by visiting vertices one by one using Lemma 2.1 (`hasTemporalWalk_of_le`). -/
theorem single_agent_exploration_sq {V : Type*} [Fintype V] {T : ℕ}
    (G : TemporalGraph V T) (hconn : G.IsAlwaysConnected)
    (hn1 : 1 ≤ Fintype.card V) (hT : Fintype.card V * Fintype.card V ≤ T) :
    G.IsSingleAgentExplorable := by
  classical
  set N := Fintype.card V
  let e : Fin N ≃ V := (Fintype.equivFin V).symm
  rw [TemporalGraph.isSingleAgentExplorable_iff]
  intro v₀
  have h0le : ∀ k : ℕ, k ≤ N → 0 + k * N ≤ T := fun k hk ↦ by
    rw [Nat.zero_add]; exact le_trans (Nat.mul_le_mul_right N hk) hT
  have hind : ∀ k : ℕ, (hkN : k ≤ N) →
      ∃ w : TemporalWalk (G.slice 0 (k * N) (h0le k hkN)),
        w.start = v₀ ∧ ∀ i : Fin k, e ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩ ∈ w.visited := by
    intro k
    induction k with
    | zero =>
      intro hkN
      refine ⟨TemporalWalk.stay (G.slice 0 (0 * N) (h0le 0 hkN)) v₀,
        TemporalWalk.stay_start _ _, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hkN
      obtain ⟨w₁, hw₁_start, hw₁⟩ := ih (by omega)
      have hT_next : 0 + (k + 1) * N ≤ T := h0le (k + 1) hkN
      have hT_add : k * N + N ≤ T := by
        have : (k + 1) * N = k * N + N := by ring
        omega
      have hT_add0 : 0 + (k * N + N) ≤ T := by omega
      have hconn_slice : (G.slice (k * N) N hT_add).IsAlwaysConnected := by
        rw [TemporalGraph.isAlwaysConnected_iff] at hconn ⊢
        intro t
        exact hconn ⟨k * N + t.val, by omega⟩
      have hwalk2 := hconn_slice.hasTemporalWalk_of_le (by omega) w₁.finish (e ⟨k, by omega⟩)
      rw [TemporalGraph.hasTemporalWalk_iff] at hwalk2
      obtain ⟨w₂, hw₂_start, hw₂_fin⟩ := hwalk2
      let Gcat : TemporalGraph V (k * N + N) := G.slice 0 (k * N + N) hT_add0
      have hG1 : Gcat.slice 0 (k * N) (by omega) = G.slice 0 (k * N) (h0le k (by omega)) := by
        funext t; simp [Gcat, TemporalGraph.slice_apply]
      have hG2 : Gcat.slice (k * N) N (by omega) = G.slice (k * N) N hT_add := by
        funext t; simp [Gcat, TemporalGraph.slice_apply]
      let w₁' : TemporalWalk (Gcat.slice 0 (k * N) (by omega)) :=
        ⟨w₁.pos, fun t ↦ by rw [hG1]; exact w₁.step t⟩
      let w₂' : TemporalWalk (Gcat.slice (k * N) N (by omega)) :=
        ⟨w₂.pos, fun t ↦ by rw [hG2]; exact w₂.step t⟩
      let wcat : TemporalWalk Gcat := TemporalWalk.append w₁' w₂' hw₂_start.symm
      have heq_len : k * N + N = (k + 1) * N := by ring
      let w : TemporalWalk (G.slice 0 ((k + 1) * N) hT_next) :=
        ⟨fun i ↦ wcat.pos ⟨i.val, by omega⟩, fun t ↦ by
          have hs := wcat.step ⟨t.val, by omega⟩
          have hGt : Gcat ⟨t.val, by omega⟩ = G.slice 0 ((k + 1) * N) hT_next t := by
            simp [Gcat, TemporalGraph.slice_apply]
          rw [hGt] at hs
          exact hs⟩
      refine ⟨w, ?_, fun i ↦ ?_⟩
      · have hst := TemporalWalk.append_start w₁' w₂' hw₂_start.symm
        change wcat.pos 0 = v₀
        exact hst.trans hw₁_start
      · by_cases hik : i.val < k
        · obtain ⟨j, hj⟩ := TemporalWalk.visited_left_subset_append w₁' w₂' hw₂_start.symm
            (hw₁ ⟨i.val, hik⟩)
          exact ⟨⟨j.val, by omega⟩, hj⟩
        · have hik_eq : i.val = k := by have := i.isLt; omega
          simp only [hik_eq]
          have hfin : e ⟨k, by omega⟩ ∈ w₂'.visited := by
            rw [← hw₂_fin]; exact TemporalWalk.finish_mem_visited w₂'
          obtain ⟨j, hj⟩ := TemporalWalk.visited_right_subset_append w₁' w₂' hw₂_start.symm hfin
          exact ⟨⟨j.val, by omega⟩, hj⟩
  obtain ⟨w, hw_start, hw⟩ := hind N le_rfl
  let wFull : TemporalWalk G :=
    ⟨fun i ↦ if h : i.val ≤ N * N then w.pos ⟨i.val, by omega⟩ else w.finish,
     fun t ↦ by
      by_cases ht : t.val < N * N
      · have h1 : t.castSucc.val ≤ N * N := by simp; omega
        have h2 : t.succ.val ≤ N * N := by simp; omega
        simp only [h1, h2, dite_true]
        have hs := w.step ⟨t.val, ht⟩
        have hGt : G.slice 0 (N * N) (h0le N le_rfl) ⟨t.val, ht⟩ = G t := by
          simp [TemporalGraph.slice_apply]
        rw [hGt] at hs
        simpa [Fin.castSucc, Fin.succ] using hs
      · by_cases hteq : t.val = N * N
        · have h1 : t.castSucc.val ≤ N * N := by simp; omega
          have h2 : ¬ t.succ.val ≤ N * N := by simp; omega
          simp only [h1, h2, dite_true, dite_false]
          left
          have hlast : (⟨t.castSucc.val, by simp; omega⟩ : Fin (N * N + 1)) = Fin.last (N * N) :=
            Fin.ext (by simp [hteq])
          rw [hlast]; rfl
        · have h1 : ¬ t.castSucc.val ≤ N * N := by simp; omega
          have h2 : ¬ t.succ.val ≤ N * N := by simp; omega
          simp only [h1, h2, dite_false]
          exact Or.inl trivial⟩
  rw [TemporalGraph.isSingleAgentExplorableFrom_iff]
  refine ⟨wFull, ?_, fun v ↦ ?_⟩
  · simpa [TemporalWalk.start_eq_pos_zero, wFull] using hw_start
  · have hv := hw (e.symm v)
    simp only [Fin.eta, Equiv.apply_symm_apply] at hv
    obtain ⟨j, hj⟩ := hv
    refine ⟨⟨j.val, by omega⟩, ?_⟩
    have hjle : j.val ≤ N * N := Nat.le_of_lt_succ j.isLt
    simpa [wFull, hjle] using hj

end GridGraphDefs

section GridDivision

/-- Every `(ℓ + 1)`-th column of the `m × n` grid forms the separator set. -/
private def gridSep (m n ℓ : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.val % (ℓ + 1) = ℓ

/-- The `t`-th column strip of width `ℓ` between consecutive separator columns. -/
private def gridStrip (m n ℓ : ℕ) (t : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.val / (ℓ + 1) = t ∧ p.2.val % (ℓ + 1) < ℓ

private lemma gridStrip_disjoint_sep (m n ℓ t : ℕ) :
    Disjoint (gridStrip m n ℓ t) (gridSep m n ℓ) := by
  refine Finset.disjoint_left.mpr fun p hp hs ↦ ?_
  simp only [gridStrip, gridSep, Finset.mem_filter, Finset.mem_univ, true_and] at hp hs
  omega

private lemma gridStrip_pairwise_disjoint (m n ℓ : ℕ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (gridStrip m n ℓ t₁) (gridStrip m n ℓ t₂) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
  simp only [gridStrip, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (h1.1.symm.trans h2.1)

private lemma gridStrip_card_le (m n ℓ t : ℕ) (hℓ1 : 1 ≤ ℓ) :
    (gridStrip m n ℓ t).card ≤ ℓ * m := by
  have hcard_prod : (Finset.univ : Finset (Fin m × Fin ℓ)).card = ℓ * m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [← hcard_prod]
  let f : Fin m × Fin n → Fin m × Fin ℓ :=
    fun p ↦ (p.1, ⟨p.2.val % (ℓ + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)
  refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
  intro a ha b hb heq
  simp only [Finset.mem_coe, gridStrip, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have h1 : a.1 = b.1 := congrArg (Prod.fst : Fin m × Fin ℓ → Fin m) heq
  have h2 : a.2.val % (ℓ + 1) % ℓ = b.2.val % (ℓ + 1) % ℓ :=
    congrArg (fun x : Fin m × Fin ℓ ↦ x.2.val) heq
  rw [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at h2
  have hdiv : a.2.val / (ℓ + 1) = b.2.val / (ℓ + 1) := ha.1.trans hb.1.symm
  have ha_eq := (Nat.div_add_mod a.2.val (ℓ + 1)).symm
  have hb_eq := (Nat.div_add_mod b.2.val (ℓ + 1)).symm
  rw [hdiv, h2] at ha_eq
  exact Prod.ext h1 (Fin.ext (by omega))

private lemma gridStrip_boundary_card_le (m n ℓ t : ℕ) (hℓ1 : 1 ≤ ℓ) :
    (regionBoundary (gridGraph m n) (gridSep m n ℓ) (gridStrip m n ℓ t)).card ≤ 2 * m := by
  classical
  let B₁ : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun s : Fin m × Fin n ↦ s.2.val = t * (ℓ + 1) + ℓ
  let B₂ : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun s : Fin m × Fin n ↦ 1 ≤ t ∧ s.2.val = (t - 1) * (ℓ + 1) + ℓ
  have hsub : regionBoundary (gridGraph m n) (gridSep m n ℓ) (gridStrip m n ℓ t) ⊆ B₁ ∪ B₂ := by
    intro s hs
    obtain ⟨hsS, p, hpR, hadj⟩ := mem_regionBoundary_iff.mp hs
    simp only [gridSep, gridStrip, Finset.mem_filter, Finset.mem_univ, true_and] at hsS hpR
    rw [gridGraph_adj] at hadj
    have hp_eq : p.2.val = t * (ℓ + 1) + p.2.val % (ℓ + 1) := by
      have h := (Nat.div_add_mod p.2.val (ℓ + 1)).symm
      rw [hpR.1, mul_comm] at h; exact h
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with ⟨_, heq⟩ | ⟨_, h1 | h2⟩
    · exfalso; rw [heq] at hpR; omega
    · -- `p.2.val + 1 = s.2.val`
      left
      have hmod : (p.2.val + 1) % (ℓ + 1) = ℓ := by rw [h1]; exact hsS
      have hpe : p.2.val % (ℓ + 1) = ℓ - 1 := by
        have hadd := Nat.add_mod p.2.val 1 (ℓ + 1)
        have h1m : 1 % (ℓ + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m, hmod] at hadd
        have hlt : p.2.val % (ℓ + 1) + 1 < ℓ + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hadd
        omega
      omega
    · -- `s.2.val + 1 = p.2.val`
      right
      have hpe : p.2.val % (ℓ + 1) = 0 := by
        have hadd := Nat.add_mod s.2.val 1 (ℓ + 1)
        have h1m : 1 % (ℓ + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hsS, h1m, Nat.mod_self, h2] at hadd
        exact hadd
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        rw [ht0', zero_mul, hpe, zero_add] at hp_eq
        omega
      refine ⟨ht1, ?_⟩
      have hsub1 : (t - 1) * (ℓ + 1) + ℓ + 1 = t * (ℓ + 1) := by
        cases t with
        | zero => omega
        | succ t' => simp; ring
      omega
  have hc_col : ∀ c : ℕ,
      (Finset.univ.filter fun s : Fin m × Fin n ↦ s.2.val = c).card ≤ m := by
    intro c
    calc (Finset.univ.filter fun s : Fin m × Fin n ↦ s.2.val = c).card
        ≤ (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
          intro a ha b hb h1
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext h1 (Fin.ext (ha.trans hb.symm))
      _ = m := Fintype.card_fin m
  have hc2 : B₂.card ≤ m := by
    refine (Finset.card_le_card ?_).trans (hc_col ((t - 1) * (ℓ + 1) + ℓ))
    intro s hs
    simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.2
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le B₁ B₂
  have h3 : B₁.card ≤ m := hc_col (t * (ℓ + 1) + ℓ)
  omega

private lemma gridStrip_no_cross_edges (m n ℓ : ℕ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    {u v : Fin m × Fin n} (hu : u ∈ gridStrip m n ℓ t₁) (hv : v ∈ gridStrip m n ℓ t₂) :
    ¬ (gridGraph m n).Adj u v := by
  intro hadj
  simp only [gridStrip, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rw [gridGraph_adj] at hadj
  have hu_eq : u.2.val = t₁ * (ℓ + 1) + u.2.val % (ℓ + 1) := by
    have h := (Nat.div_add_mod u.2.val (ℓ + 1)).symm
    rw [hu.1, mul_comm] at h; exact h
  have hv_eq : v.2.val = t₂ * (ℓ + 1) + v.2.val % (ℓ + 1) := by
    have h := (Nat.div_add_mod v.2.val (ℓ + 1)).symm
    rw [hv.1, mul_comm] at h; exact h
  rcases hadj with ⟨_, heq⟩ | ⟨_, h1 | h2⟩
  · rw [heq] at hu; exact hne (hu.1.symm.trans hv.1)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * (ℓ + 1) ≤ t₂ * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) hlt
      have : t₁ * (ℓ + 1) + (ℓ + 1) = (t₁ + 1) * (ℓ + 1) := by ring
      omega
    · have : (t₂ + 1) * (ℓ + 1) ≤ t₁ * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) hgt
      have : t₂ * (ℓ + 1) + (ℓ + 1) = (t₂ + 1) * (ℓ + 1) := by ring
      omega
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * (ℓ + 1) ≤ t₂ * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) hlt
      have : t₁ * (ℓ + 1) + (ℓ + 1) = (t₁ + 1) * (ℓ + 1) := by ring
      omega
    · have : (t₂ + 1) * (ℓ + 1) ≤ t₁ * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) hgt
      have : t₂ * (ℓ + 1) + (ℓ + 1) = (t₂ + 1) * (ℓ + 1) := by ring
      omega

/-- Strict `(ℓ * m, 2 * m)`-division of the `m × n` grid graph for any `1 ≤ ℓ ≤ n`:
taking every `(ℓ + 1)`-th column as the separator partitions the remaining columns into strips of
size at most `ℓ * m`, each adjacent to at most two separator columns (`2 * m` boundary vertices),
with strictness constant `2`. -/
theorem exists_strictDivision_gridGraph {m n ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ D : RBDivision (gridGraph m n) (ℓ * m) (2 * m), D.IsStrict 2 := by
  classical
  let q : ℕ := n / (ℓ + 1)
  let regs : Finset (Finset (Fin m × Fin n)) :=
    (Finset.range (q + 1)).image (gridStrip m n ℓ)
  let D : RBDivision (gridGraph m n) (ℓ * m) (2 * m) :=
    { sep := gridSep m n ℓ
      regions := regs
      disjoint_sep := fun R hR ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
        exact gridStrip_disjoint_sep m n ℓ t
      pairwise_disjoint := fun R₁ h₁ R₂ h₂ hne ↦ by
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp h₂
        exact gridStrip_pairwise_disjoint m n ℓ (fun h ↦ hne (congrArg (gridStrip m n ℓ) h))
      cover := fun p hp ↦ by
        have hmod : p.2.val % (ℓ + 1) < ℓ := by
          have hlt := Nat.mod_lt p.2.val (by omega : 0 < ℓ + 1)
          have hne : p.2.val % (ℓ + 1) ≠ ℓ := by
            intro heq; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, heq⟩)
          omega
        have hdiv : p.2.val / (ℓ + 1) < q + 1 := by
          have hle : p.2.val / (ℓ + 1) ≤ n / (ℓ + 1) := Nat.div_le_div_right (le_of_lt p.2.isLt)
          dsimp only [q]; omega
        refine ⟨gridStrip m n ℓ (p.2.val / (ℓ + 1)),
          Finset.mem_image.mpr ⟨p.2.val / (ℓ + 1), Finset.mem_range.mpr hdiv, rfl⟩, ?_⟩
        simp only [gridStrip, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmod
      card_region_le := fun R hR ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
        exact gridStrip_card_le m n ℓ t hℓ1
      card_boundary_le := fun R hR ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
        exact gridStrip_boundary_card_le m n ℓ t hℓ1
      no_cross_edges := fun R₁ h₁ R₂ h₂ hne u hu v hv ↦ by
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp h₂
        exact gridStrip_no_cross_edges m n ℓ (fun h ↦ hne (congrArg (gridStrip m n ℓ) h)) hu hv }
  refine ⟨D, ?_⟩
  rw [RBDivision.isStrict_iff]
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_V : (Fintype.card (Fin m × Fin n) : ℝ) = (m : ℝ) * (n : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hratio : (Fintype.card (Fin m × Fin n) : ℝ) / ((ℓ * m : ℕ) : ℝ) = (n : ℝ) / (ℓ : ℝ) := by
    rw [hcard_V, Nat.cast_mul]; field_simp
  have hq_le : (q : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
    rw [le_div_iff₀ hℓ_rpos]
    have hnat : q * ℓ ≤ n := by
      have h1 : q * (ℓ + 1) ≤ n := Nat.div_mul_le_self n (ℓ + 1)
      have h2 : q * ℓ ≤ q * (ℓ + 1) := Nat.mul_le_mul_left q (by omega)
      exact h2.trans h1
    exact_mod_cast hnat
  have h1_le_nℓ : (1 : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
    rw [one_le_div hℓ_rpos]; exact_mod_cast hℓn
  constructor
  · have hreg_nat : D.regions.card ≤ q + 1 := by
      have h1 := Finset.card_image_le (f := gridStrip m n ℓ) (s := Finset.range (q + 1))
      simpa [D, regs] using h1
    have hreg_r : (D.regions.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hreg_nat
    have hmul : 2 * (Fintype.card (Fin m × Fin n) : ℝ) / ((ℓ * m : ℕ) : ℝ) =
        2 * ((n : ℝ) / (ℓ : ℝ)) := by
      rw [mul_div_assoc, hratio]
    linarith
  · have hsep_nat : (gridSep m n ℓ).card ≤ m * q := by
      by_cases hq0 : q = 0
      · have hsep_emp : gridSep m n ℓ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [gridSep, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have h1 := Nat.div_add_mod p.2.val (ℓ + 1)
          have h2 : ℓ + 1 ≤ n := by have := p.2.isLt; omega
          have h3 : 1 ≤ n / (ℓ + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < ℓ + 1)).mpr (by omega)
          dsimp only [q] at hq0
          omega
        simp [hsep_emp]
      · have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hcard_prod : (Finset.univ : Finset (Fin m × Fin q)).card = m * q := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rw [← hcard_prod]
        let f : Fin m × Fin n → Fin m × Fin q :=
          fun p ↦ (p.1, ⟨min (p.2.val / (ℓ + 1)) (q - 1), by omega⟩)
        refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
        intro a ha b hb heq
        simp only [Finset.mem_coe, gridSep, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hlt_a : a.2.val / (ℓ + 1) < q := by
          have h1 := Nat.div_add_mod a.2.val (ℓ + 1)
          have h2 : (a.2.val / (ℓ + 1) + 1) * (ℓ + 1) ≤ n := by
            have := a.2.isLt; nlinarith
          have h3 : a.2.val / (ℓ + 1) + 1 ≤ n / (ℓ + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < ℓ + 1)).mpr h2
          dsimp only [q]; omega
        have hlt_b : b.2.val / (ℓ + 1) < q := by
          have h1 := Nat.div_add_mod b.2.val (ℓ + 1)
          have h2 : (b.2.val / (ℓ + 1) + 1) * (ℓ + 1) ≤ n := by
            have := b.2.isLt; nlinarith
          have h3 : b.2.val / (ℓ + 1) + 1 ≤ n / (ℓ + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < ℓ + 1)).mpr h2
          dsimp only [q]; omega
        have h1 : a.1 = b.1 := congrArg (Prod.fst : Fin m × Fin q → Fin m) heq
        have h2 : min (a.2.val / (ℓ + 1)) (q - 1) = min (b.2.val / (ℓ + 1)) (q - 1) :=
          congrArg (fun x : Fin m × Fin q ↦ x.2.val) heq
        rw [min_eq_left (by omega), min_eq_left (by omega)] at h2
        have ha_eq := (Nat.div_add_mod a.2.val (ℓ + 1)).symm
        have hb_eq := (Nat.div_add_mod b.2.val (ℓ + 1)).symm
        rw [ha, h2] at ha_eq
        rw [hb] at hb_eq
        exact Prod.ext h1 (Fin.ext (by omega))
    have hsep_r : (D.sep.card : ℝ) ≤ (m : ℝ) * (q : ℝ) := by exact_mod_cast hsep_nat
    have hmul : 2 * (Fintype.card (Fin m × Fin n) : ℝ) / ((ℓ * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) =
        4 * ((m : ℝ) * ((n : ℝ) / (ℓ : ℝ))) := by
      rw [mul_div_assoc, hratio, Nat.cast_mul]; push_cast; ring
    have hnn : 0 ≤ (m : ℝ) * ((n : ℝ) / (ℓ : ℝ)) := by positivity
    have hmq : (m : ℝ) * (q : ℝ) ≤ (m : ℝ) * ((n : ℝ) / (ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_left hq_le (le_of_lt hm_rpos)
    linarith

end GridDivision

section GridExploration

/-- Helper: `1 / 2 ≤ Real.log x` whenever `2 ≤ x`. -/
private lemma half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ Real.log x := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  exact h2.trans (Real.log_le_log (by norm_num) hx)

/-- Helper: `(Nat.log 2 r + 1 : ℝ) ≤ 4 * Real.log N` whenever `r ≤ N` and `2 ≤ N`. -/
private lemma natLog_add_one_le_four_log {r N : ℕ} (hrN : r ≤ N) (hN2 : 2 ≤ N) :
    ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N) hpow
    rwa [Real.log_pow] at h1
  have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := half_le_log_of_two_le (by exact_mod_cast hN2)
  have hmono : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hrN)
  have hnat : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
    push_cast; nlinarith
  exact hmono.trans hnat

/-- Helper: `x ≤ (x * y) ^ (2/3)` whenever `0 ≤ x`, `0 ≤ y`, and `x ≤ y ^ 2`. -/
private lemma le_rpow_two_thirds_of_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : x ≤ y ^ 2) : x ≤ (x * y) ^ ((2 : ℝ) / 3) := by
  have hcube : x ^ 3 ≤ (x * y) ^ 2 := by nlinarith [sq_nonneg x]
  have h1 : (x ^ 3) ^ ((1 : ℝ) / 3) ≤ ((x * y) ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  have hl : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  have hr : ((x * y) ^ 2) ^ ((1 : ℝ) / 3) = (x * y) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (x * y) 2, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [hl, hr] at h1
  exact h1

/-- Theorem (Temporal Grids, `main.tex:449-455`):
any always-connected temporal `m × n` grid (with `1 ≤ m`, `1 ≤ n`, `2 ≤ m * n`, `1 ≤ T`) can be
explored by a single agent in `O(n^(4/3) * m^(16/3) * Δ^(3/2) * (log (m * n))^(5/2))` snapshots. -/
theorem grid_exploration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n T : ℕ} (G : TemporalGraph (Fin m × Fin n) T),
        1 ≤ m → 1 ≤ n → 2 ≤ m * n → 1 ≤ T →
        G.underlying ≤ gridGraph m n →
        G.IsAlwaysConnected →
        C * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((m : ℝ) ^ ((16 : ℝ) / 3)) *
          (G.avgDegree ^ ((3 : ℝ) / 2)) *
          (Real.log ((m * n : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ≤ (T : ℝ) →
        G.IsSingleAgentExplorable := by
  classical
  obtain ⟨C₀, hC₀_pos, hsingle⟩ := exploration_of_strictDivision_single_agent_sharp.{0} (c := 2)
    (by norm_num)
  refine ⟨max (100 * C₀) 64, by positivity, fun {m n T} G hm hn hmn2 hT1 hle hconn hT ↦ ?_⟩
  set N := m * n
  have hcardV : Fintype.card (Fin m × Fin n) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmn2
  have hN_eq : (N : ℝ) = (m : ℝ) * (n : ℝ) := Nat.cast_mul m n
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := half_le_log_of_two_le hN2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT1 (by rw [hcardV]; exact hmn2)
  have hΔ_pos : 0 < G.avgDegree := by linarith
  have hΔ32_ge1 : (1 : ℝ) ≤ G.avgDegree ^ ((3 : ℝ) / 2) := Real.one_le_rpow hΔ1 (by norm_num)
  set B_rhs : ℝ := ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((m : ℝ) ^ ((16 : ℝ) / 3)) *
    (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))
  have hBrhs_nn : 0 ≤ B_rhs := by positivity
  have hT_ge : max (100 * C₀) 64 * B_rhs ≤ (T : ℝ) := by
    simpa only [B_rhs, mul_assoc] using hT
  by_cases hmn_sq : n * n < m
  · -- Tall grid (`n^2 < m`): direct `N^2` single-agent exploration beats `n^(4/3) * m^(16/3)`.
    have hlog52_ge : (1 / 8 : ℝ) ≤ Real.log (N : ℝ) ^ ((5 : ℝ) / 2) := by
      have h1 : (1 / 8 : ℝ) = ((1 / 2 : ℝ) ^ (3 : ℝ)) := by norm_num
      have h2 : ((1 / 2 : ℝ) ^ (3 : ℝ)) ≤ ((1 / 2 : ℝ) ^ ((5 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((1 / 2 : ℝ) ^ ((5 : ℝ) / 2)) ≤ Real.log (N : ℝ) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) hlogN_ge (by norm_num)
      linarith
    have hN2_le : ((N * N : ℕ) : ℝ) ≤ 8 * B_rhs := by
      have hn2_lt : (n : ℝ) ^ 2 ≤ (m : ℝ) := by
        have : n * n ≤ m := by omega
        have hcast : ((n * n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, ← sq] at hcast; exact hcast
      have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow (by positivity) hn2_lt (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos),
          show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] at h
        exact h
      have hn_sq : (n : ℝ) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) 2]; congr 1; norm_num
      have hm73 : (m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ ((16 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]
        exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have hbase : (n : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
          (n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((16 : ℝ) / 3) := by
        calc (n : ℝ) ^ 2 * (m : ℝ) ^ 2
            = (n : ℝ) ^ ((4 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ 2) := by
                rw [hn_sq]; ring
          _ ≤ (n : ℝ) ^ ((4 : ℝ) / 3) * ((m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ 2) := by gcongr
          _ ≤ (n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((16 : ℝ) / 3) := by gcongr
      have hcastN : ((N * N : ℕ) : ℝ) = (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        rw [Nat.cast_mul, hN_eq]; ring
      rw [hcastN]
      calc (n : ℝ) ^ 2 * (m : ℝ) ^ 2
          = ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) * 1 * 1 := by ring
        _ ≤ ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((16 : ℝ) / 3)) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) * (8 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))) := by
              have h8 : (1 : ℝ) ≤ 8 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2)) := by linarith
              gcongr
        _ = 8 * B_rhs := by dsimp only [B_rhs]; ring
    have hT_sq : Fintype.card (Fin m × Fin n) * Fintype.card (Fin m × Fin n) ≤ T := by
      rw [hcardV]
      have hreal : ((N * N : ℕ) : ℝ) ≤ (T : ℝ) := by
        have h64 : (64 : ℝ) * B_rhs ≤ max (100 * C₀) 64 * B_rhs :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hBrhs_nn
        linarith
      exact_mod_cast hreal
    exact single_agent_exploration_sq G hconn (by omega) hT_sq
  · -- Wide grid (`m ≤ n^2`): apply strict `(ℓ m, 2 m)`-division with `ℓ = ⌊N^(2/3) / m⌋₊`.
    have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : m ≤ n * n := by omega
      have hcast : (m : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_mul, ← sq] at hcast
    have hm_le_N23 : (m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hN_eq]
      exact le_rpow_two_thirds_of_le_sq (le_of_lt hm_pos) (le_of_lt hn_pos) hm_le_n2
    set x : ℝ := (N : ℝ) ^ ((2 : ℝ) / 3) / (m : ℝ)
    have hx_ge1 : 1 ≤ x := (one_le_div hm_pos).mpr hm_le_N23
    have hx_le_n : x ≤ (n : ℝ) := by
      rw [div_le_iff₀ hm_pos, mul_comm, ← hN_eq]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    set ℓ : ℕ := Nat.floor x
    have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : x < 1 := by
        have := Nat.lt_floor_add_one x
        dsimp only [ℓ] at h0
        rw [h0] at this; norm_num at this; exact this
      linarith)
    have hℓ_le_x : (ℓ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hℓn : ℓ ≤ n := by
      have : (ℓ : ℝ) ≤ (n : ℝ) := hℓ_le_x.trans hx_le_n
      exact_mod_cast this
    have hx_le_2ℓ : x / 2 ≤ (ℓ : ℝ) := by
      have h1 : x < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      linarith
    set r : ℕ := ℓ * m
    have hr1 : 1 ≤ r := Nat.mul_pos (by omega) (by omega)
    have hr_le_N23 : (r : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hmul : (ℓ : ℝ) * (m : ℝ) ≤ x * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ_le_x (le_of_lt hm_pos)
      have hx_mul : x * (m : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
      have hr_cast : (r : ℝ) = (ℓ : ℝ) * (m : ℝ) := Nat.cast_mul ℓ m
      linarith
    have hr_ge_half : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (r : ℝ) := by
      have hmul : (x / 2) * (m : ℝ) ≤ (ℓ : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hx_le_2ℓ (le_of_lt hm_pos)
      have hx_mul : (x / 2) * (m : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
        dsimp only [x]; field_simp
      have hr_cast : (r : ℝ) = (ℓ : ℝ) * (m : ℝ) := Nat.cast_mul ℓ m
      linarith
    have hr_le_N : r ≤ N := by
      have h1 : (r : ℝ) ≤ (N : ℝ) := hr_le_N23.trans (by
        calc (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      exact_mod_cast h1
    obtain ⟨D, hstrict⟩ := exists_strictDivision_gridGraph hm hn hℓ1 hℓn
    let D' := D.ofLe hle
    have hstrict' : D'.IsStrict 2 := hstrict.ofLe hle
    have hsqrt_r : Real.sqrt (r : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : Real.sqrt ((N : ℝ) ^ ((2 : ℝ) / 3)) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hN_pos)]
        congr 1; norm_num
      rw [← h1]
      exact Real.sqrt_le_sqrt hr_le_N23
    have hN43 : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) =
        (n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_one_add' (le_of_lt hN_pos) (by norm_num),
        show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, hN_eq,
        Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hn_pos), mul_comm]
    have hm163 : (m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ 4 = (m : ℝ) ^ ((16 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hsqrt_Δ : Real.sqrt G.avgDegree ≤ G.avgDegree ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hΔ1 (by norm_num)
    have hsqrt_L : Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      calc Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (4 * Real.log (N : ℝ)) :=
            Real.sqrt_le_sqrt (natLog_add_one_le_four_log hr_le_N hmn2)
        _ = Real.sqrt 4 * Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog52 : Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ) ≤
        2 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2)) := by
      have h32 : Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ) =
          Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (le_of_lt hlogN_pos) (by norm_num)]
        congr 1; norm_num
      have h52 : Real.log (N : ℝ) ^ ((5 : ℝ) / 2) =
          Real.log (N : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) := by
        rw [← Real.rpow_add_one' (le_of_lt hlogN_pos) (by norm_num)]
        congr 1; norm_num
      rw [h32, h52]
      have hnn : 0 ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hlogN_pos) _
      nlinarith
    have hterm1 : (N : ℝ) * Real.sqrt (r : ℝ) * ((2 * m : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
        Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤ 64 * B_rhs := by
      have h2m4 : ((2 * m : ℕ) : ℝ) ^ 4 = 16 * (m : ℝ) ^ 4 := by push_cast; ring
      rw [h2m4]
      calc (N : ℝ) * Real.sqrt (r : ℝ) * (16 * (m : ℝ) ^ 4) * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ)
          ≤ (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3)) * (16 * (m : ℝ) ^ 4) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) * (2 * Real.sqrt (Real.log (N : ℝ))) *
              Real.log (N : ℝ) := by gcongr
        _ = 32 * ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) * (m : ℝ) ^ 4 *
              (G.avgDegree ^ ((3 : ℝ) / 2)) *
              (Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ)) := by ring
        _ ≤ 32 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) * (m : ℝ) ^ 4 *
              (G.avgDegree ^ ((3 : ℝ) / 2)) *
              (2 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))) := by
              rw [hN43]; gcongr
        _ = 64 * ((n : ℝ) ^ ((4 : ℝ) / 3) * ((m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ 4) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))) := by ring
        _ = 64 * B_rhs := by rw [hm163]
    have hterm2 : (N : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) * Real.log (N : ℝ) / (r : ℝ) ≤ 16 * B_rhs := by
      have hN2r : (N : ℝ) ^ 2 / (r : ℝ) ≤
          2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) := by
        have hpos_half : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by positivity
        calc (N : ℝ) ^ 2 / (r : ℝ)
            ≤ (N : ℝ) ^ 2 / ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos_half hr_ge_half
          _ = 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
          _ = 2 * (N : ℝ) ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]
              congr 2; norm_num
          _ = 2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) := by
              rw [hN_eq, Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hn_pos)]; ring
      have hm73 : (m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ≤ (m : ℝ) ^ ((16 : ℝ) / 3) := by
        rw [← Real.rpow_add_one' (le_of_lt hm_pos) (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have hlog_le : Real.log (N : ℝ) ≤ 4 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2)) := by
        have h14 : (1 / 4 : ℝ) ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
          have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
          have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          have h3 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) hlogN_ge (by norm_num)
          linarith
        have h52 : Real.log (N : ℝ) ^ ((5 : ℝ) / 2) =
            Real.log (N : ℝ) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' (le_of_lt hlogN_pos) (by norm_num)]; congr 1; norm_num
        rw [h52]; nlinarith
      push_cast
      calc (N : ℝ) ^ 2 * (2 * (m : ℝ)) * Real.log (N : ℝ) / (r : ℝ)
          = ((N : ℝ) ^ 2 / (r : ℝ)) * (2 * (m : ℝ)) * 1 * Real.log (N : ℝ) := by ring
        _ ≤ (2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3))) * (2 * (m : ℝ)) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) * (4 * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))) := by
              gcongr
        _ = 16 * ((n : ℝ) ^ ((4 : ℝ) / 3) * ((m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ)) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (N : ℝ) ^ ((5 : ℝ) / 2))) := by ring
        _ ≤ 16 * B_rhs := by dsimp only [B_rhs]; gcongr
    apply hsingle G D' (by omega) hr1 (by omega) hconn hstrict'
    rw [hcardV]
    calc C₀ * ((N : ℝ) * Real.sqrt (r : ℝ) * ((2 * m : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ) +
          (N : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) * Real.log (N : ℝ) / (r : ℝ))
        ≤ C₀ * (100 * B_rhs) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          linarith
      _ = 100 * C₀ * B_rhs := by ring
      _ ≤ max (100 * C₀) 64 * B_rhs := mul_le_mul_of_nonneg_right (le_max_left _ _) hBrhs_nn
      _ ≤ (T : ℝ) := hT_ge

/-- Corollary (Constant-Width Temporal Grids, `main.tex:457-459`):
for any fixed `m ≥ 1`, any always-connected temporal `m × n` grid (with `n ≥ 2`) can be explored
by a single agent in `O(n^(4/3) * (log n)^(3/2))` snapshots. -/
theorem grid_exploration_const_m (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n T : ℕ} (G : TemporalGraph (Fin m × Fin n) T),
        2 ≤ n →
        G.underlying ≤ gridGraph m n →
        G.IsAlwaysConnected →
        C * ((n : ℝ) ^ ((4 : ℝ) / 3)) * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (T : ℝ) →
        G.IsSingleAgentExplorable := by
  classical
  obtain ⟨C₀, hC₀_pos, hsingle⟩ := exploration_of_strictDivision_single_agent_sharp.{0} (c := 2)
    (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set Mlog : ℝ := 2 * Real.log (m : ℝ) + 1
  have hMlog_ge1 : 1 ≤ Mlog := by
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    linarith
  set Cm : ℝ := max (C₀ * (64 * (m : ℝ) ^ ((16 : ℝ) / 3) * Real.sqrt Mlog * Mlog +
      8 * (m : ℝ) ^ ((7 : ℝ) / 3) * Mlog)) (4 * (m : ℝ) ^ 4)
  have hCm_pos : 0 < Cm := by positivity
  refine ⟨Cm, hCm_pos, fun {n T} G hn2 hle hconn hT ↦ ?_⟩
  set N := m * n
  have hcardV : Fintype.card (Fin m × Fin n) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hN2 : 2 ≤ N := by dsimp only [N]; nlinarith
  have hN_eq : (N : ℝ) = (m : ℝ) * (n : ℝ) := Nat.cast_mul m n
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogN_le : Real.log (N : ℝ) ≤ Mlog * Real.log (n : ℝ) := by
    rw [hN_eq, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hn_pos)]
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    dsimp only [Mlog]
    nlinarith
  set B_rhs : ℝ := (n : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2))
  have hBrhs_nn : 0 ≤ B_rhs := by positivity
  have hT_ge : Cm * B_rhs ≤ (T : ℝ) := by simpa only [B_rhs, mul_assoc] using hT
  by_cases hmn_sq : n * n < m
  · -- Small `n` (`n^2 < m`, hence `n ≤ m`): `N^2 ≤ m^4 ≤ 4 * m^4 * B_rhs ≤ T`.
    have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
      have : n ≤ m := by nlinarith
      exact_mod_cast this
    have hlog32_ge : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) hlogn_ge (by norm_num)
      linarith
    have hBrhs_ge : (1 / 4 : ℝ) ≤ B_rhs := by
      have hn43 : (1 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
      dsimp only [B_rhs]
      nlinarith
    have hT_sq : Fintype.card (Fin m × Fin n) * Fintype.card (Fin m × Fin n) ≤ T := by
      rw [hcardV]
      have hN2_le : ((N * N : ℕ) : ℝ) ≤ (m : ℝ) ^ 4 := by
        rw [Nat.cast_mul, hN_eq]
        have hsq : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (m : ℝ)]
      have h4m4 : (m : ℝ) ^ 4 ≤ 4 * (m : ℝ) ^ 4 * B_rhs := by
        nlinarith [pow_nonneg (le_of_lt hm_pos) 4]
      have hCm_ge : 4 * (m : ℝ) ^ 4 * B_rhs ≤ Cm * B_rhs :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hBrhs_nn
      exact_mod_cast (hN2_le.trans (h4m4.trans (hCm_ge.trans hT_ge)))
    exact single_agent_exploration_sq G hconn (by omega) hT_sq
  · -- Large `n` (`m ≤ n^2`): apply strict `(ℓ m, 2 m)`-division + `G.avgDegree ≤ 4`.
    have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : m ≤ n * n := by omega
      have hcast : (m : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_mul, ← sq] at hcast
    have hm_le_N23 : (m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hN_eq]
      exact le_rpow_two_thirds_of_le_sq (le_of_lt hm_pos) (le_of_lt hn_pos) hm_le_n2
    set x : ℝ := (N : ℝ) ^ ((2 : ℝ) / 3) / (m : ℝ)
    have hx_ge1 : 1 ≤ x := (one_le_div hm_pos).mpr hm_le_N23
    have hx_le_n : x ≤ (n : ℝ) := by
      rw [div_le_iff₀ hm_pos, mul_comm, ← hN_eq]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    set ℓ : ℕ := Nat.floor x
    have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : x < 1 := by
        have := Nat.lt_floor_add_one x
        dsimp only [ℓ] at h0
        rw [h0] at this; norm_num at this; exact this
      linarith)
    have hℓ_le_x : (ℓ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hℓn : ℓ ≤ n := by exact_mod_cast (hℓ_le_x.trans hx_le_n)
    have hx_le_2ℓ : x / 2 ≤ (ℓ : ℝ) := by
      have h1 : x < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      linarith
    set r : ℕ := ℓ * m
    have hr1 : 1 ≤ r := Nat.mul_pos (by omega) (by omega)
    have hr_le_N23 : (r : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hmul : (ℓ : ℝ) * (m : ℝ) ≤ x * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ_le_x (le_of_lt hm_pos)
      have hx_mul : x * (m : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
      have hr_cast : (r : ℝ) = (ℓ : ℝ) * (m : ℝ) := Nat.cast_mul ℓ m
      linarith
    have hr_ge_half : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (r : ℝ) := by
      have hmul : (x / 2) * (m : ℝ) ≤ (ℓ : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hx_le_2ℓ (le_of_lt hm_pos)
      have hx_mul : (x / 2) * (m : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
        dsimp only [x]; field_simp
      have hr_cast : (r : ℝ) = (ℓ : ℝ) * (m : ℝ) := Nat.cast_mul ℓ m
      linarith
    have hr_le_N : r ≤ N := by
      have h1 : (r : ℝ) ≤ (N : ℝ) := hr_le_N23.trans (by
        calc (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      exact_mod_cast h1
    obtain ⟨D, hstrict⟩ := exists_strictDivision_gridGraph hm (by omega) hℓ1 hℓn
    let D' := D.ofLe hle
    have hstrict' : D'.IsStrict 2 := hstrict.ofLe hle
    have hΔ_le4 : G.avgDegree ≤ 4 := avgDegree_le_four_of_le_gridGraph hm (by omega) G hle
    have hsqrt_Δ : Real.sqrt G.avgDegree ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hΔ_le4
    have hsqrt_r : Real.sqrt (r : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : Real.sqrt ((N : ℝ) ^ ((2 : ℝ) / 3)) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hN_pos)]
        congr 1; norm_num
      rw [← h1]
      exact Real.sqrt_le_sqrt hr_le_N23
    have hN43 : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) =
        (n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_one_add' (le_of_lt hN_pos) (by norm_num),
        show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, hN_eq,
        Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hn_pos), mul_comm]
    have hm163 : (m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ 4 = (m : ℝ) ^ ((16 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hm73 : (m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) = (m : ℝ) ^ ((7 : ℝ) / 3) := by
      rw [← Real.rpow_add_one' (le_of_lt hm_pos) (by norm_num)]; congr 1; norm_num
    have hsqrt_L : Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt Mlog * Real.sqrt (Real.log (n : ℝ)) := by
      have h1 : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * (Mlog * Real.log (n : ℝ)) :=
        (natLog_add_one_le_four_log hr_le_N hN2).trans (by linarith)
      calc Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (Mlog * Real.log (n : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt (Mlog * Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * (Real.sqrt Mlog * Real.sqrt (Real.log (n : ℝ))) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_mul (by linarith)]
        _ = 2 * Real.sqrt Mlog * Real.sqrt (Real.log (n : ℝ)) := by ring
    have hlog32 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
      congr 1; norm_num
    have hlog_le32 : Real.log (n : ℝ) ≤ 2 * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2)) := by
      have h12 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ Real.log (n : ℝ) := by linarith
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt hsq
      rw [← hlog32]
      nlinarith
    have hterm1 : (N : ℝ) * Real.sqrt (r : ℝ) * ((2 * m : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
        Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
        64 * (m : ℝ) ^ ((16 : ℝ) / 3) * Real.sqrt Mlog * Mlog * B_rhs := by
      have h2m4 : ((2 * m : ℕ) : ℝ) ^ 4 = 16 * (m : ℝ) ^ 4 := by push_cast; ring
      rw [h2m4]
      calc (N : ℝ) * Real.sqrt (r : ℝ) * (16 * (m : ℝ) ^ 4) * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ)
          ≤ (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3)) * (16 * (m : ℝ) ^ 4) * 2 *
              (2 * Real.sqrt Mlog * Real.sqrt (Real.log (n : ℝ))) *
              (Mlog * Real.log (n : ℝ)) := by gcongr
        _ = 64 * ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) * (m : ℝ) ^ 4 * Real.sqrt Mlog * Mlog *
              (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ = 64 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ 4) * Real.sqrt Mlog * Mlog *
              ((n : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2))) := by
              rw [hN43, hlog32]; ring
        _ = 64 * (m : ℝ) ^ ((16 : ℝ) / 3) * Real.sqrt Mlog * Mlog * B_rhs := by rw [hm163]
    have hterm2 : (N : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) * Real.log (N : ℝ) / (r : ℝ) ≤
        8 * (m : ℝ) ^ ((7 : ℝ) / 3) * Mlog * B_rhs := by
      have hN2r : (N : ℝ) ^ 2 / (r : ℝ) ≤
          2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) := by
        have hpos_half : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by positivity
        calc (N : ℝ) ^ 2 / (r : ℝ)
            ≤ (N : ℝ) ^ 2 / ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos_half hr_ge_half
          _ = 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
          _ = 2 * (N : ℝ) ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]
              congr 2; norm_num
          _ = 2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) := by
              rw [hN_eq, Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hn_pos)]; ring
      push_cast
      calc (N : ℝ) ^ 2 * (2 * (m : ℝ)) * Real.log (N : ℝ) / (r : ℝ)
          = ((N : ℝ) ^ 2 / (r : ℝ)) * (2 * (m : ℝ)) * Real.log (N : ℝ) := by ring
        _ ≤ (2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3))) * (2 * (m : ℝ)) *
              (Mlog * Real.log (n : ℝ)) := by gcongr
        _ ≤ (2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3))) * (2 * (m : ℝ)) *
              (Mlog * (2 * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2)))) := by gcongr
        _ = 8 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ)) * Mlog * B_rhs := by dsimp only [B_rhs]; ring
        _ = 8 * (m : ℝ) ^ ((7 : ℝ) / 3) * Mlog * B_rhs := by rw [hm73]
    apply hsingle G D' (by omega) hr1 (by omega) hconn hstrict'
    rw [hcardV]
    calc C₀ * ((N : ℝ) * Real.sqrt (r : ℝ) * ((2 * m : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
            Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (N : ℝ) +
          (N : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) * Real.log (N : ℝ) / (r : ℝ))
        ≤ C₀ * ((64 * (m : ℝ) ^ ((16 : ℝ) / 3) * Real.sqrt Mlog * Mlog +
            8 * (m : ℝ) ^ ((7 : ℝ) / 3) * Mlog) * B_rhs) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          linarith
      _ = (C₀ * (64 * (m : ℝ) ^ ((16 : ℝ) / 3) * Real.sqrt Mlog * Mlog +
            8 * (m : ℝ) ^ ((7 : ℝ) / 3) * Mlog)) * B_rhs := by ring
      _ ≤ Cm * B_rhs := mul_le_mul_of_nonneg_right (le_max_left _ _) hBrhs_nn
      _ ≤ (T : ℝ) := hT_ge

end GridExploration

end Papers.arxiv_2602_19657
end
