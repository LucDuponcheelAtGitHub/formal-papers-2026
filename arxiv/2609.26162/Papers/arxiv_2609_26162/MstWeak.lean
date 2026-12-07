module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.Distributions
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2609_26162.MstLightSubgraph
import Papers.arxiv_2609_26162.MstWeakMajorant
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Weak Minimum Spanning Tree Bounds (`arXiv:2609.26162`, Section 8)

Condition-`(I)` upper deviation, expectation, and Efron–Stein variance bounds for minimum spanning
tree cost (`mst_upper_and_var_of_cond_I`), together with the weak two-sided minimum spanning tree
theorem combining edge-cost CDF domination and `lemma_mst_low` (`thm_min_cst_weak`) and the
boundary domain-ill-definedness lemma at `p = λ log n / n`
(`thm_min_cst_weak_boundary_counterexample`).

## Main declarations

- `mst_upper_and_var_of_cond_I`: uniform high-probability upper deviation, expectation, and
  variance bounds for `mstCost` under `UniformEdgeProb` and second-moment bounds on marks and
  edge weights
- `thm_min_cst_weak`: combined high-probability two-sided deviation, expectation, and variance
  estimates for `mstCost` under `UniformEdgeProb`, Condition `(I)`, and CDF domination `(II)`
- `thm_min_cst_weak_boundary_counterexample`: domain-ill-definedness lemma showing that `H(1)`
  does not exist in `ℝ` (`¬ BddAbove {x > 0 : cdf ν x ≤ 1}` for every probability measure `ν`)
  and that at `p = λ log n / n`, `λ log n / (np) = 1` hits this undefined endpoint

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2 (Theorem 2.4, eqs. `(2.22)`–`(2.25)`, lines 386–405): `thm_min_cst_weak`,
    `thm_min_cst_weak_boundary_counterexample`.
  - Section 8 (lines 1502–1717): `mst_upper_and_var_of_cond_I`, `thm_min_cst_weak`.

## Formalization notes

- In `arXiv:2609.26162v1`, Theorem 2.4 (lines 392–404) states the weak MST bounds under the
  boundary-inclusive threshold `p ≥ λ log n / n`. When `p = λ log n / n`, the argument
  `λ log n / (np)` of `φ_n = H(λ log n / (np))` equals `1`. Because `cdf ν x ≤ 1` for every
  `x ∈ ℝ` and every probability measure `ν`, `{x > 0 : cdf ν x ≤ 1} = Set.Ioi 0` is never
  bounded above in `ℝ`, so `max {x > 0 : F(x) ≤ 1}` fails to exist in `ℝ` (its extended-real
  supremum is `+∞`, under which the upper bounds `(2.23)` and `(2.24)` hold trivially).
  `thm_min_cst_weak_boundary_counterexample` records this domain ill-definedness and shows that
  for `expMeasure 1` (satisfying `(I)` and `(II)`), `invCdf μW z → +∞` as `z → 1⁻` while
  `pSeq n = λ log n / n` hits `λ log n / (np) = 1`; `thm_min_cst_weak` requires
  `2 * λ log n / n ≤ p` as a domain guard so that `λ log n / (np) ≤ 1 / 2 < 1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Combinatorial Deletion Surgery and Efron–Stein Helpers -/

section DeletionSurgery

private lemma card_toFinset_sym2_le {α : Type*} [DecidableEq α] (e : Sym2 α) :
    e.toFinset.card ≤ 2 :=
  Sym2.ind (fun a b ↦ (Finset.card_le_card fun x hx ↦ by simpa [Sym2.mem_toFinset] using hx).trans
    ((Finset.card_insert_le a {b}).trans (by simp))) e

private lemma card_powerset_filter_le {n : ℕ} (hn1 : 1 ≤ n) (d : ℕ) :
    (((Finset.univ : Finset (Fin n)).powerset.filter (fun B ↦ B.card ≤ d)).card : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ d := by
  have heq : (Finset.univ : Finset (Fin n)).powerset.filter (fun B ↦ B.card ≤ d) =
      (Finset.range (d + 1)).biUnion (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨B.card, h, rfl⟩, fun ⟨k, hk, hB⟩ ↦ hB ▸ hk⟩
  have hnat : ((Finset.univ : Finset (Fin n)).powerset.filter (fun B ↦ B.card ≤ d)).card ≤
      (d + 1) * n ^ d := by
    rw [heq]; refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]))
    rw [Finset.card_powersetCard, Finset.card_fin]
    exact (Nat.choose_le_pow n k).trans
      (Nat.pow_le_pow_right hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact_mod_cast hnat

private lemma connected_induce_deleteEdges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (D_v : Finset (Fin n)) (D_e : Finset (Sym2 (Fin n)))
    (hcard : (D_v ∪ D_e.biUnion Sym2.toFinset).card < n)
    (hconn : (graphRemove G (D_v ∪ D_e.biUnion Sym2.toFinset)).Connected)
    (hdeg : ∀ x : Fin n, 1 ≤ degRemove G (D_v ∪ D_e.biUnion Sym2.toFinset) x) :
    ((G.deleteEdges (D_e : Set (Sym2 (Fin n)))).induce {u : Fin n | u ∉ D_v}).Connected := by
  classical
  let B : Finset (Fin n) := D_v ∪ D_e.biUnion Sym2.toFinset
  have hB_lt : B.card < n := hcard
  let G' := (G.deleteEdges (D_e : Set (Sym2 (Fin n)))).induce {u : Fin n | u ∉ D_v}
  have hnot_De : ∀ {a b : Fin n}, b ∉ B → s(a, b) ∉ D_e := fun hbB hmem ↦
    hbB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, hmem, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩))
  have hVB_ne : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [hem, Finset.card_empty, zero_add, Finset.card_fin] at h1; omega
  obtain ⟨w₀, hw₀⟩ := hVB_ne; have hw₀B : w₀ ∉ B := (Finset.mem_sdiff.mp hw₀).2
  have hw₀Dv : w₀ ∉ D_v := fun h ↦ hw₀B (Finset.mem_union_left _ h)
  rw [graphRemove_def] at hconn
  let f_hom : G.induce {v : Fin n | v ∉ B} →g G' :=
    ⟨fun u ↦ ⟨u.1, fun h ↦ u.2 (Finset.mem_union_left _ h)⟩,
      fun {_ b} hab ↦ deleteEdges_adj.mpr ⟨hab, hnot_De b.2⟩⟩
  have hreach_out : ∀ {w : Fin n} (hwB : w ∉ B),
      G'.Reachable ⟨w₀, hw₀Dv⟩ ⟨w, fun h ↦ hwB (Finset.mem_union_left _ h)⟩ := fun hwB ↦
    (hconn.preconnected ⟨w₀, hw₀B⟩ ⟨_, hwB⟩).map f_hom
  refine (connected_iff_exists_forall_reachable G').mpr ⟨⟨w₀, hw₀Dv⟩, fun x ↦ ?_⟩
  by_cases hxB : x.1 ∈ B
  · have hd := hdeg x.1; rw [degRemove_def] at hd
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hd; obtain ⟨hw_nb, hwB⟩ := Finset.mem_sdiff.mp hw
    exact (hreach_out hwB).trans (SimpleGraph.Adj.reachable (deleteEdges_adj.mpr
      ⟨((G.mem_neighborFinset x.1 w).mp hw_nb).symm, fun hm ↦ hnot_De hwB (Sym2.eq_swap ▸ hm)⟩))
  · exact hreach_out hxB

private lemma connected_and_bridgeless_of_four_conn {n : ℕ} (hn6 : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hdeg : ∀ w : Fin n, 5 ≤ G.degree w)
    (hconn : ∀ B : Finset (Fin n), B.card ≤ 4 → (graphRemove G B).Connected) :
    (G.Connected ∧ ∀ e' ∈ G.edgeSet, (G.deleteEdges {e'}).Connected) ∧
      (∀ v : Fin n, (G.induce {u : Fin n | u ≠ v}).Connected ∧
        ∀ e' ∈ (G.induce {u : Fin n | u ≠ v}).edgeSet,
          ((G.induce {u : Fin n | u ≠ v}).deleteEdges {e'}).Connected) ∧
      (∀ e : Edge n, (G.deleteEdges {e.1}).Connected ∧
        ∀ e' ∈ (G.deleteEdges {e.1}).edgeSet,
          ((G.deleteEdges {e.1}).deleteEdges {e'}).Connected) := by
  classical
  have hind : ∀ (D_v : Finset (Fin n)) (D_e : Finset (Sym2 (Fin n))),
      (D_v ∪ D_e.biUnion Sym2.toFinset).card ≤ 4 →
      ((G.deleteEdges (D_e : Set (Sym2 (Fin n)))).induce {u : Fin n | u ∉ D_v}).Connected :=
    fun D_v D_e hc ↦ connected_induce_deleteEdges D_v D_e (by omega) (hconn _ hc) fun x ↦ by
      rw [degRemove_def]
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset x)
        (D_v ∪ D_e.biUnion Sym2.toFinset)
      have h2 := Finset.card_le_card (Finset.inter_subset_right
        (s₁ := G.neighborFinset x) (s₂ := D_v ∪ D_e.biUnion Sym2.toFinset))
      have h3 := hdeg x; rw [← card_neighborFinset_eq_degree] at h3; omega
  have hdel : ∀ D_e : Finset (Sym2 (Fin n)), (D_e.biUnion Sym2.toFinset).card ≤ 4 →
      (G.deleteEdges (D_e : Set (Sym2 (Fin n)))).Connected := fun D_e hc ↦
    (Iso.connected_iff ⟨⟨Subtype.val, fun u ↦ ⟨u, Finset.notMem_empty u⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩).mp (hind ∅ D_e (by simpa using hc))
  have h1 : G.Connected := by simpa using hdel ∅ (by simp)
  have h2 : ∀ e' : Sym2 (Fin n), (G.deleteEdges {e'}).Connected := fun e' ↦ by
    simpa using hdel {e'} (by simpa using (card_toFinset_sym2_le e').trans (by omega))
  refine ⟨⟨h1, fun e' _ ↦ h2 e'⟩, fun v ↦ ⟨?_, fun e' _ ↦ ?_⟩, fun e ↦ ⟨h2 e.1, fun e' _ ↦ ?_⟩⟩
  · exact (Iso.connected_iff ⟨⟨fun u ↦ ⟨u.1, Finset.notMem_singleton.mp u.2⟩,
      fun u ↦ ⟨u.1, Finset.notMem_singleton.mpr u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      by intro a b; simp⟩).mp (hind {v} ∅ (by simp))
  · let em : Sym2 (Fin n) := Sym2.map Subtype.val e'
    have hcard : (({v} : Finset (Fin n)) ∪ ({em} : Finset _).biUnion Sym2.toFinset).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by
        rw [Finset.singleton_biUnion, Finset.card_singleton]
        have := card_toFinset_sym2_le em; omega)
    refine (Iso.connected_iff ⟨⟨fun u ↦ ⟨u.1, Finset.notMem_singleton.mp u.2⟩,
      fun u ↦ ⟨u.1, Finset.notMem_singleton.mpr u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩).mp
      (hind {v} {em} hcard)
    intro a b
    simp only [Equiv.coe_fn_mk, deleteEdges_adj, induce_adj, Finset.coe_singleton,
      Set.mem_singleton_iff]
    exact and_congr_right' (not_congr
      ⟨fun h ↦ by simpa [em] using
          congrArg (Sym2.map (Subtype.val : {u : Fin n // u ≠ v} → Fin n)) h,
        fun h ↦ (Sym2.map.injective Subtype.val_injective) (by simpa [em] using h)⟩)
  · have hcard : (({e.1, e'} : Finset (Sym2 (Fin n))).biUnion Sym2.toFinset).card ≤ 4 := by
      by_cases heq : e.1 = e'
      · subst heq; simpa using (card_toFinset_sym2_le e.1).trans (by omega)
      · rw [Finset.pair_comm, show ({e', e.1} : Finset _) = insert e' {e.1} from rfl,
          Finset.biUnion_insert, Finset.singleton_biUnion]
        exact (Finset.card_union_le _ _).trans
          (by have := card_toFinset_sym2_le e'; have := card_toFinset_sym2_le e.1; omega)
    have heq_G : (G.deleteEdges {e.1}).deleteEdges {e'} =
        G.deleteEdges (({e.1, e'} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
      ext a b; simp [deleteEdges_adj, not_or, and_assoc, and_comm]
    rw [heq_G]; exact hdel {e.1, e'} hcard

private lemma edgeFinset_eq_map_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset = ((Finset.univ : Finset (Edge n)).filter
      (fun e ↦ e.1 ∈ G.edgeFinset)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun hz ↦ ⟨z, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hz), hz, rfl⟩,
    fun ⟨_, _, hz, rfl⟩ ↦ hz⟩

private lemma edgeCost_top_eq_sum {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    edgeCost (⊤ : SimpleGraph (Fin n)) c = ∑ e : Edge n, c e.1 := by
  rw [edgeCost_def, edgeFinset_eq_map_filter, Finset.sum_map,
    Finset.filter_true_of_mem fun ⟨z, hz⟩ _ ↦
      Sym2.ind (fun u v hz ↦ by simp [Sym2.mk_isDiag_iff.not.mp hz]) z hz]; rfl

private def mstDeleteVertex {n : ℕ} {S : Type} (r : S → S → ℝ) (v : Fin n) (ω : GraphConfig n S) :
    ℝ := minSpanningTreeCost ((randomGraph ω).induce {u : Fin n | u ≠ v})
      (fun e ↦ edgeCostFn r ω (Sym2.map Subtype.val e))

private def mstDeleteEdge {n : ℕ} {S : Type} (r : S → S → ℝ) (e : Edge n) (ω : GraphConfig n S) :
    ℝ := minSpanningTreeCost ((randomGraph ω).deleteEdges {e.1})
      (Function.update (edgeCostFn r ω) e.1 0)

private lemma mstDeleteEdge_eq {n : ℕ} {S : Type} (r : S → S → ℝ) (e : Edge n)
    (ω : GraphConfig n S) : mstDeleteEdge r e ω =
      minSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (edgeCostFn r ω) := by
  classical
  dsimp [mstDeleteEdge]; rw [minSpanningTreeCost_def, minSpanningTreeCost_def]
  congr 1; ext x; rw [mem_largestCompTreeCosts_iff, mem_largestCompTreeCosts_iff]
  refine exists_congr fun C ↦ exists_congr fun T ↦ and_congr_right fun _ ↦
    and_congr_right fun hTG ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (congrArg (x = ·) (Finset.sum_congr rfl fun e' he' ↦ Sym2.ind (fun a b he' ↦ by
      have hadj : ((randomGraph ω).deleteEdges {e.1}).Adj a.1 b.1 := hTG (mem_edgeFinset.mp he')
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
      rw [Sym2.map_mk]; exact Function.update_of_ne hadj.2 0 (edgeCostFn r ω)) e' he')).to_iff

private def mstDiffSum {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) : ℝ :=
  (∑ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2) +
    ∑ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2

private lemma variance_mstCost_le_integral_mstDiffSum {n : ℕ} (hn1 : 1 ≤ n) {S : Type}
    [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0) {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (hr_pos : ∀ x y, 0 < r x y)
    (hr_symm : ∀ x y, r x y = r y x)
    (hStop_lp : MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge)) :
    let P := graphMeasure μX μW pEdge
    MemLp (mstCost r) 2 P ∧ Integrable (mstDiffSum r) P ∧
      (∀ᵐ ω ∂P, mstDiffSum r ω ≤ 2 * (n : ℝ) ^ 2 * (∑ e : Edge n, edgeCostFn r ω e.1) ^ 2) ∧
      ProbabilityTheory.variance (mstCost r) P ≤ ∫ ω, mstDiffSum r ω ∂P := by
  intro P; have := isProbabilityMeasure_graphMeasure μX μW hp
  have hae_w := ae_edgeWeight_nonneg μX μW hW_pos hp
  let S_top : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1
  have hmst_lp : MemLp (mstCost r) 2 P :=
    hStop_lp.mono' (measurable_mstCost hr_meas).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (mstCost_nonneg (fun x y ↦ (hr_pos x y).le) hW)]
      exact mstCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW)
  have hgV_meas : ∀ v : Fin n, Measurable (mstDeleteVertex (n := n) r v) := fun v ↦
    measurable_minSpanningTreeCost_comp (SimpleGraph.measurable_iff_adj.mpr fun a b ↦
      (measurable_pi_apply b.1).comp ((measurable_pi_apply a.1).comp
        (SimpleGraph.measurable_adj.comp measurable_randomGraph)))
      (fun e ↦ measurable_edgeCostFn hr_meas (Sym2.map Subtype.val e))
  have hgV_indep : ∀ v ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ Sum.inl v → ω j = ω' j) →
      mstDeleteVertex r v ω = mstDeleteVertex r v ω' := fun v ω ω' hj ↦ by
    have hG : (randomGraph ω).induce {u : Fin n | u ≠ v} =
        (randomGraph ω').induce {u : Fin n | u ≠ v} := by
      ext a b; simp only [induce_adj, randomGraph_adj]; exact exists_congr fun h ↦ by
        rw [edgeState_def, edgeState_def, hj (Sum.inr (mkEdge a.1 b.1 h)) (by simp)]
    have hc : (fun e : Sym2 {u : Fin n | u ≠ v} ↦ edgeCostFn r ω (Sym2.map Subtype.val e)) =
        (fun e ↦ edgeCostFn r ω' (Sym2.map Subtype.val e)) := by
      ext e; refine Sym2.ind (fun a b ↦ ?_) e; by_cases hab : a.1 = b.1
      · simp [hab]
      · simp only [Sym2.map_mk, edgeCostFn_mk hr_symm _ hab, vertexMark_def, edgeWeight_def]
        rw [hj (Sum.inl a.1) (fun h ↦ a.2 (Sum.inl.inj h)),
          hj (Sum.inl b.1) (fun h ↦ b.2 (Sum.inl.inj h)),
          hj (Sum.inr (mkEdge a.1 b.1 hab)) (by simp)]
    dsimp [mstDeleteVertex]; exact congrArg₂ minSpanningTreeCost hG hc
  have hgV_le : ∀ v : Fin n, ∀ {ω : GraphConfig n S}, (∀ e, 0 ≤ edgeWeight ω e) →
      0 ≤ mstDeleteVertex r v ω ∧ mstDeleteVertex r v ω ≤ S_top ω := fun v {ω} hW ↦ by
    classical
    have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
    exact ⟨minSpanningTreeCost_nonneg fun _ ↦ hc_nn _, ((minSpanningTreeCost_le_edgeCost _
      fun _ ↦ hc_nn _).trans_eq (edgeCost_map (Function.Embedding.subtype _) _
        (edgeCostFn r ω)).symm).trans ((edgeCost_le_top _ hc_nn).trans_eq (edgeCost_top_eq_sum _))⟩
  have hgV_lp : ∀ v, MemLp (mstDeleteVertex r v) 2 P := fun v ↦
    hStop_lp.mono' (hgV_meas v).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (hgV_le v hW).1]; exact (hgV_le v hW).2)
  have hgE_meas : ∀ e : Edge n, Measurable (mstDeleteEdge (n := n) r e) := fun e ↦ by
    refine measurable_minSpanningTreeCost_comp (SimpleGraph.measurable_iff_adj.mpr fun u v ↦ ?_)
      fun e' ↦ ?_
    · by_cases h : s(u, v) = e.1
      · simp [deleteEdges_adj, h]
      · simp only [deleteEdges_adj, Set.mem_singleton_iff, h, not_false_eq_true, and_true]
        exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
          (SimpleGraph.measurable_adj.comp measurable_randomGraph))
    · by_cases h : e' = e.1
      · subst h; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne h]; exact measurable_edgeCostFn hr_meas e'
  have hgE_indep : ∀ e ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ Sum.inr e → ω j = ω' j) →
      mstDeleteEdge r e ω = mstDeleteEdge r e ω' := fun e ω ω' hj ↦ by
    have hG : (randomGraph ω).deleteEdges {e.1} = (randomGraph ω').deleteEdges {e.1} := by
      ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, randomGraph_adj]
      refine and_congr_left fun hne_e ↦ exists_congr fun huv ↦ ?_
      rw [edgeState_def, edgeState_def, hj (Sum.inr (mkEdge u v huv))
        (fun heq ↦ hne_e (by simpa [mkEdge_val] using congrArg Subtype.val (Sum.inr.inj heq)))]
    have hc : Function.update (edgeCostFn r ω) e.1 0 = Function.update (edgeCostFn r ω') e.1 0 := by
      ext e'; by_cases h : e' = e.1
      · subst h; simp
      · simp only [Function.update_of_ne h]; refine Sym2.ind (fun u v h ↦ ?_) e' h
        by_cases huv : u = v
        · subst huv; simp
        · simp only [edgeCostFn_mk hr_symm _ huv, vertexMark_def, edgeWeight_def]
          rw [hj (Sum.inl u) (by simp), hj (Sum.inl v) (by simp), hj (Sum.inr (mkEdge u v huv))
            (fun heq ↦ h (by simpa [mkEdge_val] using congrArg Subtype.val (Sum.inr.inj heq)))]
    dsimp [mstDeleteEdge]; exact congrArg₂ minSpanningTreeCost hG hc
  have hgE_le : ∀ e : Edge n, ∀ {ω : GraphConfig n S}, (∀ e', 0 ≤ edgeWeight ω e') →
      0 ≤ mstDeleteEdge r e ω ∧ mstDeleteEdge r e ω ≤ S_top ω := fun e {ω} hW ↦ by
    classical
    rw [mstDeleteEdge_eq]; have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
    exact ⟨minSpanningTreeCost_nonneg hc_nn, ((minSpanningTreeCost_le_edgeCost _ hc_nn).trans
      (edgeCost_le_top _ hc_nn)).trans_eq (edgeCost_top_eq_sum _)⟩
  have hgE_lp : ∀ e, MemLp (mstDeleteEdge r e) 2 P := fun e ↦
    hStop_lp.mono' (hgE_meas e).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (hgE_le e hW).1]; exact (hgE_le e hW).2)
  have hes := variance_le_sum_delete_sq_of_memLp μX μW hp (measurable_mstCost hr_meas) hmst_lp
    hgV_meas hgV_indep hgV_lp hgE_meas hgE_indep hgE_lp
  have hV_int : Integrable (fun ω ↦ ∑ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2) P :=
    integrable_finsetSum Finset.univ fun v _ ↦ (hmst_lp.sub (hgV_lp v)).integrable_sq
  have hE_int : Integrable (fun ω ↦ ∑ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2) P :=
    integrable_finsetSum Finset.univ fun e _ ↦ (hmst_lp.sub (hgE_lp e)).integrable_sq
  rw [← integral_finsetSum Finset.univ (f := fun v ω ↦ (mstCost r ω - mstDeleteVertex r v ω) ^ 2)
      fun v _ ↦ (hmst_lp.sub (hgV_lp v)).integrable_sq,
    ← integral_finsetSum Finset.univ (f := fun e ω ↦ (mstCost r ω - mstDeleteEdge r e ω) ^ 2)
      fun e _ ↦ (hmst_lp.sub (hgE_lp e)).integrable_sq, ← integral_add hV_int hE_int] at hes
  refine ⟨hmst_lp, hV_int.add hE_int, hae_w.mono fun ω hW ↦ ?_, hes⟩
  have hm_nn := mstCost_nonneg (fun x y ↦ (hr_pos x y).le) hW
  have hm_le := mstCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have he_card : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edge]; exact_mod_cast Nat.choose_le_pow n 2
  refine ((add_le_add (Finset.sum_le_sum fun v _ ↦ (by
      have := hgV_le v hW; nlinarith only [hm_nn, hm_le, this.1, this.2,
        sq_nonneg (mstCost r ω - mstDeleteVertex r v ω)] :
      (mstCost r ω - mstDeleteVertex r v ω) ^ 2 ≤ S_top ω ^ 2))
    (Finset.sum_le_sum fun e _ ↦ (by
      have := hgE_le e hW; nlinarith only [hm_nn, hm_le, this.1, this.2,
        sq_nonneg (mstCost r ω - mstDeleteEdge r e ω)] :
      (mstCost r ω - mstDeleteEdge r e ω) ^ 2 ≤ S_top ω ^ 2))).trans_eq
      (by simp [add_mul] : (∑ _v : Fin n, S_top ω ^ 2) + ∑ _e : Edge n, S_top ω ^ 2 =
        ((n : ℝ) + (Fintype.card (Edge n) : ℝ)) * S_top ω ^ 2)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hn1_r, he_card]) (sq_nonneg _))

private lemma mstDiffSum_le_bridgelessMaj_sq {n : ℕ} (hn6 : 6 ≤ n) {S : Type} {r : S → S → ℝ}
    (hr_pos : ∀ x y, 0 < r x y) {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e)
    (hdeg : ∀ w : Fin n, 5 ≤ (randomGraph ω).degree w)
    (hconn : ∀ B : Finset (Fin n), B.card ≤ 4 → (graphRemove (randomGraph ω) B).Connected) :
    mstDiffSum r ω ≤ 2 * (n : ℝ) ^ 2 * bridgelessMaj r ω ^ 2 := by
  have hr_nn : ∀ x y, 0 ≤ r x y := fun x y ↦ (hr_pos x y).le
  have hc_nn := edgeCostFn_nonneg hr_nn hW; have hm_nn := mstCost_nonneg hr_nn hW
  obtain ⟨⟨hGc, hGb⟩, hGv, hGe⟩ := connected_and_bridgeless_of_four_conn hn6 hdeg hconn
  have hm_ub : mstCost r ω ≤ bridgelessMaj r ω := by
    rw [mstCost_def]; simpa [Function.Embedding.refl_apply, Sym2.map_id'] using
      minSpanningTreeCost_le_bridgelessMaj (Function.Embedding.refl (Fin n)) hGc hGb hW hr_nn
  have hv_sq : ∀ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2 ≤
      bridgelessMaj r ω ^ 2 := fun v ↦ by
    have hv_nn : 0 ≤ mstDeleteVertex r v ω := minSpanningTreeCost_nonneg fun _ ↦ hc_nn _
    have hv_ub : mstDeleteVertex r v ω ≤ bridgelessMaj r ω :=
      minSpanningTreeCost_le_bridgelessMaj (Function.Embedding.subtype _) (hGv v).1 (hGv v).2 hW
        hr_nn
    nlinarith only [hm_nn, hm_ub, hv_nn, hv_ub, sq_nonneg (mstCost r ω - mstDeleteVertex r v ω)]
  have he_sq : ∀ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2 ≤
      bridgelessMaj r ω ^ 2 := fun e ↦ by
    rw [mstDeleteEdge_eq]
    have he_nn : 0 ≤ minSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (edgeCostFn r ω) :=
      minSpanningTreeCost_nonneg hc_nn
    have he_ub : minSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (edgeCostFn r ω) ≤
        bridgelessMaj r ω := by
      simpa [Function.Embedding.refl_apply, Sym2.map_id'] using
        minSpanningTreeCost_le_bridgelessMaj (Function.Embedding.refl (Fin n))
          (hGe e).1 (hGe e).2 hW hr_nn
    nlinarith only [hm_nn, hm_ub, he_nn, he_ub, sq_nonneg
      (mstCost r ω - minSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (edgeCostFn r ω))]
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he_card : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edge]; exact_mod_cast Nat.choose_le_pow n 2
  dsimp [mstDiffSum]; refine ((add_le_add (Finset.sum_le_sum fun v _ ↦ hv_sq v)
    (Finset.sum_le_sum fun e _ ↦ he_sq e)).trans_eq
    (by simp [add_mul] : (∑ _v : Fin n, bridgelessMaj r ω ^ 2) +
      ∑ _e : Edge n, bridgelessMaj r ω ^ 2 =
      ((n : ℝ) + (Fintype.card (Edge n) : ℝ)) * bridgelessMaj r ω ^ 2)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hn1_r, he_card]) (sq_nonneg _))

private lemma one_le_degree_of_connected {n : ℕ} (hn2 : 2 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.Connected) (v : Fin n) : 1 ≤ T.degree v := by
  let w : Fin n := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hw : w ≠ v := by
    dsimp [w]; split_ifs with hv
    · intro h; have : (1 : ℕ) = v.1 := congrArg Fin.val h; omega
    · intro h; exact hv (congrArg Fin.val h).symm
  obtain ⟨u, hu⟩ := (hT.preconnected v w).nonempty_neighborSet_left hw.symm
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hu⟩

private lemma connected_deleteEdge_of_remove_pair {n : ℕ} (hn6 : 6 ≤ n) {H : SimpleGraph (Fin n)}
    (e : Edge n) (hconn_e : (graphRemove H e.1.toFinset).Connected) (hdeg_e : ∀ x : Fin n,
      1 ≤ ((H.neighborSet x \ (e.1.toFinset : Set (Fin n))).ncard : ℝ)) :
    (H.deleteEdges {e.1}).Connected := by
  classical
  have hB : (∅ : Finset (Fin n)) ∪ ({e.1} : Finset _).biUnion Sym2.toFinset = e.1.toFinset :=
    by simp
  have hc := connected_induce_deleteEdges (G := H) ∅ {e.1}
    (by rw [hB]; exact (card_toFinset_sym2_le e.1).trans_lt (by omega)) (by rwa [hB]) fun x ↦ by
      have h1 : 1 ≤ (H.neighborSet x \ (e.1.toFinset : Set (Fin n))).ncard := by
        exact_mod_cast hdeg_e x
      rw [degRemove_def]
      rwa [← coe_neighborFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset, ← hB] at h1
  exact (Iso.connected_iff ⟨⟨Subtype.val, fun u ↦ ⟨u, Finset.notMem_empty u⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩).mp (by simpa using hc)

private lemma mstDiffSum_le_on_good_and_light {n : ℕ} (hn6 : 6 ≤ n) {S : Type}
    {a₀ b₀ p K φ₀ : ℝ} (hb₀ : 0 < b₀) (hp0 : 0 < p) (hnp1 : 1 ≤ (n : ℝ) * p)
    (hK1 : 1 ≤ K) (hφ₀ : 0 ≤ φ₀) {r : S → S → ℝ} (hr_pos : ∀ x y, 0 < r x y)
    (hr_symm : ∀ x y, r x y = r y x) {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e)
    (hdeg_G : ω ∈ eventDeg ∅ a₀ (2 * b₀) p) (hGc : (randomGraph ω).Connected)
    (hGvc : ∀ v : Fin n, ((randomGraph ω).induce {u : Fin n | u ≠ v}).Connected)
    (hlight : ∀ B : Finset (Fin n), B.card ≤ 2 →
      (graphRemove (lightSubgraph r K (2 * φ₀) ω) B).Connected ∧
        ∀ w : Fin n, 1 ≤
          (((lightSubgraph r K (2 * φ₀) ω).neighborSet w \ (B : Set (Fin n))).ncard : ℝ)) :
    mstDiffSum r ω ≤ (32 * K ^ 2 * b₀ + 4 * K ^ 2) * (n : ℝ) ^ 2 * p * φ₀ ^ 2 := by
  classical
  have ⟨hn2, hn_pos⟩ : 2 ≤ n ∧ (0 : ℝ) < n := ⟨by omega, by exact_mod_cast (by omega : 0 < n)⟩
  let G := randomGraph ω; let H := lightSubgraph r K (2 * φ₀) ω
  have hHG : H ≤ G := lightSubgraph_le_randomGraph r K (2 * φ₀) ω
  have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
  have hM0 : 0 ≤ 2 * K * φ₀ := by positivity
  have hHM : ∀ e' ∈ H.edgeFinset, edgeCostFn r ω e' ≤ 2 * K * φ₀ := fun e' he' ↦
    (edgeCostFn_le_of_mem_lightSubgraph hr_pos hr_symm
      (zero_le_one.trans hK1) (by positivity) he').trans_eq (by ring)
  obtain ⟨T, hTG, hT, hT_min⟩ := exists_isTree_edgeCost_eq_minSpanningTreeCost hGc (edgeCostFn r ω)
  have hT_card_le : (T.edgeFinset.card : ℝ) ≤ n := by
    have hc := hT.card_edgeFinset; rw [Fintype.card_fin] at hc; exact_mod_cast (by omega : _ ≤ n)
  have hvert_sum : ∑ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2 ≤
      32 * K ^ 2 * b₀ * (n : ℝ) ^ 2 * p * φ₀ ^ 2 := by
    have hv_each : ∀ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2 ≤
        16 * K ^ 2 * b₀ * (n : ℝ) * p * φ₀ ^ 2 * (T.degree v : ℝ) := fun v ↦ by
      have h1_deg : (1 : ℝ) ≤ T.degree v := by
        exact_mod_cast one_le_degree_of_connected hn2 hT.connected v
      have h0_nb : 1 ≤ H.degree v := by
        have h1 : (1 : ℝ) ≤
            (((H.neighborSet v \ ((∅ : Finset (Fin n)) : Set (Fin n)))).ncard : ℝ) :=
          (hlight ∅ (by simp)).2 v
        rw [Finset.coe_empty, Set.sdiff_empty, ← coe_neighborFinset, Set.ncard_coe_finset,
          card_neighborFinset_eq_degree] at h1
        exact_mod_cast h1
      rw [← card_neighborFinset_eq_degree] at h0_nb
      obtain ⟨u, hu⟩ := Finset.card_pos.mp h0_nb
      have hadjH : H.Adj v u := (H.mem_neighborFinset v u).mp hu
      have h_ub1 : mstCost r ω ≤ mstDeleteVertex r v ω + 2 * K * φ₀ := by
        rw [mstCost_def]; exact minSpanningTreeCost_le_induce_ne_add
          (hGvc v) ⟨u, hadjH.ne', hHG hadjH, hHM _ (mem_edgeFinset.mpr hadjH)⟩
      have hHv_conn : (H.induce {u : Fin n | u ≠ v}).Connected :=
        (Iso.connected_iff ⟨⟨fun x ↦ ⟨x.1, Finset.notMem_singleton.mp x.2⟩,
          fun x ↦ ⟨x.1, Finset.notMem_singleton.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          by rw [graphRemove_def]; exact Iff.rfl⟩).mp (hlight {v} (by simp)).1
      have h_ub2 : mstDeleteVertex r v ω ≤ mstCost r ω + (T.degree v : ℝ) * (2 * K * φ₀) := by
        rw [mstCost_def]; exact minSpanningTreeCost_induce_ne_le_add hTG hT hT_min hHG hHv_conn
          hc_nn hM0 hHM
      have habs : |mstCost r ω - mstDeleteVertex r v ω| ≤ (T.degree v : ℝ) * (2 * K * φ₀) :=
        abs_sub_le_iff.mpr ⟨by nlinarith only [h_ub1, h1_deg, hM0], by linarith only [h_ub2]⟩
      have hdeg_T : (T.degree v : ℝ) ≤ 4 * b₀ * (n : ℝ) * p := by
        have hle_G : (T.degree v : ℝ) ≤ (G.degree v : ℝ) := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          exact_mod_cast Finset.card_le_card fun x hx ↦
            (G.mem_neighborFinset v x).mpr (hTG ((T.mem_neighborFinset v x).mp hx))
        rw [eventDeg_def, Set.mem_ofPred_eq] at hdeg_G; linarith only [hle_G, (hdeg_G v).2]
      calc (mstCost r ω - mstDeleteVertex r v ω) ^ 2
          = |mstCost r ω - mstDeleteVertex r v ω| ^ 2 := (sq_abs _).symm
        _ ≤ ((T.degree v : ℝ) * (2 * K * φ₀)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 4 * K ^ 2 * φ₀ ^ 2 * ((T.degree v : ℝ) * (T.degree v : ℝ)) := by ring
        _ ≤ 4 * K ^ 2 * φ₀ ^ 2 * (4 * b₀ * (n : ℝ) * p * (T.degree v : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdeg_T (Nat.cast_nonneg _)) (by positivity)
        _ = 16 * K ^ 2 * b₀ * (n : ℝ) * p * φ₀ ^ 2 * (T.degree v : ℝ) := by ring
    have hshake : ∑ v : Fin n, (T.degree v : ℝ) ≤ 2 * (n : ℝ) := by
      have hs : ∑ v : Fin n, (T.degree v : ℝ) = 2 * (T.edgeFinset.card : ℝ) := by
        exact_mod_cast sum_degrees_eq_twice_card_edges T
      linarith only [hs, hT_card_le]
    calc ∑ v : Fin n, (mstCost r ω - mstDeleteVertex r v ω) ^ 2
        ≤ 16 * K ^ 2 * b₀ * (n : ℝ) * p * φ₀ ^ 2 * ∑ v : Fin n, (T.degree v : ℝ) :=
          (Finset.sum_le_sum fun v _ ↦ hv_each v).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ 32 * K ^ 2 * b₀ * (n : ℝ) ^ 2 * p * φ₀ ^ 2 :=
          (mul_le_mul_of_nonneg_left hshake (by positivity)).trans_eq (by ring)
  have hedge_sum : ∑ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2 ≤
      4 * K ^ 2 * (n : ℝ) ^ 2 * p * φ₀ ^ 2 := by
    have he_each : ∀ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2 ≤
        if e.1 ∈ T.edgeFinset then (2 * K * φ₀) ^ 2 else 0 := fun e ↦ by
      rw [mstCost_def, mstDeleteEdge_eq]
      have hHe_conn : (H.deleteEdges {e.1}).Connected := connected_deleteEdge_of_remove_pair hn6 e
        (hlight e.1.toFinset (card_toFinset_sym2_le e.1)).1
        (hlight e.1.toFinset (card_toFinset_sym2_le e.1)).2
      have hHe_le : H.deleteEdges {e.1} ≤ G.deleteEdges {e.1} := SimpleGraph.deleteEdges_mono hHG
      have hlo := minSpanningTreeCost_le_deleteEdges (hHe_conn.mono hHe_le) (edgeCostFn r ω)
      have hup := minSpanningTreeCost_deleteEdges_sub_le hTG hT hT_min hHe_le hHe_conn hc_nn
        (M := 2 * K * φ₀) fun e' he' ↦ hHM e' (edgeFinset_mono (SimpleGraph.deleteEdges_le _) he')
      rw [← neg_sub, neg_sq]
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hlo) hup 2
      split_ifs at hsq ⊢ <;> simpa using hsq
    have hcard_F : ((Finset.univ.filter (fun e : Edge n ↦ e.1 ∈ T.edgeFinset)).card : ℝ) ≤ n := by
      have h2 := congrArg Finset.card (edgeFinset_eq_map_filter T); rw [Finset.card_map] at h2
      exact (by exact_mod_cast h2.symm : _ = (T.edgeFinset.card : ℝ)).trans_le hT_card_le
    calc ∑ e : Edge n, (mstCost r ω - mstDeleteEdge r e ω) ^ 2
        ≤ ∑ e : Edge n, (if e.1 ∈ T.edgeFinset then (2 * K * φ₀) ^ 2 else 0) :=
          Finset.sum_le_sum fun e _ ↦ he_each e
      _ = ((Finset.univ.filter (fun e : Edge n ↦ e.1 ∈ T.edgeFinset)).card : ℝ) *
            (2 * K * φ₀) ^ 2 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (4 * K ^ 2 * φ₀ ^ 2) :=
          (mul_le_mul_of_nonneg_right hcard_F (sq_nonneg _)).trans_eq (by ring)
      _ ≤ 4 * K ^ 2 * (n : ℝ) ^ 2 * p * φ₀ ^ 2 :=
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn_pos.le hnp1)
            (by positivity)).trans_eq (by ring)
  dsimp [mstDiffSum]; linarith only [hvert_sum, hedge_sum]

private lemma setIntegral_stateEvent_eq {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) {E : Set (GraphConfig n S)}
    (hE_meas : MeasurableSet E)
    (hE_state : ∀ ω₁ ω₂ : GraphConfig n S, edgeState ω₁ = edgeState ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E))
    {g : (Fin n → S) × (Edge n → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω in E, g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) =
      (graphMeasure μX μW pEdge).real E *
        ∫ ω, g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) := by
  classical
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have ⟨s₀⟩ : Nonempty S := by
    by_contra! h; exact zero_ne_one ((by rw [Set.univ_eq_empty_iff.mpr h, measure_empty] :
      μX Set.univ = 0).symm.trans measure_univ)
  let mkCfg : (Edge n → Bool) → GraphConfig n S :=
    fun s ↦ (splitConfig n S).symm (s, (fun _ ↦ s₀, fun _ ↦ 0))
  let f_s : (Edge n → Bool) → ℝ := fun s ↦ if mkCfg s ∈ E then 1 else 0
  have hfs : ∀ ω : GraphConfig n S, f_s (edgeState ω) = E.indicator 1 ω := fun ω ↦ by
    have hmk : ω ∈ E ↔ mkCfg (edgeState ω) ∈ E := hE_state ω _ <| by
      have h := splitConfig_apply (mkCfg (edgeState ω))
      rw [MeasurableEquiv.apply_symm_apply] at h; exact (Prod.ext_iff.mp h).1
    dsimp [f_s]; simp only [← hmk]; by_cases hω : ω ∈ E <;> simp [hω]
  have heq : E.indicator (fun ω ↦ g (vertexMark ω, edgeWeight ω)) =
      fun ω ↦ f_s (edgeState ω) * g (vertexMark ω, edgeWeight ω) := by
    ext ω; rw [hfs ω]; by_cases hω : ω ∈ E <;> simp [hω]
  rw [← integral_indicator hE_meas, heq,
    (indepFun_edgeState_mark_weight μX μW hp).integral_fun_comp_mul_comp
      (measurable_fst.comp (splitConfig n S).measurable).aemeasurable
      (measurable_snd.comp (splitConfig n S).measurable).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable hg.aestronglyMeasurable,
    funext hfs, integral_indicator_one hE_meas]

private def costPair {n : ℕ} {S : Type} [MeasurableSpace S] (r : S → S → ℝ) (e : Edge n)
    (xw : (Fin n → S) × (Edge n → ℝ)) : ℝ :=
  edgeCostFn r ((splitConfig n S).symm (fun _ ↦ false, xw)) e.1
private lemma measurable_costPair {n : ℕ} {S : Type} [MeasurableSpace S] {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (e : Edge n) : Measurable (costPair r e) :=
  (measurable_edgeCostFn hr_meas e.1).comp
    ((splitConfig n S).symm.measurable.comp (measurable_const.prodMk measurable_id))
private lemma costPair_apply {n : ℕ} {S : Type} [MeasurableSpace S] {r : S → S → ℝ}
    (hr_symm : ∀ x y, r x y = r y x) (e : Edge n) (ω : GraphConfig n S) :
    costPair r e (vertexMark ω, edgeWeight ω) = edgeCostFn r ω e.1 := by
  let ω' := (splitConfig n S).symm (fun _ ↦ false, (vertexMark ω, edgeWeight ω))
  have h := splitConfig_apply ω'; rw [MeasurableEquiv.apply_symm_apply] at h
  have hx : vertexMark ω' = vertexMark ω := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm
  have hw : edgeWeight ω' = edgeWeight ω := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2.symm
  obtain ⟨z, hz⟩ := e; refine Sym2.ind (fun u v hz ↦ ?_) z hz
  have huv := Sym2.mk_isDiag_iff.not.mp hz
  dsimp [costPair]; rw [edgeCostFn_mk hr_symm ω' huv, edgeCostFn_mk hr_symm ω huv, hx, hw]

private lemma nat_pow_mul_exp_neg_le_one (k : ℕ) {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ M > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 0 < p → M * Real.log n / n ≤ p →
      c * (n : ℝ) ^ k * Real.exp (-D * (n : ℝ) * p) ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := ((k : ℝ) + Real.log (c + 1) / Real.log 2 + 1) / D
  have hM : 0 < M := div_pos (add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg k)
    (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)) zero_lt_one) hD
  refine ⟨M, hM, fun {n} hn2 {p} _ hp_lb ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hnp : M * Real.log n ≤ (n : ℝ) * p := ((div_le_iff₀ hn_pos).mp hp_lb).trans_eq (mul_comm _ _)
  have hDnp : ((k : ℝ) + Real.log (c + 1) / Real.log 2 + 1) * Real.log n ≤ D * (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hnp hD.le
    dsimp [M] at this; rw [← mul_assoc, mul_div_cancel₀ _ hD.ne'] at this; linarith only [this]
  have hc_log : Real.log c ≤ (Real.log (c + 1) / Real.log 2) * Real.log n :=
    (Real.log_le_log hc (by linarith)).trans ((div_mul_cancel₀ (Real.log (c + 1))
      hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog_ge2
        (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)))
  rw [← Real.exp_log hc, show (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log n) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm],
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith only [hDnp, hc_log, hlog2.le.trans hlog_ge2])

private def goodGraph4Event {n : ℕ} {S : Type} (a₀ b₀ p : ℝ) : Set (GraphConfig n S) :=
  eventDeg ∅ a₀ (2 * b₀) p ∩ ⋂ B ∈ Finset.univ.powerset.filter (fun B ↦ B.card ≤ 4), eventConn B
private lemma measurableSet_goodGraph4Event {n : ℕ} {S : Type} [MeasurableSpace S] (a₀ b₀ p : ℝ) :
    MeasurableSet (goodGraph4Event (n := n) (S := S) a₀ b₀ p) :=
  (measurableSet_eventDeg ∅ a₀ (2 * b₀) p).inter
    (Finset.measurableSet_biInter _ fun B _ ↦ measurableSet_eventConn B)

private lemma goodGraph4Event_congr_edgeState {n : ℕ} {S : Type} (a₀ b₀ p : ℝ)
    {ω₁ ω₂ : GraphConfig n S} (h : edgeState ω₁ = edgeState ω₂) :
    ω₁ ∈ goodGraph4Event a₀ b₀ p ↔ ω₂ ∈ goodGraph4Event a₀ b₀ p := by
  have hG : randomGraph ω₁ = randomGraph ω₂ := by ext u v; simp [randomGraph_adj, h]
  have hd : ∀ ω : GraphConfig n S, ω ∈ eventDeg ∅ a₀ (2 * b₀) p ↔ ∀ v : Fin n,
      (3 * a₀ * (n : ℝ) * p) / 4 ≤
        (((randomGraph ω).neighborSet v \ ↑(∅ : Finset (Fin n))).ncard : ℝ) ∧
        (((randomGraph ω).neighborSet v).ncard : ℝ) ≤ 2 * (2 * b₀) * (n : ℝ) * p := fun ω ↦ by
    rw [eventDeg_def]; simp only [Set.mem_ofPred_eq]; refine forall_congr' fun v ↦ ?_
    rw [degRemove_def, ← Set.ncard_coe_finset, Finset.coe_sdiff, coe_neighborFinset,
      ← (randomGraph ω).ncard_neighborSet v]
  simp only [goodGraph4Event, Set.mem_inter_iff, Set.mem_iInter, hd, eventConn_def,
    Set.mem_ofPred_eq, hG]

private lemma prob_compl_goodGraph4Event_le {n : ℕ} (hn1 : 1 ≤ n) {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {a₀ b₀ p D_deg : ℝ} (hp0 : 0 < p) {pEdge : Edge n → ℝ}
    (hpIcc : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    (hdeg_p : (graphMeasure μX μW pEdge).real (eventDeg ∅ a₀ (2 * b₀) p) ≥
      1 - Real.exp (-D_deg * (n : ℝ) * p))
    (hconn_p : ∀ B : Finset (Fin n), B.card ≤ 4 →
      (graphMeasure μX μW pEdge).real (eventConn B) ≥ 1 - Real.exp (-(a₀ * (n : ℝ) * p) / 4)) :
    (graphMeasure μX μW pEdge).real (goodGraph4Event a₀ b₀ p)ᶜ ≤
      6 * (n : ℝ) ^ 4 * Real.exp (-min D_deg (a₀ / 4) * (n : ℝ) * p) := by
  let P := graphMeasure μX μW pEdge; let D_min := min D_deg (a₀ / 4)
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpIcc
  let B_4 := (Finset.univ : Finset (Fin n)).powerset.filter fun B ↦ B.card ≤ 4
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdeg_c : P.real (eventDeg (S := S) ∅ a₀ (2 * b₀) p)ᶜ ≤
      Real.exp (-D_min * (n : ℝ) * p) := by
    have hs_d := measureReal_add_measureReal_compl
      (measurableSet_eventDeg (S := S) ∅ a₀ (2 * b₀) p) (μ := P)
    rw [probReal_univ (μ := P)] at hs_d
    have hexp := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right (min_le_left D_deg (a₀ / 4)) (mul_nonneg hn_pos.le hp0.le)
      linarith only [this] : -D_deg * (n : ℝ) * p ≤ -D_min * (n : ℝ) * p)
    linarith only [hdeg_p, hs_d, hexp]
  have hconn_c : ∀ B ∈ B_4, P.real (eventConn (S := S) B)ᶜ ≤
      Real.exp (-D_min * (n : ℝ) * p) := fun B hB4 ↦ by
    have hcp := hconn_p B (Finset.mem_filter.mp hB4).2
    have hs_c := measureReal_add_measureReal_compl (measurableSet_eventConn (S := S) B) (μ := P)
    rw [probReal_univ (μ := P)] at hs_c
    have hexp := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right (min_le_right D_deg (a₀ / 4)) (mul_nonneg hn_pos.le hp0.le)
      linarith only [this] : -(a₀ * (n : ℝ) * p) / 4 ≤ -D_min * (n : ℝ) * p)
    linarith only [hcp, hs_c, hexp]
  have hcov : (goodGraph4Event (S := S) a₀ b₀ p)ᶜ =
      (eventDeg ∅ a₀ (2 * b₀) p)ᶜ ∪ ⋃ B ∈ B_4, (eventConn B)ᶜ := by
    ext ω; simp [goodGraph4Event, B_4]
  rw [hcov]; refine ((measureReal_union_le _ _).trans (add_le_add hdeg_c
    ((measureReal_biUnion_finset_le B_4 _).trans ((Finset.sum_le_sum hconn_c).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))))).trans ?_
  have hc4 := card_powerset_filter_le hn1 4; push_cast at hc4
  have h1n4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hn1)
  nlinarith only [hc4, h1n4, Real.exp_pos (-D_min * (n : ℝ) * p)]

end DeletionSurgery

/-! ### 2. Condition-`(I)` Upper Bounds and Weak Two-Sided MST Theorem -/

section MainTheorems

/-- Under `UniformEdgeProb pEdge a₀ b₀ γ₀ p` and Condition `(I)` (`∫ |w| ^ s ∂μW ≤ B` for `s ≥ 2`
and `∫ (r x y) ^ 2 ∂μX ≤ B` for all `x`), there exist constants `lam > 0`, `M > 2 * lam`, and `N₀`
depending only on `(a₀, b₀, γ₀, B, s, γ)` such that for `n ≥ N₀` and `p ≥ M * log n / n`, with
`φ_n = invCdf μW (lam * log n / (n * p))`:
1. `randomGraph` is connected and `mstCost r ≤ lam * n * φ_n` with probability at least
   `1 - 1 / n ^ (1 + γ)`,
2. `∫ ω, mstCost r ω ∂P ≤ lam * n * φ_n + 1 / n ^ (1 + γ)`, and
3. `variance (mstCost r) P ≤ lam * n ^ 2 * p * φ_n ^ 2 + 1 / n ^ (1 + γ)`. -/
theorem mst_upper_and_var_of_cond_I {a₀ b₀ γ₀ B s γ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hB : 0 < B) (hs : 2 ≤ s) (hγ : 0 < γ) :
    ∃ lam > 0, ∃ M > 2 * lam, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → M * Real.log n / n ≤ p →
        ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
          (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Set.Iic 0) = 0 →
          Integrable (fun w : ℝ ↦ |w| ^ s) μW → ∫ w : ℝ, |w| ^ s ∂μW ≤ B →
        ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
          (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
          (∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B) →
          (graphMeasure μX μW pEdge).real (eventConn ∅ ∩ {ω | mstCost r ω ≤
              lam * (n : ℝ) * invCdf μW (lam * Real.log n / ((n : ℝ) * p))}) ≥
              1 - 1 / (n : ℝ) ^ (1 + γ) ∧
            ∫ ω, mstCost r ω ∂graphMeasure μX μW pEdge ≤
              lam * (n : ℝ) * invCdf μW (lam * Real.log n / ((n : ℝ) * p)) +
                1 / (n : ℝ) ^ (1 + γ) ∧
            ProbabilityTheory.variance (mstCost r) (graphMeasure μX μW pEdge) ≤
              lam * (n : ℝ) ^ 2 * p *
                (invCdf μW (lam * Real.log n / ((n : ℝ) * p))) ^ 2 + 1 / (n : ℝ) ^ (1 + γ) := by
  let β : ℝ := 28 + 2 * γ; have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨lam₀, hlam₀_ge, K, hK1, M_light, hM_light, N_light, hlight_prob⟩ :=
    lightSubgraph_connected_and_deg ha₀ hb₀ hγ₀0 hγ₀1 hB β hβ
  have ⟨hlam₀, hK_pos⟩ : 0 < lam₀ ∧ 0 < K :=
    ⟨(div_pos (by norm_num) ha₀).trans_le hlam₀_ge, zero_lt_one.trans_le hK1⟩
  obtain ⟨M_deg, hM_deg, D_deg, hD_deg, N_deg, hdeg_joint⟩ :=
    lemma_deg_b_joint ha₀ hb₀ hγ₀0 hγ₀1 4
  let D_min : ℝ := min D_deg (a₀ / 4); have hD_min : 0 < D_min := lt_min hD_deg (by positivity)
  let k_exp : ℕ := Nat.ceil γ + 12
  obtain ⟨M_exp, hM_exp, hexp_kill⟩ :=
    nat_pow_mul_exp_neg_le_one k_exp hD_min (by positivity : 0 < 36 * (B * (1 + B)))
  let C_var : ℝ := 32 * K ^ 2 * b₀ + 4 * K ^ 2; have hC_var_pos : 0 < C_var := by positivity
  let lam : ℝ := lam₀ + 2 * K + C_var; have hlam : 0 < lam := by positivity
  let a8 : ℝ := 8 / a₀; have h8a_pos : 0 < a8 := by positivity
  let M : ℝ := 2 * lam + 1 + M_light + M_deg + M_exp + a8
  have hM_light_pos : 0 < M_light := (mul_pos two_pos hlam₀).trans hM_light
  have hM_pos : 0 < M := by positivity
  have hM_gt : 2 * lam < M := by dsimp [M]; linarith only [hM_light_pos, hM_deg, hM_exp, h8a_pos]
  let cB : ℕ := Nat.ceil (15 * (B * (1 + B)) + 2); let N₀ : ℕ := 16 + N_light + N_deg + cB
  refine ⟨lam, hlam, M, hM_gt, N₀, fun {n} hn {p pEdge} hconn hp_lb
    {S} _ μX _ μW _ hW_pos hW_int hW_mom {r} hr_meas hr_pos hr_symm hr_int2 ↦ ?_⟩
  classical
  rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, _, hp0, hp1, hpIoo, _⟩
  have hpIcc : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ Set.Ioo_subset_Icc_self (hpIoo e)
  let P := graphMeasure μX μW pEdge
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  have ⟨hn16, hn_light, hn_deg, hn_cB⟩ : 16 ≤ n ∧ N_light ≤ n ∧ N_deg ≤ n ∧ cB ≤ n := by
    dsimp [N₀] at hn; omega
  have ⟨hn1, hn2, hn6⟩ : 1 ≤ n ∧ 2 ≤ n ∧ 6 ≤ n := by omega
  have ⟨hn_pos, hn1_r, hn16_r⟩ : (0 : ℝ) < n ∧ (1 : ℝ) ≤ n ∧ (16 : ℝ) ≤ n :=
    ⟨by exact_mod_cast hn1, by exact_mod_cast hn1, by exact_mod_cast hn16⟩
  have hlogn_ge1 : 1 ≤ Real.log n := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [hn16_r, Real.exp_one_lt_d9]))
  have hlogn_pos : 0 < Real.log n := zero_lt_one.trans_le hlogn_ge1
  have hnp_lb : M * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have h1_le_M : 1 ≤ M := by dsimp [M]; linarith only [hlam, hM_light_pos, hM_deg, hM_exp, h8a_pos]
  have hnp1 : 1 ≤ (n : ℝ) * p :=
    (h1_le_M.trans (le_mul_of_one_le_right hM_pos.le hlogn_ge1)).trans hnp_lb
  have hanp8 : 8 ≤ a₀ * (n : ℝ) * p := by
    have h8M : 8 / a₀ ≤ M := by dsimp [M, a8]; linarith only [hlam, hM_light_pos, hM_deg, hM_exp]
    have h := (div_le_iff₀ ha₀).mp
      ((h8M.trans (le_mul_of_one_le_right hM_pos.le hlogn_ge1)).trans hnp_lb)
    linarith only [h]
  have hp_of_le_M : ∀ {m : ℝ}, m ≤ M → m * Real.log n / n ≤ p := fun hm ↦
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hlogn_pos.le) hn_pos.le).trans hp_lb
  let φ₀ : ℝ := invCdf μW (lam₀ * Real.log n / ((n : ℝ) * p))
  let φ_n : ℝ := invCdf μW (lam * Real.log n / ((n : ℝ) * p))
  have hφ₀_nn : 0 ≤ φ₀ := invCdf_nonneg μW _; have h2lam_M : 2 * lam ≤ M := hM_gt.le
  have hz_lam_lt1 : lam * Real.log n / ((n : ℝ) * p) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith only [hnp_lb, h2lam_M, hlam, hlogn_pos])
  have hlam₀_lam : lam₀ ≤ lam := by dsimp [lam]; linarith only [hK_pos, hC_var_pos]
  have hφ₀_le : φ₀ ≤ φ_n := invCdf_mono_Iio_one μW
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam₀_lam hlogn_pos.le)
      (by positivity)).trans_lt hz_lam_lt1) hz_lam_lt1
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam₀_lam hlogn_pos.le) (by positivity))
  let H := lightSubgraph (n := n) r K (2 * φ₀)
  let E_light : Finset (Fin n) → Set (GraphConfig n S) := fun B_del ↦
    {ω | (graphRemove (H ω) B_del).Connected ∧
      ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤
        (((H ω).neighborSet v \ (B_del : Set (Fin n))).ncard : ℝ)}
  have hEl_meas : ∀ B_del, MeasurableSet (E_light B_del) := fun B_del ↦
    (MeasurableSet.of_discrete (s := {G | (graphRemove G B_del).Connected ∧
      ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤
        ((G.neighborSet v \ (B_del : Set (Fin n))).ncard : ℝ)})).preimage
      (measurable_lightSubgraph hr_meas K (2 * φ₀))
  have hM_light_le : M_light ≤ M := by dsimp [M]; linarith only [hlam, hM_deg, hM_exp, h8a_pos]
  have hEl_compl : ∀ B_del : Finset (Fin n), B_del.card ≤ 4 →
      P.real (E_light B_del)ᶜ ≤ 2 / (n : ℝ) ^ β := fun B_del hBd ↦ by
    have hge := hlight_prob hn_light hconn (hp_of_le_M hM_light_le) μX μW hW_pos
      hr_meas hr_symm hr_int2 B_del hBd
    have hs_c := measureReal_add_measureReal_compl (hEl_meas B_del) (μ := P)
    rw [probReal_univ (μ := P)] at hs_c; linarith only [hge, hs_c]
  have hlam_deg1 : 1 ≤ lam₀ * a₀ / 8 * Real.log n := by
    have h16 := (div_le_iff₀ ha₀).mp hlam₀_ge; nlinarith only [h16, hlogn_ge1]
  have hEl0_sub : E_light ∅ ⊆ eventConn ∅ ∩ {ω | mstCost r ω ≤ lam * (n : ℝ) * φ_n} := by
    rintro ω ⟨hH0_conn, _⟩
    have hHG : H ω ≤ randomGraph ω := lightSubgraph_le_randomGraph r K (2 * φ₀) ω
    refine ⟨?_, ?_⟩
    · rw [eventConn_def, Set.mem_ofPred_eq, graphRemove_def]; rw [graphRemove_def] at hH0_conn
      exact hH0_conn.mono fun _ _ h ↦ hHG h
    change mstCost r ω ≤ lam * (n : ℝ) * φ_n
    have hHc : (H ω).Connected := (Iso.connected_iff
      ⟨⟨fun v ↦ ⟨v, Finset.notMem_empty v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by rw [graphRemove_def]; exact Iff.rfl⟩).mpr hH0_conn
    obtain ⟨T_H, hTH, hTH_tree⟩ := hHc.exists_isTree_le
    let _ : DecidableRel T_H.Adj := Classical.decRel T_H.Adj
    have hTH_card : (T_H.edgeFinset.card : ℝ) ≤ n := by
      have hc := hTH_tree.card_edgeFinset; rw [Fintype.card_fin] at hc
      exact_mod_cast (by omega : T_H.edgeFinset.card ≤ n)
    have h2K_lam : 2 * K ≤ lam := by dsimp [lam]; linarith only [hlam₀, hC_var_pos]
    have hT_ub : edgeCost T_H (edgeCostFn r ω) ≤ (T_H.edgeFinset.card : ℝ) * (K * (2 * φ₀)) := by
      rw [edgeCost_def]
      exact (Finset.sum_le_sum fun e he ↦ edgeCostFn_le_of_mem_lightSubgraph hr_pos hr_symm
        hK_pos.le (mul_nonneg zero_le_two hφ₀_nn) (edgeFinset_mono hTH he)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [mstCost_def]
    exact (((minSpanningTreeCost_le_edgeCost_of_isTree (hHc.mono hHG) (hTH.trans hHG) hTH_tree
      _).trans hT_ub).trans (mul_le_mul_of_nonneg_right hTH_card (by positivity))).trans
      ((by ring : (n : ℝ) * (K * (2 * φ₀)) = (2 * K) * (n : ℝ) * φ₀).le.trans
        (mul_le_mul (mul_le_mul_of_nonneg_right h2K_lam hn_pos.le) hφ₀_le hφ₀_nn (by positivity)))
  have ⟨hrpow_1γ_pos, hrpow_β_pos⟩ : 0 < (n : ℝ) ^ (1 + γ) ∧ 0 < (n : ℝ) ^ β :=
    ⟨Real.rpow_pos_of_pos hn_pos _, Real.rpow_pos_of_pos hn_pos _⟩
  have hdev_up : P.real (eventConn ∅ ∩ {ω | mstCost r ω ≤ lam * (n : ℝ) * φ_n}) ≥
      1 - 1 / (n : ℝ) ^ (1 + γ) := by
    have h2_le : 2 / (n : ℝ) ^ β ≤ 1 / (n : ℝ) ^ (1 + γ) := by
      rw [div_le_div_iff₀ hrpow_β_pos hrpow_1γ_pos, one_mul]
      refine ((mul_le_mul_of_nonneg_right (by linarith only [hn16_r] : (2 : ℝ) ≤ n)
        hrpow_1γ_pos.le).trans_eq (show (n : ℝ) * (n : ℝ) ^ (1 + γ) = (n : ℝ) ^ (1 + (1 + γ)) by
          rw [Real.rpow_add hn_pos 1 (1 + γ), Real.rpow_one])).trans
        (Real.rpow_le_rpow_of_exponent_le hn1_r (by dsimp [β]; linarith only [hγ]))
    have hmeas_t : MeasurableSet (eventConn (n := n) (S := S) ∅ ∩
        {ω : GraphConfig n S | mstCost r ω ≤ lam * (n : ℝ) * φ_n}) :=
      (measurableSet_eventConn ∅).inter (measurableSet_Iic.preimage (measurable_mstCost hr_meas))
    have hc := (measureReal_mono (Set.compl_subset_compl.mpr hEl0_sub) (measure_ne_top P _)).trans
      ((hEl_compl ∅ (by simp)).trans h2_le)
    have hs_t := measureReal_add_measureReal_compl hmeas_t (μ := P)
    rw [probReal_univ (μ := P)] at hs_t; linarith only [hc, hs_t]
  obtain ⟨hW2_int, hW2⟩ := integrable_sq_of_rpow_ge_two hs hW_int hW_mom
  obtain ⟨hStop_lp, hStop_sq_le⟩ :=
    second_moment_sum_edgeCostFn_le μX μW hpIcc hr_meas hr_symm hB hW2_int hW2 hr_int2
  obtain ⟨hmst_lp, hdiff_int, hdiff_le_top, hvar_le_diff⟩ :=
    variance_mstCost_le_integral_mstDiffSum hn1 μX μW hW_pos hpIcc hr_meas hr_pos hr_symm hStop_lp
  let S_top : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1
  have ⟨hmst_int, hStop_int⟩ : Integrable (mstCost r) P ∧ Integrable S_top P :=
    ⟨hmst_lp.integrable one_le_two, hStop_lp.integrable one_le_two⟩
  have hae_w := ae_edgeWeight_nonneg μX μW hW_pos hpIcc
  let xB : ℝ := B * (1 + B); have hxB_pos : 0 < xB := by positivity
  have hn_ge_xB : 15 * xB + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_cB)
  have hexp_up : ∫ ω, mstCost r ω ∂P ≤ lam * (n : ℝ) * φ_n + 1 / (n : ℝ) ^ (1 + γ) := by
    rw [← integral_add_compl (hEl_meas ∅) hmst_int]
    have h1 : ∫ ω in E_light ∅, mstCost r ω ∂P ≤ lam * (n : ℝ) * φ_n :=
      ((setIntegral_mono_on hmst_int.integrableOn
        (integrableOn_const (hs := measure_ne_top P _)) (hEl_meas ∅)
        fun ω hω ↦ (hEl0_sub hω).2).trans_eq (setIntegral_const _)).trans (by
        rw [smul_eq_mul]
        exact mul_le_of_le_one_left
          (mul_nonneg (mul_nonneg hlam.le hn_pos.le) (hφ₀_nn.trans hφ₀_le)) measureReal_le_one)
    have hle_S : ∫ ω in (E_light ∅)ᶜ, mstCost r ω ∂P ≤ ∫ ω in (E_light ∅)ᶜ, S_top ω ∂P :=
      integral_mono_ae hmst_int.restrict hStop_int.restrict (ae_restrict_of_ae
        (hae_w.mono fun ω hW ↦ mstCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW))
    have hcs := setIntegral_le_sqrt_of_sq_int hStop_int hStop_lp.integrable_sq
      (M_sq := (n : ℝ) ^ 4 * xB) (δ := 2 / (n : ℝ) ^ β) (by positivity) (by positivity)
      hStop_sq_le (hEl_meas ∅).compl (hEl_compl ∅ (by simp))
    refine add_le_add h1 (hle_S.trans (hcs.trans ?_))
    rw [← Real.sqrt_sq (one_div_nonneg.mpr hrpow_1γ_pos.le)]; refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 + γ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 + γ) * (2 : ℕ) = 2 + 2 * γ by push_cast; ring, mul_div_assoc',
      div_le_div_iff₀ hrpow_β_pos (Real.rpow_pos_of_pos hn_pos _), one_mul]
    have h2x_le : 2 * xB ≤ (n : ℝ) ^ 22 :=
      ((by nlinarith only [hxB_pos] : 2 * xB ≤ (15 * xB + 2) ^ 2).trans
        (pow_le_pow_left₀ (by positivity) hn_ge_xB 2)).trans
        (pow_le_pow_right₀ hn1_r (by decide : 2 ≤ 22))
    refine ((by ring : (n : ℝ) ^ 4 * xB * 2 * (n : ℝ) ^ (2 + 2 * γ) =
        (2 * xB) * ((n : ℝ) ^ 4 * (n : ℝ) ^ (2 + 2 * γ))).le.trans
      (mul_le_mul_of_nonneg_right h2x_le (by positivity))).trans_eq ?_
    rw [← mul_assoc, ← pow_add, show 22 + 4 = 26 by norm_num, ← Real.rpow_natCast (n : ℝ) 26,
      ← Real.rpow_add hn_pos]
    congr 1; dsimp [β]; linarith only []
  let E_graph : Set (GraphConfig n S) := goodGraph4Event a₀ b₀ p
  let B_2 := (Finset.univ : Finset (Fin n)).powerset.filter fun B ↦ B.card ≤ 2
  let E_light_all : Set (GraphConfig n S) := ⋂ B ∈ B_2, E_light B
  have hEg_meas : MeasurableSet E_graph := measurableSet_goodGraph4Event a₀ b₀ p
  have hEla_meas : MeasurableSet E_light_all :=
    Finset.measurableSet_biInter B_2 fun B _ ↦ hEl_meas B
  have hEg_compl : P.real E_graphᶜ ≤ 6 * (n : ℝ) ^ 4 * Real.exp (-D_min * (n : ℝ) * p) := by
    have hp_deg := hp_of_le_M (m := M_deg)
      (by dsimp [M]; linarith only [hlam, hM_light_pos, hM_exp, h8a_pos])
    exact prob_compl_goodGraph4Event_le hn1 μX μW hp0 hpIcc
      (hdeg_joint hn_deg ⟨hp0, hp1⟩ hp_deg hconn ∅ (by simp) μX μW).1
      fun B hBc ↦ (hdeg_joint hn_deg ⟨hp0, hp1⟩ hp_deg hconn B hBc μX μW).2
  have hEla_compl : P.real E_light_allᶜ ≤ 6 * (n : ℝ) ^ 2 / (n : ℝ) ^ β := by
    have hcov : E_light_allᶜ = ⋃ B ∈ B_2, (E_light B)ᶜ := by ext ω; simp [E_light_all]
    rw [hcov]; refine ((measureReal_biUnion_finset_le B_2 _).trans
      ((Finset.sum_le_sum fun B hB2 ↦ hEl_compl B
        ((Finset.mem_filter.mp hB2).2.trans (by decide))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
    have hc2 := card_powerset_filter_le hn1 2; push_cast at hc2
    exact (mul_le_mul_of_nonneg_right hc2 (by positivity)).trans_eq (by ring)
  have hI_bad1 : ∫ ω in E_graphᶜ, mstDiffSum r ω ∂P ≤ (1 / 3) / (n : ℝ) ^ (1 + γ) := by
    have h1 : ∫ ω in E_graphᶜ, mstDiffSum r ω ∂P ≤
        2 * (n : ℝ) ^ 2 * (P.real E_graphᶜ * ∫ ω, S_top ω ^ 2 ∂P) := by
      refine (integral_mono_ae hdiff_int.restrict
        (hStop_lp.integrable_sq.const_mul (2 * (n : ℝ) ^ 2)).restrict
        (ae_restrict_of_ae hdiff_le_top)).trans_eq ?_
      rw [integral_const_mul]; congr 1
      have hg_eq : (fun ω : GraphConfig n S ↦
          (∑ e : Edge n, costPair r e (vertexMark ω, edgeWeight ω)) ^ 2) = fun ω ↦ S_top ω ^ 2 :=
        funext fun ω ↦ congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ ↦ costPair_apply hr_symm e ω)
      rw [← hg_eq]; exact setIntegral_stateEvent_eq μX μW hpIcc hEg_meas.compl
        (fun ω₁ ω₂ h ↦ not_congr (goodGraph4Event_congr_edgeState a₀ b₀ p h))
        ((Finset.measurable_sum Finset.univ fun e _ ↦ measurable_costPair hr_meas e).pow_const 2)
    have h2 : 2 * (n : ℝ) ^ 2 * (P.real E_graphᶜ * ∫ ω, S_top ω ^ 2 ∂P) ≤
        12 * xB * (n : ℝ) ^ 10 * Real.exp (-D_min * (n : ℝ) * p) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hEg_compl hStop_sq_le
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) (by positivity)).trans_eq
        (by dsimp [xB]; ring)
    have hM_exp_le : M_exp ≤ M := by dsimp [M]; linarith only [hlam, hM_light_pos, hM_deg, h8a_pos]
    have hkill := hexp_kill hn2 hp0 (hp_of_le_M hM_exp_le)
    have hrpow_le : (n : ℝ) ^ 10 * (n : ℝ) ^ (1 + γ) ≤ (n : ℝ) ^ k_exp := by
      rw [← Real.rpow_natCast (n : ℝ) 10, ← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) k_exp]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r
        (by dsimp [k_exp]; push_cast; linarith only [Nat.le_ceil γ])
    refine (h1.trans h2).trans ((le_div_iff₀ hrpow_1γ_pos).mpr ?_)
    refine ((by ring : 12 * xB * (n : ℝ) ^ 10 * Real.exp (-D_min * (n : ℝ) * p) *
        (n : ℝ) ^ (1 + γ) = 12 * xB * ((n : ℝ) ^ 10 * (n : ℝ) ^ (1 + γ)) *
          Real.exp (-D_min * (n : ℝ) * p)).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
        (Real.exp_pos _).le)).trans ?_
    change 36 * xB * (n : ℝ) ^ k_exp * Real.exp (-D_min * (n : ℝ) * p) ≤ 1 at hkill
    linarith only [hkill]
  have hEg_deg5 : ∀ ω ∈ E_graph, ∀ w : Fin n, 5 ≤ (randomGraph ω).degree w := fun ω hω w ↦ by
    have hdw := hω.1; rw [eventDeg_def, Set.mem_ofPred_eq] at hdw; have hdw' := (hdw w).1
    rw [degRemove_def, Finset.sdiff_empty, card_neighborFinset_eq_degree] at hdw'
    exact_mod_cast (by linarith only [hdw', hanp8] : (5 : ℝ) ≤ (randomGraph ω).degree w)
  have hEg_conn4 : ∀ ω ∈ E_graph, ∀ B : Finset (Fin n), B.card ≤ 4 →
      (graphRemove (randomGraph ω) B).Connected := fun ω hω B hB4 ↦ by
    have h := Set.mem_iInter.mp (Set.mem_iInter.mp hω.2 B)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), hB4⟩)
    rwa [eventConn_def] at h
  obtain ⟨hR2_int, hR4_int, hR4_le⟩ :=
    fourth_moment_bridgelessMaj_le μX μW hpIcc hr_meas hr_symm hB hW2_int hW2 hr_int2
  have hI_bad2 : ∫ ω in E_graph ∩ E_light_allᶜ, mstDiffSum r ω ∂P ≤
      (1 / 3) / (n : ℝ) ^ (1 + γ) := by
    let Z : GraphConfig n S → ℝ := fun ω ↦ 2 * (n : ℝ) ^ 2 * bridgelessMaj r ω ^ 2
    have hZ_int : Integrable Z P := hR2_int.const_mul _
    have hZ2_eq : (fun ω ↦ Z ω ^ 2) = fun ω ↦ 4 * (n : ℝ) ^ 4 * bridgelessMaj r ω ^ 4 :=
      funext fun _ ↦ by dsimp [Z]; ring
    have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := hZ2_eq ▸ (hR4_int.const_mul _)
    have hZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ 4 * (n : ℝ) ^ 20 * xB ^ 2 := by
      rw [hZ2_eq, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hR4_le (by positivity)).trans_eq (by dsimp [xB]; ring)
    have hle_Z : ∫ ω in E_graph ∩ E_light_allᶜ, mstDiffSum r ω ∂P ≤
        ∫ ω in E_graph ∩ E_light_allᶜ, Z ω ∂P :=
      integral_mono_ae hdiff_int.restrict hZ_int.restrict
        ((ae_restrict_iff' (hEg_meas.inter hEla_meas.compl)).mpr (hae_w.mono fun ω hW hω ↦
          mstDiffSum_le_bridgelessMaj_sq hn6 hr_pos hW (hEg_deg5 ω hω.1) (hEg_conn4 ω hω.1)))
    have hcs := setIntegral_le_sqrt_of_sq_int hZ_int hZ2_int
      (M_sq := 4 * (n : ℝ) ^ 20 * xB ^ 2) (δ := 6 * (n : ℝ) ^ 2 / (n : ℝ) ^ β)
      (by positivity) (by positivity) hZ2_le (hEg_meas.inter hEla_meas.compl)
      ((measureReal_mono Set.inter_subset_right (measure_ne_top P _)).trans hEla_compl)
    refine hle_Z.trans (hcs.trans ?_)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 3) / (n : ℝ) ^ (1 + γ))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 + γ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 + γ) * (2 : ℕ) = 2 + 2 * γ by push_cast; ring, mul_div_assoc',
      div_le_div_iff₀ hrpow_β_pos (Real.rpow_pos_of_pos hn_pos _)]
    have h24_le : 24 * xB ^ 2 ≤ (1 / 9 : ℝ) * (n : ℝ) ^ 4 := by
      have hsq : 216 * xB ^ 2 ≤ (n : ℝ) ^ 2 :=
        ((by nlinarith only [hxB_pos] : 216 * xB ^ 2 ≤ (15 * xB + 2) ^ 2)).trans
          (pow_le_pow_left₀ (by positivity) hn_ge_xB 2)
      have hp4 := pow_le_pow_right₀ hn1_r (by decide : 2 ≤ 4); linarith only [hsq, hp4]
    refine ((by ring : 4 * (n : ℝ) ^ 20 * xB ^ 2 * (6 * (n : ℝ) ^ 2) * (n : ℝ) ^ (2 + 2 * γ) =
        (24 * xB ^ 2) * ((n : ℝ) ^ 20 * (n : ℝ) ^ 2 * (n : ℝ) ^ (2 + 2 * γ))).le.trans
      (mul_le_mul_of_nonneg_right h24_le (by positivity))).trans_eq ?_
    rw [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num, mul_assoc, ← mul_assoc ((n : ℝ) ^ 4),
      ← mul_assoc ((n : ℝ) ^ 4), ← pow_add, ← pow_add, show 4 + 20 + 2 = 26 by norm_num,
      ← Real.rpow_natCast (n : ℝ) 26, ← Real.rpow_add hn_pos]
    congr 2; dsimp [β]; ring
  have hI_good : ∫ ω in E_graph ∩ E_light_all, mstDiffSum r ω ∂P ≤
      lam * (n : ℝ) ^ 2 * p * φ_n ^ 2 := by
    have hpt : ∀ᵐ ω ∂(P.restrict (E_graph ∩ E_light_all)),
        mstDiffSum r ω ≤ C_var * (n : ℝ) ^ 2 * p * φ₀ ^ 2 :=
      (ae_restrict_iff' (hEg_meas.inter hEla_meas)).mpr (hae_w.mono fun ω hW ⟨hEg, hEla⟩ ↦ by
        obtain ⟨⟨hGc, _⟩, hGv, _⟩ :=
          connected_and_bridgeless_of_four_conn hn6 (hEg_deg5 ω hEg) (hEg_conn4 ω hEg)
        exact mstDiffSum_le_on_good_and_light hn6 hb₀ hp0 hnp1 hK1 hφ₀_nn hr_pos hr_symm hW
          hEg.1 hGc (fun v ↦ (hGv v).1) fun B hB2 ↦ by
            have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hEla B)
              (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), hB2⟩)
            exact ⟨hmem.1, fun w ↦ hlam_deg1.trans (hmem.2 w)⟩)
    have h1 : ∫ ω in E_graph ∩ E_light_all, mstDiffSum r ω ∂P ≤
        C_var * (n : ℝ) ^ 2 * p * φ₀ ^ 2 :=
      ((integral_mono_ae hdiff_int.restrict
        (integrableOn_const (hs := measure_ne_top P _)) hpt).trans_eq (setIntegral_const _)).trans
        (by rw [smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) measureReal_le_one)
    have hC_lam : C_var ≤ lam := by dsimp [lam]; linarith only [hlam₀, hK_pos]
    exact h1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_lam (sq_nonneg (n : ℝ))) hp0.le)
      (pow_le_pow_left₀ hφ₀_nn hφ₀_le 2) (sq_nonneg _) (by positivity))
  have hvar_split : ∫ ω, mstDiffSum r ω ∂P =
      ((∫ ω in E_graph ∩ E_light_all, mstDiffSum r ω ∂P) +
        ∫ ω in E_graph ∩ E_light_allᶜ, mstDiffSum r ω ∂P) +
        ∫ ω in E_graphᶜ, mstDiffSum r ω ∂P := by
    rw [← integral_add_compl hEg_meas hdiff_int]; congr 1
    conv_lhs => rw [← Set.inter_union_compl E_graph E_light_all]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (hEg_meas.inter hEla_meas.compl) hdiff_int.integrableOn hdiff_int.integrableOn
  refine ⟨hdev_up, hexp_up, hvar_le_diff.trans ?_⟩
  rw [hvar_split, add_assoc]
  exact add_le_add hI_good ((add_le_add hI_bad2 hI_bad1).trans (by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hrpow_1γ_pos.le))

/-- **Weak two-sided minimum spanning tree bounds**: under `UniformEdgeProb pEdge a₀ b₀ γ₀ p`,
Condition `(I)` (`∫ |w| ^ s ∂μW ≤ B` for `s ≥ 2` and `∫ (r x y) ^ 2 ∂μX ≤ B`), and Condition `(II)`
(`c₁ * cdf (edgeCostMeasure μX μW r) (c₂ * x) ≤ cdf μW x` for `x > 0`), there exist constants
`lam > 0`, `p₀ > 0`, and `N₀` such that whenever `N₀ ≤ n` and `2 * lam * log n / n ≤ p ≤ p₀`,
with `ζ_n = invCdf μW (1 / (lam * n * p))` and `φ_n = invCdf μW (lam * log n / (n * p))`:
1. `randomGraph` is connected and `lam⁻¹ * n * ζ_n ≤ mstCost r ≤ lam * n * φ_n` with probability
   at least `1 - lam * p`,
2. `lam⁻¹ * n * ζ_n ≤ ∫ ω, mstCost r ω ∂P ≤ lam * n * φ_n + 1 / n ^ (1 + γ)`, and
3. `variance (mstCost r) P ≤ lam * n ^ 2 * p * φ_n ^ 2 + 1 / n ^ (1 + γ)`. -/
theorem thm_min_cst_weak {a₀ b₀ γ₀ B s c₁ c₂ γ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hB : 0 < B) (hs : 2 ≤ s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 0 < γ) :
    ∃ lam > 0, ∃ p₀ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → 2 * lam * Real.log n / n ≤ p → p ≤ p₀ →
        ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
          (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Set.Iic 0) = 0 →
          Integrable (fun w : ℝ ↦ |w| ^ s) μW → ∫ w : ℝ, |w| ^ s ∂μW ≤ B →
        ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
          (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
          (∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B) →
          (∀ x > 0, c₁ * ProbabilityTheory.cdf (edgeCostMeasure μX μW r) (c₂ * x) ≤
            ProbabilityTheory.cdf μW x) →
          let ζ_n := invCdf μW (1 / (lam * (n : ℝ) * p))
          let φ_n := invCdf μW (lam * Real.log n / ((n : ℝ) * p))
          let P := graphMeasure μX μW pEdge
          P.real (eventConn ∅ ∩ {ω | lam⁻¹ * (n : ℝ) * ζ_n ≤ mstCost r ω ∧
              mstCost r ω ≤ lam * (n : ℝ) * φ_n}) ≥ 1 - lam * p ∧
            lam⁻¹ * (n : ℝ) * ζ_n ≤ ∫ ω, mstCost r ω ∂P ∧
            ∫ ω, mstCost r ω ∂P ≤ lam * (n : ℝ) * φ_n + 1 / (n : ℝ) ^ (1 + γ) ∧
            ProbabilityTheory.variance (mstCost r) P ≤
              lam * (n : ℝ) ^ 2 * p * φ_n ^ 2 + 1 / (n : ℝ) ^ (1 + γ) := by
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hmst_low⟩ := lemma_mst_low ha₀ hb₀ hγ₀0 hγ₀1
  obtain ⟨lam₁, hlam₁, M₁, hM₁, N₁, hmst_up⟩ :=
    mst_upper_and_var_of_cond_I ha₀ hb₀ hγ₀0 hγ₀1 hB hs hγ
  have hM₁_pos : 0 < M₁ := (mul_pos two_pos hlam₁).trans hM₁
  have ⟨ha1, ha2, ha3⟩ : 0 < 2 / (c₁ * θ₂) ∧ 0 < 4 / (θ₂ * c₂) ∧ 0 < c₁ * θ₂ / 2 :=
    ⟨by positivity, by positivity, by positivity⟩
  let lam : ℝ := 1 + lam₁ + M₁ / 2 + (θ₁ + 1) + 2 / (c₁ * θ₂) + 4 / (θ₂ * c₂) + θ₂ + c₁ * θ₂ / 2
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have ⟨h1_lam, hθ₂_lam, hcθ_lam, hlam₁_le, hθ₁_lam, hM₁_2lam, h2_lam⟩ :
      1 ≤ lam ∧ θ₂ ≤ lam ∧ c₁ * θ₂ / 2 ≤ lam ∧ lam₁ ≤ lam ∧ θ₁ + 1 ≤ lam ∧
        M₁ ≤ 2 * lam ∧ 2 / (c₁ * θ₂) ≤ lam := by
    dsimp [lam]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hlam₁, hM₁_pos, hθ₁, ha1, ha2, hθ₂, ha3]
  have hlam_inv_le4 : lam⁻¹ ≤ θ₂ * c₂ / 4 := by
    rw [inv_le_comm₀ hlam (by positivity), inv_div]
    dsimp [lam]; linarith only [hlam₁, hM₁_pos, hθ₁, ha1, hθ₂, ha3]
  let p₀ : ℝ := 1 / (2 * (θ₁ + 1)); have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
  refine ⟨lam, hlam, p₀, hp₀, 4 + N₁, fun {n} hn {p pEdge} hconn hp_lb hp_ub
    {S} _ μX _ μW _ hW_pos hW_int hW_mom {r} hr_meas hr_pos hr_symm hr_int2 hdom ↦ ?_⟩
  dsimp only; rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, _, hp0, _, hpIoo, _⟩
  have hpIcc : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ Set.Ioo_subset_Icc_self (hpIoo e)
  let P := graphMeasure μX μW pEdge
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have hn1 : 1 ≤ n := by omega
  have ⟨hn_pos, hn1_r, hn4_r⟩ : (0 : ℝ) < n ∧ (1 : ℝ) ≤ n ∧ (4 : ℝ) ≤ n :=
    ⟨by exact_mod_cast hn1, by exact_mod_cast hn1, by exact_mod_cast (by omega : 4 ≤ n)⟩
  have hlogn_ge1 : 1 ≤ Real.log n := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [hn4_r, Real.exp_one_lt_d9]))
  have hlogn_pos : 0 < Real.log n := zero_lt_one.trans_le hlogn_ge1
  have hnp_ge : 2 * lam * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hnp_2lam : 2 * lam ≤ (n : ℝ) * p :=
    (le_mul_of_one_le_right (by positivity) hlogn_ge1).trans hnp_ge
  have hp_M₁ : M₁ * Real.log n / n ≤ p := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM₁_2lam hlogn_pos.le) hn_pos.le).trans hp_lb
  have hp_θ₁ : θ₁ * Real.log n / n ≤ p := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hθ₁_lam, hlam]) hlogn_pos.le) hn_pos.le).trans hp_lb
  obtain ⟨hup_dev, hup_exp, hup_var⟩ :=
    hmst_up (by omega) hconn hp_M₁ μX μW hW_pos hW_int hW_mom hr_meas hr_pos hr_symm hr_int2
  have hlow_dev := hmst_low hn1 hconn hp_θ₁ μX μW hW_pos hr_meas hr_pos hr_symm
  let ζ_n : ℝ := invCdf μW (1 / (lam * (n : ℝ) * p))
  let φ₁ : ℝ := invCdf μW (lam₁ * Real.log n / ((n : ℝ) * p))
  let φ_n : ℝ := invCdf μW (lam * Real.log n / ((n : ℝ) * p))
  have hζ_nn : 0 ≤ ζ_n := invCdf_nonneg μW _; have hφ₁_nn : 0 ≤ φ₁ := invCdf_nonneg μW _
  have hz_φ_lt1 : lam * Real.log n / ((n : ℝ) * p) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith only [hnp_ge, hlam, hlogn_pos])
  have hφ₁_le : φ₁ ≤ φ_n := invCdf_mono_Iio_one μW
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam₁_le hlogn_pos.le)
      (by positivity)).trans_lt hz_φ_lt1) hz_φ_lt1
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam₁_le hlogn_pos.le) (by positivity))
  let z_low : ℝ := θ₂ / ((n : ℝ) * p); have hz_low_pos : 0 < z_low := div_pos hθ₂ (by positivity)
  have hz_low_lt1 : z_low < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [hnp_2lam, hθ₂_lam, hlam])
  have hcz_lt1 : c₁ * z_low / 2 < 1 := (div_lt_one two_pos).mpr <| by
    dsimp [z_low]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith only [hnp_2lam, hcθ_lam, hlam]
  have hdom_le :=
    invCdf_dom_le μW (edgeCostMeasure μX μW r) hW_pos hc₁ hc₂ hdom hz_low_pos hz_low_lt1 hcz_lt1
  have hζ_arg_le : 1 / (lam * (n : ℝ) * p) ≤ c₁ * z_low / 2 := by
    dsimp [z_low]; rw [div_le_iff₀ (by positivity),
      show c₁ * (θ₂ / ((n : ℝ) * p)) / 2 * (lam * (n : ℝ) * p) =
        (c₁ * θ₂ / 2) * lam * (((n : ℝ) * p) / ((n : ℝ) * p)) by ring,
      div_self (mul_pos hn_pos hp0).ne', mul_one]
    have h := (div_le_iff₀ (mul_pos hc₁ hθ₂)).mp h2_lam; linarith only [h]
  have hζ_le_dom : ζ_n ≤ invCdf μW (c₁ * z_low / 2) :=
    invCdf_mono_Iio_one μW (hζ_arg_le.trans_lt hcz_lt1) hcz_lt1 hζ_arg_le
  have hlow_pt : θ₂ * c₂ / 2 * (n : ℝ) * ζ_n ≤
      θ₂ * (n : ℝ) * invCdf (edgeCostMeasure μX μW r) z_low :=
    ((by ring : θ₂ * c₂ / 2 * (n : ℝ) * ζ_n = θ₂ * (n : ℝ) * ((c₂ / 2) * ζ_n)).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζ_le_dom (by positivity))
        (by positivity))).trans (mul_le_mul_of_nonneg_left hdom_le (by positivity))
  have hlam_inv_zeta : lam⁻¹ * (n : ℝ) * ζ_n ≤ θ₂ * c₂ / 2 * (n : ℝ) * ζ_n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hlam_inv_le4.trans (by linarith only [mul_pos hθ₂ hc₂])) hn_pos.le) hζ_nn
  let E_low : Set (GraphConfig n S) :=
    eventConn ∅ ∩ {ω | mstCost r ω ≥ θ₂ * (n : ℝ) * invCdf (edgeCostMeasure μX μW r) z_low}
  let E_up : Set (GraphConfig n S) := eventConn ∅ ∩ {ω | mstCost r ω ≤ lam₁ * (n : ℝ) * φ₁}
  let E_both : Set (GraphConfig n S) := eventConn ∅ ∩
    {ω | lam⁻¹ * (n : ℝ) * ζ_n ≤ mstCost r ω ∧ mstCost r ω ≤ lam * (n : ℝ) * φ_n}
  have hElow_m : MeasurableSet E_low :=
    (measurableSet_eventConn ∅).inter (measurableSet_Ici.preimage (measurable_mstCost hr_meas))
  have hEup_m : MeasurableSet E_up :=
    (measurableSet_eventConn ∅).inter (measurableSet_Iic.preimage (measurable_mstCost hr_meas))
  have hsub_both : E_low ∩ E_up ⊆ E_both := fun ω ⟨⟨hc_ω, hlo_ω⟩, _, hup_ω⟩ ↦
    ⟨hc_ω, (hlam_inv_zeta.trans hlow_pt).trans hlo_ω,
      (hup_ω : mstCost r ω ≤ lam₁ * (n : ℝ) * φ₁).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hlam₁_le hn_pos.le) hφ₁_le hφ₁_nn (by positivity))⟩
  have h1nγ_le_p : 1 / (n : ℝ) ^ (1 + γ) ≤ p :=
    (one_div_le_one_div_of_le hn_pos ((Real.rpow_one (n : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [hγ])))).trans
      ((div_le_iff₀ hn_pos).mpr (by linarith only [hnp_2lam, h1_lam, hlam]))
  have hcomb_prob : P.real E_both ≥ 1 - lam * p := by
    have ht_m : MeasurableSet E_both := (measurableSet_eventConn ∅).inter
      ((measurableSet_Ici.preimage (measurable_mstCost hr_meas)).inter
        (measurableSet_Iic.preimage (measurable_mstCost hr_meas)))
    have hs_lo := measureReal_add_measureReal_compl hElow_m (μ := P)
    have hs_up := measureReal_add_measureReal_compl hEup_m (μ := P)
    have hs_t := measureReal_add_measureReal_compl ht_m (μ := P)
    rw [probReal_univ (μ := P)] at hs_lo hs_up hs_t
    have hc_le : P.real E_bothᶜ ≤ P.real E_lowᶜ + P.real E_upᶜ :=
      (measureReal_mono ((Set.compl_subset_compl.mpr hsub_both).trans (by rw [Set.compl_inter]))
        (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hmul_p : (θ₁ + 1) * p ≤ lam * p := mul_le_mul_of_nonneg_right hθ₁_lam hp0.le
    linarith only [hs_lo, hs_up, hs_t, hlow_dev, hup_dev, hc_le, h1nγ_le_p, hmul_p]
  obtain ⟨hW2_int, hW2⟩ := integrable_sq_of_rpow_ge_two hs hW_int hW_mom
  obtain ⟨hStop_lp, _⟩ :=
    second_moment_sum_edgeCostFn_le μX μW hpIcc hr_meas hr_symm hB hW2_int hW2 hr_int2
  obtain ⟨hmst_lp, _, _, _⟩ :=
    variance_mstCost_le_integral_mstDiffSum hn1 μX μW hW_pos hpIcc hr_meas hr_pos hr_symm hStop_lp
  have hmst_int : Integrable (mstCost r) P := hmst_lp.integrable one_le_two
  have hexp_lo : lam⁻¹ * (n : ℝ) * ζ_n ≤ ∫ ω, mstCost r ω ∂P := by
    have hElow_half : 1 / 2 ≤ P.real E_low := by
      have hθp : θ₁ * p ≤ 1 / 2 := calc
        θ₁ * p ≤ (θ₁ + 1) * p₀ := mul_le_mul (by linarith only []) hp_ub hp0.le (by positivity)
        _ = 1 / 2 := by dsimp [p₀]; field_simp [(by positivity : θ₁ + 1 ≠ 0)]
      linarith only [hlow_dev, hθp]
    have hae_nn : 0 ≤ᵐ[P] mstCost r := (ae_edgeWeight_nonneg μX μW hW_pos hpIcc).mono fun ω hW ↦
      mstCost_nonneg (fun x y ↦ (hr_pos x y).le) hW
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_inv_le4 hn_pos.le)
      hζ_nn).trans_eq (by ring : θ₂ * c₂ / 4 * (n : ℝ) * ζ_n =
        (1 / 2) * (θ₂ * c₂ / 2 * (n : ℝ) * ζ_n))).trans
      ((mul_le_mul_of_nonneg_right hElow_half (by positivity)).trans ?_)
    rw [← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
      hmst_int.integrableOn hElow_m fun _ hω ↦ hlow_pt.trans hω.2).trans
      (setIntegral_le_integral hmst_int hae_nn)
  exact ⟨hcomb_prob, hexp_lo,
    hup_exp.trans (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_right hlam₁_le hn_pos.le) hφ₁_le hφ₁_nn (by positivity))
      le_rfl),
    hup_var.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlam₁_le (sq_nonneg (n : ℝ))) hp0.le)
      (pow_le_pow_left₀ hφ₁_nn hφ₁_le 2) (sq_nonneg _) (by positivity)) le_rfl)⟩

end MainTheorems

/-! ### 3. Boundary Domain-Ill-Definedness Lemma for Theorem 2.4 at `λ log n / (np) = 1` -/

section BoundaryCounterexample

private lemma edgeCostMeasure_dirac_one (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    edgeCostMeasure (Measure.dirac ()) μW (fun _ _ ↦ (1 : ℝ)) = μW := by
  rw [edgeCostMeasure_def]; ext s hs
  have hm : Measurable (fun q : (Unit × Unit) × ℝ ↦ (1 : ℝ) * q.2) :=
    measurable_const.mul measurable_snd
  rw [Measure.map_apply hm hs,
    show (fun q : (Unit × Unit) × ℝ ↦ (1 : ℝ) * q.2) ⁻¹' s = Set.univ ×ˢ s by
      ext ⟨_, w⟩; simp only [Set.mem_preimage, one_mul, Set.mem_prod, Set.mem_univ, true_and],
    Measure.prod_prod, measure_univ, one_mul]

/-- **Boundary domain-ill-definedness lemma for `H(1)` at `p = λ * log n / n`**:
for **every** probability measure `ν : Measure ℝ`, `{x : ℝ | 0 < x ∧ cdf ν x ≤ 1} = Set.Ioi 0`
is not bounded above, so `max {x > 0 : F(x) ≤ 1}` fails to exist in `ℝ` (with extended-real
supremum `+∞`). With `μX := Measure.dirac ()`, `μW := ProbabilityTheory.expMeasure 1`,
`r := fun _ _ ↦ 1`, `B := 2`, `s := 2`, and `c₁ = c₂ = 1`, Conditions `(I)` and `(II)` hold and
`invCdf μW z` grows without bound as `z → 1⁻`, while for every `lam > 0`, the boundary sequence
`pSeq n := lam * Real.log n / n` (`UniformEdgeProb`, `lam * log n / n ≤ pSeq`, `pSeq → 0`) hits
the undefined endpoint `lam * log n / (n * pSeq n) = 1`. -/
theorem thm_min_cst_weak_boundary_counterexample :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) ∧
      ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1}) ∧
    let μX : Measure Unit := Measure.dirac ()
    let μW : Measure ℝ := ProbabilityTheory.expMeasure 1
    let r : Unit → Unit → ℝ := fun _ _ ↦ (1 : ℝ)
    IsProbabilityMeasure μW ∧
    μW (Set.Iic 0) = 0 ∧
    Integrable (fun w : ℝ ↦ |w| ^ (2 : ℝ)) μW ∧
    ∫ w : ℝ, |w| ^ (2 : ℝ) ∂μW ≤ 2 ∧
    (∀ x : Unit, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ 2) ∧
    (∀ x > 0, (1 : ℝ) * ProbabilityTheory.cdf (edgeCostMeasure μX μW r) (1 * x) ≤
      ProbabilityTheory.cdf μW x) ∧
    (∀ M : ℝ, ∃ z ∈ Set.Ioo (0 : ℝ) 1, M < invCdf μW z) ∧
    ∀ {lam : ℝ}, 0 < lam →
      let pSeq : ℕ → ℝ := fun n ↦ lam * Real.log n / n
      Filter.Tendsto pSeq Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        pSeq n ∈ Set.Ioo (0 : ℝ) 1 ∧
        UniformEdgeProb (fun _ : Edge n ↦ pSeq n) (1 / 6) 1 (1 / 3) (pSeq n) ∧
        lam * Real.log n / n ≤ pSeq n ∧
        lam * Real.log n / ((n : ℝ) * pSeq n) = 1 := by
  have hall : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) ∧
      ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} := by
    intro ν _
    have hset : {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro _; exact cdf_le_one ν x
    exact ⟨hset, hset ▸ not_bddAbove_Ioi 0⟩
  refine ⟨hall, ?_⟩
  intro μX μW r
  have : IsProbabilityMeasure μW := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have heq_sq : (fun w : ℝ ↦ |w| ^ (2 : ℝ)) = fun w : ℝ ↦ w ^ 2 := by
    ext w; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hr_sq : (fun y : Unit ↦ ((1 : ℝ) ^ 2)) = fun _ ↦ (1 : ℝ) := by ext; norm_num
  have hinv_unb : ∀ M : ℝ, ∃ z ∈ Set.Ioo (0 : ℝ) 1, M < invCdf μW z := fun M ↦ by
    let x : ℝ := max 1 (M + 1)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
    refine ⟨1 - Real.exp (-x), ⟨sub_pos.mpr hexp_lt1, sub_lt_self 1 hexp_pos⟩, ?_⟩
    have hcdf_eq : ProbabilityTheory.cdf μW x = 1 - Real.exp (-x) := by
      dsimp [μW]
      rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x, ite_eq_left hx_pos.le, one_mul]
    have hx_le : x ≤ invCdf μW (1 - Real.exp (-x)) := by
      rw [invCdf_def]
      exact le_csSup (bddAbove_setOf_invCdf μW (sub_lt_self 1 hexp_pos)) ⟨hx_pos, hcdf_eq.le⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one M) (le_max_right 1 (M + 1))) hx_le
  refine ⟨inferInstance,
    by rw [show (Set.Iic (0 : ℝ)) = {w | ¬ 0 < w} from Set.ext fun _ ↦ not_lt.symm, ← ae_iff]
       exact TauCeti.Probability.ae_pos_expMeasure 1,
    by rw [heq_sq]; exact TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2,
    by rw [heq_sq, TauCeti.Probability.integral_sq_expMeasure zero_lt_one]; norm_num,
    fun _ ↦ ⟨hr_sq ▸ integrable_const (1 : ℝ), by
      rw [hr_sq, integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num⟩,
    fun x _ ↦ by rw [edgeCostMeasure_dirac_one μW, one_mul, one_mul],
    hinv_unb, ?_⟩
  intro lam hlam pSeq
  have hp_tend : Filter.Tendsto pSeq Filter.atTop (nhds 0) := by
    simpa [pSeq, mul_div_assoc] using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul lam
  refine ⟨hp_tend, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4,
    hp_tend.eventually (gt_mem_nhds zero_lt_one)] with n hn4 hp_lt1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp_Ioo : pSeq n ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [pSeq]; positivity, hp_lt1⟩
  have harg1 : lam * Real.log n / ((n : ℝ) * pSeq n) = 1 := by
    dsimp [pSeq]; rw [mul_div_cancel₀ _ hn_pos.ne', div_self (mul_pos hlam hlog_pos).ne']
  exact ⟨hp_Ioo, uniformEdgeProb_const hn4 hp_Ioo, le_rfl, harg1⟩

end BoundaryCounterexample
end Papers.arxiv_2609_26162
end
end
