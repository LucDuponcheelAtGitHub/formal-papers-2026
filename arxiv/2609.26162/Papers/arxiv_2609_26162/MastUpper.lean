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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Upper Bounds, Expectation, and Variance of Maximum Cost Spanning Trees

Dyadic tail-segmentation expectation (`mastCost_expectation_le_of_tail`, `s > 1`) and Efron–Stein
deletion-surgery variance (`mastCost_variance_le_of_tail`, `s > 2`) bounds, generic edge-cost
inverse-CCDF upper bounds (`lemma_max_cst_up`), and the main upper deviation, expectation, and
variance theorem (`thm_max_cst_up`) for `mastCost` from Sections 2 and 5 of Ganesan
(`arXiv:2609.26162` (`v1`)).

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Deterministic Dyadic Segmentation and Graph Helpers -/

private lemma edgeFinset_eq_map_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset = ((Finset.univ : Finset (Edge n)).filter
      (fun e ↦ e.1 ∈ G.edgeFinset)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun hz ↦ ⟨z, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hz), hz, rfl⟩,
    fun ⟨_, _, hz, rfl⟩ ↦ hz⟩
private lemma edgeCost_top_eq_sum {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    edgeCost (⊤ : SimpleGraph (Fin n)) c = ∑ e : Edge n, c e.1 := by
  rw [edgeCost_def, edgeFinset_eq_map_filter, Finset.sum_map]
  rw [Finset.filter_true_of_mem fun ⟨z, hz⟩ _ ↦
    Sym2.ind (fun u v hz ↦ by simp [Sym2.mk_isDiag_iff.not.mp hz]) z hz]; rfl
private lemma sq_sum_le_card_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmid : (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] at h0
  linarith
private lemma dyad_ind_eq_zero_of_le {x y : ℝ} (hy : 0 < y) {j : ℕ}
    (hj : Nat.ceil (x / y) + 1 ≤ j) :
    (if (2 : ℝ) ^ (j + 1) * y < x then (1 : ℝ) else 0) = 0 := by
  have h1 : x / y < ((j + 1 : ℕ) : ℝ) := by
    have h2 : (Nat.ceil (x / y) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith [Nat.le_ceil (x / y)]
  have hpow : ((j + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.lt_two_pow_self
  exact ite_eq_right_iff.mpr fun hlt ↦
    absurd hlt (not_lt.mpr ((div_lt_iff₀ hy).mp (h1.trans hpow)).le)
private lemma summable_dyad_pointwise (p_pow : ℕ) (x y : ℝ) (hy : 0 < y) :
    Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
      (if (2 : ℝ) ^ (j + 1) * y < x then 1 else 0)) :=
  summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (x / y) + 1)) fun j hj ↦ by
    rw [dyad_ind_eq_zero_of_le hy (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)), mul_zero]
private lemma le_dyad_pow (p_pow : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ p_pow ≤ (2 * y) ^ p_pow + ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
      (if (2 : ℝ) ^ (j + 1) * y < x then 1 else 0) := by
  classical
  have hs := summable_dyad_pointwise p_pow x y hy
  by_cases hle : x ≤ 2 * y
  · have htsum_nn : 0 ≤ ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
        (if (2 : ℝ) ^ (j + 1) * y < x then 1 else 0) :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    linarith [pow_le_pow_left₀ hx hle p_pow]
  · have hex : ∃ m : ℕ, x ≤ (2 : ℝ) ^ (m + 1) * y := ⟨Nat.ceil (x / y) + 1, by
      by_contra! hgt
      have h0 := dyad_ind_eq_zero_of_le hy (le_refl (Nat.ceil (x / y) + 1))
      simp only [hgt, ↓reduceIte] at h0; exact one_ne_zero h0⟩
    let m : ℕ := Nat.find hex; have hm_spec : x ≤ (2 : ℝ) ^ (m + 1) * y := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, zero_add, pow_one] at hm_spec; linarith
    have hK_lt : (2 : ℝ) ^ (m - 1 + 1) * y < x := not_le.mp (Nat.find_min hex (by omega))
    have hK_le : x ≤ (2 : ℝ) ^ (m - 1 + 2) * y := by rwa [show m - 1 + 2 = m + 1 by omega]
    have h1 := hs.le_tsum (m - 1) fun _ _ ↦ by split_ifs <;> positivity
    simp only [hK_lt, ↓reduceIte, mul_one] at h1
    linarith [pow_le_pow_left₀ hx hK_le p_pow, (by positivity : (0 : ℝ) ≤ (2 * y) ^ p_pow)]
private def dyadCount {n : ℕ} {S : Type} (r : S → S → ℝ) (y : ℝ) (j : ℕ)
    (ω : GraphConfig n S) : ℝ :=
  ∑ e : Edge n, (if edgeState ω e = true then (1 : ℝ) else 0) *
    (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0)
private lemma dyadCount_nonneg {n : ℕ} {S : Type} (r : S → S → ℝ) (y : ℝ) (j : ℕ)
    (ω : GraphConfig n S) : 0 ≤ dyadCount r y j ω :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
private lemma measurable_dyadCount {n : ℕ} {S : Type} [MeasurableSpace S] {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (y : ℝ) (j : ℕ) :
    Measurable (dyadCount (n := n) r y j) :=
  Finset.measurable_sum Finset.univ fun e _ ↦
    (Measurable.ite ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e))
      measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_lt measurable_const (measurable_edgeCostFn hr_meas e.1))
        measurable_const measurable_const)
private lemma sum_subset_pow_le_dyad (p_pow : ℕ) {n : ℕ} {S : Type} {r : S → S → ℝ}
    (hr_nn : ∀ x y, 0 ≤ r x y) {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e)
    {F : Finset (Edge n)} (hF_card : F.card ≤ n) (hF_state : ∀ e ∈ F, edgeState ω e = true)
    {y : ℝ} (hy : 0 < y) :
    ∑ e ∈ F, (edgeCostFn r ω e.1) ^ p_pow ≤ (2 : ℝ) ^ p_pow * (n : ℝ) * y ^ p_pow +
      ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow * dyadCount r y j ω := by
  have hc_nn : ∀ e : Sym2 (Fin n), 0 ≤ edgeCostFn r ω e := edgeCostFn_nonneg hr_nn hW
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ e : Edge n, Nat.ceil (edgeCostFn r ω e.1 / y) + 1 ≤ M :=
    ⟨Finset.univ.sup fun e : Edge n ↦ Nat.ceil (edgeCostFn r ω e.1 / y) + 1,
      fun e ↦ Finset.le_sup (f := fun e : Edge n ↦
        Nat.ceil (edgeCostFn r ω e.1 / y) + 1) (Finset.mem_univ e)⟩
  have hsum_dyad : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 2) * y) ^ p_pow * dyadCount r y j ω) :=
    summable_of_ne_finset_zero (s := Finset.range M) fun j hj ↦ by
      have hjM : M ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      have hdy0 : dyadCount r y j ω = 0 := Finset.sum_eq_zero fun e _ ↦ by
        rw [dyad_ind_eq_zero_of_le hy ((hM e).trans hjM), mul_zero]
      rw [hdy0, mul_zero]
  have hF_le_dyad : ∀ j : ℕ,
      (∑ e ∈ F, if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then (1 : ℝ) else 0) ≤
        dyadCount r y j ω := fun j ↦ by
    rw [Finset.sum_congr rfl fun e he ↦
      show (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then (1 : ℝ) else 0) =
        (if edgeState ω e = true then (1 : ℝ) else 0) *
          (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0) by simp [hF_state e he]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun _ _ _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hsum_pt : ∀ e ∈ F,
      Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
        (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0)) :=
    fun e _ ↦ summable_dyad_pointwise p_pow (edgeCostFn r ω e.1) y hy
  have h1 : ∑ e ∈ F, (edgeCostFn r ω e.1) ^ p_pow ≤
      (∑ _e ∈ F, (2 * y) ^ p_pow) +
        ∑' j : ℕ, ∑ e ∈ F, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
          (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0) := by
    refine (Finset.sum_le_sum fun e _ ↦ le_dyad_pow p_pow (hc_nn e.1) hy).trans_eq ?_
    rw [Finset.sum_add_distrib, Summable.tsum_finsetSum hsum_pt]
  have h2 : (∑ _e ∈ F, (2 * y) ^ p_pow) ≤ (2 : ℝ) ^ p_pow * (n : ℝ) * y ^ p_pow := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    have hFc : (F.card : ℝ) ≤ n := by exact_mod_cast hF_card
    exact (mul_le_mul_of_nonneg_right hFc (by positivity)).trans_eq (by ring)
  have h3 : (∑' j : ℕ, ∑ e ∈ F, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow *
        (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0)) ≤
      ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y) ^ p_pow * dyadCount r y j ω :=
    hasSum_mono (summable_sum hsum_pt).hasSum hsum_dyad.hasSum fun j ↦ by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hF_le_dyad j) (by positivity)
  exact h1.trans (add_le_add h2 h3)
private lemma mastCost_le_dyad {n : ℕ} (hn1 : 1 ≤ n) {S : Type} {r : S → S → ℝ}
    (hr_nn : ∀ x y, 0 ≤ r x y) {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e)
    {y : ℝ} (hy : 0 < y) :
    mastCost r ω ≤ 2 * (n : ℝ) * y + ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y) * dyadCount r y j ω := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩; rw [mastCost_def]
  obtain ⟨C, T, _, hTG, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
    (maxSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω) (edgeCostFn r ω))
  let emb : Sym2 C.supp ↪ Sym2 (Fin n) := (Function.Embedding.subtype (· ∈ C.supp)).sym2Map
  let toEdge : {e : Sym2 C.supp // e ∈ T.edgeFinset} ↪ Edge n :=
    ⟨fun e ↦ ⟨emb e.1, Sym2.ind (fun a b hz ↦ Sym2.mk_isDiag_iff.not.mpr
        (Subtype.val_injective.ne (T.ne_of_adj (mem_edgeFinset.mp hz)))) e.1 e.2⟩,
      fun _ _ h ↦ Subtype.ext (emb.injective (congrArg Subtype.val h))⟩
  let F : Finset (Edge n) := Finset.univ.map toEdge
  have hF_card : F.card ≤ n := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
    have hcs : Fintype.card C.supp ≤ n :=
      (Fintype.card_subtype_le (· ∈ (C.supp : Set (Fin n)))).trans_eq (Fintype.card_fin n)
    have := hT.card_edgeFinset; omega
  have hF_state : ∀ e ∈ F, edgeState ω e = true := fun e he ↦ by
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp he; refine Sym2.ind (fun a b hz ↦ ?_) z hz
    have hadj : (randomGraph ω).Adj a.1 b.1 := hTG (mem_edgeFinset.mp hz)
    exact (randomGraph_adj_of_ne ω hadj.ne).mp hadj
  rw [hsum, ← Finset.sum_attach T.edgeFinset fun z ↦ edgeCostFn r ω (Sym2.map Subtype.val z),
    ← Finset.univ_eq_attach]
  change (∑ x ∈ Finset.univ, (fun e : Edge n ↦ edgeCostFn r ω e.1) (toEdge x)) ≤ _
  rw [← Finset.sum_map Finset.univ toEdge (fun e ↦ edgeCostFn r ω e.1)]
  simpa only [pow_one] using sum_subset_pow_le_dyad 1 hr_nn hW hF_card hF_state hy
private lemma card_edgeFinset_le_of_mem_eventDeg_empty {n : ℕ} {S : Type} {A₀ B₀ p : ℝ}
    {ω : GraphConfig n S} (hω : ω ∈ eventDeg (∅ : Finset (Fin n)) A₀ B₀ p) :
    ((randomGraph ω).edgeFinset.card : ℝ) ≤ B₀ * (n : ℝ) ^ 2 * p := by
  rw [eventDeg_def, mem_ofPred_eq] at hω
  have hshake : 2 * ((randomGraph ω).edgeFinset.card : ℝ) =
      ∑ v : Fin n, ((randomGraph ω).degree v : ℝ) := by
    exact_mod_cast (sum_degrees_eq_twice_card_edges (randomGraph ω)).symm
  have hsum : ∑ v : Fin n, ((randomGraph ω).degree v : ℝ) ≤ (n : ℝ) * (2 * B₀ * (n : ℝ) * p) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ (hω v).2
  linarith
private lemma ae_nonneg_edgeWeight {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
  rw [Filter.eventually_all]; intro e
  have h0 : (graphMeasure μX μW pEdge) ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
    rwa [← (hasLaw_edgeWeight μX μW hp e).map_eq,
      Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
  exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)
private lemma two_le_of_uniformEdgeProb {n : ℕ} (hn1 : 1 ≤ n) {a₀ b₀ γ₀ p : ℝ}
    {pEdge : Edge n → ℝ} (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p) : 2 ≤ n := by
  by_contra! hlt; obtain rfl : n = 1 := by omega
  rw [uniformEdgeProb_iff] at hconn
  have hu := (hconn.2.2.2.2.2.2.2 ⟨0, zero_lt_one⟩ Finset.univ (by simp; linarith)).1
  have hempty : (Finset.univ : Finset (Fin 1)).erase ⟨0, zero_lt_one⟩ = ∅ := by
    ext v; fin_cases v; simp
  rw [hempty, Finset.sum_empty] at hu; push_cast at hu; nlinarith [hconn.1, hconn.2.2.2.2.1]
private lemma le_of_mul_log_div_lt_one {N₀ n : ℕ} (hn2 : 2 ≤ n) {M p : ℝ} (hp1 : p < 1)
    (hM_gt : (N₀ : ℝ) / Real.log 2 < M) (hp_lb : M * Real.log n / n ≤ p) : N₀ ≤ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hM_pos : 0 < M := (div_nonneg (Nat.cast_nonneg N₀) hlog2.le).trans_lt hM_gt
  by_contra! hlt; have hn_le : (n : ℝ) ≤ N₀ := by exact_mod_cast hlt.le
  have h1 : 1 < M * Real.log n / n := (one_lt_div hn_pos).mpr <|
    (hn_le.trans_eq (div_mul_cancel₀ _ hlog2.ne').symm).trans_lt
      (mul_lt_mul hM_gt hlog_ge2 hlog2 hM_pos.le)
  linarith

/-! ### 2. Independence of Graph Events and Reusable Expectation Bound (`s > 1`) -/

private lemma eventDeg_congr_edgeState {n : ℕ} {S : Type} (B : Finset (Fin n)) (A₀ B₀ p : ℝ)
    {ω₁ ω₂ : GraphConfig n S} (h : edgeState ω₁ = edgeState ω₂) :
    ω₁ ∈ eventDeg B A₀ B₀ p ↔ ω₂ ∈ eventDeg B A₀ B₀ p := by
  have hnb : ∀ v, (randomGraph ω₁).neighborFinset v = (randomGraph ω₂).neighborFinset v :=
    fun v ↦ by ext u; simp [mem_neighborFinset, randomGraph_adj, h]
  have hdeg : ∀ v, (randomGraph ω₁).degree v = (randomGraph ω₂).degree v := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb v]
  simp only [eventDeg_def, mem_ofPred_eq, degRemove_def, hnb, hdeg]
private lemma eventConn_congr_edgeState {n : ℕ} {S : Type} (B : Finset (Fin n))
    {ω₁ ω₂ : GraphConfig n S} (h : edgeState ω₁ = edgeState ω₂) :
    ω₁ ∈ eventConn B ↔ ω₂ ∈ eventConn B := by
  have hG : randomGraph ω₁ = randomGraph ω₂ := by ext u v; simp [randomGraph_adj, h]
  simp only [eventConn_def, mem_ofPred_eq, graphRemove_def, hG]
private lemma integral_edgeState_mul_markWeight {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) (f : (Edge n → Bool) → ℝ)
    {g : (Fin n → S) × (Edge n → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, f (edgeState ω) * g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) =
      (∫ ω, f (edgeState ω) ∂(graphMeasure μX μW pEdge)) *
        ∫ ω, g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  exact (indepFun_edgeState_mark_weight μX μW hp).integral_fun_comp_mul_comp
    (measurable_fst.comp (splitConfig n S).measurable).aemeasurable
    (measurable_snd.comp (splitConfig n S).measurable).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable hg.aestronglyMeasurable
private lemma exists_stateIndicator {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    [IsProbabilityMeasure μX] {E : Set (GraphConfig n S)}
    (hE_state : ∀ ω₁ ω₂ : GraphConfig n S, edgeState ω₁ = edgeState ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    ∃ f_s : (Edge n → Bool) → ℝ, ∀ ω : GraphConfig n S,
      f_s (edgeState ω) = E.indicator 1 ω := by
  have ⟨s₀⟩ : Nonempty S := by
    by_contra! h; exact zero_ne_one ((by rw [univ_eq_empty_iff.mpr h, measure_empty] :
      μX univ = 0).symm.trans measure_univ)
  let mkCfg : (Edge n → Bool) → GraphConfig n S :=
    fun s ↦ (splitConfig n S).symm (s, (fun _ ↦ s₀, fun _ ↦ 0))
  refine ⟨fun s ↦ (have := Classical.dec (mkCfg s ∈ E); if mkCfg s ∈ E then 1 else 0), fun ω ↦ ?_⟩
  have hmk : ω ∈ E ↔ mkCfg (edgeState ω) ∈ E := hE_state ω _ <| by
    have h := splitConfig_apply (mkCfg (edgeState ω))
    rw [MeasurableEquiv.apply_symm_apply] at h; exact (Prod.ext_iff.mp h).1
  by_cases hω : ω ∈ E
  · simp [hω, hmk.mp hω]
  · simp [hω, mt hmk.mpr hω]
private lemma setIntegral_stateEvent_eq {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) {E : Set (GraphConfig n S)}
    (hE_meas : MeasurableSet E)
    (hE_state : ∀ ω₁ ω₂ : GraphConfig n S, edgeState ω₁ = edgeState ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E))
    {g : (Fin n → S) × (Edge n → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω in E, g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) =
      (graphMeasure μX μW pEdge).real E *
        ∫ ω, g (vertexMark ω, edgeWeight ω) ∂(graphMeasure μX μW pEdge) := by
  obtain ⟨f_s, hfs⟩ := exists_stateIndicator μX hE_state
  have heq : E.indicator (fun ω ↦ g (vertexMark ω, edgeWeight ω)) =
      fun ω ↦ f_s (edgeState ω) * g (vertexMark ω, edgeWeight ω) := by
    ext ω; rw [hfs ω]; by_cases hω : ω ∈ E <;> simp [hω]
  rw [← integral_indicator hE_meas, heq, integral_edgeState_mul_markWeight μX μW hp f_s hg,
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
private lemma setIntegral_eventDeg_dyadCount_le {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {A₀ B₀ p : ℝ} (hB₀ : 0 < B₀) (hp0 : 0 < p) {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x) (y : ℝ) (j : ℕ) :
    Integrable (dyadCount r y j) ((graphMeasure μX μW pEdge).restrict (eventDeg ∅ A₀ B₀ p)) ∧
      ∫ ω in eventDeg ∅ A₀ B₀ p, dyadCount r y j ω ∂(graphMeasure μX μW pEdge) ≤
        B₀ * (n : ℝ) ^ 2 * p * ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let E_d : Set (GraphConfig n S) := eventDeg ∅ A₀ B₀ p
  have hEd_meas : MeasurableSet E_d := measurableSet_eventDeg ∅ A₀ B₀ p
  have hs_int : ∀ e : Edge n,
      Integrable (fun ω ↦ if edgeState ω e = true then (1 : ℝ) else 0) (P.restrict E_d) := fun e ↦
    (integrable_const (1 : ℝ)).mono' ((Measurable.ite
      ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e))
      measurable_const measurable_const).aestronglyMeasurable.restrict)
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  have hterm_int : ∀ e : Edge n, Integrable (fun ω ↦ (if edgeState ω e = true then (1 : ℝ) else 0) *
      (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0)) (P.restrict E_d) := fun e ↦
    (integrable_const (1 : ℝ)).mono' (((Measurable.ite
      ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e))
      measurable_const measurable_const).mul (Measurable.ite
      (measurableSet_lt measurable_const (measurable_edgeCostFn hr_meas e.1))
      measurable_const measurable_const)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  refine ⟨by unfold dyadCount; exact integrable_finsetSum Finset.univ fun e _ ↦ hterm_int e, ?_⟩
  have hterm : ∀ e : Edge n,
      ∫ ω in E_d, (if edgeState ω e = true then (1 : ℝ) else 0) *
          (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0) ∂P =
        (∫ ω in E_d, (if edgeState ω e = true then (1 : ℝ) else 0) ∂P) *
          ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y) := fun e ↦ by
    let E_de : Set (GraphConfig n S) := E_d ∩ {ω | edgeState ω e = true}
    have hEde_meas : MeasurableSet E_de :=
      hEd_meas.inter ((MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e))
    let g : (Fin n → S) × (Edge n → ℝ) → ℝ :=
      fun xw ↦ if (2 : ℝ) ^ (j + 1) * y < costPair r e xw then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_costPair hr_meas e))
        measurable_const measurable_const
    have h1 : ∫ ω in E_d, (if edgeState ω e = true then (1 : ℝ) else 0) *
          (if (2 : ℝ) ^ (j + 1) * y < edgeCostFn r ω e.1 then 1 else 0) ∂P =
        ∫ ω in E_de, g (vertexMark ω, edgeWeight ω) ∂P := by
      rw [← integral_indicator hEd_meas, ← integral_indicator hEde_meas]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        by_cases h1 : ω ∈ E_d <;> by_cases h2 : edgeState ω e = true <;>
          simp [g, E_de, h1, h2, costPair_apply hr_symm e ω])
    have h2 : P.real E_de = ∫ ω in E_d, (if edgeState ω e = true then (1 : ℝ) else 0) ∂P := by
      rw [← integral_indicator_one hEde_meas, ← integral_indicator hEd_meas]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        by_cases h1 : ω ∈ E_d <;> by_cases h2 : edgeState ω e = true <;> simp [E_de, h1, h2])
    have h3 : ∫ ω, g (vertexMark ω, edgeWeight ω) ∂P =
        ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y) := by
      have heq : (fun ω : GraphConfig n S ↦ g (vertexMark ω, edgeWeight ω)) =
          ((fun ω ↦ edgeCostFn r ω e.1) ⁻¹' Ioi ((2 : ℝ) ^ (j + 1) * y)).indicator 1 := by
        ext ω; dsimp [g]; rw [costPair_apply hr_symm e ω]; simp [indicator]
      rw [heq, integral_indicator_one (measurableSet_Ioi.preimage (measurable_edgeCostFn hr_meas
          e.1)), measureReal_def, ← Measure.map_apply (measurable_edgeCostFn hr_meas e.1)
          measurableSet_Ioi, (hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq,
        ← measureReal_def, ← ccdf_def]
    rw [h1, setIntegral_stateEvent_eq μX μW hp hEde_meas
      (fun ω₁ ω₂ h ↦ and_congr (eventDeg_congr_edgeState ∅ A₀ B₀ p h) (by simp [h])) hg_meas,
      h2, h3]
  unfold dyadCount; rw [integral_finsetSum Finset.univ fun e _ ↦ hterm_int e,
    Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ccdf_nonneg _ _)
  rw [← integral_finsetSum Finset.univ fun e _ ↦ hs_int e]
  have hsum_state : ∀ ω : GraphConfig n S,
      (∑ e : Edge n, if edgeState ω e = true then (1 : ℝ) else 0) =
        ((randomGraph ω).edgeFinset.card : ℝ) := fun ω ↦ by
    conv_rhs => rw [edgeFinset_eq_map_filter]
    rw [Finset.card_map, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨z, hz⟩ _ ↦ if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact Sym2.ind (fun u v hz ↦ by
      rw [mem_edgeFinset]; exact (randomGraph_adj_of_ne ω (Sym2.mk_isDiag_iff.not.mp hz)).symm) z hz
  exact ((setIntegral_mono_on (integrable_finsetSum Finset.univ fun e _ ↦ hs_int e)
    integrableOn_const hEd_meas fun ω hω ↦ (hsum_state ω).trans_le
      (card_edgeFinset_le_of_mem_eventDeg_empty hω)).trans_eq (setIntegral_const _)).trans
    (mul_le_of_le_one_left (by positivity)
      ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one))
private lemma lintegral_eventDeg_dyad_pow_le (p_pow : ℕ) {n : ℕ} (hn1 : 1 ≤ n) {S : Type}
    [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] {A₀ B₀ p s C_tail y_n : ℝ}
    (hB₀ : 0 < B₀) (hp0 : 0 < p) (hs : (p_pow : ℝ) < s) (hC_tail : 0 < C_tail) (hy_n : 0 < y_n)
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x)
    (htail : ∀ j : ℕ, ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y_n) ≤
      C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p))) :
    ∫⁻ ω in eventDeg ∅ A₀ B₀ p,
      ENNReal.ofReal ((2 : ℝ) ^ p_pow * (n : ℝ) * y_n ^ p_pow +
        ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω)
      ∂(graphMeasure μX μW pEdge) ≤
      ENNReal.ofReal (((2 : ℝ) ^ p_pow +
        (4 : ℝ) ^ p_pow * B₀ * C_tail / (1 - (2 : ℝ) ^ ((p_pow : ℝ) - s))) *
          (n : ℝ) * y_n ^ p_pow) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let ν := P.restrict (eventDeg ∅ A₀ B₀ p); have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hr_lt1 : (2 : ℝ) ^ ((p_pow : ℝ) - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr_pos : 0 < (2 : ℝ) ^ ((p_pow : ℝ) - s) := Real.rpow_pos_of_pos zero_lt_two _
  have hgeom : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ ((p_pow : ℝ) - s)) ^ j) :=
    summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hpoint : ∀ ω : GraphConfig n S,
      ENNReal.ofReal ((2 : ℝ) ^ p_pow * (n : ℝ) * y_n ^ p_pow +
        ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p_pow * (n : ℝ) * y_n ^ p_pow) +
        ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω) :=
    fun ω ↦ by
      rw [ENNReal.ofReal_add (by positivity)
        (tsum_nonneg fun j ↦ mul_nonneg (by positivity) (dyadCount_nonneg r y_n j ω))]; gcongr
      by_cases hsum : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω)
      · exact (ENNReal.ofReal_tsum_of_nonneg
          (fun j ↦ mul_nonneg (by positivity) (dyadCount_nonneg r y_n j ω)) hsum).le
      · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]; simp
  have hterm_j : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω) ∂ν ≤
      ENNReal.ofReal ((4 : ℝ) ^ p_pow * B₀ * C_tail * (n : ℝ) * y_n ^ p_pow *
        ((2 : ℝ) ^ ((p_pow : ℝ) - s)) ^ j) := fun j ↦ by
    obtain ⟨hdy_int, hdy_bd⟩ :=
      setIntegral_eventDeg_dyadCount_le (A₀ := A₀) μX μW hB₀ hp0 hp hr_meas hr_symm y_n j
    rw [← ofReal_integral_eq_lintegral_ofReal (hdy_int.const_mul _)
      (ae_of_all _ fun ω ↦ mul_nonneg (by positivity) (dyadCount_nonneg r y_n j ω))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [integral_const_mul]
    have hbd := mul_le_mul_of_nonneg_left
      (hdy_bd.trans (mul_le_mul_of_nonneg_left (htail j) (by positivity)))
      (by positivity : 0 ≤ ((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow)
    have hpow_eq : ((2 : ℝ) ^ (j + 2)) ^ p_pow / ((2 : ℝ) ^ j) ^ s =
        (4 : ℝ) ^ p_pow * ((2 : ℝ) ^ ((p_pow : ℝ) - s)) ^ j := by
      rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_pow, mul_comm (((2 : ℝ) ^ j) ^ p_pow),
        mul_div_assoc, ← pow_mul, mul_comm j p_pow, ← Real.rpow_natCast 2 (p_pow * j),
        Nat.cast_mul, ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two,
        mul_comm (j : ℝ) s, ← Real.rpow_sub zero_lt_two, ← sub_mul,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    exact hbd.trans_eq ((by rw [mul_pow]; ring :
        ((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow *
          (B₀ * (n : ℝ) ^ 2 * p * (C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p)))) =
        B₀ * C_tail * (n : ℝ) * y_n ^ p_pow * (((2 : ℝ) ^ (j + 2)) ^ p_pow / ((2 : ℝ) ^ j) ^ s) *
          (((n : ℝ) * p) / ((n : ℝ) * p))).trans
      (by rw [div_self (mul_pos hn_pos hp0).ne', mul_one, hpow_eq]; ring))
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum
    (f := fun j ω ↦ ENNReal.ofReal (((2 : ℝ) ^ (j + 2) * y_n) ^ p_pow * dyadCount r y_n j ω))
    fun j ↦ ((measurable_const.mul
      (measurable_dyadCount hr_meas y_n j)).ennreal_ofReal).aemeasurable]
  have hconst_le : ∫⁻ _ in eventDeg ∅ A₀ B₀ p,
      ENNReal.ofReal ((2 : ℝ) ^ p_pow * (n : ℝ) * y_n ^ p_pow) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ p_pow * (n : ℝ) * y_n ^ p_pow) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
  refine (add_le_add hconst_le (tsum_le_tsum hterm_j)).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (hgeom.mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
private lemma nat_pow_mul_exp_neg_le_one (k : ℕ) {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ M > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 0 < p → M * Real.log n / n ≤ p →
      c * (n : ℝ) ^ k * Real.exp (-D * (n : ℝ) * p) ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := ((k : ℝ) + Real.log (c + 1) / Real.log 2 + 1) / D
  have hM : 0 < M := div_pos (add_pos_of_nonneg_of_pos
    (add_nonneg (Nat.cast_nonneg k) (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le))
    zero_lt_one) hD
  refine ⟨M, hM, fun {n} hn2 {p} _ hp_lb ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hnp : M * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hDnp : ((k : ℝ) + Real.log (c + 1) / Real.log 2 + 1) * Real.log n ≤ D * (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hnp hD.le
    dsimp [M] at this; rw [← mul_assoc, mul_div_cancel₀ _ hD.ne'] at this; linarith
  have hc_log : Real.log c ≤ (Real.log (c + 1) / Real.log 2) * Real.log n :=
    (Real.log_le_log hc (by linarith)).trans ((div_mul_cancel₀ (Real.log (c + 1))
      hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog_ge2
        (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)))
  have hnk : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [← Real.exp_log hc, hnk, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [hlog2.le.trans hlog_ge2])

/-- **Reusable dyadic expectation upper bound for `mastCost`** (`s > 1`): under
`BoundedAvgEdgeProb pEdge A₀ B₀ p`, integrable edge costs bounded in expectation by `B_mom`, and
dyadic tail bound `ccdf μ_cost (2 ^ (j + 1) * y_n) ≤ C_tail / ((2 ^ j) ^ s * (n * p))` with
`y_n ≥ y₀ > 0`, `E[mastCost r] ≤ γ * n * y_n` for `p ≥ M * log n / n`. -/
theorem mastCost_expectation_le_of_tail {A₀ B₀ s C_tail y₀ B_mom : ℝ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hs : 1 < s) (hC_tail : 0 < C_tail)
    (hy₀ : 0 < y₀) (hB_mom : 0 < B_mom) :
    ∃ M > 0, ∃ γ > 0,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, BoundedAvgEdgeProb pEdge A₀ B₀ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Iic 0) = 0 →
      ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable id (edgeCostMeasure μX μW r) →
        ∫ x, x ∂(edgeCostMeasure μX μW r) ≤ B_mom →
      ∀ {y_n : ℝ}, y₀ ≤ y_n →
        (∀ j : ℕ, ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y_n) ≤
          C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p))) →
        ∫ ω, mastCost r ω ∂(graphMeasure μX μW pEdge) ≤ γ * (n : ℝ) * y_n := by
  obtain ⟨M₁, hM₁, D₁, hD₁, N₁, hdeg_a⟩ := lemma_deg_a hA₀ hB₀ 0
  obtain ⟨M₂, hM₂, hexp_kill⟩ := nat_pow_mul_exp_neg_le_one 2 hD₁ (div_pos hB_mom hy₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_lt1 : (2 : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let N₀ : ℕ := N₁ + 2; let M : ℝ := (N₀ : ℝ) / Real.log 2 + 1 + M₁ + M₂
  let γ : ℝ := 3 + 4 * B₀ * C_tail / (1 - (2 : ℝ) ^ (1 - s))
  have hγ_pos : 0 < γ := by
    dsimp [γ]; have : 0 < 1 - (2 : ℝ) ^ (1 - s) := sub_pos.mpr hr_lt1; positivity
  refine ⟨M, by dsimp [M]; positivity, γ, hγ_pos, ?_⟩
  intro n hn1 p hpIoo hp_lb pEdge hdeg S _ μX _ μW _ hW_pos r hr_meas hr_pos hr_symm
    hc_int hc_mom y_n hy_n htail
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((boundedAvgEdgeProb_iff.mp hdeg).2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  have hy_pos : 0 < y_n := hy₀.trans_le hy_n; have hae_w := ae_nonneg_edgeWeight μX hW_pos hp
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hle0 : ∀ᵐ ω ∂P, mastCost r ω ≤ 0 := hae_w.mono fun ω hW ↦ by
      have h := mastCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW
      have hempty : (Finset.univ : Finset (Edge 1)) = ∅ := by
        ext ⟨z, hz⟩; exact Sym2.ind (fun u v hz ↦
          absurd (Subsingleton.elim u v) (Sym2.mk_isDiag_iff.not.mp hz)) z hz
      rwa [hempty, Finset.sum_empty] at h
    exact (integral_nonpos_of_ae hle0).trans (by positivity)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := hlog2.le.trans
    (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
  have hn_ge : N₀ ≤ n := le_of_mul_log_div_lt_one hn2 hpIoo.2 (by dsimp [M]; linarith) hp_lb
  have he_int : ∀ e : Edge n, Integrable (fun ω ↦ edgeCostFn r ω e.1) P := fun e ↦
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_edgeCostFn hr_meas e.1).aemeasurable).mp
      (by rwa [(hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq])
  let S_top : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1
  have hStop_int : Integrable S_top P := integrable_finsetSum Finset.univ fun e _ ↦ he_int e
  have hmast_int : Integrable (mastCost r) P :=
    hStop_int.mono' (measurable_mastCost hr_meas).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (mastCost_nonneg (fun x y ↦ (hr_pos x y).le) hW)]
      exact mastCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW)
  let E_d : Set (GraphConfig n S) := eventDeg ∅ A₀ B₀ p
  have hEd_meas : MeasurableSet E_d := measurableSet_eventDeg ∅ A₀ B₀ p
  rw [← integral_add_compl hEd_meas hmast_int]
  have h_on_Ed : ∫ ω in E_d, mastCost r ω ∂P ≤
      (2 + 4 * B₀ * C_tail / (1 - (2 : ℝ) ^ (1 - s))) * (n : ℝ) * y_n := by
    have hnn_Ed : 0 ≤ᵐ[P.restrict E_d] mastCost r :=
      ae_restrict_of_ae (hae_w.mono fun ω hW ↦ mastCost_nonneg (fun x y ↦ (hr_pos x y).le) hW)
    have hlin1 := lintegral_eventDeg_dyad_pow_le (A₀ := A₀) 1 hn1 μX μW hB₀ hpIoo.left
      (by push_cast; exact hs) hC_tail hy_pos hp hr_meas hr_symm htail
    have hlin1' : ∫⁻ ω in E_d,
        ENNReal.ofReal (2 * (n : ℝ) * y_n +
          ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y_n) * dyadCount r y_n j ω) ∂P ≤
        ENNReal.ofReal ((2 + 4 * B₀ * C_tail / (1 - (2 : ℝ) ^ (1 - s))) * (n : ℝ) * y_n) := by
      simpa only [pow_one, Nat.cast_one] using hlin1
    have hl_le : ∫⁻ ω in E_d, ENNReal.ofReal (mastCost r ω) ∂P ≤
        ENNReal.ofReal ((2 + 4 * B₀ * C_tail / (1 - (2 : ℝ) ^ (1 - s))) * (n : ℝ) * y_n) :=
      (lintegral_mono_ae (ae_restrict_of_ae (hae_w.mono fun ω hW ↦ ENNReal.ofReal_le_ofReal
        (mastCost_le_dyad hn1 (fun x y ↦ (hr_pos x y).le) hW hy_pos)))).trans hlin1'
    rw [← ofReal_integral_eq_lintegral_ofReal hmast_int.restrict hnn_Ed] at hl_le
    exact (ENNReal.ofReal_le_ofReal_iff
      (by have : 0 < 1 - (2 : ℝ) ^ (1 - s) := sub_pos.mpr hr_lt1; positivity)).mp hl_le
  have h_on_Edc : ∫ ω in E_dᶜ, mastCost r ω ∂P ≤ (n : ℝ) * y_n := by
    have hle_top : ∫ ω in E_dᶜ, mastCost r ω ∂P ≤ P.real E_dᶜ * ∫ ω, S_top ω ∂P :=
      (integral_mono_ae hmast_int.restrict hStop_int.restrict (ae_restrict_of_ae
        (hae_w.mono fun ω hW ↦
          mastCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW))).trans_eq <| by
        have hg_eq : (fun ω : GraphConfig n S ↦ ∑ e : Edge n, costPair r e
            (vertexMark ω, edgeWeight ω)) = S_top :=
          funext fun ω ↦ Finset.sum_congr rfl fun e _ ↦ costPair_apply hr_symm e ω
        rw [← hg_eq]; exact setIntegral_stateEvent_eq μX μW hp hEd_meas.compl
          (fun ω₁ ω₂ h ↦ not_congr (eventDeg_congr_edgeState ∅ A₀ B₀ p h))
          (Finset.measurable_sum Finset.univ fun e _ ↦ measurable_costPair hr_meas e)
    have hStop_le : ∫ ω, S_top ω ∂P ≤ (n : ℝ) ^ 2 * B_mom := by
      rw [integral_finsetSum Finset.univ fun e _ ↦ he_int e]
      refine (Finset.sum_le_sum fun e _ ↦ ((hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e
        ).integral_comp hc_int.aestronglyMeasurable).trans_le hc_mom).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2) hB_mom.le
    have hpos_N₀ : 0 ≤ (N₀ : ℝ) / Real.log 2 := div_nonneg (Nat.cast_nonneg N₀) hlog2.le
    have hp_M₁ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₁ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
    have hp_M₂ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₂ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
    have hEd_ge := hdeg_a (by omega) hpIoo hp_M₁ hdeg ∅ (by simp) μX μW
    have hEd_sum := measureReal_add_measureReal_compl hEd_meas (μ := P)
    rw [probReal_univ] at hEd_sum
    have hStop_nn : 0 ≤ ∫ ω, S_top ω ∂P := integral_nonneg_of_ae (hae_w.mono fun ω hW ↦
      Finset.sum_nonneg fun e _ ↦ edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW e.1)
    have hprod_le : P.real E_dᶜ * ∫ ω, S_top ω ∂P ≤ y₀ :=
      ((mul_le_mul (by linarith) hStop_le hStop_nn (Real.exp_pos _).le).trans_eq
        (by field_simp [hy₀.ne'] : Real.exp (-D₁ * (n : ℝ) * p) * ((n : ℝ) ^ 2 * B_mom) =
          y₀ * ((B_mom / y₀) * (n : ℝ) ^ 2 * Real.exp (-D₁ * (n : ℝ) * p)))).trans
        (mul_le_of_le_one_right hy₀.le (hexp_kill hn2 hpIoo.1 hp_M₂))
    exact hle_top.trans (hprod_le.trans (hy_n.trans
      (le_mul_of_one_le_left hy_pos.le (by exact_mod_cast hn1))))
  exact (add_le_add h_on_Ed h_on_Edc).trans_eq (by dsimp [γ]; ring)

/-! ### 3. Efron–Stein Deletion Surgery and Reusable Variance Bound (`s > 2`) -/

private lemma memLp_sum_and_mastCost {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_pos : ∀ x y, 0 < r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r)) :
    (∀ e : Edge n, MemLp (fun ω ↦ edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge)) ∧
      MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge) ∧
      MemLp (mastCost r) 2 (graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  have hc_lp : MemLp id 2 (edgeCostMeasure μX μW r) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hc_int2
  have he_lp : ∀ e : Edge n, MemLp (fun ω ↦ edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge) :=
    fun e ↦ hc_lp.comp_measurePreserving
      ⟨measurable_edgeCostFn hr_meas e.1, (hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq⟩
  have hStop : MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge) :=
    memLp_finsetSum Finset.univ fun e _ ↦ he_lp e
  refine ⟨he_lp, hStop, hStop.mono' (measurable_mastCost hr_meas).aestronglyMeasurable ?_⟩
  exact (ae_nonneg_edgeWeight μX hW_pos hp).mono fun ω hW ↦ by
    rw [Real.norm_of_nonneg (mastCost_nonneg (fun x y ↦ (hr_pos x y).le) hW)]
    exact mastCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW
private def mastDeleteVertex {n : ℕ} {S : Type} (r : S → S → ℝ) (v : Fin n)
    (ω : GraphConfig n S) : ℝ :=
  maxSpanningTreeCost ((randomGraph ω).induce {u : Fin n | u ≠ v})
    (fun e ↦ edgeCostFn r ω (Sym2.map Subtype.val e))
private def mastDeleteEdge {n : ℕ} {S : Type} (r : S → S → ℝ) (e : Edge n)
    (ω : GraphConfig n S) : ℝ :=
  maxSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (Function.update (edgeCostFn r ω) e.1 0)
private lemma mastDeleteEdge_eq {n : ℕ} {S : Type} (r : S → S → ℝ) (e : Edge n)
    (ω : GraphConfig n S) : mastDeleteEdge r e ω =
      maxSpanningTreeCost ((randomGraph ω).deleteEdges {e.1}) (edgeCostFn r ω) := by
  classical
  dsimp [mastDeleteEdge]; rw [maxSpanningTreeCost_def, maxSpanningTreeCost_def]
  congr 1; ext x; rw [mem_largestCompTreeCosts_iff, mem_largestCompTreeCosts_iff]
  refine exists_congr fun C ↦ exists_congr fun T ↦ and_congr_right fun _ ↦
    and_congr_right fun hTG ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hsum_eq : (∑ e' ∈ T.edgeFinset,
      Function.update (edgeCostFn r ω) e.1 0 (Sym2.map Subtype.val e')) =
      ∑ e' ∈ T.edgeFinset, edgeCostFn r ω (Sym2.map Subtype.val e') :=
    Finset.sum_congr rfl fun e' he' ↦ Sym2.ind (fun a b he' ↦ by
      have hadj : ((randomGraph ω).deleteEdges {e.1}).Adj a.1 b.1 := hTG (mem_edgeFinset.mp he')
      rw [deleteEdges_adj, mem_singleton_iff] at hadj
      rw [Sym2.map_mk]; exact Function.update_of_ne hadj.2 0 (edgeCostFn r ω)) e' he'
  rw [hsum_eq]
private def diffSum {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) : ℝ :=
  (∑ v : Fin n, (mastCost r ω - mastDeleteVertex r v ω) ^ 2) +
    ∑ e : Edge n, (mastCost r ω - mastDeleteEdge r e ω) ^ 2
private lemma variance_mastCost_le_integral_diffSum {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_pos : ∀ x y, 0 < r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r)) (hn1 : 1 ≤ n) :
    let P := graphMeasure μX μW pEdge
    Integrable (diffSum r) P ∧
      (∀ᵐ ω ∂P, diffSum r ω ≤ 2 * (n : ℝ) ^ 2 * (∑ e : Edge n, edgeCostFn r ω e.1) ^ 2) ∧
      variance (mastCost r) P ≤ ∫ ω, diffSum r ω ∂P := by
  intro P; have := isProbabilityMeasure_graphMeasure μX μW hp
  have hae_w := ae_nonneg_edgeWeight μX hW_pos hp
  obtain ⟨_, hStop_lp, hmast_lp⟩ :=
    memLp_sum_and_mastCost μX μW hW_pos hp hr_meas hr_pos hr_symm hc_int2
  let S_top : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1
  have hgV_meas : ∀ v : Fin n, Measurable (mastDeleteVertex (n := n) r v) := fun v ↦
    measurable_maxSpanningTreeCost_comp (SimpleGraph.measurable_iff_adj.mpr fun a b ↦
      (measurable_pi_apply b.1).comp ((measurable_pi_apply a.1).comp
        (SimpleGraph.measurable_adj.comp measurable_randomGraph)))
      (fun e ↦ measurable_edgeCostFn hr_meas (Sym2.map Subtype.val e))
  have hgV_indep : ∀ v ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ Sum.inl v → ω j = ω' j) →
      mastDeleteVertex r v ω = mastDeleteVertex r v ω' := fun v ω ω' hj ↦ by
    have hG : (randomGraph ω).induce {u : Fin n | u ≠ v} =
        (randomGraph ω').induce {u : Fin n | u ≠ v} := by
      ext a b; simp only [induce_adj, randomGraph_adj]
      exact exists_congr fun h ↦ by
        rw [edgeState_def, edgeState_def, hj (Sum.inr (mkEdge a.1 b.1 h)) (by simp)]
    have hc : (fun e : Sym2 {u : Fin n | u ≠ v} ↦ edgeCostFn r ω (Sym2.map Subtype.val e)) =
        (fun e ↦ edgeCostFn r ω' (Sym2.map Subtype.val e)) := by
      ext e; refine Sym2.ind (fun a b ↦ ?_) e; by_cases hab : a.1 = b.1
      · simp [hab]
      · simp only [Sym2.map_mk, edgeCostFn_mk hr_symm _ hab, vertexMark_def, edgeWeight_def]
        rw [hj (Sum.inl a.1) (fun h ↦ a.2 (Sum.inl.inj h)),
          hj (Sum.inl b.1) (fun h ↦ b.2 (Sum.inl.inj h)),
          hj (Sum.inr (mkEdge a.1 b.1 hab)) (by simp)]
    dsimp [mastDeleteVertex]; exact congrArg₂ maxSpanningTreeCost hG hc
  have hgV_le : ∀ v : Fin n, ∀ {ω : GraphConfig n S}, (∀ e, 0 ≤ edgeWeight ω e) →
      0 ≤ mastDeleteVertex r v ω ∧ mastDeleteVertex r v ω ≤ S_top ω := fun v {ω} hW ↦ by
    classical
    have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
    exact ⟨maxSpanningTreeCost_nonneg fun _ ↦ hc_nn _,
      ((maxSpanningTreeCost_le_edgeCost _ fun _ ↦ hc_nn _).trans_eq
        (edgeCost_map (Function.Embedding.subtype _) _ (edgeCostFn r ω)).symm).trans
        ((edgeCost_le_top _ hc_nn).trans_eq (edgeCost_top_eq_sum _))⟩
  have hgV_lp : ∀ v, MemLp (mastDeleteVertex r v) 2 P := fun v ↦
    hStop_lp.mono' (hgV_meas v).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (hgV_le v hW).1]; exact (hgV_le v hW).2)
  have hgE_meas : ∀ e : Edge n, Measurable (mastDeleteEdge (n := n) r e) := fun e ↦ by
    refine measurable_maxSpanningTreeCost_comp (SimpleGraph.measurable_iff_adj.mpr fun u v ↦ ?_)
      fun e' ↦ ?_
    · by_cases h : s(u, v) = e.1
      · simp [deleteEdges_adj, h]
      · simp only [deleteEdges_adj, mem_singleton_iff, h, not_false_eq_true, and_true]
        exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
          (SimpleGraph.measurable_adj.comp measurable_randomGraph))
    · by_cases h : e' = e.1
      · subst h; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne h]; exact measurable_edgeCostFn hr_meas e'
  have hgE_indep : ∀ e ω ω', (∀ j : Fin n ⊕ Edge n, j ≠ Sum.inr e → ω j = ω' j) →
      mastDeleteEdge r e ω = mastDeleteEdge r e ω' := fun e ω ω' hj ↦ by
    have hG : (randomGraph ω).deleteEdges {e.1} = (randomGraph ω').deleteEdges {e.1} := by
      ext u v; simp only [deleteEdges_adj, mem_singleton_iff, randomGraph_adj]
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
    dsimp [mastDeleteEdge]; exact congrArg₂ maxSpanningTreeCost hG hc
  have hgE_le : ∀ e : Edge n, ∀ {ω : GraphConfig n S}, (∀ e', 0 ≤ edgeWeight ω e') →
      0 ≤ mastDeleteEdge r e ω ∧ mastDeleteEdge r e ω ≤ S_top ω := fun e {ω} hW ↦ by
    classical
    rw [mastDeleteEdge_eq]; have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
    exact ⟨maxSpanningTreeCost_nonneg hc_nn,
      ((maxSpanningTreeCost_le_edgeCost _ hc_nn).trans (edgeCost_le_top _ hc_nn)).trans_eq
        (edgeCost_top_eq_sum _)⟩
  have hgE_lp : ∀ e, MemLp (mastDeleteEdge r e) 2 P := fun e ↦
    hStop_lp.mono' (hgE_meas e).aestronglyMeasurable (hae_w.mono fun ω hW ↦ by
      rw [Real.norm_of_nonneg (hgE_le e hW).1]; exact (hgE_le e hW).2)
  have hes := variance_le_sum_delete_sq_of_memLp μX μW hp (measurable_mastCost hr_meas) hmast_lp
    hgV_meas hgV_indep hgV_lp hgE_meas hgE_indep hgE_lp
  have hV_int : Integrable (fun ω ↦ ∑ v : Fin n, (mastCost r ω - mastDeleteVertex r v ω) ^ 2) P :=
    integrable_finsetSum Finset.univ fun v _ ↦ (hmast_lp.sub (hgV_lp v)).integrable_sq
  have hE_int : Integrable (fun ω ↦ ∑ e : Edge n, (mastCost r ω - mastDeleteEdge r e ω) ^ 2) P :=
    integrable_finsetSum Finset.univ fun e _ ↦ (hmast_lp.sub (hgE_lp e)).integrable_sq
  rw [← integral_finsetSum Finset.univ (f := fun v ω ↦ (mastCost r ω - mastDeleteVertex r v ω) ^ 2)
      fun v _ ↦ (hmast_lp.sub (hgV_lp v)).integrable_sq,
    ← integral_finsetSum Finset.univ (f := fun e ω ↦ (mastCost r ω - mastDeleteEdge r e ω) ^ 2)
      fun e _ ↦ (hmast_lp.sub (hgE_lp e)).integrable_sq, ← integral_add hV_int hE_int] at hes
  refine ⟨hV_int.add hE_int, hae_w.mono fun ω hW ↦ ?_, hes⟩
  have hm_nn := mastCost_nonneg (fun x y ↦ (hr_pos x y).le) hW
  have hm_le := mastCost_le_sum_edgeCostFn (fun x y ↦ (hr_pos x y).le) hW
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have he_card : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edge]; exact_mod_cast Nat.choose_le_pow n 2
  refine ((add_le_add (Finset.sum_le_sum fun v _ ↦ (by
      have := hgV_le v hW; nlinarith [sq_nonneg (mastCost r ω - mastDeleteVertex r v ω)] :
      (mastCost r ω - mastDeleteVertex r v ω) ^ 2 ≤ S_top ω ^ 2))
    (Finset.sum_le_sum fun e _ ↦ (by
      have := hgE_le e hW; nlinarith [sq_nonneg (mastCost r ω - mastDeleteEdge r e ω)] :
      (mastCost r ω - mastDeleteEdge r e ω) ^ 2 ≤ S_top ω ^ 2))).trans_eq
      (by simp [add_mul] : (∑ _v : Fin n, S_top ω ^ 2) + ∑ _e : Edge n, S_top ω ^ 2 =
        ((n : ℝ) + (Fintype.card (Edge n) : ℝ)) * S_top ω ^ 2)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
private lemma connected_deleteEdges_of_eventConn_pair {n : ℕ} (hn5 : 5 ≤ n) {S : Type}
    {A₀ B₀ p : ℝ} (hAnp : 4 ≤ A₀ * (n : ℝ) * p) {ω : GraphConfig n S}
    (hdeg : ω ∈ eventDeg ∅ A₀ B₀ p) (e : Edge n) (hconn_e : ω ∈ eventConn e.1.toFinset) :
    ((randomGraph ω).deleteEdges {e.1}).Connected := by
  classical
  let G := randomGraph ω; obtain ⟨z, hz⟩ := e
  refine Sym2.ind (fun u₁ v₁ hz hconn_e ↦ ?_) z hz hconn_e
  let Ge := G.deleteEdges {s(u₁, v₁)}; let B : Finset (Fin n) := s(u₁, v₁).toFinset
  have hB_mem : ∀ w : Fin n, w ∈ B ↔ w = u₁ ∨ w = v₁ := fun w ↦ by
    rw [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [eventConn_def, mem_ofPred_eq, graphRemove_def] at hconn_e
  have hVB_ne : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [hem, Finset.card_empty, zero_add, Finset.card_fin,
      Sym2.card_toFinset_of_not_isDiag _ hz] at hcard; omega
  obtain ⟨w₀, hw₀⟩ := hVB_ne; have hw₀B : w₀ ∉ B := (Finset.mem_sdiff.mp hw₀).2
  have hreach_out : ∀ w : Fin n, w ∉ B → Ge.Reachable w₀ w := fun w hwB ↦
    (hconn_e ⟨w₀, hw₀B⟩ ⟨w, hwB⟩).map ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab,
      fun heq ↦ by
        rw [mem_singleton_iff, Sym2.eq_iff] at heq
        exact heq.elim (fun h ↦ a.2 ((hB_mem a.1).mpr (Or.inl h.1)))
          (fun h ↦ a.2 ((hB_mem a.1).mpr (Or.inr h.1)))⟩⟩
  have hex_nb : ∀ x : Fin n, ∃ w : Fin n, w ∉ B ∧ Ge.Adj x w := fun x ↦ by
    rw [eventDeg_def, mem_ofPred_eq] at hdeg; have hx_deg := (hdeg x).1
    rw [degRemove_def, Finset.sdiff_empty, card_neighborFinset_eq_degree] at hx_deg
    have hdeg3 : 3 ≤ (G.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]; exact_mod_cast (by linarith : (3 : ℝ) ≤ G.degree x)
    have hdiff_pos : 0 < (G.neighborFinset x \ B).card := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset x) B
      have := (Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset x ∩ B ⊆ B)
        ).trans_eq (Sym2.card_toFinset_of_not_isDiag _ hz); omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos; obtain ⟨hw_nb, hwB⟩ := Finset.mem_sdiff.mp hw
    refine ⟨w, hwB, deleteEdges_adj.mpr ⟨(G.mem_neighborFinset x w).mp hw_nb, fun heq ↦ ?_⟩⟩
    rw [mem_singleton_iff, Sym2.eq_iff] at heq
    exact heq.elim (fun h ↦ hwB ((hB_mem w).mpr (Or.inr h.2)))
      (fun h ↦ hwB ((hB_mem w).mpr (Or.inl h.2)))
  refine (connected_iff_exists_forall_reachable Ge).mpr ⟨w₀, fun v ↦ ?_⟩
  by_cases hvB : v ∈ B
  · obtain ⟨w, hwB, hvw⟩ := hex_nb v; exact (hreach_out w hwB).trans hvw.symm.reachable
  · exact hreach_out v hvB
private lemma sum_vertex_neighbor_sq_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (c : Sym2 (Fin n) → ℝ) : ∑ v : Fin n, ∑ u ∈ T.neighborFinset v, (c s(v, u)) ^ 2 =
      2 * ∑ e : Edge n, if e.1 ∈ T.edgeFinset then (c e.1) ^ 2 else 0 := by
  classical
  have hinc : ∀ v : Fin n, ∑ u ∈ T.neighborFinset v, (c s(v, u)) ^ 2 =
      ∑ e ∈ T.edgeFinset, if v ∈ e then (c e) ^ 2 else 0 := fun v ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ ↦ s(v, u))
      (fun u hu ↦ Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((T.mem_neighborFinset v u).mp hu),
        Sym2.mem_mk_left v u⟩)
      (fun u₁ hu₁ _ _ heq ↦ (Sym2.eq_iff.mp heq).elim And.right
        fun h ↦ absurd h.2.symm ((T.mem_neighborFinset v u₁).mp hu₁).ne)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_filter, mem_edgeFinset] at he; refine Sym2.ind (fun a b he ↦ ?_) e he
    rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact ⟨b, (T.mem_neighborFinset v b).mpr he.1, rfl⟩
    · exact ⟨a, (T.mem_neighborFinset v a).mpr he.1.symm, Sym2.eq_swap⟩
  simp_rw [hinc]; rw [Finset.sum_comm]
  have he_two : ∀ e ∈ T.edgeFinset,
      (∑ v : Fin n, if v ∈ e then (c e) ^ 2 else 0) = 2 * (c e) ^ 2 := fun e he ↦ by
    have hcard : (Finset.univ.filter (fun v : Fin n ↦ v ∈ e)).card = 2 := by
      rw [show Finset.univ.filter (fun v : Fin n ↦ v ∈ e) = e.toFinset by
        ext v; simp [Sym2.mem_toFinset]]
      exact Sym2.card_toFinset_of_not_isDiag e (T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
  rw [Finset.sum_congr rfl he_two, ← Finset.mul_sum]; congr 1
  conv_lhs => rw [edgeFinset_eq_map_filter]
  rw [Finset.sum_map, Finset.sum_filter]; rfl
private def goodGraphEvent {n : ℕ} {S : Type} (a₀ b₀ p : ℝ) : Set (GraphConfig n S) :=
  eventDeg (∅ : Finset (Fin n)) a₀ (2 * b₀) p ∩ eventConn (∅ : Finset (Fin n)) ∩
    (⋂ v : Fin n, eventConn {v}) ∩ (⋂ e : Edge n, eventConn e.1.toFinset)
private lemma measurableSet_goodGraphEvent {n : ℕ} {S : Type} [MeasurableSpace S] (a₀ b₀ p : ℝ) :
    MeasurableSet (goodGraphEvent (n := n) (S := S) a₀ b₀ p) :=
  (((measurableSet_eventDeg ∅ a₀ (2 * b₀) p).inter (measurableSet_eventConn ∅)).inter
    (MeasurableSet.iInter fun v ↦ measurableSet_eventConn {v})).inter
    (MeasurableSet.iInter fun e ↦ measurableSet_eventConn e.1.toFinset)
private lemma goodGraphEvent_congr_edgeState {n : ℕ} {S : Type} (a₀ b₀ p : ℝ)
    {ω₁ ω₂ : GraphConfig n S} (h : edgeState ω₁ = edgeState ω₂) :
    ω₁ ∈ goodGraphEvent a₀ b₀ p ↔ ω₂ ∈ goodGraphEvent a₀ b₀ p :=
  (((eventDeg_congr_edgeState ∅ a₀ (2 * b₀) p h).and (eventConn_congr_edgeState ∅ h)).and
    (mem_iInter.trans <| (forall_congr' fun (v : Fin n) ↦
      eventConn_congr_edgeState {v} h).trans mem_iInter.symm)).and
    (mem_iInter.trans <| (forall_congr' fun (e : Edge n) ↦
      eventConn_congr_edgeState e.1.toFinset h).trans mem_iInter.symm)
private lemma diffSum_le_on_goodGraph {n : ℕ} (hn5 : 5 ≤ n) {S : Type} {a₀ b₀ p y_n : ℝ}
    (hb₀ : 0 < b₀) (hp0 : 0 < p) (hanp : 4 ≤ a₀ * (n : ℝ) * p) (hy_pos : 0 < y_n)
    {r : S → S → ℝ} (hr_pos : ∀ x y, 0 < r x y) {ω : GraphConfig n S}
    (hEg : ω ∈ goodGraphEvent a₀ b₀ p) (hW : ∀ e, 0 ≤ edgeWeight ω e) :
    diffSum r ω ≤ (8 * b₀ * (n : ℝ) * p + 1) * ((2 : ℝ) ^ 2 * (n : ℝ) * y_n ^ 2 +
      ∑' j : ℕ, ((2 : ℝ) ^ (j + 2) * y_n) ^ 2 * dyadCount r y_n j ω) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨⟨⟨hdeg_ω, hconn_0⟩, hconn_v⟩, hconn_e⟩ := hEg
  have hc_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW
  have hG_conn : (randomGraph ω).Connected := by
    rw [eventConn_def, mem_ofPred_eq, graphRemove_def] at hconn_0
    exact (Iso.connected_iff ⟨⟨Subtype.val, fun v ↦ ⟨v, Finset.notMem_empty v⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩).mp hconn_0
  obtain ⟨T, hTG, hT, hT_max⟩ := exists_isTree_edgeCost_eq_maxSpanningTreeCost hG_conn
    (edgeCostFn r ω)
  have hedge_sum : ∑ e : Edge n, (mastCost r ω - mastDeleteEdge r e ω) ^ 2 ≤
      ∑ e : Edge n, if e.1 ∈ T.edgeFinset then (edgeCostFn r ω e.1) ^ 2 else 0 :=
    Finset.sum_le_sum fun e _ ↦ by
      rw [mastCost_def, mastDeleteEdge_eq]
      have hGe :=
        connected_deleteEdges_of_eventConn_pair hn5 hanp hdeg_ω e (mem_iInter.mp hconn_e e)
      have hsq := pow_le_pow_left₀
        (sub_nonneg.mpr (maxSpanningTreeCost_deleteEdges_le hGe (edgeCostFn r ω)))
        (maxSpanningTreeCost_sub_deleteEdges_le hGe hTG hT hT_max hc_nn) 2
      split_ifs at hsq ⊢ <;> simpa using hsq
  have hvert_sum : ∑ v : Fin n, (mastCost r ω - mastDeleteVertex r v ω) ^ 2 ≤
      8 * b₀ * (n : ℝ) * p *
        ∑ e : Edge n, if e.1 ∈ T.edgeFinset then (edgeCostFn r ω e.1) ^ 2 else 0 := by
    have hv_each : ∀ v : Fin n, (mastCost r ω - mastDeleteVertex r v ω) ^ 2 ≤
        4 * b₀ * (n : ℝ) * p * ∑ u ∈ T.neighborFinset v, (edgeCostFn r ω s(v, u)) ^ 2 := fun v ↦ by
      have hcv := mem_iInter.mp hconn_v v; rw [eventConn_def, mem_ofPred_eq, graphRemove_def] at hcv
      have hGv : ((randomGraph ω).induce {u : Fin n | u ≠ v}).Connected :=
        (Iso.connected_iff ⟨⟨fun u ↦ ⟨u.1, Finset.notMem_singleton.mp u.2⟩,
          fun u ↦ ⟨u.1, Finset.notMem_singleton.mpr u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          Iff.rfl⟩).mp hcv
      rw [mastCost_def]; dsimp [mastDeleteVertex]
      have hdeg_T : ((T.neighborFinset v).card : ℝ) ≤ 4 * b₀ * (n : ℝ) * p := by
        have hle_G : ((T.neighborFinset v).card : ℝ) ≤ ((randomGraph ω).degree v : ℝ) := by
          rw [← card_neighborFinset_eq_degree]
          exact_mod_cast Finset.card_le_card fun u hu ↦
            ((randomGraph ω).mem_neighborFinset v u).mpr (hTG ((T.mem_neighborFinset v u).mp hu))
        rw [eventDeg_def, mem_ofPred_eq] at hdeg_ω; linarith [(hdeg_ω v).2]
      exact (pow_le_pow_left₀
        (sub_nonneg.mpr (maxSpanningTreeCost_induce_ne_le hG_conn hGv hc_nn))
        (maxSpanningTreeCost_sub_induce_ne_le hGv hTG hT hT_max hc_nn) 2).trans
        ((sq_sum_le_card_sum_sq (T.neighborFinset v) fun u ↦ edgeCostFn r ω s(v, u)).trans
          (mul_le_mul_of_nonneg_right hdeg_T (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    exact ((Finset.sum_le_sum fun v _ ↦ hv_each v).trans_eq (Finset.mul_sum _ _ _).symm).trans_eq
      (by rw [sum_vertex_neighbor_sq_eq]; ring)
  let F : Finset (Edge n) := Finset.univ.filter (fun e ↦ e.1 ∈ T.edgeFinset)
  have hF_card : F.card ≤ n := by
    have hTc := hT.card_edgeFinset
    rw [edgeFinset_eq_map_filter T, Finset.card_map, Fintype.card_fin] at hTc
    dsimp only [F]; omega
  have hF_state : ∀ e ∈ F, edgeState ω e = true := fun ⟨z, hz⟩ he ↦ by
    have heG := edgeFinset_mono hTG (Finset.mem_filter.mp he).2
    exact Sym2.ind (fun u v hz heG ↦ (randomGraph_adj_of_ne ω (Sym2.mk_isDiag_iff.not.mp hz)).mp
      (mem_edgeFinset.mp heG)) z hz heG
  have hrho := sum_subset_pow_le_dyad 2 (fun x y ↦ (hr_pos x y).le) hW hF_card hF_state hy_pos
  rw [Finset.sum_filter] at hrho; dsimp [diffSum]
  exact ((add_le_add hvert_sum hedge_sum).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hrho (by positivity))
private lemma prob_compl_goodGraph_le {n : ℕ} (hn2 : 2 ≤ n) {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {a₀ b₀ γ₀ p D₁ : ℝ} {pEdge : Edge n → ℝ} (hpIoo : p ∈ Ioo (0 : ℝ) 1)
    (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p)
    (hdeg_p : (graphMeasure μX μW pEdge).real (eventDeg ∅ a₀ (2 * b₀) p) ≥
      1 - Real.exp (-D₁ * (n : ℝ) * p))
    (hconn_p : ∀ B : Finset (Fin n), B.card ≤ 2 →
      (graphMeasure μX μW pEdge).real (eventConn B) ≥ 1 - Real.exp (-(a₀ * (n : ℝ) * p) / 4)) :
    (graphMeasure μX μW pEdge).real (goodGraphEvent a₀ b₀ p)ᶜ ≤
      3 * (n : ℝ) ^ 2 * Real.exp (-min D₁ (a₀ / 4) * (n : ℝ) * p) := by
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((uniformEdgeProb_iff.mp hconn).2.2.2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let D_min := min D₁ (a₀ / 4)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp_nn := mul_nonneg hn_pos.le hpIoo.1.le
  have hcompl_deg : P.real (eventDeg (S := S) ∅ a₀ (2 * b₀) p)ᶜ ≤
      Real.exp (-D_min * (n : ℝ) * p) := by
    have hs := measureReal_add_measureReal_compl
      (measurableSet_eventDeg (S := S) (∅ : Finset (Fin n)) a₀ (2 * b₀) p) (μ := P)
    rw [probReal_univ] at hs
    have hd : Real.exp (-D₁ * (n : ℝ) * p) ≤ Real.exp (-D_min * (n : ℝ) * p) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right (min_le_left D₁ (a₀ / 4)) hnp_nn; linarith only [this])
    linarith [hdeg_p]
  have hcompl_conn : ∀ B : Finset (Fin n), B.card ≤ 2 →
      P.real (eventConn (S := S) B)ᶜ ≤ Real.exp (-D_min * (n : ℝ) * p) := fun B hB ↦ by
    have h1 := hconn_p B hB
    have hs := measureReal_add_measureReal_compl (measurableSet_eventConn (S := S) B) (μ := P)
    rw [probReal_univ] at hs
    have hd : Real.exp (-(a₀ * (n : ℝ) * p) / 4) ≤ Real.exp (-D_min * (n : ℝ) * p) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right (min_le_right D₁ (a₀ / 4)) hnp_nn; linarith only [this])
    linarith
  rw [show (goodGraphEvent (S := S) a₀ b₀ p)ᶜ = (eventDeg ∅ a₀ (2 * b₀) p)ᶜ ∪ (eventConn ∅)ᶜ ∪
    (⋃ v : Fin n, (eventConn {v})ᶜ) ∪ (⋃ e : Edge n, (eventConn e.1.toFinset)ᶜ) by
    simp only [goodGraphEvent, compl_inter, compl_iInter]]
  have hu_v : P.real (⋃ v : Fin n, (eventConn {v})ᶜ) ≤ (n : ℝ) * Real.exp (-D_min * (n : ℝ) * p) :=
    (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun v _ ↦ hcompl_conn {v} (by simp)).trans_eq (by simp))
  have hu_e : P.real (⋃ e : Edge n, (eventConn e.1.toFinset)ᶜ) ≤
      (n : ℝ) ^ 2 * Real.exp (-D_min * (n : ℝ) * p) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun e _ ↦
      hcompl_conn e.1.toFinset (Sym2.card_toFinset_of_not_isDiag e.1 e.2).le).trans
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2)
            (Real.exp_pos _).le))
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hcard_sum : 1 + 1 + (n : ℝ) + (n : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  have hu1 := measureReal_union_le (μ := P)
    ((eventDeg (S := S) ∅ a₀ (2 * b₀) p)ᶜ ∪ (eventConn ∅)ᶜ ∪ ⋃ v : Fin n, (eventConn {v})ᶜ)
    (⋃ e : Edge n, (eventConn e.1.toFinset)ᶜ)
  have hu2 := measureReal_union_le (μ := P)
    ((eventDeg (S := S) ∅ a₀ (2 * b₀) p)ᶜ ∪ (eventConn ∅)ᶜ)
    (⋃ v : Fin n, (eventConn {v})ᶜ)
  have hu3 := measureReal_union_le (μ := P)
    (eventDeg (S := S) ∅ a₀ (2 * b₀) p)ᶜ (eventConn ∅)ᶜ
  dsimp only [P] at hcompl_deg hcompl_conn hu_v hu_e hu1 hu2 hu3
  nlinarith [hu1, hu2, hu3, hcompl_deg, hcompl_conn ∅ (by simp), hu_v, hu_e,
    Real.exp_pos (-D_min * (n : ℝ) * p)]

/-- **Reusable Efron–Stein + dyadic variance upper bound for `mastCost`** (`s > 2`): under
`UniformEdgeProb pEdge a₀ b₀ γ₀ p`, square-integrable edge costs with `E[c(e)²] ≤ B_mom`, and
dyadic tail bound `ccdf μ_cost (2 ^ (j + 1) * y_n) ≤ C_tail / ((2 ^ j) ^ s * (n * p))` with
`y_n ≥ y₀ > 0`, `Var(mastCost r) ≤ γ * n² * p * y_n²` for `p ≥ M * log n / n`. -/
theorem mastCost_variance_le_of_tail {a₀ b₀ γ₀ s C_tail y₀ B_mom : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hs : 2 < s) (hC_tail : 0 < C_tail) (hy₀ : 0 < y₀) (hB_mom : 0 < B_mom) :
    ∃ M > 0, ∃ γ > 0,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → M * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Iic 0) = 0 →
      ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r) →
        ∫ x, x ^ 2 ∂(edgeCostMeasure μX μW r) ≤ B_mom →
      ∀ {y_n : ℝ}, y₀ ≤ y_n →
        (∀ j : ℕ, ccdf (edgeCostMeasure μX μW r) ((2 : ℝ) ^ (j + 1) * y_n) ≤
          C_tail / (((2 : ℝ) ^ j) ^ s * ((n : ℝ) * p))) →
        variance (mastCost r) (graphMeasure μX μW pEdge) ≤
          γ * (n : ℝ) ^ 2 * p * y_n ^ 2 := by
  obtain ⟨M₁, hM₁, D₁, hD₁, N₁, hjoint⟩ := lemma_deg_b_joint ha₀ hb₀ hγ₀0 hγ₀1 2
  let D_min : ℝ := min D₁ (a₀ / 4); have hD_min : 0 < D_min := lt_min hD₁ (by positivity)
  obtain ⟨M₂, hM₂, hexp_kill⟩ := nat_pow_mul_exp_neg_le_one 8 hD_min
    (div_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hB_mom) (sq_pos_of_pos hy₀))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_lt1 : (2 : ℝ) ^ (2 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_rho : ℝ := 4 + 16 * (2 * b₀) * C_tail / (1 - (2 : ℝ) ^ (2 - s))
  have hC_rho : 0 < C_rho := by
    dsimp [C_rho]; have : 0 < 1 - (2 : ℝ) ^ (2 - s) := sub_pos.mpr hr_lt1; positivity
  let N₀ : ℕ := N₁ + 5
  let M : ℝ := (N₀ : ℝ) / Real.log 2 + 1 + M₁ + M₂ + (4 / a₀ + 1) / Real.log 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let γ : ℝ := (8 * b₀ + 1) * C_rho + 1
  refine ⟨M, hM_pos, γ, by dsimp [γ]; positivity, ?_⟩
  intro n hn1 p pEdge hconn hp_lb S _ μX _ μW _ hW_pos r hr_meas hr_pos hr_symm
    hc_int2 hc_mom2 y_n hy_n htail
  have hn2 : 2 ≤ n := two_le_of_uniformEdgeProb hn1 hconn
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨(uniformEdgeProb_iff.mp hconn).2.2.2.2.1, (uniformEdgeProb_iff.mp hconn).2.2.2.2.2.1⟩
  have hp0 : 0 < p := hpIoo.1
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((uniformEdgeProb_iff.mp hconn).2.2.2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_nn := hlog2.le.trans hlog_ge2
  have hM_terms : 0 ≤ (N₀ : ℝ) / Real.log 2 ∧ 0 < (4 / a₀ + 1) / Real.log 2 :=
    ⟨by positivity, by positivity⟩
  have hn_ge : N₀ ≤ n := le_of_mul_log_div_lt_one hn2 hpIoo.2 (by dsimp [M]; linarith) hp_lb
  have hy_pos : 0 < y_n := hy₀.trans_le hy_n; have hae_w := ae_nonneg_edgeWeight μX hW_pos hp
  obtain ⟨he_lp, hStop_lp, _⟩ :=
    memLp_sum_and_mastCost μX μW hW_pos hp hr_meas hr_pos hr_symm hc_int2
  obtain ⟨hdiff_int, hdiff_top, hes⟩ :=
    variance_mastCost_le_integral_diffSum μX μW hW_pos hp hr_meas hr_pos hr_symm hc_int2 hn1
  let S_top : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1
  have hEg_meas : MeasurableSet (goodGraphEvent (n := n) (S := S) a₀ b₀ p) :=
    measurableSet_goodGraphEvent a₀ b₀ p
  have hnp_ge : M * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hanp_ge4 : 4 ≤ a₀ * (n : ℝ) * p ∧ 1 ≤ (n : ℝ) * p := by
    have h1 : 4 / a₀ + 1 ≤ (n : ℝ) * p :=
      ((div_mul_cancel₀ (4 / a₀ + 1) hlog2.ne').symm.trans_le
        (mul_le_mul (by dsimp [M]; linarith) hlog_ge2 hlog2.le hM_pos.le)).trans hnp_ge
    exact ⟨((div_le_iff₀ ha₀).mp (by linarith : 4 / a₀ ≤ (n : ℝ) * p)).trans_eq (by ring),
      by linarith [div_pos (by norm_num : (0 : ℝ) < 4) ha₀]⟩
  let K : ℝ := 8 * b₀ * (n : ℝ) * p + 1; have hK_pos : 0 < K := by dsimp [K]; positivity
  rw [← integral_add_compl hEg_meas hdiff_int] at hes
  have hdiff_nn : ∀ ω : GraphConfig n S, 0 ≤ diffSum r ω := fun ω ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h_on_Eg : ∫ ω in goodGraphEvent a₀ b₀ p, diffSum r ω ∂P ≤
      (8 * b₀ + 1) * C_rho * (n : ℝ) ^ 2 * p * y_n ^ 2 := by
    have hl_le : ENNReal.ofReal (K⁻¹ * ∫ ω in goodGraphEvent a₀ b₀ p, diffSum r ω ∂P) ≤
        ENNReal.ofReal (C_rho * (n : ℝ) * y_n ^ 2) := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        (hdiff_int.const_mul K⁻¹).restrict
        (ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.mpr hK_pos.le) (hdiff_nn ω))]
      refine (setLIntegral_mono_ae' hEg_meas (hae_w.mono fun ω hW hEg ↦
        ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hK_pos).mpr
          (diffSum_le_on_goodGraph (by omega) hb₀ hp0 hanp_ge4.1 hy_pos hr_pos hEg hW)))).trans
        ((lintegral_mono_set
          (fun _ h ↦ h.1.1.1 : goodGraphEvent a₀ b₀ p ⊆ eventDeg ∅ a₀ (2 * b₀) p)).trans ?_)
      exact (lintegral_eventDeg_dyad_pow_le (A₀ := a₀) 2 hn1 μX μW (mul_pos two_pos hb₀) hp0
        (by push_cast; exact hs) hC_tail hy_pos hp hr_meas hr_symm htail).trans_eq
        (by push_cast; congr 1; dsimp [C_rho]; ring)
    have hK_le : K ≤ (8 * b₀ + 1) * (n : ℝ) * p := by dsimp [K]; linarith [hanp_ge4.2]
    exact (((inv_mul_le_iff₀ hK_pos).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      hl_le)).trans (mul_le_mul_of_nonneg_right hK_le (by positivity))).trans_eq (by ring)
  have h_on_Egc : ∫ ω in (goodGraphEvent a₀ b₀ p)ᶜ, diffSum r ω ∂P ≤
      (n : ℝ) ^ 2 * p * y_n ^ 2 := by
    have hle1 : ∫ ω in (goodGraphEvent a₀ b₀ p)ᶜ, diffSum r ω ∂P ≤
        2 * (n : ℝ) ^ 2 * (P.real (goodGraphEvent a₀ b₀ p)ᶜ * ∫ ω, S_top ω ^ 2 ∂P) := by
      refine (integral_mono_ae hdiff_int.restrict
        (hStop_lp.integrable_sq.const_mul _).restrict (ae_restrict_of_ae hdiff_top)).trans_eq ?_
      rw [integral_const_mul]; congr 1
      have hgsq : (fun ω : GraphConfig n S ↦
          (∑ e : Edge n, costPair r e (vertexMark ω, edgeWeight ω)) ^ 2) = fun ω ↦ S_top ω ^ 2 :=
        funext fun ω ↦ congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ ↦ costPair_apply hr_symm e ω)
      rw [← hgsq]
      exact setIntegral_stateEvent_eq μX μW hp hEg_meas.compl
        (fun ω₁ ω₂ h ↦ not_congr (goodGraphEvent_congr_edgeState a₀ b₀ p h))
        ((Finset.measurable_sum Finset.univ fun e _ ↦ measurable_costPair hr_meas e).pow_const 2)
    have hStop2_le : ∫ ω, S_top ω ^ 2 ∂P ≤ B_mom * (n : ℝ) ^ 4 := by
      have hcs : ∀ ω, S_top ω ^ 2 ≤ (n : ℝ) ^ 2 * ∑ e : Edge n, (edgeCostFn r ω e.1) ^ 2 :=
        fun ω ↦ (sq_sum_le_card_sum_sq Finset.univ fun e : Edge n ↦ edgeCostFn r ω e.1).trans
          (mul_le_mul_of_nonneg_right
            (by rw [Finset.card_univ, card_edge]; exact_mod_cast Nat.choose_le_pow n 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      refine ((integral_mono hStop_lp.integrable_sq
        ((integrable_finsetSum Finset.univ fun e _ ↦ (he_lp e).integrable_sq).const_mul _)
        hcs).trans_eq (by rw [integral_const_mul,
          integral_finsetSum Finset.univ fun e _ ↦ (he_lp e).integrable_sq])).trans ?_
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
        ((hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).integral_comp (f := fun x ↦ x ^ 2)
          hc_int2.aestronglyMeasurable).trans_le hc_mom2) (sq_nonneg _)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edge]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_pow n 2 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)
          hB_mom.le) (sq_nonneg _)).trans_eq (by ring)
    have hp_M₁ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₁ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
    have hp_M₂ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₂ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
    have hEgc_le := prob_compl_goodGraph_le hn2 μX μW hpIoo hconn
      (hjoint (by omega) hpIoo hp_M₁ hconn ∅ (by simp) μX μW).1
      (fun B hB ↦ (hjoint (by omega) hpIoo hp_M₁ hconn B hB μX μW).2)
    have hprod_le :
        2 * (n : ℝ) ^ 2 * (P.real (goodGraphEvent a₀ b₀ p)ᶜ * ∫ ω, S_top ω ^ 2 ∂P) ≤ y₀ ^ 2 :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul hEgc_le hStop2_le
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) (by positivity)).trans_eq
        (by dsimp [D_min]; field_simp [hy₀.ne']; ring :
          2 * (n : ℝ) ^ 2 * ((3 * (n : ℝ) ^ 2 * Real.exp (-min D₁ (a₀ / 4) * (n : ℝ) * p)) *
            (B_mom * (n : ℝ) ^ 4)) =
          y₀ ^ 2 * ((6 * B_mom / y₀ ^ 2) * (n : ℝ) ^ 8 * Real.exp (-D_min * (n : ℝ) * p)))).trans
        (mul_le_of_le_one_right (sq_nonneg y₀) (hexp_kill hn2 hp0 hp_M₂))
    have hn2p_ge1 : 1 ≤ (n : ℝ) ^ 2 * p := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [hanp_ge4.2]
    exact hle1.trans (hprod_le.trans
      ((pow_le_pow_left₀ hy₀.le hy_n 2).trans (le_mul_of_one_le_left (sq_nonneg y_n) hn2p_ge1)))
  exact hes.trans ((add_le_add h_on_Eg h_on_Egc).trans_eq (by dsimp [γ]; ring))

/-! ### 4. Inverse-CCDF Upper Bounds (`lemma_max_cst_up` and `thm_max_cst_up`) -/

private lemma edgeCostMeasure_Iic_zero_eq_zero {S : Type} [MeasurableSpace S]
    (μX : Measure S) {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (hr_pos : ∀ x y, 0 < r x y) :
    (edgeCostMeasure μX μW r) (Iic 0) = 0 := by
  rw [edgeCostMeasure_def]
  have hf : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [Measure.map_apply hf measurableSet_Iic,
    show (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) ⁻¹' Iic 0 = univ ×ˢ Iic 0 by
      ext ⟨⟨x, y⟩, w⟩; simp only [mem_preimage, mem_Iic, mem_prod, mem_univ, true_and]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (hr_pos x y),
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos (hr_pos x y).le h⟩,
    Measure.prod_prod, hW_pos, mul_zero]
private lemma integrable_id_and_le_of_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) (hmom2 : ∫ x, x ^ 2 ∂ν ≤ B) :
    Integrable id ν ∧ ∫ x, x ∂ν ≤ 1 + B := by
  have hint1 : Integrable id ν :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint2).integrable
      one_le_two
  have h12 : Integrable (fun x : ℝ ↦ (1 : ℝ) + x ^ 2) ν := (integrable_const 1).add hint2
  refine ⟨hint1, ((integral_mono hint1 h12 fun x ↦
    show x ≤ (1 : ℝ) + x ^ 2 by nlinarith [sq_nonneg (x - 1)]).trans_eq
      (show ∫ x, (1 : ℝ) + x ^ 2 ∂ν = 1 + ∫ x, x ^ 2 ∂ν by
        rw [integral_add (integrable_const 1) hint2, integral_const]; simp)).trans (by linarith)⟩
private lemma dyad_tail_of_scale_dom {C₀ x₀ s c₁ c₂ u : ℝ} (hC₀ : 0 < C₀) (hx₀ : 0 < x₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 3 ≤ u)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν_pos : ν (Iic 0) = 0) (μ_c : Measure ℝ)
    (hscale : ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x)
    (hdom : ∀ x > 0, c₁ * ccdf μ_c (c₂ * x) ≤ ccdf ν x) :
    let K := 1 + x₀ / invCcdf ν 2
    let y := c₂ * K * invCcdf ν u
    c₂ * invCcdf ν 2 ≤ y ∧ ∀ j : ℕ, ccdf μ_c ((2 : ℝ) ^ (j + 1) * y) ≤
      ((1 + C₀) / c₁) / (((2 : ℝ) ^ j) ^ s * u) := by
  intro K y; have hw₀_pos : 0 < invCcdf ν 2 := invCcdf_pos ν hν_pos one_lt_two
  have hu0 : 0 < u := by linarith
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [div_pos hx₀ hw₀_pos]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hH_ge : invCcdf ν 2 ≤ invCcdf ν u :=
    invCcdf_mono ν one_lt_two (by linarith : 1 < u) (by linarith : (2 : ℝ) ≤ u)
  have hH_pos : 0 < invCcdf ν u := hw₀_pos.trans_le hH_ge
  have hy_ge : c₂ * invCcdf ν 2 ≤ y := by
    dsimp [y]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((one_mul _).symm.trans_le (mul_le_mul hK_ge1 hH_ge hw₀_pos.le hK_pos.le)) hc₂.le
  have h2KH_gt : x₀ < 2 * (K * invCcdf ν u) := by
    have hx_le : x₀ ≤ K * invCcdf ν u := by
      have := mul_le_mul (by dsimp [K]; linarith : x₀ / invCcdf ν 2 ≤ K) hH_ge hw₀_pos.le hK_pos.le
      rwa [div_mul_cancel₀ _ hw₀_pos.ne'] at this
    linarith
  have hccdf_2KH : ccdf ν (2 * (K * invCcdf ν u)) ≤ 1 / u := by
    rw [← mul_assoc]; exact (ccdf_antitone ν ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * K) hH_pos.le))).trans
      (ccdf_invCcdf_le ν (by linarith : 1 < u))
  refine ⟨hy_ge, fun j ↦ ?_⟩
  have hdom_j : ccdf μ_c ((2 : ℝ) ^ (j + 1) * y) ≤
      c₁⁻¹ * ccdf ν ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) := by
    have hd := hdom ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) (by positivity)
    rw [show c₂ * ((2 : ℝ) ^ (j + 1) * (K * invCcdf ν u)) = (2 : ℝ) ^ (j + 1) * y by
      dsimp [y]; ring] at hd
    exact (le_inv_mul_iff₀ hc₁).mpr hd
  refine hdom_j.trans ?_; rcases j with _ | j
  · simp only [zero_add, pow_one, pow_zero, Real.one_rpow, one_mul]
    exact (mul_le_mul_of_nonneg_left hccdf_2KH (inv_nonneg.mpr hc₁.le)).trans
      ((by field_simp [hc₁.ne', hu0.ne'] : c₁⁻¹ * (1 / u) = (1 / c₁) / u).trans_le
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc₁.le) hu0.le))
  · rw [show (2 : ℝ) ^ (j + 1 + 1) * (K * invCcdf ν u) =
        (2 : ℝ) ^ (j + 1) * (2 * (K * invCcdf ν u)) by rw [pow_succ]; ring]
    have hpos_rpow : 0 < ((2 : ℝ) ^ (j + 1)) ^ s := Real.rpow_pos_of_pos (by positivity) _
    exact (mul_le_mul_of_nonneg_left
      (hscale ((2 : ℝ) ^ (j + 1)) (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero j))
        (2 * (K * invCcdf ν u)) h2KH_gt) (inv_nonneg.mpr hc₁.le)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hccdf_2KH (by positivity))
        (inv_nonneg.mpr hc₁.le)).trans
        ((by field_simp [hc₁.ne', hpos_rpow.ne', hu0.ne'] :
            c₁⁻¹ * (C₀ / ((2 : ℝ) ^ (j + 1)) ^ s * (1 / u)) =
              (C₀ / c₁) / (((2 : ℝ) ^ (j + 1)) ^ s * u)).trans_le
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc₁.le)
            (mul_pos hpos_rpow hu0).le)))
private lemma mastCost_moments_le_of_dom {a₀ b₀ γ₀ C₀ x₀ s c₁ c₂ B_c : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hC₀ : 0 < C₀) (hx₀ : 0 < x₀) (hs : 3 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hBc : 0 < B_c)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν_pos : ν (Iic 0) = 0)
    (hν_scale : ∀ a > 1, ∀ x > x₀, ccdf ν (a * x) ≤ (C₀ / a ^ s) * ccdf ν x) :
    ∃ M > 0, ∃ D_exp > 0, ∃ V_var > 0,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → M * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Iic 0) = 0 →
      ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r) →
        ∫ x, x ^ 2 ∂(edgeCostMeasure μX μW r) ≤ B_c →
        (∀ x > 0, c₁ * ccdf (edgeCostMeasure μX μW r) (c₂ * x) ≤ ccdf ν x) →
        (∫ ω, mastCost r ω ∂(graphMeasure μX μW pEdge) ≤
            D_exp * (n : ℝ) * invCcdf ν ((n : ℝ) * p)) ∧
          variance (mastCost r) (graphMeasure μX μW pEdge) ≤
            V_var * (n : ℝ) ^ 2 * p * (invCcdf ν ((n : ℝ) * p)) ^ 2 := by
  let w₀ : ℝ := invCcdf ν 2; have hw₀_pos : 0 < w₀ := invCcdf_pos ν hν_pos one_lt_two
  let K_ν : ℝ := 1 + x₀ / w₀; have hKν_pos : 0 < K_ν := by dsimp [K_ν]; positivity
  let C_tail : ℝ := (1 + C₀) / c₁; have hCtail_pos : 0 < C_tail := by dsimp [C_tail]; positivity
  obtain ⟨M₁, hM₁, γ₁, hγ₁, hexp_bd⟩ := mastCost_expectation_le_of_tail ha₀ (mul_pos two_pos hb₀)
    (by linarith : 1 < s) hCtail_pos (mul_pos hc₂ hw₀_pos) (by positivity : 0 < 1 + B_c)
  obtain ⟨M₂, hM₂, γ₂, hγ₂, hvar_bd⟩ := mastCost_variance_le_of_tail ha₀ hb₀ hγ₀0 hγ₀1
    (by linarith : 2 < s) hCtail_pos (mul_pos hc₂ hw₀_pos) hBc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := M₁ + M₂ + 3 / Real.log 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM_pos, γ₁ * (c₂ * K_ν), by positivity, γ₂ * (c₂ * K_ν) ^ 2, by positivity, ?_⟩
  intro n hn1 p pEdge hconn hp_lb S _ μX _ μW _ hW_pos r hr_meas hr_pos hr_symm hc_int2 hc_mom2 hdom
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  obtain ⟨hc_int1, hc_mom1⟩ := integrable_id_and_le_of_sq hc_int2 hc_mom2
  have hn2 : 2 ≤ n := two_le_of_uniformEdgeProb hn1 hconn
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨(uniformEdgeProb_iff.mp hconn).2.2.2.2.1, (uniformEdgeProb_iff.mp hconn).2.2.2.2.2.1⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_nn := hlog2.le.trans hlog_ge2
  have h3log2 : 0 < 3 / Real.log 2 := by positivity
  have hnp_ge3 : 3 ≤ (n : ℝ) * p := by
    have hnp : M * Real.log n ≤ (n : ℝ) * p := by
      have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have h1 := (mul_le_mul (by dsimp [M]; linarith : 3 / Real.log 2 ≤ M) hlog_ge2 hlog2.le
      hM_pos.le).trans hnp
    rwa [div_mul_cancel₀ (3 : ℝ) hlog2.ne'] at h1
  obtain ⟨hyn_ge, htail⟩ := dyad_tail_of_scale_dom hC₀ hx₀ hc₁ hc₂ hnp_ge3 ν hν_pos
    (edgeCostMeasure μX μW r) hν_scale hdom
  have hyn_ge' : c₂ * w₀ ≤ c₂ * K_ν * invCcdf ν ((n : ℝ) * p) := by simpa [w₀, K_ν] using hyn_ge
  have hp_M₁ := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₁ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
  have hp_M₂ := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M₂ ≤ M) hlog_nn) hn_pos.le).trans hp_lb
  exact ⟨(hexp_bd hn1 hpIoo hp_M₁ (lemma_deg_b_degCond hn2 hconn) μX μW hW_pos hr_meas hr_pos
      hr_symm hc_int1 hc_mom1 hyn_ge' htail).trans_eq (by dsimp [K_ν, w₀]; ring),
    (hvar_bd hn1 hconn hp_M₂ μX μW hW_pos hr_meas hr_pos hr_symm hc_int2 hc_mom2
      hyn_ge' htail).trans_eq (by dsimp [K_ν, w₀]; ring)⟩

/-- **Generic upper bounds for `mastCost` in terms of edge-cost inverse CCDF**: under
`UniformEdgeProb` and edge-cost CCDF scaling `ccdf μ_cost (a * x) ≤ (C₀ / a ^ s) * ccdf μ_cost x`
with `s > 3`, both `E[mastCost r] ≤ γ * n * invCcdf μ_cost (n * p)` and
`Var(mastCost r) ≤ γ * n² * p * (invCcdf μ_cost (n * p))²` hold for `p ≥ M * log n / n`. -/
theorem lemma_max_cst_up {a₀ b₀ γ₀ C₀ x₀ s : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hC₀ : 0 < C₀) (hx₀ : 0 < x₀) (hs : 3 < s)
    {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_pos : ∀ x y, 0 < r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hscale : ∀ a > 1, ∀ x > x₀,
      ccdf (edgeCostMeasure μX μW r) (a * x) ≤
        (C₀ / a ^ s) * ccdf (edgeCostMeasure μX μW r) x) :
    ∃ M > 0, ∃ γ > 0,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → M * Real.log n / n ≤ p →
        (∫ ω, mastCost r ω ∂(graphMeasure μX μW pEdge) ≤
            γ * (n : ℝ) * invCcdf (edgeCostMeasure μX μW r) ((n : ℝ) * p)) ∧
          variance (mastCost r) (graphMeasure μX μW pEdge) ≤
            γ * (n : ℝ) ^ 2 * p * (invCcdf (edgeCostMeasure μX μW r) ((n : ℝ) * p)) ^ 2 := by
  let μ_c := edgeCostMeasure μX μW r
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  have hIic_c : μ_c (Iic 0) = 0 := edgeCostMeasure_Iic_zero_eq_zero μX hW_pos hr_meas hr_pos
  obtain ⟨hc_int2, hc_mom2⟩ := lemma_hz_c μ_c (measure_mono_null Iio_subset_Iic_self hIic_c)
    hC₀ hx₀ (by linarith : 2 < s) hscale
  have hB₂_pos : 0 < 4 * x₀ ^ 2 + 2 * C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2)) := by
    have : 0 < (s - 2) * (2 : ℝ) ^ (2 - 0 + (s - 4)) := by
      rw [show (2 : ℝ) - 0 + (s - 4) = s - 2 by ring]
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _)
    rw [show (2 : ℝ) - 0 + (s - 4) = s - 2 by ring] at this
    positivity
  obtain ⟨M, hM, D_exp, hD, V_var, hV, hbd⟩ := mastCost_moments_le_of_dom ha₀ hb₀ hγ₀0 hγ₀1
    hC₀ hx₀ hs zero_lt_one zero_lt_one hB₂_pos μ_c hIic_c hscale
  refine ⟨M, hM, D_exp + V_var, by positivity, fun {n} hn1 {p} {pEdge} hconn hp_lb ↦ ?_⟩
  have hp0 : 0 < p := (uniformEdgeProb_iff.mp hconn).2.2.2.2.1
  obtain ⟨he, hv⟩ := hbd hn1 hconn hp_lb μX μW hW_pos hr_meas hr_pos hr_symm hc_int2 hc_mom2
    (fun x _ ↦ by rw [one_mul, one_mul])
  exact ⟨he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) (invCcdf_nonneg _ _)),
    hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hp0.le) (sq_nonneg _))⟩

/-- **Upper deviation, expectation, and variance bounds for `mastCost`**: under `UniformEdgeProb`,
edge-weight CCDF scaling `ccdf μW (a * x) ≤ (C₀ / a ^ s) * ccdf μW x` (`s > 3`), and stochastic
domination `c₁ * ccdf μ_cost (c₂ * x) ≤ ccdf μW x`, there exists `θ > 0` (uniform over `(S, μX, r)`
satisfying `E[r(X₁, X₂)²] ≤ δ_up`; the continuity and lower-moment parts of condition `(ii)` in
`thm_max_cst_low` are not needed for the upper bound) such that for `p ≥ θ * log n / n`:
1. `P(mastCost r ≤ θ * n * invCcdf μW (n * p)) ≥ 1 - θ⁻¹ * p`,
2. `E[mastCost r] ≤ θ * n * invCcdf μW (n * p)`,
3. `Var(mastCost r) ≤ θ * n² * p * (invCcdf μW (n * p))²`. -/
theorem thm_max_cst_up {a₀ b₀ γ₀ δ_up C₀ x₀ s c₁ c₂ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hδ_up : 0 < δ_up) (hC₀ : 0 < C₀) (hx₀ : 0 < x₀) (hs : 3 < s)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hW_scale : ∀ a > 1, ∀ x > x₀, ccdf μW (a * x) ≤ (C₀ / a ^ s) * ccdf μW x) :
    ∃ θ > 0,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → θ * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX) →
        ∫ q, (r q.1 q.2) ^ 2 ∂(μX.prod μX) ≤ δ_up →
        (∀ x > 0, c₁ * ccdf (edgeCostMeasure μX μW r) (c₂ * x) ≤ ccdf μW x) →
        (graphMeasure μX μW pEdge).real
            {ω | mastCost r ω ≤ θ * (n : ℝ) * invCcdf μW ((n : ℝ) * p)} ≥ 1 - θ⁻¹ * p ∧
          ∫ ω, mastCost r ω ∂(graphMeasure μX μW pEdge) ≤
            θ * (n : ℝ) * invCcdf μW ((n : ℝ) * p) ∧
          variance (mastCost r) (graphMeasure μX μW pEdge) ≤
            θ * (n : ℝ) ^ 2 * p * (invCcdf μW ((n : ℝ) * p)) ^ 2 := by
  obtain ⟨hW_int2, hW_mom2⟩ := lemma_hz_c μW (measure_mono_null Iio_subset_Iic_self hW_pos)
    hC₀ hx₀ (by linarith : 2 < s) hW_scale
  let B_W : ℝ := 4 * x₀ ^ 2 + 2 * C₀ * x₀ ^ 2 / ((s - 2) * (2 : ℝ) ^ (s - 2))
  have hBW_pos : 0 < B_W := by
    dsimp [B_W]; have : 0 < (s - 2) * (2 : ℝ) ^ (s - 2) := mul_pos (by linarith)
      (Real.rpow_pos_of_pos zero_lt_two _); positivity
  obtain ⟨M, hM, D_exp, hD, V_var, hV, hbd⟩ := mastCost_moments_le_of_dom ha₀ hb₀ hγ₀0 hγ₀1
    hC₀ hx₀ hs hc₁ hc₂ (mul_pos hδ_up hBW_pos) μW hW_pos hW_scale
  let θ : ℝ := M + 2 * D_exp + 4 * V_var + 3 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3log2 : 0 < 3 / Real.log 2 := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  refine ⟨θ, hθ_pos, ?_⟩
  intro n hn1 p pEdge hconn hp_lb S _ μX _ r hr_meas hr_pos hr_symm hr_int2 hr_up hdom
  have hn2 : 2 ≤ n := two_le_of_uniformEdgeProb hn1 hconn
  have hp0 : 0 < p := (uniformEdgeProb_iff.mp hconn).2.2.2.2.1
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((uniformEdgeProb_iff.mp hconn).2.2.2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp
  let P := graphMeasure μX μW pEdge; let μ_c := edgeCostMeasure μX μW r
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hc_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ_c ∧ ∫ x, x ^ 2 ∂μ_c ≤ δ_up * B_W := by
    have hf : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
      (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul measurable_snd
    have hfn_eq : (fun x : ℝ ↦ x ^ 2) ∘ (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) =
        fun q : (S × S) × ℝ ↦ (r q.1.1 q.1.2) ^ 2 * q.2 ^ 2 := by ext q; simp [mul_pow]
    refine ⟨by
        dsimp [μ_c]
        rw [edgeCostMeasure_def, integrable_map_measure
          (continuous_pow 2).measurable.aestronglyMeasurable hf.aemeasurable, hfn_eq]
        exact hr_int2.mul_prod hW_int2, ?_⟩
    dsimp [μ_c]; rw [edgeCostMeasure_def,
      integral_map hf.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_prod_mul (f := fun q : S × S ↦ (r q.1 q.2) ^ 2) (g := fun w : ℝ ↦ w ^ 2)]
    exact mul_le_mul hr_up hW_mom2 (integral_nonneg fun _ ↦ sq_nonneg _) hδ_up.le
  have hp_M := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [θ]; linarith : M ≤ θ) (hlog2.le.trans hlog_ge2))
    hn_pos.le).trans hp_lb
  obtain ⟨he_raw, hv_raw⟩ := hbd hn1 hconn hp_M μX μW hW_pos hr_meas hr_pos hr_symm
    hc_sq.1 hc_sq.2 hdom
  let H_n : ℝ := invCcdf μW ((n : ℝ) * p)
  have hnp_ge2 : (2 : ℝ) ≤ (n : ℝ) * p := by
    have hnp : θ * Real.log n ≤ (n : ℝ) * p := by
      have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have h1 := (mul_le_mul (by dsimp [θ]; linarith : 3 / Real.log 2 ≤ θ) hlog_ge2 hlog2.le
      hθ_pos.le).trans hnp
    rw [div_mul_cancel₀ (3 : ℝ) hlog2.ne'] at h1; linarith
  have hHn_pos : 0 < H_n := (invCcdf_pos μW hW_pos one_lt_two).trans_le
    (invCcdf_mono μW one_lt_two (show (1 : ℝ) < (n : ℝ) * p by linarith) hnp_ge2)
  refine ⟨?_, he_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [θ]; linarith : D_exp ≤ θ) hn_pos.le) hHn_pos.le),
    hv_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [θ]; linarith : V_var ≤ θ) (sq_nonneg _))
        hp0.le) (sq_nonneg _))⟩
  have hmast_lp := (memLp_sum_and_mastCost μX μW hW_pos hp hr_meas hr_pos hr_symm hc_sq.1).2.2
  let t_dev : ℝ := (θ / 2) * (n : ℝ) * H_n; have ht_pos : 0 < t_dev := by dsimp [t_dev]; positivity
  have hsub_compl : {ω : GraphConfig n S | mastCost r ω ≤ θ * (n : ℝ) * H_n}ᶜ ⊆
      {ω | t_dev ≤ |mastCost r ω - ∫ ω', mastCost r ω' ∂P|} := fun ω hω ↦ by
    have hgt : θ * (n : ℝ) * H_n < mastCost r ω := not_le.mp hω
    have hmean_le : ∫ ω', mastCost r ω' ∂P ≤ (θ / 2) * (n : ℝ) * H_n :=
      he_raw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [θ]; linarith : D_exp ≤ θ / 2) hn_pos.le) hHn_pos.le)
    rw [mem_ofPred_eq]; dsimp [t_dev]; exact le_trans (by linarith) (le_abs_self _)
  have hcheb_p : P {ω | mastCost r ω ≤ θ * (n : ℝ) * H_n}ᶜ ≤ ENNReal.ofReal (θ⁻¹ * p) :=
    (measure_mono hsub_compl).trans ((meas_ge_le_variance_div_sq hmast_lp ht_pos).trans
      (ENNReal.ofReal_le_ofReal <| ((div_le_div_of_nonneg_right hv_raw (sq_nonneg _)).trans_eq
        (by dsimp [t_dev]; field_simp [hθ_pos.ne', hn_pos.ne', hHn_pos.ne']; ring :
          (V_var * (n : ℝ) ^ 2 * p * H_n ^ 2) / t_dev ^ 2 = (4 * V_var / θ ^ 2) * p)).trans
        ((mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by dsimp [θ]; linarith : 4 * V_var ≤ θ) (sq_nonneg _))
          hp0.le).trans_eq (by field_simp [hθ_pos.ne']))))
  have hcompl_real : P.real {ω | mastCost r ω ≤ θ * (n : ℝ) * H_n}ᶜ ≤ θ⁻¹ * p := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_p).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsum := measureReal_add_measureReal_compl
    (s := {ω : GraphConfig n S | mastCost r ω ≤ θ * (n : ℝ) * H_n})
    (measurableSet_le (measurable_mastCost hr_meas) measurable_const) (μ := P)
  rw [probReal_univ] at hsum; dsimp [P, H_n] at hcompl_real hsum ⊢; linarith

end Papers.arxiv_2609_26162
end
