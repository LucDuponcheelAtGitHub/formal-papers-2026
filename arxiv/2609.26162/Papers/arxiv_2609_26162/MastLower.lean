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

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Lower Deviation Bounds for Maximum Cost Spanning Trees

Quasi lower deviation bound (`mast_lower_bound_weak`) and high-probability lower bound
(`thm_max_cst_low`) for `mastCost` from Sections 2 and 4 of Ganesan (`arXiv:2609.26162` (`v1`)).

-/

public section
noncomputable section
namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Heavy Subgraph, Degree Sums, and Edge Expectations -/

private lemma connected_iff_mem_eventConn_empty {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    ω ∈ eventConn (∅ : Finset (Fin n)) ↔ (randomGraph ω).Connected := by
  rw [eventConn_def, mem_ofPred_eq, graphRemove_def]; exact Iso.connected_iff
    ⟨⟨Subtype.val, fun v ↦ ⟨v, Finset.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
private lemma card_edgeFinset_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) = ∑ e : Edge n, if e.1 ∈ G.edgeFinset then (1 : ℝ) else 0 := by
  have heq : G.edgeFinset = ((Finset.univ : Finset (Edge n)).filter
      (fun e ↦ e.1 ∈ G.edgeFinset)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun hz ↦ ⟨z, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hz), hz, rfl⟩,
      fun ⟨_, _, hz, rfl⟩ ↦ hz⟩
  conv_lhs => rw [heq]
  rw [Finset.card_map, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
private lemma measure_not_nonneg_edgeWeight_eq_zero {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    (graphMeasure μX μW pEdge) {ω | ¬ ∀ e : Edge n, 0 ≤ edgeWeight ω e} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null (s := fun e : Edge n ↦
    (fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) fun e ↦ ?_)
  · simp only [mem_ofPred_eq, not_forall, not_le] at hω; obtain ⟨e, he⟩ := hω
    exact mem_iUnion.mpr ⟨e, he.le⟩
  · rwa [← (hasLaw_edgeWeight μX μW hp e).map_eq,
      Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
private def heavyGraph {n : ℕ} (t : ℝ) (s : Edge n → Bool) (w : Edge n → ℝ) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, s (mkEdge u v h) = true ∧ t < w (mkEdge u v h)
  symm := ⟨fun _ _ ⟨h, hs, hw⟩ ↦ ⟨h.symm, by rwa [mkEdge_swap], by rwa [mkEdge_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩
private abbrev heavySubgraph {n : ℕ} {S : Type} (t : ℝ) (ω : GraphConfig n S) :
    SimpleGraph (Fin n) := heavyGraph t (edgeState ω) (edgeWeight ω)
private instance instDecidableRelHeavyGraphAdj {n : ℕ} (t : ℝ) (s : Edge n → Bool)
    (w : Edge n → ℝ) : DecidableRel (heavyGraph t s w).Adj := fun u v ↦
  if h : u = v then isFalse fun ⟨hne, _⟩ ↦ hne h else decidable_of_iff
    (s (mkEdge u v h) = true ∧ t < w (mkEdge u v h)) ⟨fun hsw ↦ ⟨h, hsw⟩, fun ⟨_, hsw⟩ ↦ hsw⟩
private lemma heavyGraph_neg_one_eq_randomGraph {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    heavyGraph (-1) (edgeState ω) (fun _ ↦ 0) = randomGraph ω := by
  ext u v; simp [heavyGraph, randomGraph_adj]
private lemma card_heavyGraph_edgeFinset {n : ℕ} (t : ℝ) (s : Edge n → Bool) (w : Edge n → ℝ) :
    ((heavyGraph t s w).edgeFinset.card : ℝ) =
      ∑ e : Edge n, if s e = true ∧ t < w e then (1 : ℝ) else 0 := by
  rw [card_edgeFinset_eq_sum]
  refine Finset.sum_congr rfl fun ⟨z, hz⟩ _ ↦ if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine Sym2.ind (fun u v hz ↦ ?_) z hz; rw [mem_edgeFinset]
  exact ⟨fun ⟨_, hsw⟩ ↦ hsw, fun hsw ↦ ⟨Sym2.mk_isDiag_iff.not.mp hz, hsw⟩⟩
private lemma degree_heavyGraph_eq {n : ℕ} (t : ℝ) (s : Edge n → Bool) (w : Edge n → ℝ)
    (u : Fin n) : ((heavyGraph t s w).degree u : ℝ) = ∑ v ∈ Finset.univ.erase u,
      if h : v = u then 0 else if s (mkEdge v u h) = true ∧ t < w (mkEdge v u h) then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hnb : (heavyGraph t s w).neighborFinset u =
      (Finset.univ.erase u).filter (fun v ↦ (heavyGraph t s w).Adj v u) := by
    ext v; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, adj_comm]
    exact ⟨fun h ↦ ⟨((heavyGraph t s w).ne_of_adj h).symm, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hnb, Finset.sum_filter]; exact Finset.sum_congr rfl fun v hv ↦ by
    simp [Finset.ne_of_mem_erase hv, heavyGraph]
private lemma measurable_heavyPair_ind (t : ℝ) :
    Measurable (fun bw : Bool × ℝ ↦ if bw.1 = true ∧ t < bw.2 then (1 : ℝ) else 0) :=
  Measurable.ite (((MeasurableSet.of_discrete (s := {true})).preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd)) measurable_const measurable_const
private lemma measurableSet_heavyGraph_cfg {n : ℕ} {S : Type} [MeasurableSpace S] (t : ℝ)
    (Q : SimpleGraph (Fin n) → Prop) :
    MeasurableSet {ω : GraphConfig n S | Q (heavySubgraph t ω)} := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  have hm : Measurable (heavySubgraph t : GraphConfig n S → SimpleGraph (Fin n)) := by
    rw [SimpleGraph.measurable_iff_adj]; intro u v; by_cases h : u = v
    · subst h; simp only [heavySubgraph, heavyGraph, ne_eq, not_true_eq_false, IsEmpty.exists_iff]
      exact measurable_const
    · simp only [heavySubgraph, heavyGraph, ne_eq, h, not_false_eq_true, exists_true_left]
      refine measurable_to_prop ?_; rw [Set.preimage_singleton_true]
      exact ((MeasurableSet.of_discrete (s := {true})).preimage
        (measurable_edgeState (mkEdge u v h))).inter
        (measurableSet_lt measurable_const (measurable_edgeWeight (mkEdge u v h)))
  exact hm (MeasurableSet.of_discrete (s := {H | Q H}))
private lemma integral_heavy_ind_eq {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW] {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) (t : ℝ) (e : Edge n) :
    ∫ ω, (if edgeState ω e = true ∧ t < edgeWeight ω e then (1 : ℝ) else 0)
      ∂(graphMeasure μX μW pEdge) = pEdge e * ccdf μW t := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  let fs : (Edge n → Bool) → ℝ := fun s ↦ if s e = true then 1 else 0
  let fw : (Fin n → S) × (Edge n → ℝ) → ℝ := fun xw ↦ if t < xw.2 e then 1 else 0
  have hfw : Measurable fw := Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply e).comp measurable_snd)) measurable_const measurable_const
  have heq : (fun ω : GraphConfig n S ↦
      if edgeState ω e = true ∧ t < edgeWeight ω e then (1 : ℝ) else 0) =
      fun ω ↦ fs (edgeState ω) * fw (vertexMark ω, edgeWeight ω) := by
    ext ω; dsimp [fs, fw]; split_ifs <;> simp_all
  rw [heq, (indepFun_edgeState_mark_weight μX μW hp).integral_fun_comp_mul_comp
    (measurable_fst.comp (splitConfig n S).measurable).aemeasurable
    (measurable_snd.comp (splitConfig n S).measurable).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable hfw.aestronglyMeasurable]
  have hs : (fun ω : GraphConfig n S ↦ fs (edgeState ω)) =
      ((fun ω ↦ edgeState ω e) ⁻¹' {true}).indicator 1 := by
    ext ω; dsimp [fs]; by_cases h : edgeState ω e = true <;> simp [h]
  have hw : (fun ω : GraphConfig n S ↦ fw (vertexMark ω, edgeWeight ω)) =
      ((fun ω ↦ edgeWeight ω e) ⁻¹' Ioi t).indicator 1 := by
    ext ω; dsimp [fw]; by_cases h : t < edgeWeight ω e <;> simp [h]
  rw [hs, integral_indicator_one ((MeasurableSet.of_discrete (s := {true})).preimage
      (measurable_edgeState e)), measureReal_def, ← Measure.map_apply (measurable_edgeState e)
      (MeasurableSet.of_discrete (s := {true})), (hasLaw_edgeState μX μW hp e).map_eq,
    bernoulliBoolMeasure_singleton_true, ENNReal.toReal_ofReal (hp e).1, hw,
    integral_indicator_one (measurableSet_Ioi.preimage (measurable_edgeWeight e)), measureReal_def,
    ← Measure.map_apply (measurable_edgeWeight e) measurableSet_Ioi,
    (hasLaw_edgeWeight μX μW hp e).map_eq, ← measureReal_def, ← ccdf_def]

/-! ### 2. Chebyshev Inequality on Vertex-Disjoint Matchings -/

private def symMarkCost {n : ℕ} {S : Type} (r : S → S → ℝ) (x : Fin n → S) (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (r (x u) (x v) + r (x v) (x u)) / 2,
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e
private lemma symMarkCost_mk {n : ℕ} {S : Type} {r : S → S → ℝ} (hr_symm : ∀ a b, r a b = r b a)
    (x : Fin n → S) (u v : Fin n) : symMarkCost r x s(u, v) = r (x u) (x v) := by
  simp only [symMarkCost, Sym2.lift_mk, hr_symm (x v) (x u)]; ring
private lemma chebyshev_matching_marks {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    [IsProbabilityMeasure μX] {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_pos : ∀ a b, 0 < r a b) (hr_symm : ∀ a b, r a b = r b a)
    (hr_int2 : Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX))
    {M : Finset (Sym2 (Fin n))} (hM_nodiag : ∀ e ∈ M, ¬ e.IsDiag)
    (hM_disj : (M : Set (Sym2 (Fin n))).Pairwise (fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M.card) :
    (Measure.pi fun _ : Fin n ↦ μX)
      {x | ∑ e ∈ M, symMarkCost r x e < (k : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) / 2} ≤
      ENNReal.ofReal (4 * variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX) /
        ((k : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2)) := by
  let πX := Measure.pi (fun _ : Fin n ↦ μX); let μ_m := ∫ q, r q.1 q.2 ∂(μX.prod μX)
  let σ_m_sq := variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX)
  have hr_lp : MemLp (fun q : S × S ↦ r q.1 q.2) 2 (μX.prod μX) :=
    (memLp_two_iff_integrable_sq hr_meas.aestronglyMeasurable).mpr hr_int2
  have hμ_pos : 0 < μ_m := by
    have hsupp : Function.support (fun q : S × S ↦ r q.1 q.2) = Set.univ :=
      Set.eq_univ_of_forall fun q ↦ (hr_pos q.1 q.2).ne'
    dsimp [μ_m]; rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun q : S × S ↦
      (hr_pos q.1 q.2).le) (hr_lp.integrable one_le_two), hsupp, measure_univ]; exact zero_lt_one
  let Y : Sym2 (Fin n) → (Fin n → S) → ℝ := fun e x ↦ symMarkCost r x e
  have hY_law : ∀ e ∈ M, MemLp (Y e) 2 πX ∧ (∫ x, Y e x ∂πX) = μ_m ∧
      variance (Y e) πX = σ_m_sq := fun e he ↦ by
    have hnd := hM_nodiag e he; refine Sym2.ind (fun u v hnd ↦ ?_) e hnd
    have hmp :=
      TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μX) (Sym2.mk_isDiag_iff.not.mp hnd)
    rw [show Y s(u, v) = (fun q : S × S ↦ r q.1 q.2) ∘ (fun x : Fin n → S ↦ (x u, x v)) from
      funext fun x ↦ symMarkCost_mk hr_symm x u v]
    have hrm : Measurable (fun q : S × S ↦ r q.1 q.2) := hr_meas
    refine ⟨hr_lp.comp_measurePreserving hmp, ?_, ?_⟩
    · dsimp [πX, μ_m]; rw [← hmp.map_eq, integral_map hmp.aemeasurable hrm.aestronglyMeasurable]
    · dsimp [πX, σ_m_sq]; rw [← hmp.map_eq, variance_map hrm.aemeasurable hmp.aemeasurable]
  have hY_indep : (M : Set (Sym2 (Fin n))).Pairwise (fun e₁ e₂ ↦ IndepFun (Y e₁) (Y e₂) πX) := by
    intro e₁ he₁ e₂ he₂ hne; have hdisj_v := hM_disj he₁ he₂ hne
    refine Sym2.ind (fun u₁ v₁ hdisj_v ↦ Sym2.ind (fun u₂ v₂ hdisj_v ↦ ?_) e₂ hdisj_v) e₁ hdisj_v
    let mb := fun {S₀ : Set (Fin n)} {i : Fin n} (hi : i ∈ S₀) ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun j (x : Fin n → S) ↦ x j) (S := S₀) hi
    have hST : Disjoint ({u₁, v₁} : Set (Fin n)) {u₂, v₂} := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hdisj_v w (by rcases hw₁ with rfl | rfl <;> simp) (by rcases hw₂ with rfl | rfl <;> simp)
    rw [show Y s(u₁, v₁) = fun x ↦ r (x u₁) (x v₁) from funext fun x ↦ symMarkCost_mk hr_symm x _ _,
      show Y s(u₂, v₂) = fun x ↦ r (x u₂) (x v₂) from funext fun x ↦ symMarkCost_mk hr_symm x _ _]
    exact TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((iIndepFun_pi (μ := fun _ : Fin n ↦ μX) fun _ ↦ aemeasurable_id).precomp
        Subtype.val_injective) (fun i _ ↦ measurable_pi_apply i) hST
      (hr_meas.comp ((mb (by simp)).prodMk (mb (by simp))))
      (hr_meas.comp ((mb (by simp)).prodMk (mb (by simp))))
  let U : (Fin n → S) → ℝ := ∑ e ∈ M, Y e
  have hU_lp : MemLp U 2 πX := memLp_finsetSum' M fun e he ↦ (hY_law e he).1
  have hU_mean : ∫ x, U x ∂πX = (M.card : ℝ) * μ_m := by
    change (∫ x, (∑ e ∈ M, Y e) x ∂πX) = _; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum M fun e he ↦ (hY_law e he).1.integrable one_le_two]
    simp_rw [Finset.sum_congr rfl fun e he ↦ (hY_law e he).2.1, Finset.sum_const, nsmul_eq_mul]
  have hU_var : variance U πX = (M.card : ℝ) * σ_m_sq := by
    rw [IndepFun.variance_sum (fun e he ↦ (hY_law e he).1) hY_indep]
    simp_rw [Finset.sum_congr rfl fun e he ↦ (hY_law e he).2.2, Finset.sum_const, nsmul_eq_mul]
  have hL_pos : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have hkL : (k : ℝ) ≤ M.card := by exact_mod_cast hkM
  have hsub : {x : Fin n → S | ∑ e ∈ M, symMarkCost r x e < (k : ℝ) * μ_m / 2} ⊆
      {x | (M.card : ℝ) * μ_m / 2 ≤ |U x - ∫ x', U x' ∂πX|} := fun x hx ↦ by
    change ∑ e ∈ M, Y e x < (k : ℝ) * μ_m / 2 at hx
    rw [mem_ofPred_eq, hU_mean]; dsimp [U]; rw [Finset.sum_apply x M Y]
    exact le_trans (by nlinarith) (neg_le_abs _)
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hU_lp (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [hU_var, show (M.card : ℝ) * σ_m_sq / ((M.card : ℝ) * μ_m / 2) ^ 2 =
      4 * σ_m_sq / ((M.card : ℝ) * μ_m ^ 2) by field_simp [hL_pos.ne', hμ_pos.ne']; ring]
  have hσ_nn : 0 ≤ σ_m_sq := variance_nonneg _ _; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hkL (sq_nonneg μ_m))
private lemma prob_mastCost_ge_of_heavy_matching {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_pos : ∀ a b, 0 < r a b)
    (hr_symm : ∀ a b, r a b = r b a)
    (hr_int2 : Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX)) {t : ℝ} (ht0 : 0 ≤ t)
    {k : ℕ} (hk1 : 1 ≤ k) : (graphMeasure μX μW pEdge).real
      (eventConn ∅ ∩ {ω | t * ((k : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) / 2) ≤ mastCost r ω}) ≥
      (graphMeasure μX μW pEdge).real
        (eventConn ∅ ∩ {ω | ∃ M, IsMatching (heavySubgraph t ω) M ∧ k ≤ M.card}) -
        4 * variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX) /
          ((k : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := fun e ↦ isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  let P := graphMeasure μX μW pEdge; let μ_m := ∫ q, r q.1 q.2 ∂(μX.prod μX)
  let σ_m_sq := variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX)
  let πB : Measure (Edge n → Bool) := Measure.pi fun e ↦ bernoulliBoolMeasure (pEdge e)
  let πX := Measure.pi fun _ : Fin n ↦ μX; let πW := Measure.pi fun _ : Edge n ↦ μW
  let A : Set (GraphConfig n S) := eventConn ∅ ∩ {ω | t * ((k : ℝ) * μ_m / 2) ≤ mastCost r ω}
  let E_match : Set (GraphConfig n S) :=
    eventConn ∅ ∩ {ω | ∃ M, IsMatching (heavySubgraph t ω) M ∧ k ≤ M.card}
  let E' : Set (GraphConfig n S) := E_match ∩ {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}
  have hA_meas : MeasurableSet A := (measurableSet_eventConn ∅).inter
    (measurableSet_le measurable_const (measurable_mastCost hr_meas))
  have hEm_meas : MeasurableSet E_match := (measurableSet_eventConn ∅).inter
    (measurableSet_heavyGraph_cfg t fun H ↦ ∃ M, IsMatching H M ∧ k ≤ M.card)
  have hEw_meas : MeasurableSet {ω : GraphConfig n S | ∀ e : Edge n, 0 ≤ edgeWeight ω e} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter fun e ↦ measurableSet_le
      (measurable_const : Measurable fun _ : GraphConfig n S ↦ (0 : ℝ)) (measurable_edgeWeight e)
  have hE'_eq : P.real E' = P.real E_match := by
    have h0 : P (E_match \ {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) (measure_not_nonneg_edgeWeight_eq_zero μX hW_pos hp)
    rw [measureReal_def, measureReal_def]; congr 1
    rw [← measure_inter_add_sdiff E_match hEw_meas, h0, add_zero]
  let φ := splitConfig n S; have hmp := measurePreserving_splitConfig μX μW hp
  have hU_meas : MeasurableSet (φ.symm ⁻¹' (E' \ A)) :=
    φ.symm.measurable ((hEm_meas.inter hEw_meas).diff hA_meas)
  have hprod : P (E' \ A) = ∫⁻ s, (∫⁻ w, πX {x | φ.symm (s, (x, w)) ∈ E' \ A} ∂πW) ∂πB := by
    have hpre : P (E' \ A) = (πB.prod (πX.prod πW)) (φ.symm ⁻¹' (E' \ A)) := by
      change (graphMeasure μX μW pEdge) (E' \ A) =
        ((Measure.pi fun e ↦ bernoulliBoolMeasure (pEdge e)).prod ((Measure.pi fun _ ↦ μX).prod
          (Measure.pi fun _ ↦ μW))) ((splitConfig n S).symm ⁻¹' (E' \ A))
      have hu : MeasurableSet ((splitConfig n S).symm ⁻¹' (E' \ A)) := hU_meas
      rw [← hmp.measure_preimage hu.nullMeasurableSet]; refine congrArg _ (Set.ext fun ω ↦ ?_)
      change ω ∈ E' \ A ↔ (splitConfig n S).symm ((splitConfig n S) ω) ∈ E' \ A
      rw [MeasurableEquiv.symm_apply_apply]
    rw [hpre, Measure.prod_apply hU_meas]
    exact lintegral_congr fun s ↦ Measure.prod_apply_symm (hU_meas.preimage measurable_prodMk_left)
  let SW : Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    {sw | (heavyGraph (-1) sw.1 (fun _ ↦ 0)).Connected ∧
      (∃ M, IsMatching (heavyGraph t sw.1 sw.2) M ∧ k ≤ M.card) ∧ ∀ e, 0 ≤ sw.2 e}
  have hslice : ∀ s w, πX {x | φ.symm (s, (x, w)) ∈ E' \ A} ≤
      ENNReal.ofReal (4 * σ_m_sq / ((k : ℝ) * μ_m ^ 2)) := fun s w ↦ by
    have hst : ∀ x, edgeState (φ.symm (s, (x, w))) = s := fun _ ↦ rfl
    have hwt : ∀ x, edgeWeight (φ.symm (s, (x, w))) = w := fun _ ↦ rfl
    have hmk : ∀ x, vertexMark (φ.symm (s, (x, w))) = x := fun _ ↦ rfl
    by_cases hsw : (s, w) ∈ SW
    · obtain ⟨hconn, ⟨M, hM, hkM⟩, hw⟩ := hsw; rw [isMatching_def] at hM
      have hsub_x : {x : Fin n → S | φ.symm (s, (x, w)) ∈ E' \ A} ⊆
          {x | ∑ e ∈ M, symMarkCost r x e < (k : ℝ) * μ_m / 2} := fun x hx ↦ by
        rw [mem_ofPred_eq]; by_contra hlt; apply hx.2; let ωx := φ.symm (s, (x, w))
        have hconn_G : (randomGraph ωx).Connected := by
          rwa [← heavyGraph_neg_one_eq_randomGraph ωx, hst x]
        have hM_G : IsMatching (randomGraph ωx) M := by
          rw [isMatching_def]; refine ⟨fun e he ↦ SimpleGraph.edgeSet_mono (G₁ := heavyGraph t s w)
            (G₂ := randomGraph ωx) (fun u v ⟨huv, hs_e, _⟩ ↦ ⟨huv, by rw [hst x]; exact hs_e⟩)
            (hM.1 e he), hM.2⟩
        have hmast : ∑ e ∈ M, edgeCostFn r ωx e ≤ mastCost r ωx := by
          rw [mastCost_def]; exact sum_le_maxSpanningTreeCost_of_isMatching hconn_G hM_G
            (edgeCostFn_nonneg (fun a b ↦ (hr_pos a b).le) fun e ↦ by rw [hwt x]; exact hw e)
        have hsum_le : t * ∑ e ∈ M, symMarkCost r x e ≤ ∑ e ∈ M, edgeCostFn r ωx e := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e he ↦ ?_
          have h1 := hM.1 e he; refine Sym2.ind (fun u v h1 ↦ ?_) e h1; obtain ⟨huv, _, htw⟩ := h1
          rw [symMarkCost_mk hr_symm x u v, edgeCostFn_mk hr_symm ωx huv, hmk x, hwt x, mul_comm t]
          exact mul_le_mul_of_nonneg_left htw.le (hr_pos _ _).le
        exact ⟨(connected_iff_mem_eventConn_empty _).mpr hconn_G,
          (mul_le_mul_of_nonneg_left (not_lt.mp hlt) ht0).trans (hsum_le.trans hmast)⟩
      exact (measure_mono hsub_x).trans (chebyshev_matching_marks μX hr_meas hr_pos hr_symm hr_int2
        (fun e he ↦ (heavyGraph t s w).not_isDiag_of_mem_edgeSet (hM.1 e he)) hM.2 hk1 hkM)
    · have hempty : {x : Fin n → S | φ.symm (s, (x, w)) ∈ E' \ A} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hconn, M, hM, hkM⟩, hw⟩, _⟩; apply hsw
        have hG := (connected_iff_mem_eventConn_empty _).mp hconn
        rw [← heavyGraph_neg_one_eq_randomGraph, hst x] at hG
        dsimp [heavySubgraph] at hM; rw [hst x, hwt x] at hM
        exact ⟨hG, ⟨M, hM, hkM⟩, fun e ↦ by simpa [hwt x] using hw e⟩
      rw [hempty, measure_empty]; simp
  have hle : P (E' \ A) ≤ ENNReal.ofReal (4 * σ_m_sq / ((k : ℝ) * μ_m ^ 2)) := by
    rw [hprod]; exact (lintegral_mono fun s ↦ lintegral_mono (hslice s)).trans_eq (by simp)
  have hdiff_le : P.real (E' \ A) ≤ 4 * σ_m_sq / ((k : ℝ) * μ_m ^ 2) := by
    rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by norm_num) (variance_nonneg _ _))
        (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))))
  have hsplit : P.real E' ≤ P.real (E' ∩ A) + P.real (E' \ A) :=
    (by congr 1; exact (inter_union_sdiff E' A).symm :
      P.real E' = P.real (E' ∩ A ∪ E' \ A)).trans_le (measureReal_union_le _ _)
  linarith [hE'_eq, measureReal_mono (μ := P) (inter_subset_right (s := E') (t := A))]

/-! ### 3. Unified Heavy-Edge Matching Concentration -/

private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log n := by
  have he1 := Real.exp_one_lt_d9; have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ n)
private lemma choose_le_exp_mul_div_pow {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((n.choose m : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  let x : ℝ := (m : ℝ) / n; have hx_pos : 0 < x := div_pos hm_pos hn_pos
  have hterm : ((n.choose m : ℕ) : ℝ) * x ^ m ≤ (Real.exp 1) ^ m := by
    refine ((by simp [mul_comm] : ((n.choose m : ℕ) : ℝ) * x ^ m =
      x ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ)).trans_le (add_pow x 1 n ▸ Finset.single_le_sum
        (fun i _ ↦ (by positivity : 0 ≤ x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))).trans
      ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]; congr 1
    exact mul_div_cancel₀ _ hn_pos.ne'
  exact ((le_div_iff₀ (pow_pos hx_pos m)).mpr hterm).trans_eq
    (by rw [← div_pow, div_div_eq_mul_div])
private lemma sum_vertex_erase_eq_sum_edge_inter {n : ℕ} (g : Edge n → ℝ) (V : Finset (Fin n)) :
    (∑ u ∈ V, ∑ v ∈ Finset.univ.erase u, if h : v = u then 0 else g (mkEdge v u h)) =
      ∑ e : Edge n, ((e.1.toFinset ∩ V).card : ℝ) * g e := by
  have hu_eq : ∀ u : Fin n, (∑ v ∈ Finset.univ.erase u, if h : v = u then 0 else g (mkEdge v u h)) =
      ∑ e : Edge n, if u ∈ e.1 then g e else 0 := fun u ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v hv ↦ mkEdge v u (Finset.ne_of_mem_erase hv)) (fun _ _ ↦ by simp)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun ⟨z, hz⟩ he ↦ ?_)
      (fun v hv ↦ by simp [Finset.ne_of_mem_erase hv])
    · exact ((mkEdge_eq_iff (Finset.ne_of_mem_erase hv₁) (Finset.ne_of_mem_erase hv₂)).mp heq).elim
        And.left fun h ↦ absurd h.2.symm (Finset.ne_of_mem_erase hv₂)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine Sym2.ind (fun a b hz he ↦ ?_) z hz he
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, rfl⟩
  simp_rw [hu_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcard : (e.1.toFinset ∩ V).card = (V.filter (fun u ↦ u ∈ e.1)).card := by
    congr 1; ext u; simp [Sym2.mem_toFinset, and_comm]
  rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private lemma prob_heavy_degree_sum_ge_le {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {A₀ B₀ p t_n : ℝ} {pEdge : Edge n → ℝ} (hdeg : BoundedAvgEdgeProb pEdge A₀ B₀ p)
    (hq : 1 / ((n : ℝ) * p) ≤ ccdf μW t_n) (hn1 : 1 ≤ n) (V : Finset (Fin n)) :
    (graphMeasure μX μW pEdge).real {ω | (A₀ / 8) * (n : ℝ) ^ 2 * p * ccdf μW t_n ≤
      ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ)} ≤
      Real.exp ((-(A₀ / 8) * n + 4 * B₀ * V.card) * ((n : ℝ) * p * ccdf μW t_n)) := by
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((boundedAvgEdgeProb_iff.mp hdeg).2.2.2.2.1 e)
  have hp0 : 0 < p := (boundedAvgEdgeProb_iff.mp hdeg).2.2.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq0 : 0 < ccdf μW t_n := (one_div_pos.mpr (mul_pos hn_pos hp0)).trans_le hq
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let cV : Edge n → ℕ := fun e ↦ (e.1.toFinset ∩ V).card
  let X : Edge n → GraphConfig n S → ℝ := fun e ω ↦
    ((cV e : ℝ) / 2) * (if edgeState ω e = true ∧ t_n < edgeWeight ω e then 1 else 0)
  have hX_indep : iIndepFun X P := ((iIndepFun_pi (μ := graphCoordMeasure μX μW pEdge)
    fun _ ↦ aemeasurable_id).precomp Sum.inr_injective).comp
    (fun e (bw : Bool × ℝ) ↦ ((cV e : ℝ) / 2) * (if bw.1 = true ∧ t_n < bw.2 then 1 else 0))
    (fun _ ↦ measurable_const.mul (measurable_heavyPair_ind t_n))
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦ measurable_const.mul
    ((measurable_heavyPair_ind t_n).comp (measurable_pi_apply (Sum.inr e : Fin n ⊕ Edge n)))
  have hX_01 : ∀ e ω, X e ω ∈ Icc (0 : ℝ) 1 := fun e ω ↦ by
    have hcV : (cV e : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_card
      Finset.inter_subset_left).trans (Sym2.card_toFinset_of_not_isDiag e.1 e.2).le
    dsimp [X]; split_ifs <;> refine ⟨by positivity, by linarith⟩
  have hsub : {ω : GraphConfig n S | (A₀ / 8) * (n : ℝ) ^ 2 * p * ccdf μW t_n ≤
      ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ)} ⊆
      {ω | (A₀ / 16) * (n : ℝ) ^ 2 * p * ccdf μW t_n ≤ ∑ e ∈ Finset.univ, X e ω} := fun ω hω ↦ by
    have hdeg_eq : ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ) = 2 * ∑ e : Edge n, X e ω := by
      dsimp only [heavySubgraph]; simp_rw [degree_heavyGraph_eq]
      rw [sum_vertex_erase_eq_sum_edge_inter (fun e ↦
        if edgeState ω e = true ∧ t_n < edgeWeight ω e then (1 : ℝ) else 0), Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [X]; ring
    rw [mem_ofPred_eq, hdeg_eq] at hω; rw [mem_ofPred_eq]; linarith
  have hmean_sum : ∑ e ∈ Finset.univ, ∫ ω, X e ω ∂P ≤
      (B₀ / 2) * V.card * ((n : ℝ) * p * ccdf μW t_n) := by
    have hX_mean : ∀ e : Edge n, ∫ ω, X e ω ∂P = ((cV e : ℝ) / 2) * (pEdge e * ccdf μW t_n) :=
      fun e ↦ (integral_const_mul _ _).trans (congrArg _ (integral_heavy_ind_eq μX μW hp t_n e))
    simp_rw [hX_mean]
    have hsum_p : ∑ e : Edge n, (cV e : ℝ) * pEdge e ≤ B₀ * n * p * V.card := by
      rw [(sum_vertex_erase_eq_sum_edge_inter pEdge V).symm,
        show (∑ u ∈ V, ∑ v ∈ Finset.univ.erase u, if h : v = u then 0 else pEdge (mkEdge v u h)) =
          ∑ u ∈ V, ∑ v ∈ Finset.univ.erase u, edgeProb pEdge v u from
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ by
            simp [Finset.ne_of_mem_erase hv, edgeProb_of_ne]]
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hdeg' := boundedAvgEdgeProb_iff.mp hdeg
      exact (Finset.sum_le_sum fun u _ ↦ (hdeg'.2.2.2.2.2 u).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_n hdeg'.2.1.le) hp0.le)).trans_eq (by simp [mul_comm])
    rw [show (∑ e : Edge n, ((cV e : ℝ) / 2) * (pEdge e * ccdf μW t_n)) =
      (ccdf μW t_n / 2) * ∑ e : Edge n, (cV e : ℝ) * pEdge e by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left hsum_p (by positivity)).trans_eq (by ring)
  have hmarkov := measure_ge_le_exp_mul_mgf ((A₀ / 16) * (n : ℝ) ^ 2 * p * ccdf μW t_n) (t := 2)
    zero_le_two (hX_indep.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.univ)
      (fun e _ ↦ (hX_meas e).aemeasurable) (fun e _ ↦ ae_of_all _ (hX_01 e)) 2)
  have hmgf := hX_indep.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.univ)
    (fun e _ ↦ (hX_meas e).aemeasurable) (fun e _ ↦ ae_of_all _ (hX_01 e)) 2
  refine (measureReal_mono hsub).trans (hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf
    (Real.exp_pos _).le).trans ?_)); rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have he2 : Real.exp 2 - 1 ≤ 8 := by
    have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hm_nn : 0 ≤ ∑ e ∈ Finset.univ, ∫ ω, X e ω ∂P :=
    Finset.sum_nonneg fun e _ ↦ integral_nonneg fun ω ↦ (hX_01 e ω).1
  nlinarith [(boundedAvgEdgeProb_iff.mp hdeg).2.1]
private lemma prob_no_heavy_matching_le {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    let r₀ := min (1 / 4) (min (A₀ / (64 * B₀)) (A₀ / 384))
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 →
      (64 / A₀) * Real.log n / n ≤ p → ∀ {pEdge : Edge n → ℝ}, BoundedAvgEdgeProb pEdge A₀ B₀ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX] {t_n : ℝ},
        1 / ((n : ℝ) * p) ≤ ccdf μW t_n → ∃ k : ℕ, 1 ≤ k ∧ (r₀ ^ 2 / 4) * (n : ℝ) ≤ (k : ℝ) ∧
          (graphMeasure μX μW pEdge).real
            {ω | ¬ ∃ M_set, IsMatching (heavySubgraph t_n ω) M_set ∧ k ≤ M_set.card} ≤
            Real.exp (-(A₀ / 64) * (n : ℝ) * p) := by
  intro r₀; have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let ψ : ℝ := r₀ ^ 2; have hψ_pos : 0 < ψ := sq_pos_of_pos hr₀_pos
  have hψ_le_r₀ : ψ ≤ r₀ := by
    dsimp [ψ]; nlinarith [min_le_left (1 / 4 : ℝ) (min (A₀ / (64 * B₀)) (A₀ / 384))]
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ψ + 4); refine ⟨N₂ + 16, by omega, ?_⟩
  intro n hn p hpIoo hp_lb pEdge hdeg S _ μX _ t_n hq
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((boundedAvgEdgeProb_iff.mp hdeg).2.2.2.2.1 e)
  have hp0 : 0 < p := hpIoo.1; have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let q : ℝ := ccdf μW t_n; have hq0 : 0 < q := (one_div_pos.mpr (mul_pos hn_pos hp0)).trans_le hq
  have hnpq_ge1 : 1 ≤ (n : ℝ) * p * q := by
    have := mul_le_mul_of_nonneg_left hq (mul_pos hn_pos hp0).le
    rwa [mul_one_div_cancel (mul_pos hn_pos hp0).ne'] at this
  let k : ℕ := Nat.floor ((ψ / 2) * n); have hn_ge_N₂ : (N₂ : ℝ) ≤ n := by exact_mod_cast (by omega)
  have hpsi_n : 2 < (ψ / 2) * n := by
    have hmul := mul_lt_mul_of_pos_left ((by linarith : 4 / ψ < 4 / ψ + 4).trans
      (hN₂.trans_le hn_ge_N₂)) hψ_pos
    rw [mul_div_cancel₀ _ hψ_pos.ne'] at hmul; linarith
  have hk_ge2 : 2 ≤ k := Nat.le_floor hpsi_n.le
  have hk_lb : (ψ / 4) * n ≤ k := by have := Nat.lt_floor_add_one ((ψ / 2) * n); linarith
  have hk_ub : (2 * k : ℝ) ≤ ψ * n := by linarith [Nat.floor_le (by positivity : 0 ≤ (ψ / 2) * n)]
  have h2k_le_n : 2 * k ≤ n := by
    have hψ1 := mul_le_of_le_one_left hn_pos.le
      (hψ_le_r₀.trans ((min_le_left (1 / 4 : ℝ) _).trans (by norm_num)))
    exact_mod_cast (by push_cast; linarith : ((2 * k : ℕ) : ℝ) ≤ n)
  refine ⟨k, by omega, hk_lb, ?_⟩; let T_thr : ℝ := (A₀ / 8) * (n : ℝ) ^ 2 * p * q
  let E_low : Set (GraphConfig n S) := {ω | ((heavySubgraph t_n ω).edgeFinset.card : ℝ) < T_thr}
  let E_deg : Set (GraphConfig n S) := ⋃ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * k),
    {ω | T_thr ≤ ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ)}
  have hsub_bad : {ω : GraphConfig n S |
      ¬ ∃ M_set, IsMatching (heavySubgraph t_n ω) M_set ∧ k ≤ M_set.card} ⊆ E_low ∪ E_deg :=
    fun ω hno ↦ by
      by_contra hmem
      have hcard_ge : T_thr ≤ ((heavySubgraph t_n ω).edgeFinset.card : ℝ) :=
        not_lt.mp fun hlt ↦ hmem (Or.inl hlt)
      refine hno (exists_isMatching_card_ge_of_degree_sum_lt (by simpa using h2k_le_n)
        fun V hV ↦ ?_)
      have hlt_T : ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ) < T_thr := not_le.mp fun hge ↦
        hmem (Or.inr (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hV⟩) hge))
      exact_mod_cast hlt_T.trans_le hcard_ge
  have hP_low : P.real E_low ≤ Real.exp (-(A₀ / 32) * n) := by
    let Z : Edge n → GraphConfig n S → ℝ :=
      fun e ω ↦ if edgeState ω e = true ∧ t_n < edgeWeight ω e then 1 else 0
    have hZ_indep : iIndepFun Z P :=
      ((iIndepFun_pi (μ := graphCoordMeasure μX μW pEdge) fun _ ↦ aemeasurable_id).precomp
        Sum.inr_injective).comp _ (fun _ ↦ measurable_heavyPair_ind t_n)
    have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦ (measurable_heavyPair_ind t_n).comp
      (measurable_pi_apply (Sum.inr e : Fin n ⊕ Edge n))
    have hsum_p : (A₀ / 4) * (n : ℝ) ^ 2 * p ≤ ∑ e : Edge n, pEdge e := by
      have hid := sum_vertex_erase_eq_sum_edge_inter pEdge Finset.univ
      have h2 : ∑ e : Edge n, ((e.1.toFinset ∩ Finset.univ).card : ℝ) * pEdge e =
          2 * ∑ e : Edge n, pEdge e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.inter_univ, Sym2.card_toFinset_of_not_isDiag e.1 e.2]; push_cast; rfl
      have hlhs : (∑ v ∈ Finset.univ, ∑ u ∈ Finset.univ.erase v,
          if h : u = v then 0 else pEdge (mkEdge u v h)) =
          ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u hu ↦ by
          simp [Finset.ne_of_mem_erase hu, edgeProb_of_ne]
      rw [h2, hlhs] at hid
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
      have hv_ge : ∀ v : Fin n, (A₀ / 2) * n * p ≤ ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v :=
        fun v ↦ (mul_le_mul_of_nonneg_right ((by ring : (A₀ / 2) * n = A₀ * ((n : ℝ) / 2)).trans_le
          (mul_le_mul_of_nonneg_left hn1_ge hA₀.le)) hp0.le).trans
          ((boundedAvgEdgeProb_iff.mp hdeg).2.2.2.2.2 v).1
      have hsum_v : (n : ℝ) * ((A₀ / 2) * n * p) ≤
          ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v := by
        simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hv_ge v
      linarith
    have hm_Z : (A₀ / 4) * (n : ℝ) ^ 2 * p * q ≤ ∑ e ∈ Finset.univ, ∫ ω, Z e ω ∂P := by
      dsimp only [Z]; rw [Finset.sum_congr rfl fun e _ ↦ integral_heavy_ind_eq μX μW hp t_n e,
        ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum_p hq0.le
    have hsub_Z : E_low ⊆
        {ω | ∑ e ∈ Finset.univ, Z e ω ≤ (1 - (1 / 2 : ℝ)) * ∑ e ∈ Finset.univ, ∫ ω', Z e ω' ∂P} :=
      fun ω hω ↦ by
        rw [mem_ofPred_eq]; dsimp [E_low, T_thr, heavySubgraph] at hω
        rw [card_heavyGraph_edgeFinset] at hω; change ∑ e : Edge n, Z e ω < _ at hω; linarith
    have hch := hZ_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ) (δ := 1 / 2)
      (fun e _ ↦ (hZ_meas e).aemeasurable)
      (fun e _ ↦ ae_of_all _ fun ω ↦ by dsimp [Z]; split_ifs <;> norm_num) (by norm_num)
    have hn_le_n2pq : (n : ℝ) ≤ (n : ℝ) ^ 2 * p * q := (mul_one (n : ℝ)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hnpq_ge1 hn_pos.le).trans_eq (by ring))
    exact (measureReal_mono hsub_Z).trans (hch.trans (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hn_le_n2pq hA₀.le])))
  have hP_deg : P.real E_deg ≤ Real.exp (-(A₀ / 32) * n) := by
    let m : ℕ := 2 * k; have hm1 : 1 ≤ m := by omega
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hBψ : -(A₀ / 8) * n + 4 * B₀ * m ≤ -(A₀ / 16) * n := by
      have hm_ub : (m : ℝ) ≤ r₀ * n := (by dsimp [m]; push_cast; linarith : (m : ℝ) ≤ ψ * n).trans
        (mul_le_mul_of_nonneg_right hψ_le_r₀ hn_pos.le)
      have hr1 : r₀ ≤ A₀ / (64 * B₀) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : 4 * B₀ * m ≤ (A₀ / 16) * n :=
        (mul_le_mul_of_nonneg_left hm_ub (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1 hn_pos.le)
            (by positivity)).trans_eq (by field_simp [hB₀.ne']; ring))
      linarith
    have hV_bd : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        P.real {ω | T_thr ≤ ∑ u ∈ V, ((heavySubgraph t_n ω).degree u : ℝ)} ≤
          Real.exp (-(A₀ / 16) * n) := fun V hV ↦ by
      have h1 := prob_heavy_degree_sum_ge_le μX μW hdeg hq (by omega) V
      rw [(Finset.mem_powersetCard.mp hV).2] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_); have hneg : -(A₀ / 16) * n ≤ 0 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hBψ (by linarith : 0 ≤ (n : ℝ) * p * q)).trans
        ((mul_le_mul_of_nonpos_left hnpq_ge1 hneg).trans_eq (mul_one _))
    refine ((Finset.sum_le_sum hV_bd).trans_eq (by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow hm1 h2k_le_n)
        (Real.exp_pos _).le).trans ?_)
    have hm_lb : (ψ / 2) * n ≤ m := by dsimp [m]; push_cast; linarith
    have hm_ub : (m : ℝ) ≤ ψ * n := by dsimp [m]; push_cast; linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hdiv_le : Real.exp 1 * n / m ≤ 6 / ψ := by
      rw [div_le_div_iff₀ hm_pos hψ_pos]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h6ψ_gt1 : 1 < 6 / ψ := (one_lt_div hψ_pos).mpr (by dsimp [ψ]; nlinarith [hr₀_pos])
    have hlog_u : Real.log (6 / ψ) ≤ 6 / r₀ := by
      let u : ℝ := Real.sqrt 6 / r₀; have hu_pos : 0 < u := by positivity
      have hu2 : 6 / ψ = u ^ 2 := by dsimp [u, ψ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hs6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [hu2, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_le_sub_one_of_pos hu_pos,
        div_lt_div_of_pos_right hs6 hr₀_pos, show 2 * (3 / r₀) = 6 / r₀ by ring]
    have hpow_le : (Real.exp 1 * n / m) ^ m ≤ Real.exp (6 * r₀ * n) := by
      refine (pow_le_pow_left₀ (by positivity) hdiv_le m).trans ?_
      rw [← Real.exp_log (by linarith : 0 < 6 / ψ), ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul hm_ub hlog_u (Real.log_nonneg h6ψ_gt1.le)
        (by positivity)).trans_eq (by dsimp [ψ]; field_simp [hr₀_pos.ne']))
    refine (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hr2 : r₀ ≤ A₀ / 384 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have hp1 : (n : ℝ) * p ≤ n := mul_le_of_le_one_right hn_pos.le hpIoo.2.le
  have hexp_np : Real.exp (-(A₀ / 32) * n) ≤ Real.exp (-(A₀ / 32) * n * p) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hunion : P.real (E_low ∪ E_deg) ≤ 2 * Real.exp (-(A₀ / 32) * n * p) :=
    (measureReal_union_le _ _).trans (by linarith)
  have h1_le_Anp : 1 ≤ (A₀ / 64) * n * p := by
    have hnp : (64 / A₀) * Real.log n ≤ n * p := by
      have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hmul := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (by positivity)
      (one_le_log_of_ge_sixteen (by omega))).trans hnp) (by positivity : 0 ≤ A₀ / 64)
    rw [show (A₀ / 64) * (64 / A₀) = 1 by field_simp [hA₀.ne']] at hmul; linarith
  have h2_le : (2 : ℝ) ≤ Real.exp ((A₀ / 64) * n * p) :=
    ((by norm_num : (2 : ℝ) = 1 + 1).trans_le (Real.add_one_le_exp 1)).trans
      (Real.exp_le_exp.mpr (by linarith))
  exact (measureReal_mono hsub_bad).trans (hunion.trans
    ((mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)))

/-! ### 4. Main Lower Deviation Bounds (`mast_lower_bound_weak` and `thm_max_cst_low`) -/

private lemma witness_of_continuousOn_ccdf (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) (hW_cont : ∃ x₁ > 0, ContinuousOn (ccdf μW) (Ici x₁)) :
    ∃ c_t > 0, ∃ M_t > 0,
      ∀ u : ℝ, M_t ≤ u → ∃ t ≥ 0, c_t * invCcdf μW u ≤ t ∧ 1 / u ≤ ccdf μW t := by
  obtain ⟨x₁, hx₁, hcont⟩ := hW_cont
  rcases eq_or_lt_of_le (ccdf_nonneg μW x₁) with hzero | hpos
  · let w₀ := invCcdf μW 2 / 2; have hw₀ : 0 < w₀ := half_pos (invCcdf_pos μW hW_pos one_lt_two)
    refine ⟨w₀ / x₁, by positivity, 2, two_pos, fun u hu ↦ ⟨w₀, hw₀.le, ?_,
      (one_div_le_one_div_of_le zero_lt_two hu).trans
        (le_ccdf_half_invCcdf μW hW_pos one_lt_two)⟩⟩
    have hinv_le : invCcdf μW u ≤ x₁ := by
      rw [invCcdf_def]
      by_cases hne : ({x : ℝ | 0 < x ∧ 1 / u ≤ ccdf μW x} : Set ℝ).Nonempty
      · exact csSup_le hne fun x hx ↦ le_of_not_gt fun hgt ↦ by
          linarith [hx.2, hzero.symm ▸ ccdf_antitone μW hgt.le,
            one_div_pos.mpr (zero_lt_two.trans_le hu)]
      · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hx₁.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₁]; exact mul_le_mul_of_nonneg_left hinv_le hw₀.le
  · refine ⟨1, zero_lt_one, 1 / ccdf μW x₁ + 1, by positivity, fun u hu ↦
      ⟨invCcdf μW u, invCcdf_nonneg _ _, by simp,
        (((lemma_hz_b μW hx₁ hpos hcont).2 u (by linarith)).2).symm.le⟩⟩

private lemma mast_lower_bound_weak_of_witness {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (ht_choice : ∃ c_t > 0, ∃ M_t > 0,
      ∀ u : ℝ, M_t ≤ u → ∃ t ≥ 0, c_t * invCcdf μW u ≤ t ∧ 1 / u ≤ ccdf μW t) :
    ∃ M > 0, ∃ lam > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, BoundedAvgEdgeProb pEdge A₀ B₀ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX) →
        (graphMeasure μX μW pEdge).real (eventConn ∅ ∩
            {ω | lam * (n : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) *
              invCcdf μW ((n : ℝ) * p) ≤ mastCost r ω}) ≥
          1 - Real.exp (-lam * (n : ℝ) * p) -
            variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX) /
              (lam * (n : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2) -
            (graphMeasure μX μW pEdge).real (eventConn ∅)ᶜ := by
  obtain ⟨N₀, hN₀16, hmatch⟩ := prob_no_heavy_matching_le hA₀ hB₀ μW
  let r₀ : ℝ := min (1 / 4) (min (A₀ / (64 * B₀)) (A₀ / 384))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨c_t, hc_t, M_t, hMt, ht_choice⟩ := ht_choice
  let c_k : ℝ := r₀ ^ 2 / 4; have hc_k : 0 < c_k := by dsimp [c_k]; positivity
  let lam : ℝ := min (A₀ / 64) (min (c_k / 4) (c_t * c_k / 2))
  have hlam : 0 < lam := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let M : ℝ := 64 / A₀ + M_t; refine ⟨M, by dsimp [M]; positivity, lam, hlam, N₀, ?_⟩
  intro n hn p hpIoo hp_lb pEdge hdeg S _ μX _ r hr_meas hr_pos hr_symm hr_int2
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((boundedAvgEdgeProb_iff.mp hdeg).2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let μ_m := ∫ q, r q.1 q.2 ∂(μX.prod μX)
  let σ_m_sq := variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log n := one_le_log_of_ge_sixteen (by omega)
  have hnp_ge : M * Real.log n ≤ n * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hp_64 : (64 / A₀) * Real.log n / n ≤ p := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by linarith)) hn_pos.le).trans hp_lb
  have hMt_le_M : M_t ≤ M := by dsimp [M]; linarith [div_pos (by norm_num : (0 : ℝ) < 64) hA₀]
  obtain ⟨t_n, ht0, ht_lb, hq_tn⟩ := ht_choice ((n : ℝ) * p) ((le_mul_of_one_le_right hMt.le
    hlog1).trans ((mul_le_mul_of_nonneg_right hMt_le_M (by linarith)).trans hnp_ge))
  obtain ⟨k, hk1, hk_lb, hbad_match⟩ := hmatch hn hpIoo hp_64 hdeg μX hq_tn
  have hcheb :=
    prob_mastCost_ge_of_heavy_matching μX μW hW_pos hp hr_meas hr_pos hr_symm hr_int2 ht0 hk1
  have hμ_nn : 0 ≤ μ_m := integral_nonneg fun q : S × S ↦ (hr_pos q.1 q.2).le
  have hthresh : lam * n * μ_m * invCcdf μW (n * p) ≤ t_n * (k * μ_m / 2) := by
    have hlam3 : lam ≤ c_t * c_k / 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc lam * n * μ_m * invCcdf μW (n * p)
        ≤ (c_t * c_k / 2) * n * μ_m * invCcdf μW (n * p) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam3 hn_pos.le) hμ_nn)
          (invCcdf_nonneg _ _)
      _ = (c_t * invCcdf μW (n * p)) * ((c_k * n) * μ_m / 2) := by ring
      _ ≤ t_n * (k * μ_m / 2) := mul_le_mul ht_lb (by dsimp [c_k, r₀] at hk_lb ⊢; nlinarith)
          (by positivity) ht0
  have hsub_A : eventConn (∅ : Finset (Fin n)) ∩ {ω | t_n * (k * μ_m / 2) ≤ mastCost r ω} ⊆
      eventConn (∅ : Finset (Fin n)) ∩ {ω | lam * n * μ_m * invCcdf μW (n * p) ≤ mastCost r ω} :=
    fun ω ⟨hc, hm⟩ ↦ ⟨hc, hthresh.trans hm⟩
  let E_match : Set (GraphConfig n S) :=
    eventConn ∅ ∩ {ω | ∃ M_set, IsMatching (heavySubgraph t_n ω) M_set ∧ k ≤ M_set.card}
  have hEm_meas : MeasurableSet E_match := (measurableSet_eventConn ∅).inter
    (measurableSet_heavyGraph_cfg t_n fun H ↦ ∃ M_set, IsMatching H M_set ∧ k ≤ M_set.card)
  have hEm_sum := measureReal_add_measureReal_compl hEm_meas (μ := P)
  rw [probReal_univ, compl_inter] at hEm_sum
  change P.real E_match + P.real ((eventConn (∅ : Finset (Fin n)))ᶜ ∪
    {ω | ¬ ∃ M_set, IsMatching (heavySubgraph t_n ω) M_set ∧ k ≤ M_set.card}) = 1 at hEm_sum
  have hEm_ub := measureReal_union_le (μ := P) (eventConn (∅ : Finset (Fin n)))ᶜ
    {ω | ¬ ∃ M_set, IsMatching (heavySubgraph t_n ω) M_set ∧ k ≤ M_set.card}
  have hexp_le : Real.exp (-(A₀ / 64) * n * p) ≤ Real.exp (-lam * n * p) :=
    Real.exp_le_exp.mpr <| by
      have hlam1 : lam ≤ A₀ / 64 := min_le_left _ _
      nlinarith [mul_nonneg hn_pos.le hpIoo.1.le]
  have hvar_le : 4 * σ_m_sq / (k * μ_m ^ 2) ≤ σ_m_sq / (lam * n * μ_m ^ 2) := by
    by_cases hμ0 : μ_m = 0
    · simp [hμ0]
    · have hμ2 : 0 < μ_m ^ 2 := sq_pos_of_ne_zero hμ0
      have hlam2 : 4 * lam * n ≤ k := by
        have h := (min_le_right (A₀ / 64) _).trans (min_le_left (c_k / 4) (c_t * c_k / 2))
        dsimp [c_k, r₀] at h hk_lb; linarith [mul_le_mul_of_nonneg_right h hn_pos.le]
      rw [show 4 * σ_m_sq / (k * μ_m ^ 2) = σ_m_sq / ((k / 4 : ℝ) * μ_m ^ 2) by
        field_simp [(show (0 : ℝ) < k by exact_mod_cast hk1).ne', hμ2.ne']]
      exact div_le_div_of_nonneg_left (variance_nonneg _ _) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hμ2.le)
  have hmono_A := measureReal_mono (μ := P) hsub_A
  dsimp [P, μ_m, σ_m_sq, E_match] at hmono_A hEm_sum hEm_ub hvar_le
  linarith only [hmono_A, hcheb, hEm_sum, hEm_ub, hbad_match, hexp_le, hvar_le]

/-- **Quasi lower deviation bound for `mastCost`**: under `BoundedAvgEdgeProb pEdge A₀ B₀ p`,
positive edge weights with complementary CDF continuous on `[x₁, ∞)`, and positive symmetric
square-integrable mark cost factor `r`, `mastCost r` exceeds
`lam * n * E[r(X₁, X₂)] * invCcdf μW (n * p)` on `eventConn ∅` with high probability. -/
theorem mast_lower_bound_weak {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hW_cont : ∃ x₁ > 0, ContinuousOn (ccdf μW) (Ici x₁)) :
    ∃ M > 0, ∃ lam > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, BoundedAvgEdgeProb pEdge A₀ B₀ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX) →
        (graphMeasure μX μW pEdge).real (eventConn ∅ ∩
            {ω | lam * (n : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) *
              invCcdf μW ((n : ℝ) * p) ≤ mastCost r ω}) ≥
          1 - Real.exp (-lam * (n : ℝ) * p) -
            variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX) /
              (lam * (n : ℝ) * (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2) -
            (graphMeasure μX μW pEdge).real (eventConn ∅)ᶜ :=
  mast_lower_bound_weak_of_witness hA₀ hB₀ μW hW_pos
    (witness_of_continuousOn_ccdf μW hW_pos hW_cont)

/-- **Lower bound for maximum spanning tree cost under a threshold witness**: same conclusion as
`thm_max_cst_low`, replacing large-argument continuity of `ccdf μW` with an explicit lower-tail
witness `c_t * invCcdf μW u ≤ t` satisfying `1 / u ≤ ccdf μW t` for all large `u`. -/
theorem thm_max_cst_low_of_witness {a₀ b₀ γ₀ δ_low δ_up : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hδ_low : 0 < δ_low) (hδ_up : 0 < δ_up)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (ht_choice : ∃ c_t > 0, ∃ M_t > 0,
      ∀ u : ℝ, M_t ≤ u → ∃ t ≥ 0, c_t * invCcdf μW u ≤ t ∧ 1 / u ≤ ccdf μW t) :
    ∃ lam > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
      UniformEdgeProb pEdge a₀ b₀ γ₀ p → lam * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX] {r : S → S → ℝ},
        Measurable (Function.uncurry r) → (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX) →
        δ_low ≤ (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2 → ∫ q, (r q.1 q.2) ^ 2 ∂(μX.prod μX) ≤ δ_up →
        (graphMeasure μX μW pEdge).real
          (eventConn ∅ ∩ {ω | lam⁻¹ * (n : ℝ) * invCcdf μW ((n : ℝ) * p) ≤ mastCost r ω}) ≥
          1 - lam / (n : ℝ) := by
  obtain ⟨M₁, hM₁, lam₁, hlam₁, N₁, hweak⟩ :=
    mast_lower_bound_weak_of_witness ha₀ (mul_pos two_pos hb₀) μW hW_pos ht_choice
  obtain ⟨M₂, hM₂, N₂, hconn_b⟩ := lemma_deg_b ha₀ hb₀ hγ₀0 hγ₀1 0
  let N₀ : ℕ := N₁ + N₂ + 2; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let lam : ℝ := (N₀ : ℝ) / Real.log 2 + 3 + M₁ + M₂ + 1 / lam₁ + 4 / a₀ +
    1 / (lam₁ * Real.sqrt δ_low) + δ_up / (lam₁ * δ_low)
  have hpos_terms : 0 ≤ (N₀ : ℝ) / Real.log 2 ∧ 0 < 1 / lam₁ ∧ 0 < 4 / a₀ ∧
      0 < 1 / (lam₁ * Real.sqrt δ_low) ∧ 0 < δ_up / (lam₁ * δ_low) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  refine ⟨lam, hlam_pos, ?_⟩
  intro n hn1 p pEdge hconn hp_lb S _ μX _ r hr_meas hr_pos hr_symm hr_int2 hr_low hr_up
  have hn2 : 2 ≤ n := by
    by_contra! hlt; have hn_eq : n = 1 := by omega
    subst hn_eq; rw [uniformEdgeProb_iff] at hconn
    have hu := (hconn.2.2.2.2.2.2.2 ⟨0, zero_lt_one⟩ Finset.univ (by simp; linarith)).1
    have hempty : (Finset.univ : Finset (Fin 1)).erase ⟨0, zero_lt_one⟩ = ∅ := by
      ext v; fin_cases v; simp
    rw [hempty, Finset.sum_empty] at hu; push_cast at hu; nlinarith [hconn.2.2.2.2.1]
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨(uniformEdgeProb_iff.mp hconn).2.2.2.2.1, (uniformEdgeProb_iff.mp hconn).2.2.2.2.2.1⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hn_ge : N₀ ≤ n := by
    by_contra! hlt; have hn_le : (n : ℝ) ≤ N₀ := by exact_mod_cast hlt.le
    have h1 : 1 < lam * Real.log n / n := (one_lt_div hn_pos).mpr <|
      (hn_le.trans_eq (div_mul_cancel₀ _ hlog2.ne').symm).trans_lt
        (mul_lt_mul (by dsimp [lam]; linarith) hlog_ge2 hlog2 hlam_pos.le)
    linarith [hpIoo.2]
  have hlog_nn : 0 ≤ Real.log n := hlog2.le.trans hlog_ge2
  have hp_M₁ : M₁ * Real.log n / n ≤ p := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [lam]; linarith) hlog_nn) hn_pos.le).trans hp_lb
  have hp_M₂ : M₂ * Real.log n / n ≤ p := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [lam]; linarith) hlog_nn) hn_pos.le).trans hp_lb
  have hw := hweak (by omega) hpIoo hp_M₁ (lemma_deg_b_degCond hn2 hconn) μX
    hr_meas hr_pos hr_symm hr_int2
  have hc := hconn_b (by omega) hpIoo hp_M₂ hconn ∅ (by simp) μX μW
  have hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ Ioo_subset_Icc_self ((uniformEdgeProb_iff.mp hconn).2.2.2.2.2.2.1 e)
  have := isProbabilityMeasure_graphMeasure μX μW hp; let P := graphMeasure μX μW pEdge
  let μ_m := ∫ q, r q.1 q.2 ∂(μX.prod μX)
  let σ_m_sq := variance (fun q : S × S ↦ r q.1 q.2) (μX.prod μX)
  have hsum_c := measureReal_add_measureReal_compl
    (measurableSet_eventConn (S := S) (∅ : Finset (Fin n))) (μ := P)
  rw [probReal_univ] at hsum_c
  have hnp_ge : lam * Real.log n ≤ n * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hexp_inv : ∀ {d : ℝ}, 0 < d → 1 / d ≤ lam → Real.exp (-d * n * p) ≤ 1 / n :=
    fun {d} hd hdl ↦ by
      have h1 := (mul_le_mul_of_nonneg_right hdl hlog_nn).trans hnp_ge
      rw [one_div_mul_eq_div, div_le_iff₀ hd] at h1
      exact (Real.exp_le_exp.mpr (by linarith : -d * n * p ≤ -Real.log n)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hn_pos, one_div])
  have hexp_conn : Real.exp (-(a₀ * n * p) / 4) ≤ 1 / n := by
    rw [show -(a₀ * (n : ℝ) * p) / 4 = -(a₀ / 4) * n * p by ring]
    exact hexp_inv (by positivity) ((by rw [one_div_div] : 1 / (a₀ / 4) = 4 / a₀).trans_le
      (by dsimp [lam]; linarith))
  have hexp_lam₁ : Real.exp (-lam₁ * n * p) ≤ 1 / n := hexp_inv hlam₁ (by dsimp [lam]; linarith)
  have hσ_le := (variance_le_expectation_sq hr_meas.aestronglyMeasurable).trans hr_up
  have hcheb_le : σ_m_sq / (lam₁ * n * μ_m ^ 2) ≤ (δ_up / (lam₁ * δ_low)) / n := by
    rw [div_div]; exact div_le_div₀ (by positivity) hσ_le (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hr_low (mul_nonneg hlam₁.le hn_pos.le)])
  have hμ_ge : Real.sqrt δ_low ≤ μ_m := (Real.sqrt_le_sqrt hr_low).trans_eq
    (Real.sqrt_sq (integral_nonneg fun q : S × S ↦ (hr_pos q.1 q.2).le))
  have hinv_lam : lam⁻¹ ≤ lam₁ * μ_m := ((one_div lam ▸ (div_le_iff₀' hlam_pos).mpr
    ((div_le_iff₀ (by positivity)).mp (by dsimp [lam]; linarith)))).trans
    (mul_le_mul_of_nonneg_left hμ_ge hlam₁.le)
  have hthresh : lam⁻¹ * n * invCcdf μW (n * p) ≤ lam₁ * n * μ_m * invCcdf μW (n * p) :=
    (by ring : lam₁ * (n : ℝ) * μ_m = (lam₁ * μ_m) * n) ▸ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv_lam hn_pos.le) (invCcdf_nonneg _ _)
  have hsub_A : eventConn (∅ : Finset (Fin n)) ∩
      {ω | lam₁ * n * μ_m * invCcdf μW (n * p) ≤ mastCost r ω} ⊆
      eventConn (∅ : Finset (Fin n)) ∩ {ω | lam⁻¹ * n * invCcdf μW (n * p) ≤ mastCost r ω} :=
    fun ω ⟨hc_ω, hm_ω⟩ ↦ ⟨hc_ω, hthresh.trans hm_ω⟩
  have hlam_rhs : 2 + δ_up / (lam₁ * δ_low) ≤ lam := by dsimp [lam]; linarith
  have hrhs : (1 / (n : ℝ)) + ((δ_up / (lam₁ * δ_low)) / n) + (1 / n) ≤ lam / n := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hmono := measureReal_mono (μ := P) hsub_A
  dsimp [P, μ_m, σ_m_sq] at hmono hsum_c hcheb_le
  linarith only [hmono, hw, hc, hsum_c, hexp_conn, hexp_lam₁, hcheb_le, hrhs]

/-- **High-probability lower bound for maximum spanning tree cost**: under `UniformEdgeProb`,
positive edge weights with complementary CDF continuous for all large arguments, and uniform
first/second moment bounds `δ_low ≤ (E[r(X₁, X₂)])²` and `E[r(X₁, X₂)²] ≤ δ_up`, there exists
`lam > 0` such that for `p ≥ lam * log n / n`, `randomGraph` is connected and
`mastCost r ≥ lam⁻¹ * n * invCcdf μW (n * p)` with probability at least `1 - lam / n`. -/
theorem thm_max_cst_low {a₀ b₀ γ₀ δ_low δ_up : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    (hδ_low : 0 < δ_low) (hδ_up : 0 < δ_up)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hW_cont : ∃ x₁ > 0, ContinuousOn (ccdf μW) (Ici x₁)) :
    ∃ lam > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
      UniformEdgeProb pEdge a₀ b₀ γ₀ p → lam * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX] {r : S → S → ℝ},
        Measurable (Function.uncurry r) → (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        Integrable (fun q : S × S ↦ (r q.1 q.2) ^ 2) (μX.prod μX) →
        δ_low ≤ (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2 → ∫ q, (r q.1 q.2) ^ 2 ∂(μX.prod μX) ≤ δ_up →
        (graphMeasure μX μW pEdge).real
          (eventConn ∅ ∩ {ω | lam⁻¹ * (n : ℝ) * invCcdf μW ((n : ℝ) * p) ≤ mastCost r ω}) ≥
          1 - lam / (n : ℝ) :=
  thm_max_cst_low_of_witness ha₀ hb₀ hγ₀0 hγ₀1 hδ_low hδ_up μW hW_pos
    (witness_of_continuousOn_ccdf μW hW_pos hW_cont)

end Papers.arxiv_2609_26162
end
