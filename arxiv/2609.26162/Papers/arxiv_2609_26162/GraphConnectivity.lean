module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Edge-Probability Conditions, Vertex Degree Concentration, and Connectivity

High-probability vertex degree and connectivity bounds for inhomogeneous and homogeneous Bernoulli
random graphs after deleting a bounded deterministic vertex set.

## Main declarations

- `edgeProb`, `UniformEdgeProb`, `BoundedAvgEdgeProb`, `uniformEdgeProb_const`
- `graphRemove`, `degRemove`, `eventDeg`, `eventConn`, `measurableSet_eventDeg`,
  `measurableSet_eventConn`
- `lemma_deg_a`, `lemma_deg_b_degCond`, `lemma_deg_b_joint`, `lemma_deg_b`,
  `prob_induce_connected_const`

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162`, `v1`):
  - Section 2: `UniformEdgeProb`, `uniformEdgeProb_const`.
  - Section 3 (Lemma 3): `BoundedAvgEdgeProb`, `graphRemove`, `degRemove`, `eventDeg`,
    `eventConn`, `lemma_deg_a`, `lemma_deg_b_degCond`, `lemma_deg_b`,
    `prob_induce_connected_const`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_26162

/-! ### 4. Edge-Probability Conditions, Subgraph Removal, and Degree / Connectivity Bounds -/

section ConnectivityAndDegree

/-- Symmetric edge probability between `u` and `v`, returning `0` on the diagonal. -/
def edgeProb {n : ℕ} (pEdge : Edge n → ℝ) (u v : Fin n) : ℝ :=
  if h : u = v then 0 else pEdge (mkEdge u v h)

@[simp] theorem edgeProb_self {n : ℕ} (pEdge : Edge n → ℝ) (u : Fin n) :
    edgeProb pEdge u u = 0 := by simp [edgeProb]

@[simp] theorem edgeProb_of_ne {n : ℕ} (pEdge : Edge n → ℝ) {u v : Fin n} (h : u ≠ v) :
    edgeProb pEdge u v = pEdge (mkEdge u v h) := by simp [edgeProb, h]

theorem edgeProb_comm {n : ℕ} (pEdge : Edge n → ℝ) (u v : Fin n) :
    edgeProb pEdge u v = edgeProb pEdge v u := by
  by_cases h : u = v
  · subst h; simp
  · simp only [edgeProb_of_ne _ h, edgeProb_of_ne _ (Ne.symm h)]
    exact congrArg pEdge (mkEdge_swap _ _ _).symm

/-- Edge-probability connectivity condition requiring uniform lower bounds across subsets of size
at least `γ₀ * n` and upper bounds on vertex expected degree. -/
def UniformEdgeProb {n : ℕ} (pEdge : Edge n → ℝ) (a₀ b₀ γ₀ p : ℝ) : Prop :=
  0 < a₀ ∧ 0 < b₀ ∧ 0 < γ₀ ∧ γ₀ < 1 / 2 ∧ 0 < p ∧ p < 1 ∧ (∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ u : Fin n, ∀ S : Finset (Fin n), γ₀ * (n : ℝ) ≤ (S.card : ℝ) →
      a₀ * (n : ℝ) * p ≤ (∑ v ∈ S.erase u, edgeProb pEdge u v) ∧
        (∑ v ∈ Finset.univ.erase u, edgeProb pEdge u v) ≤ b₀ * (n : ℝ) * p

theorem uniformEdgeProb_iff {n : ℕ} {pEdge : Edge n → ℝ} {a₀ b₀ γ₀ p : ℝ} :
    UniformEdgeProb pEdge a₀ b₀ γ₀ p ↔ 0 < a₀ ∧ 0 < b₀ ∧ 0 < γ₀ ∧ γ₀ < 1 / 2 ∧
      0 < p ∧ p < 1 ∧ (∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ u : Fin n, ∀ S : Finset (Fin n), γ₀ * (n : ℝ) ≤ (S.card : ℝ) →
        a₀ * (n : ℝ) * p ≤ (∑ v ∈ S.erase u, edgeProb pEdge u v) ∧
          (∑ v ∈ Finset.univ.erase u, edgeProb pEdge u v) ≤ b₀ * (n : ℝ) * p := by rfl

/-- Vertex degree-expectation condition bounding average incident edge probability at every vertex
between `A₀ * p` and `B₀ * p`. -/
def BoundedAvgEdgeProb {n : ℕ} (pEdge : Edge n → ℝ) (A₀ B₀ p : ℝ) : Prop :=
  0 < A₀ ∧ 0 < B₀ ∧ 0 < p ∧ p < 1 ∧ (∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ v : Fin n, A₀ * ((n - 1 : ℕ) : ℝ) * p ≤ (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) ∧
      (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) ≤ B₀ * ((n - 1 : ℕ) : ℝ) * p

theorem boundedAvgEdgeProb_iff {n : ℕ} {pEdge : Edge n → ℝ} {A₀ B₀ p : ℝ} :
    BoundedAvgEdgeProb pEdge A₀ B₀ p ↔ 0 < A₀ ∧ 0 < B₀ ∧ 0 < p ∧ p < 1 ∧
      (∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ v : Fin n,
        A₀ * ((n - 1 : ℕ) : ℝ) * p ≤ (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) ∧
          (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) ≤ B₀ * ((n - 1 : ℕ) : ℝ) * p := by rfl

/-- Homogeneous `pEdge = fun _ ↦ p` (`0 < p < 1`) satisfies `UniformEdgeProb`
when `n ≥ 4`. -/
theorem uniformEdgeProb_const {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    UniformEdgeProb (n := n) (fun _ ↦ p) (1 / 6) 1 (1 / 3) p := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hp.1, hp.2, fun _ ↦ hp, ?_⟩
  intro u S hS
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS_ge2 : 2 ≤ S.card := by exact_mod_cast (by linarith only [hn_real, hS] : (1 : ℝ) < S.card)
  have herase : (S.card : ℝ) - 1 ≤ ((S.erase u).card : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ S.card)]
    exact_mod_cast Finset.pred_card_le_card_erase
  have hlow_card : (1 / 6 : ℝ) * (n : ℝ) ≤ ((S.erase u).card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge2
    linarith only [hS, herase, h2]
  have hsum_S : ∑ v ∈ S.erase u, edgeProb (fun _ ↦ p) u v = ((S.erase u).card : ℝ) * p := by
    rw [Finset.sum_congr rfl fun v hv ↦ edgeProb_of_ne _ (Finset.ne_of_mem_erase hv).symm]; simp
  have hsum_univ : ∑ v ∈ Finset.univ.erase u, edgeProb (fun _ ↦ p) u v =
      ((n - 1 : ℕ) : ℝ) * p := by
    rw [Finset.sum_congr rfl fun v hv ↦ edgeProb_of_ne _ (Finset.ne_of_mem_erase hv).symm]
    simp [Finset.card_erase_of_mem (Finset.mem_univ u)]
  rw [hsum_S, hsum_univ]
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  exact ⟨by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hlow_card hp.1.le,
    by simpa [one_mul] using mul_le_mul_of_nonneg_right hle hp.1.le⟩

/-- Subgraph obtained from `G` by deleting the deterministic vertex set `B`. -/
def graphRemove {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ B} := G.induce {v | v ∉ B}

/-- Definitional unfolding of `graphRemove`. -/
theorem graphRemove_def {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    graphRemove G B = G.induce {v | v ∉ B} := by rfl

/-- Degree of vertex `v` in `G` counting only neighbors outside `B`. -/
def degRemove {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] : ℕ := (G.neighborFinset v \ B).card

/-- Definitional unfolding of `degRemove`. -/
theorem degRemove_def {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] : degRemove G B v = (G.neighborFinset v \ B).card := by rfl

/-- Event `E_{deg}(B)` of high `degRemove` and bounded total degree at all vertices. -/
def eventDeg {n : ℕ} {S : Type} (B : Finset (Fin n)) (A₀ B₀ p : ℝ) : Set (GraphConfig n S) :=
  {ω | ∀ v : Fin n, (3 * A₀ * (n : ℝ) * p) / 4 ≤ (degRemove (randomGraph ω) B v : ℝ) ∧
    ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p}

/-- Definitional unfolding of `eventDeg`. -/
theorem eventDeg_def {n : ℕ} {S : Type} (B : Finset (Fin n)) (A₀ B₀ p : ℝ) :
    eventDeg (S := S) B A₀ B₀ p =
      {ω | ∀ v : Fin n, (3 * A₀ * (n : ℝ) * p) / 4 ≤ (degRemove (randomGraph ω) B v : ℝ) ∧
        ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p} := by rfl

/-- Event `E_{con}(B)` that `graphRemove (randomGraph ω) B` is connected. -/
def eventConn {n : ℕ} {S : Type} (B : Finset (Fin n)) : Set (GraphConfig n S) :=
  {ω | (graphRemove (randomGraph ω) B).Connected}

/-- Definitional unfolding of `eventConn`. -/
theorem eventConn_def {n : ℕ} {S : Type} (B : Finset (Fin n)) :
    eventConn (S := S) B = {ω | (graphRemove (randomGraph ω) B).Connected} := by rfl

private lemma measurableSet_of_randomGraph_pred {n : ℕ} {S : Type} [MeasurableSpace S]
    (P : SimpleGraph (Fin n) → Prop) : MeasurableSet {ω : GraphConfig n S | P (randomGraph ω)} := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  exact measurable_randomGraph (MeasurableSet.of_discrete (s := {G | P G}))

/-- `eventDeg B A₀ B₀ p` is measurable. -/
theorem measurableSet_eventDeg {n : ℕ} {S : Type} [MeasurableSpace S]
    (B : Finset (Fin n)) (A₀ B₀ p : ℝ) : MeasurableSet (eventDeg (S := S) B A₀ B₀ p) := by
  let P : SimpleGraph (Fin n) → Prop := fun G ↦ ∀ v : Fin n,
    (3 * A₀ * (n : ℝ) * p) / 4 ≤ ((G.neighborSet v \ (B : Set (Fin n))).ncard : ℝ) ∧
      ((G.neighborSet v).ncard : ℝ) ≤ 2 * B₀ * (n : ℝ) * p
  have heq : eventDeg (S := S) B A₀ B₀ p = {ω | P (randomGraph ω)} := by
    ext ω; simp only [eventDeg, Set.mem_ofPred_eq, P]; refine forall_congr' fun v ↦ ?_
    rw [degRemove, ← Set.ncard_coe_finset, Finset.coe_sdiff, SimpleGraph.coe_neighborFinset,
      ← (randomGraph ω).ncard_neighborSet v]
  rw [heq]; exact measurableSet_of_randomGraph_pred P

/-- `eventConn B` is measurable. -/
theorem measurableSet_eventConn {n : ℕ} {S : Type} [MeasurableSpace S] (B : Finset (Fin n)) :
    MeasurableSet (eventConn (S := S) B) :=
  measurableSet_of_randomGraph_pred (fun G ↦ (graphRemove G B).Connected)

private lemma erase_sdiff_eq_map_subtype {n : ℕ} (v : Fin n) (B : Finset (Fin n)) :
    Finset.univ.erase v \ B = Finset.map (Function.Embedding.subtype (· ≠ v))
      ((Finset.univ : Finset {u : Fin n // u ≠ v}).filter (fun u ↦ u.1 ∉ B)) := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
    Finset.mem_filter, true_and, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨hne, huB⟩ ↦ ⟨u, hne, huB, rfl⟩, fun ⟨_, hne, huB, rfl⟩ ↦ ⟨hne, huB⟩⟩

private lemma degRemove_eq_sum_indicator {n : ℕ} {S : Type} (ω : GraphConfig n S)
    (B : Finset (Fin n)) (v : Fin n) : (degRemove (randomGraph ω) B v : ℝ) =
      ∑ u ∈ (Finset.univ : Finset {u : Fin n // u ≠ v}).filter (fun u ↦ u.1 ∉ B),
        if edgeState ω (mkEdge v u.1 u.2.symm) = true then (1 : ℝ) else 0 := by
  rw [degRemove, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hset : (randomGraph ω).neighborFinset v \ B =
      ((Finset.univ.erase v \ B).filter (fun u ↦ (randomGraph ω).Adj v u)) := by
    ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hadj, huB⟩ ↦ ⟨⟨hadj.ne', huB⟩, hadj⟩, fun ⟨⟨_, huB⟩, hadj⟩ ↦ ⟨hadj, huB⟩⟩
  rw [hset, Finset.sum_filter, erase_sdiff_eq_map_subtype, Finset.sum_map]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [Function.Embedding.coe_subtype, randomGraph_adj_of_ne ω u.2.symm]

private lemma sum_edgeProb_sub_B {n : ℕ} {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1) (v : Fin n) (B : Finset (Fin n)) :
    (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) - (B.card : ℝ) ≤
      ∑ u ∈ (Finset.univ : Finset {u : Fin n // u ≠ v}).filter (fun u ↦ u.1 ∉ B),
        pEdge (mkEdge v u.1 u.2.symm) := by
  have hsplit : ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v =
      (∑ u ∈ Finset.univ.erase v \ B, edgeProb pEdge u v) +
        ∑ u ∈ Finset.univ.erase v ∩ B, edgeProb pEdge u v := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hinter : ∑ u ∈ Finset.univ.erase v ∩ B, edgeProb pEdge u v ≤ (B.card : ℝ) := by
    calc _ ≤ ∑ _u ∈ Finset.univ.erase v ∩ B, (1 : ℝ) := Finset.sum_le_sum fun u hu ↦ by
          rw [edgeProb_of_ne _ (Finset.ne_of_mem_erase (Finset.mem_inter.mp hu).1)]
          exact (hp _).2.le
      _ ≤ (B.card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hmap : ∑ u ∈ Finset.univ.erase v \ B, edgeProb pEdge u v =
      ∑ u ∈ (Finset.univ : Finset {u : Fin n // u ≠ v}).filter (fun u ↦ u.1 ∉ B),
        pEdge (mkEdge v u.1 u.2.symm) := by
    rw [erase_sdiff_eq_map_subtype, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Function.Embedding.coe_subtype, edgeProb_of_ne _ u.2]; rw [mkEdge_swap]
  linarith only [hsplit, hinter, hmap]

private lemma sum_edgeProb_erase_eq {n : ℕ} (pEdge : Edge n → ℝ) (v : Fin n) :
    ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v =
      ∑ u : {u : Fin n // u ≠ v}, pEdge (mkEdge v u.1 u.2.symm) := by
  have h : Finset.univ.erase v = Finset.map (Function.Embedding.subtype (· ≠ v)) Finset.univ := by
    ext u; simp
  rw [h, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Function.Embedding.coe_subtype, edgeProb_of_ne _ u.2]; rw [mkEdge_swap]

private lemma lemma_deg_a_vertex {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    {A₀ B₀ p : ℝ} (hdeg : BoundedAvgEdgeProb pEdge A₀ B₀ p)
    (hn : 16 ≤ n) (B : Finset (Fin n)) (hB_small : (B.card : ℝ) ≤ (1 / 16 : ℝ) * A₀ * n * p)
    (v : Fin n) :
    (graphMeasure μX μW pEdge).real {ω | ¬ ((3 * A₀ * (n : ℝ) * p) / 4 ≤
      (degRemove (randomGraph ω) B v : ℝ) ∧
        ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p)} ≤
      2 * Real.exp (-min (A₀ / 112) (3 / 8 * B₀) * (n : ℝ) * p) := by
  have hprob := isProbabilityMeasure_graphMeasure μX μW hp
  let μ := graphMeasure μX μW pEdge
  let X : {u : Fin n // u ≠ v} → GraphConfig n S → ℝ :=
    fun u ω ↦ if edgeState ω (mkEdge v u.1 u.2.symm) = true then 1 else 0
  have hinj : Function.Injective (fun u : {u : Fin n // u ≠ v} ↦ mkEdge v u.1 u.2.symm) :=
    fun _ _ heq ↦ Subtype.ext <| Sym2.congr_right.mp <| by
      simpa only [mkEdge_val] using congrArg Subtype.val heq
  have hind : iIndepFun X μ := ((iIndepFun_edgeState μX μW hp).precomp hinj).comp
    (fun _ b ↦ if b = true then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hX_meas : ∀ u, Measurable (X u) := fun u ↦ Measurable.ite
    ((measurableSet_singleton true).preimage (measurable_edgeState _))
    measurable_const measurable_const
  have hX_01 : ∀ u ω, X u ω ∈ Set.Icc (0 : ℝ) 1 := fun u ω ↦ by dsimp [X]; split_ifs <;> norm_num
  have hX_int : ∀ u, ∫ ω, X u ω ∂μ = pEdge (mkEdge v u.1 u.2.symm) := fun u ↦ by
    let A : Set (GraphConfig n S) := (fun ω ↦ edgeState ω (mkEdge v u.1 u.2.symm)) ⁻¹' {true}
    have hA : MeasurableSet A := (measurableSet_singleton true).preimage (measurable_edgeState _)
    have heq : X u = A.indicator 1 := by ext ω; simp [X, A, Set.indicator]
    rw [heq, integral_indicator_one hA]
    exact ((hasLaw_edgeState μX μW hp _).measureReal_eq (measurableSet_singleton true)).trans
      (bernoulliBoolMeasure_real_singleton_true (hp _))
  rcases hdeg with ⟨hA₀, hB₀, hp0, _, hpIoo, hsum_v⟩; have hsum_bounds := hsum_v v
  let s_low : Finset {u : Fin n // u ≠ v} := Finset.univ.filter (fun u ↦ u.1 ∉ B)
  let m_low : ℝ := ∑ u ∈ s_low, ∫ ω, X u ω ∂μ
  have hm_low_ge : (7 / 8 : ℝ) * A₀ * n * p ≤ m_low := by
    have h1 : (∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v) - (B.card : ℝ) ≤ m_low := by
      simp_rw [m_low, hX_int]; exact sum_edgeProb_sub_B hpIoo v B
    have hn16 : (15 / 16 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith only [h16]
    have hA_mul : (15 / 16 : ℝ) * A₀ * (n : ℝ) * p ≤ A₀ * ((n - 1 : ℕ) : ℝ) * p := by
      calc (15 / 16 : ℝ) * A₀ * (n : ℝ) * p = A₀ * ((15 / 16 : ℝ) * (n : ℝ)) * p := by ring
        _ ≤ A₀ * ((n - 1 : ℕ) : ℝ) * p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn16 hA₀.le) hp0.le
    linarith only [h1, hB_small, hA_mul, hsum_bounds.1]
  have h_low_tail : μ.real {ω | ¬ (3 * A₀ * (n : ℝ) * p) / 4 ≤
      (degRemove (randomGraph ω) B v : ℝ)} ≤ Real.exp (-(A₀ / 112) * (n : ℝ) * p) := by
    have hsub : {ω | ¬ (3 * A₀ * (n : ℝ) * p) / 4 ≤ (degRemove (randomGraph ω) B v : ℝ)} ⊆
        {ω | ∑ u ∈ s_low, X u ω ≤ (1 - (1 / 7 : ℝ)) * m_low} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
      rw [← degRemove_eq_sum_indicator ω B v]; linarith only [hω, hm_low_ge]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hind.measureReal_sum_le_one_sub_mul_le_exp (fun u _ ↦ (hX_meas u).aemeasurable)
        (fun u _ ↦ ae_of_all _ (hX_01 u)) (by norm_num)).trans (Real.exp_le_exp.mpr ?_))
    have hmul := mul_le_mul_of_nonneg_right hm_low_ge (by norm_num : (0 : ℝ) ≤ (1 / 7 : ℝ) ^ 2 / 2)
    linarith only [hmul]
  let m_up : ℝ := ∑ u : {u : Fin n // u ≠ v}, ∫ ω, X u ω ∂μ
  have hm_eq : m_up = ∑ u ∈ Finset.univ.erase v, edgeProb pEdge u v := by
    simp_rw [m_up, hX_int]; exact (sum_edgeProb_erase_eq pEdge v).symm
  have hm_up_le : m_up ≤ B₀ * (n : ℝ) * p := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hB₀.le) hp0.le
    linarith only [hm_eq, hsum_bounds.2, hmul]
  have hm_up_pos : 0 < m_up := by
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have h2 : 0 < A₀ * ((n - 1 : ℕ) : ℝ) * p := by positivity
    linarith only [hm_eq, hsum_bounds.1, h2]
  have h_up_tail : μ.real {ω | ¬ ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p} ≤
      Real.exp (-(3 / 8 * B₀) * (n : ℝ) * p) := by
    let δ : ℝ := (2 * B₀ * (n : ℝ) * p) / m_up - 1
    have hδ1 : 1 ≤ δ := by
      have h2 : 2 ≤ (2 * B₀ * (n : ℝ) * p) / m_up :=
        (le_div_iff₀ hm_up_pos).mpr (by linarith only [hm_up_le])
      linarith only [h2]
    have h1δ : (1 + δ) * m_up = 2 * B₀ * (n : ℝ) * p := by
      dsimp only [δ]; field_simp [hm_up_pos.ne']; ring
    have hsub : {ω | ¬ ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p} ⊆
        {ω | (1 + δ) * m_up ≤ ∑ u : {u : Fin n // u ≠ v}, X u ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
      have hdeg_eq : ((randomGraph ω).degree v : ℝ) = ∑ u : {u : Fin n // u ≠ v}, X u ω := by
        rw [show (randomGraph ω).degree v = degRemove (randomGraph ω) ∅ v by simp [degRemove],
          degRemove_eq_sum_indicator, Finset.filter_true_of_mem fun _ _ ↦ Finset.notMem_empty _]
      rw [← hdeg_eq, h1δ]; exact hω.le
    have hchern := hind.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ) (δ := δ)
      (fun u _ ↦ (hX_meas u).aemeasurable) (fun u _ ↦ ae_of_all _ (hX_01 u))
      (by linarith only [hδ1])
    change _ ≤ Real.exp (-m_up * δ ^ 2 / (2 + 2 * δ / 3)) at hchern
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hchern.trans (Real.exp_le_exp.mpr ?_))
    have hden_pos : 0 < 2 + 2 * δ / 3 := by linarith only [hδ1]
    have hmδ : B₀ * (n : ℝ) * p ≤ m_up * δ := by
      have : m_up * δ = 2 * B₀ * (n : ℝ) * p - m_up := by
        dsimp only [δ]; field_simp [hm_up_pos.ne']
      linarith only [this, hm_up_le]
    have hrate : 3 / 8 * B₀ * (n : ℝ) * p ≤ m_up * δ ^ 2 / (2 + 2 * δ / 3) := by
      rw [le_div_iff₀ hden_pos]
      have hmδ_nn : 0 ≤ 3 / 8 * (m_up * δ) :=
        mul_nonneg (by norm_num) (mul_nonneg hm_up_pos.le (by linarith only [hδ1]))
      calc 3 / 8 * B₀ * (n : ℝ) * p * (2 + 2 * δ / 3)
          ≤ 3 / 8 * (m_up * δ) * (8 / 3 * δ) :=
            mul_le_mul (by linarith only [hmδ]) (by linarith only [hδ1]) hden_pos.le hmδ_nn
        _ = m_up * δ ^ 2 := by ring
    have hneg_eq : -m_up * δ ^ 2 / (2 + 2 * δ / 3) = -(m_up * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
    linarith only [hrate, hneg_eq]
  have hcov : {ω : GraphConfig n S | ¬ ((3 * A₀ * (n : ℝ) * p) / 4 ≤
      (degRemove (randomGraph ω) B v : ℝ) ∧
        ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p)} =
      {ω | ¬ (3 * A₀ * (n : ℝ) * p) / 4 ≤ (degRemove (randomGraph ω) B v : ℝ)} ∪
        {ω | ¬ ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hcov]; refine (measureReal_union_le _ _).trans ?_
  have hnp : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0.le
  have h1 : Real.exp (-(A₀ / 112) * (n : ℝ) * p) ≤
      Real.exp (-min (A₀ / 112) (3 / 8 * B₀) * (n : ℝ) * p) := Real.exp_le_exp.mpr (by
    have h := mul_le_mul_of_nonneg_right (min_le_left (A₀ / 112) (3 / 8 * B₀)) hnp
    linarith only [h])
  have h2 : Real.exp (-(3 / 8 * B₀) * (n : ℝ) * p) ≤
      Real.exp (-min (A₀ / 112) (3 / 8 * B₀) * (n : ℝ) * p) := Real.exp_le_exp.mpr (by
    have h := mul_le_mul_of_nonneg_right (min_le_right (A₀ / 112) (3 / 8 * B₀)) hnp
    linarith only [h])
  linarith only [h_low_tail, h_up_tail, h1, h2]

/-- Under `BoundedAvgEdgeProb pEdge A₀ B₀ p`, for `p ≥ M * log n / n`, all vertices satisfy
`(3 * A₀ * n * p) / 4 ≤ degRemove` and `degree ≤ 2 * B₀ * n * p` simultaneously with probability
at least `1 - exp (-D * n * p)`. -/
theorem lemma_deg_a {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (b : ℕ) :
    ∃ M > 0, ∃ D > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, BoundedAvgEdgeProb pEdge A₀ B₀ p →
      ∀ (B : Finset (Fin n)), B.card ≤ b →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW],
        (graphMeasure μX μW pEdge).real (eventDeg B A₀ B₀ p) ≥ 1 - Real.exp (-D * (n : ℝ) * p) := by
  let D₀ : ℝ := min (A₀ / 112) (3 / 8 * B₀)
  have hD₀ : 0 < D₀ := lt_min (by positivity) (by positivity)
  refine ⟨max (4 / D₀) (8 * ((b : ℝ) + 1) / A₀), by positivity, D₀ / 2, by positivity, 16, ?_⟩
  intro n hn p hpIoo hp_lb pEdge hdeg B hB S _ μX _ μW _
  have hprob := isProbabilityMeasure_graphMeasure μX μW
    (fun e ↦ Set.Ioo_subset_Icc_self (hdeg.2.2.2.2.1 e))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp_lb : max (4 / D₀) (8 * ((b : ℝ) + 1) / A₀) * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hlog_ge2 : 2 ≤ Real.log n := by
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h1 := Real.exp_one_lt_d9; have h0 := Real.exp_pos 1; nlinarith only [h1, h0]
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog := Real.log_le_log (Real.exp_pos 2) (by linarith only [hexp2, hn16])
    rwa [Real.log_exp] at hlog
  have hB_small : (B.card : ℝ) ≤ (1 / 16 : ℝ) * A₀ * (n : ℝ) * p := by
    have hM2 := (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by linarith only [hlog_ge2])).trans hnp_lb
    have hmul := mul_le_mul_of_nonneg_left hlog_ge2 (by positivity : 0 ≤ 8 * ((b : ℝ) + 1) / A₀)
    have h16 : (16 : ℝ) * ((b : ℝ) + 1) / A₀ = 8 * ((b : ℝ) + 1) / A₀ * 2 := by ring
    have h1 : 16 * ((b : ℝ) + 1) / A₀ ≤ (n : ℝ) * p := by linarith only [hM2, hmul, h16]
    have h2 : (B.card : ℝ) ≤ (b : ℝ) + 1 := by
      have hBr : (B.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB
      linarith only [hBr]
    have h3 := (div_le_iff₀ hA₀).mp h1; linarith only [h2, h3]
  have hsum_compl := measureReal_add_measureReal_compl (measurableSet_eventDeg (S := S) B A₀ B₀ p)
    (μ := graphMeasure μX μW pEdge)
  rw [probReal_univ] at hsum_compl
  suffices hbad : (graphMeasure μX μW pEdge).real (eventDeg (S := S) B A₀ B₀ p)ᶜ ≤
      Real.exp (-(D₀ / 2) * (n : ℝ) * p) by linarith only [hsum_compl, hbad]
  have hcompl : (eventDeg (S := S) B A₀ B₀ p)ᶜ = ⋃ v ∈ (Finset.univ : Finset (Fin n)),
      {ω : GraphConfig n S | ¬ ((3 * A₀ * (n : ℝ) * p) / 4 ≤
        (degRemove (randomGraph ω) B v : ℝ) ∧
          ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p)} := by ext ω; simp [eventDeg]
  rw [hcompl]; refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hsum_le : ∑ v : Fin n, (graphMeasure μX μW pEdge).real
      {ω : GraphConfig n S | ¬ ((3 * A₀ * (n : ℝ) * p) / 4 ≤
        (degRemove (randomGraph ω) B v : ℝ) ∧
          ((randomGraph ω).degree v : ℝ) ≤ 2 * B₀ * (n : ℝ) * p)} ≤
      (n : ℝ) * (2 * Real.exp (-D₀ * (n : ℝ) * p)) := by
    calc _ ≤ ∑ _v : Fin n, 2 * Real.exp (-D₀ * (n : ℝ) * p) := Finset.sum_le_sum fun v _ ↦
          lemma_deg_a_vertex μX μW (fun e ↦ Set.Ioo_subset_Icc_self (hdeg.2.2.2.2.1 e))
            hdeg hn B hB_small v
      _ = (n : ℝ) * (2 * Real.exp (-D₀ * (n : ℝ) * p)) := by simp
  refine hsum_le.trans ?_
  have h2n : 2 * (n : ℝ) ≤ Real.exp (D₀ / 2 * (n : ℝ) * p) := by
    have hM1 := (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith only [hlog_ge2])).trans hnp_lb
    rw [div_mul_eq_mul_div, div_le_iff₀ hD₀] at hM1
    have hn_sq : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith only [h2]
    have hexp_n2 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
    exact hn_sq.trans (hexp_n2 ▸ Real.exp_le_exp.mpr (by linarith only [hM1]))
  calc (n : ℝ) * (2 * Real.exp (-D₀ * (n : ℝ) * p))
      = (2 * (n : ℝ)) * Real.exp (-D₀ * (n : ℝ) * p) := by ring
    _ ≤ Real.exp (D₀ / 2 * (n : ℝ) * p) * Real.exp (-D₀ * (n : ℝ) * p) :=
        mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
    _ = Real.exp (-(D₀ / 2) * (n : ℝ) * p) := by rw [← Real.exp_add]; congr 1; ring

/-- `UniformEdgeProb` with `n ≥ 2` implies `BoundedAvgEdgeProb` with `a₀` and `2 * b₀`. -/
theorem lemma_deg_b_degCond {n : ℕ} (hn : 2 ≤ n) {pEdge : Edge n → ℝ} {a₀ b₀ γ₀ p : ℝ}
    (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p) :
    BoundedAvgEdgeProb pEdge a₀ (2 * b₀) p := by
  rcases hconn with ⟨ha₀, hb₀, _, hγ₀1, hp0, hp1, hpIoo, hS_cond⟩
  refine ⟨ha₀, by linarith only [hb₀], hp0, hp1, hpIoo, fun v ↦ ?_⟩
  have huniv : γ₀ * (n : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_fin]; exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith only [hγ₀1])
  have h := hS_cond v Finset.univ huniv
  rw [Finset.sum_congr rfl fun u _ ↦ edgeProb_comm pEdge u v]
  have h1 : a₀ * ((n - 1 : ℕ) : ℝ) * p ≤ a₀ * (n : ℝ) * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n 1) ha₀.le) hp0.le
  have h2 : b₀ * (n : ℝ) * p ≤ (2 * b₀) * ((n - 1 : ℕ) : ℝ) * p := by
    have hsub : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    calc b₀ * (n : ℝ) * p ≤ b₀ * (2 * ((n - 1 : ℕ) : ℝ)) * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hb₀.le) hp0.le
      _ = (2 * b₀) * ((n - 1 : ℕ) : ℝ) * p := by ring
  exact ⟨h1.trans h.1, h.2.trans h2⟩

private lemma not_connected_induce_exists_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (V' : Finset (Fin n)) (hV'_ne : V'.Nonempty) (hnc : ¬ (G.induce (V' : Set (Fin n))).Connected) :
    ∃ S ⊆ V', 1 ≤ S.card ∧ 2 * S.card ≤ V'.card ∧ ∀ u ∈ S, ∀ v ∈ V' \ S, ¬ G.Adj u v := by
  classical
  let H := G.induce (V' : Set (Fin n))
  have hne : Nonempty {v : Fin n // v ∈ (V' : Set (Fin n))} := let ⟨v, hv⟩ := hV'_ne; ⟨⟨v, hv⟩⟩
  have hnp : ¬ H.Preconnected := fun hp ↦ hnc ⟨hp⟩
  rw [SimpleGraph.Preconnected] at hnp; push Not at hnp; obtain ⟨x, y, hxy⟩ := hnp
  let S₁ : Finset (Fin n) := V'.filter (fun v ↦ ∃ hv : v ∈ V', H.Reachable x ⟨v, hv⟩)
  let S₂ : Finset (Fin n) := V' \ S₁
  have hS₁ : S₁ ⊆ V' := Finset.filter_subset _ _
  have hcard_sum : S₁.card + S₂.card = V'.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS₁]
  have hno_cross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    obtain ⟨_, hu', hru⟩ := Finset.mem_filter.mp hu
    have hv' : v ∈ V' := (Finset.mem_sdiff.mp hv).1
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr
      ⟨hv', hv', hru.trans (show H.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ from hadj).reachable⟩)
  by_cases hle : 2 * S₁.card ≤ V'.card
  · exact ⟨S₁, hS₁, Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr
      ⟨x.2, x.2, SimpleGraph.Reachable.rfl⟩⟩, hle, hno_cross⟩
  · refine ⟨S₂, Finset.sdiff_subset, Finset.card_pos.mpr ⟨y.1, Finset.mem_sdiff.mpr
        ⟨y.2, fun h ↦ let ⟨_, _, hr⟩ := Finset.mem_filter.mp h; hxy hr⟩⟩, by omega,
      fun u hu v hv hadj ↦ ?_⟩
    have hvS₁ : v ∈ S₁ := by
      by_contra hnv
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hnv⟩)
    exact hno_cross v hvS₁ u hu hadj.symm

private lemma prob_cross_cut_le {n : ℕ} {S₀ : Type} [MeasurableSpace S₀]
    (μX : Measure S₀) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1)
    (S T : Finset (Fin n)) (hST : Disjoint S T) {a : ℝ}
    (ha : ∀ u ∈ S, a ≤ ∑ v ∈ T, edgeProb pEdge u v) :
    (graphMeasure μX μW pEdge).real
      {ω : GraphConfig n S₀ | ∀ u ∈ S, ∀ v ∈ T, ¬ (randomGraph ω).Adj u v} ≤
      Real.exp (-a * (S.card : ℝ)) := by
  classical
  have := isProbabilityMeasure_graphCoordMeasure μX μW (fun e ↦ Set.Ioo_subset_Icc_self (hp e))
  let fST : {u // u ∈ S} × {v // v ∈ T} → Edge n := fun p ↦ mkEdge p.1.1 p.2.1
    (fun heq ↦ Finset.disjoint_left.mp hST p.1.2 (heq ▸ p.2.2))
  have hinj : Function.Injective fST := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq ↦ by
    rw [mkEdge_eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact absurd (h1 ▸ v₂.2) (Finset.disjoint_left.mp hST u₁.2)
  let E_ST : Finset (Edge n) := Finset.univ.image fST
  let boxE : Edge n → Set (Bool × ℝ) :=
    fun e ↦ if e ∈ E_ST then ({false} : Set Bool) ×ˢ Set.univ else Set.univ
  let box : ∀ i : Fin n ⊕ Edge n, Set (GraphFiber S₀ n i)
    | .inl _ => Set.univ
    | .inr e => boxE e
  have hevent_eq : {ω : GraphConfig n S₀ | ∀ u ∈ S, ∀ v ∈ T, ¬ (randomGraph ω).Adj u v} =
      Set.univ.pi box := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Sum.forall]
    refine ⟨fun h ↦ ⟨fun _ ↦ trivial, fun e ↦ ?_⟩, fun ⟨_, he⟩ u hu v hv ↦ ?_⟩
    · change (ω (.inr e) : Bool × ℝ) ∈ boxE e
      dsimp only [boxE]; split_ifs with he
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp he
        have huv : u.1 ≠ v.1 := fun heq ↦ Finset.disjoint_left.mp hST u.2 (heq ▸ v.2)
        have hnadj := h u.1 u.2 v.1 v.2; rw [randomGraph_adj_of_ne ω huv] at hnadj
        cases hval : edgeState ω (fST (u, v))
        · exact ⟨by simpa [edgeState_def] using hval, trivial⟩
        · exact absurd hval hnadj
      · trivial
    · have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hST hu (heq ▸ hv)
      have hspec : (ω (.inr (fST (⟨u, hu⟩, ⟨v, hv⟩))) : Bool × ℝ) ∈
          boxE (fST (⟨u, hu⟩, ⟨v, hv⟩)) := he (fST (⟨u, hu⟩, ⟨v, hv⟩))
      have hmem : fST (⟨u, hu⟩, ⟨v, hv⟩) ∈ E_ST :=
        Finset.mem_image_of_mem fST (Finset.mem_univ _)
      dsimp only [boxE] at hspec; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at hspec
      rw [randomGraph_adj_of_ne ω huv,
        show edgeState ω (mkEdge u v huv) = false by simpa [edgeState_def] using hspec.1]
      simp
  rw [hevent_eq, measureReal_def, graphMeasure_def, Measure.pi_pi, Fintype.prod_sum_type]
  have hleft : ∏ v : Fin n, graphCoordMeasure μX μW pEdge (.inl v) (box (.inl v)) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ measure_univ
  have hright : ∏ e : Edge n, graphCoordMeasure μX μW pEdge (.inr e) (box (.inr e)) =
      ∏ e ∈ E_ST, ENNReal.ofReal (1 - pEdge e) := by
    have hite : ∀ e : Edge n, graphCoordMeasure μX μW pEdge (.inr e) (box (.inr e)) =
        if e ∈ E_ST then ENNReal.ofReal (1 - pEdge e) else 1 := fun e ↦ by
      refine (congrArg (fun m : Measure (Bool × ℝ) ↦ m (boxE e))
        (graphCoordMeasure_inr μX μW pEdge e)).trans ?_
      dsimp only [boxE]; split_ifs
      · rw [Measure.prod_prod, measure_univ, mul_one, bernoulliBoolMeasure_singleton_false]
      · have := isProbabilityMeasure_bernoulliBoolMeasure (Set.Ioo_subset_Icc_self (hp e))
        exact measure_univ
    simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hleft, one_mul, hright,
    ← ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.mpr (hp e).2.le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2.le)]
  have hexp_le : ∏ e ∈ E_ST, (1 - pEdge e) ≤ Real.exp (-∑ e ∈ E_ST, pEdge e) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr (hp e).2.le)
      (fun e _ ↦ Real.one_sub_le_exp_neg (pEdge e))
  refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_eq : ∑ e ∈ E_ST, pEdge e = ∑ u ∈ S, ∑ v ∈ T, edgeProb pEdge u v := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h), Fintype.sum_prod_type]
    simp_rw [fST, ← edgeProb_of_ne pEdge _]
    rw [Finset.sum_coe_sort S (fun u ↦ ∑ v : T, edgeProb pEdge u v)]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort T (fun v ↦ edgeProb pEdge u v)
  have hsum_lb : a * (S.card : ℝ) ≤ ∑ e ∈ E_ST, pEdge e := by
    rw [hsum_eq]
    calc a * (S.card : ℝ) = ∑ _u ∈ S, a := by simp [mul_comm]
      _ ≤ ∑ u ∈ S, ∑ v ∈ T, edgeProb pEdge u v := Finset.sum_le_sum fun u hu ↦ ha u hu
  linarith only [hsum_lb]

private lemma prob_induce_not_connected_le {n : ℕ} {S₀ : Type} [MeasurableSpace S₀]
    (μX : Measure S₀) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Ioo (0 : ℝ) 1)
    (V' : Finset (Fin n)) (hV'_ge2 : 2 ≤ V'.card) {a : ℝ} (ha_log : 2 * Real.log V'.card ≤ a)
    (ha_cut : ∀ S ⊆ V', 1 ≤ S.card → 2 * S.card ≤ V'.card →
      ∀ u ∈ S, a ≤ ∑ v ∈ V' \ S, edgeProb pEdge u v) :
    (graphMeasure μX μW pEdge).real
      {ω : GraphConfig n S₀ | ¬ ((randomGraph ω).induce (V' : Set (Fin n))).Connected} ≤
      2 * Real.exp (-a / 2) := by
  classical
  have hprob := isProbabilityMeasure_graphMeasure μX μW (fun e ↦ Set.Ioo_subset_Icc_self (hp e))
  let k := V'.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let cuts : Finset (Finset (Fin n)) := V'.powerset.filter (fun S ↦ 1 ≤ S.card ∧ 2 * S.card ≤ k)
  have hsub : {ω : GraphConfig n S₀ | ¬ ((randomGraph ω).induce (V' : Set (Fin n))).Connected} ⊆
      ⋃ S ∈ cuts, {ω | ∀ u ∈ S, ∀ v ∈ V' \ S, ¬ (randomGraph ω).Adj u v} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨S, hSV', hS1, hS2, hno⟩ :=
      not_connected_induce_exists_cut (randomGraph ω) V' (Finset.card_pos.mp (by omega)) hω
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSV', hS1, hS2⟩, hno⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le cuts _).trans ?_)
  have hcuts_eq : cuts = (Finset.Icc 1 (k / 2)).biUnion (fun r ↦ V'.powersetCard r) := by
    ext S; simp only [cuts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨S.card, ⟨h1, by omega⟩, h, rfl⟩,
      fun ⟨r, ⟨h1, h2⟩, h, hcard⟩ ↦ ⟨h, hcard ▸ h1, by omega⟩⟩
  rw [hcuts_eq, Finset.sum_biUnion]
  swap
  · intro r₁ _ r₂ _ hr
    exact Finset.disjoint_left.mpr fun S hS1 hS2 ↦
      absurd ((Finset.mem_powersetCard.mp hS1).2.symm.trans (Finset.mem_powersetCard.mp hS2).2) hr
  let q : ℝ := Real.exp (-a / 2)
  have hq_le_half : q ≤ 1 / 2 := by
    have hlog_ge : Real.log 2 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hV'_ge2)
    have h1 : (2 : ℝ) ≤ Real.exp (a / 2) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith only [ha_log, hlog_ge])
    have hq_eq : q = (Real.exp (a / 2))⁻¹ := by
      dsimp only [q]; rw [← Real.exp_neg]; congr 1; ring
    rw [hq_eq, one_div]; exact inv_anti₀ (by positivity) h1
  have hterm_le : ∀ r ∈ Finset.Icc 1 (k / 2),
      ∑ S ∈ V'.powersetCard r, (graphMeasure μX μW pEdge).real
        {ω : GraphConfig n S₀ | ∀ u ∈ S, ∀ v ∈ V' \ S, ¬ (randomGraph ω).Adj u v} ≤ q ^ r := by
    intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    calc _ ≤ ∑ _S ∈ V'.powersetCard r, Real.exp (-a * (r : ℝ)) := Finset.sum_le_sum fun S hS ↦ by
          obtain ⟨hSV', hSr⟩ := Finset.mem_powersetCard.mp hS; rw [← hSr]
          exact prob_cross_cut_le μX μW hp S (V' \ S) disjoint_sdiff_self_right
            (ha_cut S hSV' (by omega) (by omega))
      _ = ((k.choose r : ℕ) : ℝ) * Real.exp (-a * (r : ℝ)) := by simp [Finset.card_powersetCard, k]
      _ ≤ (k : ℝ) ^ r * Real.exp (-a * (r : ℝ)) := by gcongr; exact_mod_cast Nat.choose_le_pow k r
      _ = ((k : ℝ) * Real.exp (-a)) ^ r := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ q ^ r := pow_le_pow_left₀ (by positivity) (by
          have hk_exp : (k : ℝ) ≤ Real.exp (a / 2) :=
            (Real.exp_log hk_pos).symm ▸ Real.exp_le_exp.mpr (by linarith only [ha_log])
          calc (k : ℝ) * Real.exp (-a) ≤ Real.exp (a / 2) * Real.exp (-a) :=
                mul_le_mul_of_nonneg_right hk_exp (Real.exp_pos _).le
            _ = q := by rw [← Real.exp_add]; congr 1; ring) r
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hshift : ∑ r ∈ Finset.Icc 1 (k / 2), q ^ r = q * ∑ i ∈ Finset.range (k / 2), q ^ i := by
    have hIcc : Finset.Icc 1 (k / 2) =
        (Finset.range (k / 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pow_succ']
  rw [hshift]
  have hgeom : ∑ i ∈ Finset.range (k / 2), q ^ i ≤ 2 := by
    have hmul := mul_geom_sum q (k / 2)
    have hle1 : (1 - q) * ∑ i ∈ Finset.range (k / 2), q ^ i ≤ 1 := by
      linarith only [hmul, pow_nonneg (Real.exp_pos (-a / 2)).le (k / 2)]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k / 2), q ^ i :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
    have hmul2 := mul_le_mul_of_nonneg_right (by linarith only [hq_le_half] : 1 / 2 ≤ 1 - q) hsum_nn
    linarith only [hle1, hmul2]
  exact (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos (-a / 2)).le).trans_eq (mul_comm _ _)

private lemma two_mul_exp_neg_half_le {x : ℝ} (hx : Real.log 2 ≤ x / 4) :
    2 * Real.exp (-x / 2) ≤ Real.exp (-x / 4) := by
  have hexp4 : (2 : ℝ) ≤ Real.exp (x / 4) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (x / 4) := Real.exp_le_exp.mpr hx
  calc 2 * Real.exp (-x / 2)
      ≤ Real.exp (x / 4) * Real.exp (-x / 2) := mul_le_mul_of_nonneg_right hexp4 (Real.exp_pos _).le
    _ = Real.exp (-x / 4) := by rw [← Real.exp_add]; congr 1; ring

/-- Joint degree-and-connectivity bound: under `UniformEdgeProb pEdge a₀ b₀ γ₀ p` and
`p ≥ M * log n / n`, both `eventDeg B a₀ (2 * b₀) p` and `eventConn B` occur with high
probability. -/
theorem lemma_deg_b_joint {a₀ b₀ γ₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2) (b : ℕ) :
    ∃ M > 0, ∃ D > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, UniformEdgeProb pEdge a₀ b₀ γ₀ p →
      ∀ (B : Finset (Fin n)), B.card ≤ b →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW],
        (graphMeasure μX μW pEdge).real (eventDeg B a₀ (2 * b₀) p) ≥
            1 - Real.exp (-D * (n : ℝ) * p) ∧
          (graphMeasure μX μW pEdge).real (eventConn B) ≥
            1 - Real.exp (-(a₀ * (n : ℝ) * p) / 4) := by
  obtain ⟨M₁, hM₁, D, hD, N₀, hdeg_a⟩ := lemma_deg_a ha₀ (mul_pos two_pos hb₀) b
  have h12γ : 0 < 1 - 2 * γ₀ := by linarith only [hγ₀1]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b : ℝ) / (1 - 2 * γ₀) + 2)
  refine ⟨max M₁ (4 / a₀), by positivity, D, hD, max N₀ (max 4 N₁), ?_⟩
  intro n hn p hpIoo hp_lb pEdge hconn B hB S _ μX _ μW _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hp_lb₁ : M₁ * Real.log n / n ≤ p :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
      hn_pos.le).trans hp_lb
  have hp_lb₂ : (4 / a₀) * Real.log n / n ≤ p :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)
      hn_pos.le).trans hp_lb
  refine ⟨hdeg_a (le_trans (le_max_left _ _) hn) hpIoo hp_lb₁
    (lemma_deg_b_degCond (by omega) hconn) B hB μX μW, ?_⟩
  have hprob := isProbabilityMeasure_graphMeasure μX μW
    (fun e ↦ Set.Ioo_subset_Icc_self (hconn.2.2.2.2.2.2.1 e))
  have hnp_lb : 4 / a₀ * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb₂ hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hn_ge : (N₁ : ℝ) ≤ (n : ℝ) :=
    by exact_mod_cast (le_trans (le_max_right 4 N₁) (le_trans (le_max_right N₀ _) hn))
  have hb_bound : (b : ℝ) + 2 * (1 - 2 * γ₀) < (1 - 2 * γ₀) * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (hN₁.trans_le hn_ge) h12γ
    field_simp [h12γ.ne'] at hmul; linarith only [hmul]
  have hB_lt : B.card + 2 ≤ n := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (le_trans (le_max_left 4 N₁) (le_trans (le_max_right N₀ _) hn))
    have hγn : 4 * γ₀ ≤ 2 * γ₀ * (n : ℝ) := by nlinarith only [hn4, hγ₀0]
    have hB_real : (B.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB
    exact_mod_cast (by linarith only [hb_bound, hγn, hB_real] : (B.card : ℝ) + 2 ≤ (n : ℝ))
  let V' : Finset (Fin n) := Finset.univ \ B
  have hV'_card_eq : V'.card = n - B.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  have hV'_ge2 : 2 ≤ V'.card := by omega
  have ha_ge_log : 4 * Real.log n ≤ a₀ * (n : ℝ) * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha₀] at hnp_lb; linarith only [hnp_lb]
  have ha_log : 2 * Real.log V'.card ≤ a₀ * (n : ℝ) * p := by
    have hV'_pos : (0 : ℝ) < (V'.card : ℝ) := by exact_mod_cast (by omega : 0 < V'.card)
    have hV'_le : (V'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hV'_card_eq ▸ Nat.sub_le n B.card)
    have hlog_le := Real.log_le_log hV'_pos hV'_le
    have hlog2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    linarith only [ha_ge_log, hlog_le, hlog2]
  have ha_cut : ∀ T ⊆ V', 1 ≤ T.card → 2 * T.card ≤ V'.card →
      ∀ u ∈ T, a₀ * (n : ℝ) * p ≤ ∑ v ∈ V' \ T, edgeProb pEdge u v := by
    intro T hTV' _ hT2 u huT
    have hcard_diff : γ₀ * (n : ℝ) ≤ ((V' \ T).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hTV', Nat.cast_sub (by omega), hV'_card_eq,
        Nat.cast_sub (by omega)]
      have h1 : (2 * T.card : ℝ) ≤ ((n - B.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * T.card ≤ n - B.card)
      rw [Nat.cast_sub (by omega)] at h1
      have hB_r : (B.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB
      linarith only [hb_bound, h1, hB_r, hγ₀1]
    rw [← Finset.erase_eq_of_notMem fun hu ↦ (Finset.mem_sdiff.mp hu).2 huT]
    exact (hconn.2.2.2.2.2.2.2 u (V' \ T) hcard_diff).1
  have hnot_conn := prob_induce_not_connected_le μX μW hconn.2.2.2.2.2.2.1 V' hV'_ge2 ha_log ha_cut
  have hevent_eq : (eventConn (S := S) B)ᶜ =
      {ω : GraphConfig n S | ¬ ((randomGraph ω).induce (V' : Set (Fin n))).Connected} := by
    ext ω; simp only [Set.mem_compl_iff, eventConn, Set.mem_ofPred_eq, not_iff_not]
    refine SimpleGraph.Iso.connected_iff
      ⟨⟨fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
        fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hmeas_conn : MeasurableSet (eventConn (S := S) B) :=
    measurableSet_of_randomGraph_pred (fun G ↦ (graphRemove G B).Connected)
  have hsum_compl := measureReal_add_measureReal_compl hmeas_conn (μ := graphMeasure μX μW pEdge)
  rw [probReal_univ, hevent_eq] at hsum_compl
  have hlog2 := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n)
  have h2e := two_mul_exp_neg_half_le
    (by linarith only [ha_ge_log, hlog2] : Real.log 2 ≤ (a₀ * (n : ℝ) * p) / 4)
  linarith only [hsum_compl, hnot_conn, h2e]

/-- Under `UniformEdgeProb pEdge a₀ b₀ γ₀ p`, for `p ≥ M * log n / n`, the subgraph
`graphRemove (randomGraph ω) B` is connected with probability at least
`1 - exp (-(a₀ * n * p) / 4)`. -/
theorem lemma_deg_b {a₀ b₀ γ₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2) (b : ℕ) :
    ∃ M > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
      ∀ {pEdge : Edge n → ℝ}, UniformEdgeProb pEdge a₀ b₀ γ₀ p →
      ∀ (B : Finset (Fin n)), B.card ≤ b →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW],
        (graphMeasure μX μW pEdge).real (eventConn B) ≥ 1 - Real.exp (-(a₀ * (n : ℝ) * p) / 4) := by
  obtain ⟨M, hM, _, _, N₀, hjoint⟩ := lemma_deg_b_joint ha₀ hb₀ hγ₀0 hγ₀1 b
  refine ⟨M, hM, N₀, ?_⟩
  intro n hn p hp hplb pEdge hconn B hB S _ μX _ μW _
  exact (hjoint hn hp hplb hconn B hB μX μW).2

/-- **Homogeneous induced-subgraph connectivity**: for constant edge probability `p`, any vertex
subset `V'` of size `k ≥ N₀` with `M * log k / k ≤ p` induces a connected subgraph with probability
at least `1 - exp (-k * p / 8)`. -/
theorem prob_induce_connected_const :
    ∃ M > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ} (V' : Finset (Fin n)), N₀ ≤ V'.card →
      ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → M * Real.log V'.card / V'.card ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW],
        (graphMeasure μX μW (fun _ ↦ p)).real
            {ω | ((randomGraph ω).induce (V' : Set (Fin n))).Connected} ≥
          1 - Real.exp (-(V'.card : ℝ) * p / 8) := by
  refine ⟨8, by norm_num, 2, ?_⟩
  intro n V' hV' p hpIoo hp_lb S _ μX _ μW _
  have hprob := isProbabilityMeasure_graphMeasure (n := n) μX μW
    (pEdge := fun _ ↦ p) (fun _ ↦ Set.Ioo_subset_Icc_self hpIoo)
  have hk_pos : (0 : ℝ) < (V'.card : ℝ) := by exact_mod_cast (by omega : 0 < V'.card)
  have hkp_lb : 8 * Real.log V'.card ≤ (V'.card : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hk_pos.le; rwa [mul_div_cancel₀ _ hk_pos.ne'] at this
  have ha_cut : ∀ T ⊆ V', 1 ≤ T.card → 2 * T.card ≤ V'.card →
      ∀ u ∈ T, (V'.card : ℝ) * p / 2 ≤ ∑ v ∈ V' \ T, edgeProb (fun _ ↦ p) u v := by
    intro T hTV' _ hT2 u huT
    have hdisj : ∀ v ∈ V' \ T, u ≠ v := fun v hv heq ↦ (Finset.mem_sdiff.mp hv).2 (heq ▸ huT)
    have hsum : ∑ v ∈ V' \ T, edgeProb (fun _ ↦ p) u v = ((V' \ T).card : ℝ) * p := by
      rw [Finset.sum_congr rfl fun v hv ↦ edgeProb_of_ne _ (hdisj v hv)]; simp
    rw [hsum, Finset.card_sdiff_of_subset hTV', Nat.cast_sub (by omega)]
    have h2 : 2 * (T.card : ℝ) ≤ (V'.card : ℝ) := by exact_mod_cast hT2
    have hhalf : (V'.card : ℝ) / 2 ≤ (V'.card : ℝ) - (T.card : ℝ) := by linarith only [h2]
    calc (V'.card : ℝ) * p / 2 = (V'.card : ℝ) / 2 * p := by ring
      _ ≤ ((V'.card : ℝ) - (T.card : ℝ)) * p := mul_le_mul_of_nonneg_right hhalf hpIoo.1.le
  have hlog_nn : 0 ≤ Real.log V'.card :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ V'.card))
  have hnot := prob_induce_not_connected_le μX μW (fun _ ↦ hpIoo) V' hV'
    (by linarith only [hkp_lb, hlog_nn]) ha_cut
  have hmeas : MeasurableSet {ω : GraphConfig n S |
      ((randomGraph ω).induce (V' : Set (Fin n))).Connected} :=
    measurableSet_of_randomGraph_pred (fun G ↦ (G.induce (V' : Set (Fin n))).Connected)
  have hsum_compl := measureReal_add_measureReal_compl hmeas (μ := graphMeasure μX μW (fun _ ↦ p))
  rw [probReal_univ] at hsum_compl
  change (graphMeasure μX μW (fun _ ↦ p)).real
    {ω : GraphConfig n S | ((randomGraph ω).induce (V' : Set (Fin n))).Connected}ᶜ ≤ _ at hnot
  have hlog2 := Real.log_le_log (by norm_num) (by exact_mod_cast hV' : (2 : ℝ) ≤ V'.card)
  have h2_exp := two_mul_exp_neg_half_le (by linarith only [hkp_lb, hlog2] :
    Real.log 2 ≤ ((V'.card : ℝ) * p / 2) / 4)
  have halg : -((V'.card : ℝ) * p / 2) / 4 = -(V'.card : ℝ) * p / 8 := by ring
  rw [halg] at h2_exp
  change (graphMeasure μX μW (fun _ ↦ p)).real _ ≥ _; linarith only [hsum_compl, hnot, h2_exp]

end ConnectivityAndDegree


end Papers.arxiv_2609_26162

end
