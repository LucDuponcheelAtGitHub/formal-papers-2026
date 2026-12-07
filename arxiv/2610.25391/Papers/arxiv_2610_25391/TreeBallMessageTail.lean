module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ContractedTree
public import Papers.arxiv_2610_25391.ExplorationCoupling
public import Papers.arxiv_2610_25391.GWTreeMessageWellDefined
public import Papers.arxiv_2610_25391.RandomGraphLocality

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.List.CommonPrefix
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Local Tree Messages, Compound-Poisson MGF, and Tree-Ball Exponential Tail

Formalizes the local neighborhood `localJ`, the local contracted-tree message `localTreeMsgY`,
Galton–Watson message monotonicity and compound-Poisson exponential moment bounds, and the
tree-ball exponential tail (`eq:tree-message-joint-tail`) on `G(Fin n, d / n)` from Section 3.3
of `arXiv:2610.25391v2` (`section/coupling-independence.tex`, lines 650–874), using standard
Lean axioms only.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.localJ`, `Papers.arxiv_2610_25391.localTreeMsgY`: local
  neighborhood choice `J_v` and contracted-tree message `Y(α; T_v, node(v))`.
- `Papers.arxiv_2610_25391.exists_mgf_param_le_one`,
  `Papers.arxiv_2610_25391.lintegral_forest_compound_poisson_le`: dominated-convergence MGF
  parameter selection and compound-Poisson forest MGF bound.
- `Papers.arxiv_2610_25391.treeBallEvent`,
  `Papers.arxiv_2610_25391.prob_treeBallEvent_localTreeMsgY_gt_le`: tree-ball event and
  exponential tail (`eq:tree-message-joint-tail`).

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
Section 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory Topology

attribute [local instance] fintypeContractedNode decidableEqContractedNode

/-! ### 1. Local Neighborhood `localJ` and Local Tree Message `localTreeMsgY` -/

section LocalMessageDefs

private lemma dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {v x y : V}
    (hxr : G.Reachable v x) (hadj : G.Adj x y) : G.dist v y ≤ G.dist v x + 1 := by
  obtain ⟨p, hp⟩ := hxr.exists_walk_length_eq_dist
  exact (SimpleGraph.dist_le (p.append (.cons hadj .nil))).trans (by simp [hp])

private lemma exists_walk_induce_closedBall {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (ℓ : ℕ) (x : (closedBall G v ℓ : Set V)) :
    ∃ p : (G.induce (closedBall G v ℓ : Set V)).Walk ⟨v, mem_closedBall_self G v ℓ⟩ x,
      p.length = G.dist v x.1 := by
  classical
  obtain ⟨hxr, hxd⟩ := mem_closedBall.mp x.2; obtain ⟨p, hp⟩ := hxr.exists_walk_length_eq_dist
  let pB := p.induce (closedBall G v ℓ : Set V) fun z hz ↦ mem_closedBall.mpr
    ⟨⟨p.takeUntil z hz⟩, (SimpleGraph.dist_le _).trans
      ((Walk.length_takeUntil_le_length p hz).trans (hp ▸ hxd))⟩
  have hm := Walk.length_map (Embedding.induce (closedBall G v ℓ : Set V)).toHom pB
  rw [Walk.map_induce] at hm; exact ⟨pB, hm.symm.trans hp⟩

/-- Every closed ball in a finite simple graph induces a connected subgraph. -/
theorem connected_induce_closedBall {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (ℓ : ℕ) :
    (G.induce (closedBall G v ℓ : Set V)).Connected := by
  have : Nonempty (closedBall G v ℓ : Set V) := ⟨⟨v, mem_closedBall_self G v ℓ⟩⟩
  have hr (c : (closedBall G v ℓ : Set V)) :
      (G.induce (closedBall G v ℓ : Set V)).Reachable ⟨v, mem_closedBall_self G v ℓ⟩ c :=
    let ⟨p, _⟩ := exists_walk_induce_closedBall G v ℓ c; ⟨p⟩
  exact ⟨fun a b ↦ (hr a).symm.trans (hr b)⟩

/-- Distance from the center `v` inside `G[closedBall G v ℓ]` equals `G.dist v x`. -/
lemma induce_closedBall_dist_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (ℓ : ℕ)
    (x : (closedBall G v ℓ : Set V)) :
    (G.induce (closedBall G v ℓ : Set V)).dist ⟨v, mem_closedBall_self G v ℓ⟩ x = G.dist v x.1 := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_induce_closedBall G v ℓ x; exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (connected_induce_closedBall G v ℓ ⟨v, mem_closedBall_self G v ℓ⟩ x
      ).exists_walk_length_eq_dist
    exact (by rw [Walk.length_map, hp] : (p.map (Embedding.induce _).toHom).length = _) ▸
      SimpleGraph.dist_le (p.map (Embedding.induce (closedBall G v ℓ : Set V)).toHom)

/-- Any connected induced subgraph of a tree-or-unicyclic induced subgraph is tree-or-unicyclic. -/
lemma isTreeOrUnicyclic_induce_subset {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S B : Finset V} (hSB : S ⊆ B) (hSconn : (G.induce (S : Set V)).Connected)
    (hB : IsTreeOrUnicyclic (G.induce (B : Set V))) :
    IsTreeOrUnicyclic (G.induce (S : Set V)) := by
  classical
  let SB : Finset (B : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ S
  let e : G.induce (S : Set V) ≃g (G.induce (B : Set V)).induce (SB : Set _) :=
    { toFun := fun x ↦ ⟨⟨x.1, hSB x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hSB_conn : ((G.induce (B : Set V)).induce (SB : Set _)).Connected := by
    have : Nonempty (SB : Set (B : Set V)) := ⟨e hSconn.nonempty.some⟩
    exact ⟨fun a b ↦ by
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
      exact (hSconn (e.symm a) (e.symm b)).map e.toHom⟩
  refine ⟨hSconn, ?_⟩
  rw [edgeFinset_card, Fintype.card_congr e.mapEdgeSet, ← edgeFinset_card,
    Fintype.card_congr e.toEquiv]
  exact (hB.induce_of_connected hSB_conn).2

/-- A tree-or-unicyclic finite graph that is not a tree is unicyclic. -/
lemma isUnicyclic_of_isTreeOrUnicyclic_not_isTree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hTU : IsTreeOrUnicyclic H) (hnotT : ¬ H.IsTree) :
    H.IsUnicyclic := by
  refine ⟨hTU.1, le_antisymm hTU.2 ?_⟩; by_contra hlt; push Not at hlt
  have hcc : Fintype.card H.ConnectedComponent = 1 := Fintype.card_eq_one_iff.mpr
    ⟨H.connectedComponentMk hTU.1.nonempty.some,
      fun q ↦ q.ind fun _ ↦ ConnectedComponent.eq.mpr (hTU.1 _ _)⟩
  have hlb := card_verts_le_card_edgeFinset_add_card_connectedComponent H
  rw [Nat.card_eq_fintype_card, hcc] at hlb
  exact hnotT ((isTree_iff_connected_and_card (G := H)).mpr ⟨hTU.1, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]; omega⟩)

/-- On `EventLocalTreeOrUnicyclic n ℓ'`, every closed ball of radius `ℓ ≤ ℓ'` is
tree-or-unicyclic. -/
theorem isTreeOrUnicyclic_closedBall_of_mem_eventLocalTreeOrUnicyclic {n ℓ ℓ' : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hE : G ∈ EventLocalTreeOrUnicyclic n ℓ') (hℓ : ℓ ≤ ℓ') (v : Fin n) :
    IsTreeOrUnicyclic (G.induce (closedBall G v ℓ : Set (Fin n))) := by
  classical
  refine isTreeOrUnicyclic_induce_subset (closedBall_mono G v hℓ)
    (connected_induce_closedBall G v ℓ) ⟨connected_induce_closedBall G v ℓ', ?_⟩
  have hset : (closedBall G v ℓ' : Set (Fin n)) = {u | G.Reachable v u ∧ G.dist v u ≤ ℓ'} := by
    ext u; simp [mem_closedBall]
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, hset]
  exact (mem_eventLocalTreeOrUnicyclic.mp hE) v

/-- Local neighborhood `J_v`: `B_G(v, 2 L)` if it induces a tree, else `B_G(v, 4 L)`. -/
noncomputable def localJ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ) : Finset (Fin n) :=
  by classical
     exact if (G.induce (closedBall G v (2 * L) : Set (Fin n))).IsTree then
       closedBall G v (2 * L) else closedBall G v (4 * L)

lemma localJ_eq_closedBall_two_of_isTree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ)
    (hT : (G.induce (closedBall G v (2 * L) : Set (Fin n))).IsTree) :
    localJ G v L = closedBall G v (2 * L) := by
  classical dsimp only [localJ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hT h

lemma localJ_eq_closedBall_four_of_not_isTree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ)
    (hT : ¬ (G.induce (closedBall G v (2 * L) : Set (Fin n))).IsTree) :
    localJ G v L = closedBall G v (4 * L) := by
  classical dsimp only [localJ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hT

lemma mem_localJ_self {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ) :
    v ∈ localJ G v L := by
  classical dsimp only [localJ]; split_ifs <;> exact mem_closedBall_self G v _

lemma localJ_subset_closedBall {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ) :
    localJ G v L ⊆ closedBall G v (4 * L) := by
  classical dsimp only [localJ]; split_ifs
  · exact closedBall_mono G v (by omega)
  · exact Subset.rfl

lemma connected_induce_localJ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L : ℕ) :
    (G.induce (localJ G v L : Set (Fin n))).Connected := by
  by_cases h : (G.induce (closedBall G v (2 * L) : Set (Fin n))).IsTree
  · rw [localJ_eq_closedBall_two_of_isTree G v L h]; exact connected_induce_closedBall G v _
  · rw [localJ_eq_closedBall_four_of_not_isTree G v L h]; exact connected_induce_closedBall G v _

lemma isTreeOrUnicyclic_localJ_of_mem_eventLocalTreeOrUnicyclic {n L ℓ' : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hE : G ∈ EventLocalTreeOrUnicyclic n ℓ') (h4L : 4 * L ≤ ℓ') (v : Fin n) :
    IsTreeOrUnicyclic (G.induce (localJ G v L : Set (Fin n))) :=
  isTreeOrUnicyclic_induce_subset (localJ_subset_closedBall G v L) (connected_induce_localJ G v L)
    (isTreeOrUnicyclic_closedBall_of_mem_eventLocalTreeOrUnicyclic hE h4L v)

/-- Local contracted-tree message `Y_v = Y(α; T_v, node(v))` when `G[J_v]` is tree-or-unicyclic,
and `0` otherwise. -/
noncomputable def localTreeMsgY {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (L D R r : ℕ) (α : ℝ) : ℝ := by
  classical
  exact if hJ : IsTreeOrUnicyclic (G.induce (localJ G v L : Set (Fin n))) then
    treeMessage (isTree_contractedTree G (localJ G v L) hJ)
      (contractIsGood G (localJ G v L) (highDegVerts G D) r)
      (contractCostY G (localJ G v L) (2 * ((D : ℝ) ^ R + 1))) α
      (contractNode G (localJ G v L) ⟨v, mem_localJ_self G v L⟩)
  else 0

lemma localTreeMsgY_eq_of_isTreeOrUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L D R r : ℕ) (α : ℝ)
    (hJ : IsTreeOrUnicyclic (G.induce (localJ G v L : Set (Fin n)))) :
    localTreeMsgY G v L D R r α =
      treeMessage (isTree_contractedTree G (localJ G v L) hJ)
        (contractIsGood G (localJ G v L) (highDegVerts G D) r)
        (contractCostY G (localJ G v L) (2 * ((D : ℝ) ^ R + 1))) α
        (contractNode G (localJ G v L) ⟨v, mem_localJ_self G v L⟩) := by
  classical
  have hJ' : @IsTreeOrUnicyclic _ _ (G.induce (localJ G v L : Set (Fin n))) (Classical.decRel _) :=
    ⟨hJ.1, by
      rw [@SimpleGraph.edgeFinset_card _ _ (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
        @Fintype.card_congr _ _ (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)) _
          (Equiv.refl _), ← SimpleGraph.edgeFinset_card]; exact hJ.2⟩
  dsimp only [localTreeMsgY]; split_ifs with h <;> [rfl; exact absurd hJ' h]

lemma localTreeMsgY_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (L D R r : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ localTreeMsgY G v L D R r α := by
  classical dsimp only [localTreeMsgY]
  split_ifs <;> [exact treeMessage_nonneg _ _ _ hα (contractCostY_nonneg (by positivity)) _; rfl]

end LocalMessageDefs

/-! ### 2. GW Message Monotonicity, Dominated Convergence, and Compound-Poisson MGF -/

section GWMonotonicityAndMGF

lemma ulamHarrisAlive_mono {ω₁ ω₂ : List ℕ → ℕ} (hω : ω₁ ≤ ω₂) :
    ∀ u : List ℕ, ulamHarrisAlive ω₁ u = true → ulamHarrisAlive ω₂ u = true
  | [], _ => ulamHarrisAlive_nil ω₂
  | i :: u, h => by
    rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 (hω []), ulamHarrisAlive_mono (fun w ↦ hω (i :: w)) u h.2⟩

lemma gwNodeIsBad_mono {D r : ℕ} {ω₁ ω₂ : List ℕ → ℕ} (hω : ω₁ ≤ ω₂) (u : List ℕ)
    (h : gwNodeIsBad D r ω₁ u = true) : gwNodeIsBad D r ω₂ u = true := by
  rw [gwNodeIsBad_eq_true_iff] at h ⊢; obtain ⟨v, hv, hd, hdist⟩ := h
  exact ⟨v, ulamHarrisAlive_mono hω v hv, lt_of_lt_of_le hd (hω v), hdist⟩

lemma gwNodeIsBadPlus_mono {D r L_b : ℕ} {ω₁ ω₂ : List ℕ → ℕ} (hω : ω₁ ≤ ω₂) (u : List ℕ)
    (h : gwNodeIsBadPlus D r L_b ω₁ u = true) : gwNodeIsBadPlus D r L_b ω₂ u = true := by
  rw [gwNodeIsBadPlus_eq_true_iff] at h ⊢; exact h.imp (gwNodeIsBad_mono hω u) id

lemma gwTreeMsgCut_mono_config {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D R : ℕ)
    {ω₁ ω₂ : List ℕ → ℕ} (hω : ω₁ ≤ ω₂) {isBad₁ isBad₂ : List ℕ → Bool}
    (hbad : ∀ u, isBad₁ u = true → isBad₂ u = true) :
    ∀ (ℓ : ℕ) (u : List ℕ),
      gwTreeMsgCut α D R ω₁ isBad₁ ℓ u ≤ gwTreeMsgCut α D R ω₂ isBad₂ ℓ u
  | 0, _ => le_rfl
  | ℓ + 1, u => by
    rw [gwTreeMsgCut_succ, gwTreeMsgCut_succ]; refine add_le_add le_rfl ?_
    have hsub := Finset.range_mono (hω u)
    let f₂ (i : ℕ) := gwTreeMsgCut α D R ω₂ isBad₂ ℓ (u ++ [i])
    have ih (i : ℕ) := gwTreeMsgCut_mono_config hα0 hα1 D R hω hbad ℓ (u ++ [i])
    have hnn (i : ℕ) : 0 ≤ f₂ i := gwTreeMsgCut_nonneg hα0 D R ω₂ isBad₂ ℓ (u ++ [i])
    cases hb1 : isBad₁ u
    · cases hb2 : isBad₂ u <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact mul_le_mul_of_nonneg_left ((Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _,
          fun i hi ↦ (ih i).trans (le_fold_max_of_mem (f := f₂) (hsub hi))⟩) hα0
      · exact (mul_le_of_le_one_left (zero_le_fold_max _ _) hα1).trans <|
          (Finset.fold_max_le _).mpr ⟨Finset.sum_nonneg fun i _ ↦ hnn i,
            fun i hi ↦ (ih i).trans (Finset.single_le_sum (fun j _ ↦ hnn j) (hsub hi))⟩
    · simp only [hbad u hb1, ↓reduceIte]
      exact (Finset.sum_le_sum fun i _ ↦ ih i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnn i)

lemma monotone_gwTreeMsgCutX {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D R r ℓ : ℕ) :
    Monotone (gwTreeMsgCutX α D R r ℓ) := fun _ _ hω ↦
  gwTreeMsgCut_mono_config hα0 hα1 D R hω (fun u ↦ gwNodeIsBad_mono hω u) ℓ []

lemma monotone_gwTreeMsgCutY {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D R r ℓ : ℕ) :
    Monotone (gwTreeMsgCutY α D R r ℓ) := fun _ _ hω ↦
  gwTreeMsgCut_mono_config hα0 hα1 D R hω (fun u ↦ gwNodeIsBadPlus_mono hω u) ℓ []

lemma ulamHarrisTreeDist_symm (u v : List ℕ) : ulamHarrisTreeDist u v = ulamHarrisTreeDist v u := by
  simp only [ulamHarrisTreeDist_def, List.commonPrefixLength_comm u v, add_comm]

lemma ulamHarrisTreeDist_triangle (u v w : List ℕ) :
    ulamHarrisTreeDist u w ≤ ulamHarrisTreeDist u v + ulamHarrisTreeDist v w := by
  simp only [ulamHarrisTreeDist_def]
  have := List.commonPrefixLength_le_length_left u v
  have := List.commonPrefixLength_le_length_right u v
  have := List.commonPrefixLength_le_length_left v w
  have := List.commonPrefixLength_le_length_right v w
  have := List.commonPrefixLength_le_length_left u w
  have := List.commonPrefixLength_le_length_right u w
  have := List.min_commonPrefixLength_le u v w; omega

lemma ulamHarrisTreeDist_append_singleton (u : List ℕ) (i : ℕ) :
    ulamHarrisTreeDist u (u ++ [i]) = 1 := by
  rw [ulamHarrisTreeDist_def]
  have hcpl : List.commonPrefixLength u (u ++ [i]) = u.length := by
    induction u with
    | nil => simp [List.commonPrefixLength_nil_left]
    | cons _ _ ih => simp [List.commonPrefixLength_cons_cons, ih]
  rw [hcpl, List.length_append, List.length_singleton]; omega

/-- Choosing `t ∈ (0, t₀]` via dominated convergence so `t * a₀ + lam * (M_Y(t) - 1) ≤ 1`. -/
lemma exists_mgf_param_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ≥0∞} (hXm : Measurable X) (hYm : Measurable Y)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hintX : Integrable (fun ω ↦ Real.exp (t₀ * (X ω).toReal)) μ)
    (hintY : Integrable (fun ω ↦ Real.exp (t₀ * (Y ω).toReal)) μ) (a₀ : ℝ) (lam : ℝ≥0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ t₀ ∧
      Integrable (fun ω ↦ Real.exp (t * (X ω).toReal)) μ ∧
      Integrable (fun ω ↦ Real.exp (t * (Y ω).toReal)) μ ∧
      t * a₀ + (lam : ℝ) * ((∫ ω, Real.exp (t * (Y ω).toReal) ∂μ) - 1) ≤ 1 := by
  let seq (m : ℕ) : ℝ := t₀ / ((m : ℝ) + 1)
  have hle (m : ℕ) : seq m ≤ t₀ := div_le_self ht₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have htend : Tendsto seq atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hbd (Z : Ω → ℝ≥0∞) (m : ℕ) (ω : Ω) :
      ‖Real.exp (seq m * (Z ω).toReal)‖ ≤ Real.exp (t₀ * (Z ω).toReal) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hle m) ENNReal.toReal_nonneg)
  have hdom {Z : Ω → ℝ≥0∞} (hZm : Measurable Z)
      (hZ : Integrable (fun ω ↦ Real.exp (t₀ * (Z ω).toReal)) μ) (m : ℕ) :
      Integrable (fun ω ↦ Real.exp (seq m * (Z ω).toReal)) μ :=
    hZ.mono' (Real.measurable_exp.comp (measurable_const.mul hZm.ennreal_toReal)
      ).aestronglyMeasurable (.of_forall (hbd Z m))
  have hMY : Tendsto (fun m ↦ ∫ ω, Real.exp (seq m * (Y ω).toReal) ∂μ) atTop (𝓝 1) := by
    rw [show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp (t₀ * (Y ω).toReal))
      (fun m ↦ (hdom hYm hintY m).aestronglyMeasurable) hintY (fun m ↦ .of_forall (hbd Y m))
      (.of_forall fun ω ↦ ?_)
    have h := (Real.continuous_exp.tendsto 0).comp
      (show Tendsto (fun m ↦ seq m * (Y ω).toReal) atTop (𝓝 0) by
        simpa only [zero_mul] using htend.mul_const (Y ω).toReal)
    simpa only [Function.comp_def, Real.exp_zero] using h
  have hcomb : Tendsto (fun m ↦ seq m * a₀ +
      (lam : ℝ) * ((∫ ω, Real.exp (seq m * (Y ω).toReal) ∂μ) - 1)) atTop (𝓝 0) := by
    simpa using (htend.mul_const a₀).add
      ((tendsto_const_nhds (x := (lam : ℝ))).mul (hMY.sub (tendsto_const_nhds (x := (1 : ℝ)))))
  obtain ⟨m, hm⟩ := (hcomb.eventually (Iio_mem_nhds zero_lt_one)).exists
  exact ⟨seq m, div_pos ht₀ (by positivity), hle m, hdom hXm hintX m, hdom hYm hintY m, hm.le⟩

private lemma lintegral_prod_measure_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∀ k : ℕ, ∫⁻ x, (∏ j : Fin k, f (x j)) ∂Measure.pi (fun _ : Fin k ↦ μ) = (∫⁻ a, f a ∂μ) ^ k
  | 0 => by simp
  | k + 1 => by
    have htail : Measurable (fun y : Fin k → α ↦ ∏ j : Fin k, f (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ hf.comp (measurable_pi_apply j)
    have hg : Measurable (fun p : α × (Fin k → α) ↦ f p.1 * ∏ j : Fin k, f (p.2 j)) :=
      (hf.comp measurable_fst).mul (htail.comp measurable_snd)
    have hstep :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).lintegral_comp hg
    have hrew : ∫⁻ x : Fin (k + 1) → α, (∏ j : Fin (k + 1), f (x j)) ∂Measure.pi (fun _ ↦ μ) =
        ∫⁻ x : Fin (k + 1) → α,
          (fun p : α × (Fin k → α) ↦ f p.1 * ∏ j : Fin k, f (p.2 j))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0 x)
          ∂Measure.pi (fun _ ↦ μ) :=
      lintegral_congr fun x ↦ by
        rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [hrew, hstep, lintegral_prod _ hg.aemeasurable]
    simp_rw [lintegral_const_mul _ htail]
    rw [lintegral_mul_const _ hf, lintegral_prod_measure_pi μ hf k, pow_succ']

private lemma map_proj_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun f : ℕ → α ↦ fun i : Fin m ↦ f i.1) =
      Measure.pi (fun _ : Fin m ↦ μ) := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (MeasurableSet.univ_pi hs)]
  let t (k : ℕ) : Set α := if hk : k < m then s ⟨k, hk⟩ else Set.univ
  have hpre : (fun f : ℕ → α ↦ fun i : Fin m ↦ f i.1) ⁻¹' Set.univ.pi s =
      ((Finset.range m : Finset ℕ) : Set ℕ).pi t := by
    ext f; simp only [t, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩, fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) (s := Finset.range m) (fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk; simpa [t, hk'] using hs ⟨k, hk'⟩),
    ← Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k)) m]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.2]

/-- Measurability of the root-offspring sum `ω ↦ ∑ i < ω [], φ (ulamHarrisShift [i] ω)`. -/
lemma measurable_root_shift_sum {φ : (List ℕ → ℕ) → ℝ} (hφ : Measurable φ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ∑ i ∈ Finset.range (ω []), φ (ulamHarrisShift [i] ω)) := by
  let f (p : ℕ × (ℕ → List ℕ → ℕ)) : ℝ := ∑ i ∈ Finset.range p.1, φ (p.2 i)
  have hf : Measurable f := measurable_from_prod_countable_right fun m ↦
    Finset.measurable_sum (Finset.range m) fun i _ ↦ hφ.comp (measurable_pi_apply i)
  exact hf.comp ((measurable_pi_apply []).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i]))

/-- Compound-Poisson exponential moment bound on `forestMeasure k (poissonMeasure lam)`. -/
lemma lintegral_forest_compound_poisson_le {lam : ℝ≥0} {t a₀ M_Y : ℝ}
    (hMY0 : 0 ≤ M_Y) (hle1 : t * a₀ + (lam : ℝ) * (M_Y - 1) ≤ 1)
    {φ : (List ℕ → ℕ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * φ ω)) ∂gwTreeMeasure (poissonMeasure lam) ≤
      ENNReal.ofReal M_Y) (k : ℕ) :
    ∫⁻ ωs, ENNReal.ofReal (Real.exp (t * ((k : ℝ) * a₀ +
        ∑ j : Fin k, ∑ i ∈ Finset.range (ωs j []), φ (ulamHarrisShift [i] (ωs j)))))
      ∂forestMeasure k (poissonMeasure lam) ≤ ENNReal.ofReal (Real.exp (k : ℝ)) := by
  let μ_P := poissonMeasure lam; let μ_T := gwTreeMeasure μ_P
  let h (ω : List ℕ → ℕ) := ENNReal.ofReal (Real.exp (t * φ ω))
  let g (ω : List ℕ → ℕ) :=
    ENNReal.ofReal (Real.exp (t * (a₀ + ∑ i ∈ Finset.range (ω []), φ (ulamHarrisShift [i] ω))))
  have hh_meas : Measurable h :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hφ_meas))
  have hmap_meas : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
    measurable_const.mul <| measurable_const.add (measurable_root_shift_sum hφ_meas)
  have hfac (ωs : Fin k → List ℕ → ℕ) : ENNReal.ofReal (Real.exp (t * ((k : ℝ) * a₀ +
      ∑ j : Fin k, ∑ i ∈ Finset.range (ωs j []), φ (ulamHarrisShift [i] (ωs j))))) =
      ∏ j : Fin k, g (ωs j) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hfac, forestMeasure_def]; rw [lintegral_prod_measure_pi μ_T hg_meas k]
  have hsingle : ∫⁻ ω, g ω ∂μ_T ≤ ENNReal.ofReal (Real.exp 1) := by
    have hg_eq (ω : List ℕ → ℕ) : g ω = ENNReal.ofReal (Real.exp (t * a₀)) *
        ∏ i ∈ Finset.range (ω []), h (ulamHarrisShift [i] ω) := by
      dsimp only [g, h]; rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    have hprod_meas : Measurable (fun p : ℕ × (ℕ → List ℕ → ℕ) ↦
        ∏ i ∈ Finset.range p.1, h (p.2 i)) := measurable_from_prod_countable_right fun m ↦
      Finset.measurable_prod (Finset.range m) fun i _ ↦ hh_meas.comp (measurable_pi_apply i)
    have hprod_comp : Measurable (fun ω : List ℕ → ℕ ↦
        ∏ i ∈ Finset.range (ω []), h (ulamHarrisShift [i] ω)) := hprod_meas.comp hmap_meas
    simp_rw [hg_eq]; rw [lintegral_const_mul _ hprod_comp]
    have hshift : ∫⁻ ω, ∏ i ∈ Finset.range (ω []), h (ulamHarrisShift [i] ω) ∂μ_T =
        ∫⁻ m, (∫⁻ ω, h ω ∂μ_T) ^ m ∂μ_P := by
      have h1 := lintegral_map hprod_meas hmap_meas (μ := μ_T)
      rw [gwTreeMeasure_map_root_shift μ_P] at h1
      rw [← h1, lintegral_prod _ hprod_meas.aemeasurable]; refine lintegral_congr fun m ↦ ?_
      have h2 := lintegral_map (Finset.measurable_prod Finset.univ fun i : Fin m ↦ fun _ ↦
          hh_meas.comp (measurable_pi_apply i))
        (measurable_pi_iff.mpr fun i : Fin m ↦ measurable_pi_apply i.1)
        (μ := Measure.infinitePi fun _ : ℕ ↦ μ_T)
      dsimp only [Function.comp_def] at h2
      rw [map_proj_infinitePi μ_T m, lintegral_prod_measure_pi μ_T hh_meas m] at h2
      rw [h2]; exact lintegral_congr fun f ↦ (Fin.prod_univ_eq_prod_range (fun i ↦ h (f i)) m).symm
    rw [hshift]
    have hpois : ∫⁻ m, (∫⁻ ω, h ω ∂μ_T) ^ m ∂μ_P ≤
        ENNReal.ofReal (Real.exp ((M_Y - 1) * (lam : ℝ))) :=
      (lintegral_mono fun m ↦ (pow_le_pow_left' hφ_mgf m).trans_eq
        (ENNReal.ofReal_pow hMY0 m).symm).trans_eq <|
        TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun m ↦ pow_nonneg hMY0 m) lam
          (TauCeti.Probability.hasSum_pow_poissonMeasure lam M_Y)
    exact (mul_le_mul_of_nonneg_left hpois bot_le).trans <| by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  exact (pow_le_pow_left' hsingle k).trans_eq <| by
    rw [← ENNReal.ofReal_pow (Real.exp_pos 1).le, ← Real.exp_nat_mul, mul_one]

/-- Comparison between the Lebesgue integral of `exp(t * f)` and the Bochner integral of
`exp(t * Z.toReal)` when `ENNReal.ofReal (f ω) ≤ Z ω` and `Z` is a.e. finite. -/
lemma lintegral_exp_le_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {Z : Ω → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (hZ_fin : ∀ᵐ ω ∂μ, Z ω ≠ ⊤)
    (hZ_int : Integrable (fun ω ↦ Real.exp (t * (Z ω).toReal)) μ)
    (hle : ∀ ω, ENNReal.ofReal (f ω) ≤ Z ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * f ω)) ∂μ ≤
      ENNReal.ofReal (∫ ω, Real.exp (t * (Z ω).toReal) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hZ_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  refine lintegral_mono_ae ?_; filter_upwards [hZ_fin] with ω hω
  exact ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hω).mp (hle ω)) ht

/-- Chernoff conversion from an `ℝ≥0∞` exponential tail bound to a `μ.real` tail bound. -/
lemma measureReal_le_of_exp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {t x B : ℝ} (hB0 : 0 ≤ B)
    (hbd : ENNReal.ofReal (Real.exp (t * x)) * μ A ≤ ENNReal.ofReal B) :
    μ.real A ≤ B * Real.exp (-t * x) := by
  have hreal : Real.exp (t * x) * μ.real A ≤ B := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hB0] at h1
  calc μ.real A = (Real.exp (t * x) * μ.real A) * Real.exp (-t * x) := by
        rw [mul_assoc, mul_comm (μ.real A), ← mul_assoc, ← Real.exp_add]; simp
    _ ≤ B * Real.exp (-t * x) := mul_le_mul_of_nonneg_right hreal (Real.exp_pos _).le

end GWMonotonicityAndMGF

/-! ### 3. Tree-Ball Deterministic Domination and Exponential Tail -/

section TreeBallTail

/-- Event that the closed ball `closedBall G v L₀` induces a tree (`\mathcal{A}_v^T`). -/
def treeBallEvent {n : ℕ} (v : Fin n) (L₀ : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) | (G.induce (closedBall G v L₀ : Set (Fin n))).IsTree}

lemma mem_treeBallEvent {n : ℕ} {v : Fin n} {L₀ : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ treeBallEvent v L₀ ↔ (G.induce (closedBall G v L₀ : Set (Fin n))).IsTree := Iff.rfl

private lemma ulamHarrisAlive_prefix_lt {ω : List ℕ → ℕ} :
    ∀ (p : List ℕ) (c : ℕ) (q : List ℕ),
      ulamHarrisAlive ω (p ++ c :: q) = true → c < ω p ∧ ulamHarrisAlive ω p = true
  | [], c, _, h => by
    rw [List.nil_append, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ulamHarrisAlive_nil ω⟩
  | a :: p, c, q, h => by
    rw [List.cons_append, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, hp⟩ := ulamHarrisAlive_prefix_lt p c q h.2
    rw [ulamHarrisShift_def] at hc; dsimp only at hc; rw [List.singleton_append] at hc
    exact ⟨hc, by rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h.1, hp⟩⟩

/-- Every seed lies at root `[]` of some forest component of `exploreRun`, and conversely. -/
lemma seed_at_root_of_bfsGood {n k : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {L₀ : ℕ}
    {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ} (hB : BFSGood G v L₀ seeds initLabel) :
    let st := exploreRun L₀ seeds initLabel G
    (∀ x ∈ Finset.univ.image seeds, ∃ j : Fin k, st.vertOf j [] = some x) ∧
    (∀ j : Fin k, ∃ x ∈ Finset.univ.image seeds, st.vertOf j [] = some x) := by
  classical
  obtain ⟨_, huniq, hvprops, hch⟩ := exploreRun_reproduces_ball hB
  let st := exploreRun L₀ seeds initLabel G; let S := Finset.univ.image seeds
  have hnonseed : ∀ (j : Fin k) (x₀ : Fin n), st.vertOf j [] = some x₀ →
      ∀ (p : List ℕ) (c : ℕ), ulamHarrisAlive (st.forest j) (p ++ [c]) = true →
        initLabel j + p.length < L₀ →
        ∃ y ∈ closedBall G v L₀ \ S, st.vertOf j (p ++ [c]) = some y := fun j x₀ hx₀ p ↦ by
    induction p using List.reverseRecOn with
    | nil =>
      intro c hal hlt
      have hdx₀ : G.dist v x₀ < L₀ := by have := (hvprops j [] x₀ hx₀).2.1; simp at this; omega
      obtain ⟨y, hy, hyv, _, _⟩ :=
        (hch j [] x₀ hx₀ hdx₀).1 c (ulamHarrisAlive_prefix_lt [] c [] hal).1
      exact ⟨y, hy, hyv⟩
    | append_singleton p' c' ih =>
      intro c hal hlt
      obtain ⟨hc, hal'⟩ := ulamHarrisAlive_prefix_lt (p' ++ [c']) c [] (by simpa using hal)
      obtain ⟨y', _, hy'v⟩ := ih c' hal' (by simp at hlt; omega)
      have hdy' : G.dist v y' < L₀ := by have := (hvprops j (p' ++ [c']) y' hy'v).2.1; omega
      obtain ⟨y, hy, hyv, _, _⟩ := (hch j (p' ++ [c']) y' hy'v hdy').1 c hc
      exact ⟨y, hy, hyv⟩
  have hmain (m : ℕ) : (∀ x ∈ S, G.dist v x = m → ∃ j : Fin k, st.vertOf j [] = some x) ∧
      (∀ j : Fin k, initLabel j = m → ∃ x ∈ S, st.vertOf j [] = some x) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have h1 : ∀ x ∈ S, G.dist v x = m → ∃ j : Fin k, st.vertOf j [] = some x :=
        fun x hxS hdx ↦ by
          obtain ⟨⟨j, u⟩, hju, _⟩ := huniq x (hB.seeds_sub hxS)
          obtain ⟨_, hdist, hal⟩ := hvprops j u x hju
          cases u using List.reverseRecOn with
          | nil => exact ⟨j, hju⟩
          | append_singleton p c =>
            simp only [List.length_append, List.length_singleton] at hdist
            obtain ⟨x₀, _, hx₀⟩ := (ih (initLabel j) (by omega)).2 j rfl
            have hlen_lt : initLabel j + p.length < L₀ := by
              have := (mem_closedBall.mp (hB.seeds_sub hxS)).2; omega
            obtain ⟨y, hy, hyv⟩ := hnonseed j x₀ hx₀ p c hal hlen_lt
            exact absurd hxS (Option.some.inj (hju.symm.trans hyv) ▸ (Finset.mem_sdiff.mp hy).2)
      refine ⟨h1, fun j hjm ↦ ?_⟩
      let Sm := Finset.univ.filter fun j : Fin k ↦ initLabel j = m
      let Vm := S.filter fun x ↦ G.dist v x = m
      have hVm_eq : Vm = Sm.image seeds := by
        ext x; simp only [Vm, Sm, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨j, hj⟩, hdm⟩ ↦ ⟨j, (hB.label_eq j).trans (hj ▸ hdm), hj⟩,
          fun ⟨j, hjm, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ (hB.label_eq j).symm.trans hjm⟩⟩
      let f (x : {x // x ∈ Vm}) : Fin k :=
        (h1 x.1 (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2).choose
      have hf_spec (x : {x // x ∈ Vm}) : st.vertOf (f x) [] = some x.1 :=
        (h1 x.1 (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2).choose_spec
      have hf_inj : Function.Injective f := fun a b hab ↦
        Subtype.ext <| Option.some.inj ((hf_spec a).symm.trans (hab ▸ hf_spec b))
      have himg : Vm.attach.image f = Sm := Finset.eq_of_subset_of_card_le (fun j hj ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
          simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (hvprops (f x) [] x.1 (hf_spec x)).2.1; simp at this
          exact this.symm.trans (Finset.mem_filter.mp x.2).2)
        (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hVm_eq,
              Finset.card_image_of_injective _ hB.inj])
      have hj_mem : j ∈ Vm.attach.image f := himg ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj_mem
      exact ⟨x.1, (Finset.mem_filter.mp x.2).1, hf_spec x⟩
  exact ⟨fun x hx ↦ (hmain (G.dist v x)).1 x hx rfl, fun j ↦ (hmain (initLabel j)).2 j rfl⟩

/-- In a tree `T`, a neighbor `y` of `x` with `T.dist r y ≤ T.dist r x` is uniquely the
predecessor of `x` on `treePath hT r x`. -/
lemma tree_pred_eq_of_adj_dist_le {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r x y : V} (hadj : T.Adj x y) (hle : T.dist r y ≤ T.dist r x) :
    y = (treePath hT r x).getVert (T.dist r x - 1) ∧ T.dist r y + 1 = T.dist r x := by
  have hy_mem : y ∈ (treePath hT r x).support := by
    by_contra hnot
    have hnot_rev : y ∉ (treePath hT x r).support := by
      rwa [← treePath_reverse hT r x, Walk.support_reverse, List.mem_reverse]
    have hlen : T.dist y r = (Walk.cons hadj.symm (treePath hT x r)).length := by
      rw [← length_treePath hT y r, treePath_unique hT ((treePath_isPath hT x r).cons hnot_rev)]
    rw [Walk.length_cons, length_treePath hT x r, SimpleGraph.dist_comm,
      SimpleGraph.dist_comm (u := x)] at hlen; omega
  have hdist_add := (mem_treePath_iff_dist hT r y x).mp hy_mem
  have hdyx : T.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
  obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy_mem
  rw [length_treePath hT r x] at hi
  have hid : T.dist r y = i := by rw [← hget]; exact dist_treePath_getVert hT r x hi
  exact ⟨by rw [← hget, ← hid]; congr 1; omega, by omega⟩

/-- Ulam–Harris tree distance is dominated by tree graph distance under a child-respecting
encoding on a convex subset `U`. -/
lemma ulamHarrisTreeDist_le_dist_of_child_map {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (ρ : V) (U : V → Prop)
    (hU : ∀ a b, U a → U b → ∀ z ∈ (treePath hT a b).support, U z) (code : V → List ℕ)
    (hch : ∀ a, U a → ∀ b, U b → T.Adj a b → T.dist ρ b = T.dist ρ a + 1 →
      ∃ c, code b = code a ++ [c])
    {a b : V} (ha : U a) (hb : U b) : ulamHarrisTreeDist (code a) (code b) ≤ T.dist a b := by
  have hw : ∀ {x y : V} (q : T.Walk x y), (∀ z ∈ q.support, U z) →
      ulamHarrisTreeDist (code x) (code y) ≤ q.length := by
    intro x y q
    induction q with
    | nil => intro _; simp [ulamHarrisTreeDist_def]; omega
    | @cons x y z hadj q' ih =>
      intro hq; have hx := hq x List.mem_cons_self
      have hy := hq y (List.mem_cons_of_mem _ q'.start_mem_support)
      have h1 : ulamHarrisTreeDist (code x) (code y) = 1 := by
        rcases lt_trichotomy (T.dist ρ x) (T.dist ρ y) with hlt | heq | hgt
        · have := dist_le_add_one_of_adj (hT.1 ρ x) hadj
          obtain ⟨c, hc⟩ := hch x hx y hy hadj (by omega)
          rw [hc]; exact ulamHarrisTreeDist_append_singleton (code x) c
        · exfalso; have := (tree_pred_eq_of_adj_dist_le hT (r := ρ) hadj heq.ge).2; omega
        · have := dist_le_add_one_of_adj (hT.1 ρ y) hadj.symm
          obtain ⟨c, hc⟩ := hch y hy x hx hadj.symm (by omega)
          rw [hc, ulamHarrisTreeDist_symm]; exact ulamHarrisTreeDist_append_singleton (code y) c
      have hih := ih fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)
      exact (ulamHarrisTreeDist_triangle _ _ _).trans (by rw [h1, Walk.length_cons]; omega)
  rw [← length_treePath hT a b]; exact hw (treePath hT a b) (hU a b ha hb)

/-- On `treeBallEvent v L₀`, single-seed BFS from `![v]` satisfies `BFSGood`. -/
lemma bfsGood_of_treeBallEvent {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {L₀ : ℕ}
    (hT : G ∈ treeBallEvent v L₀) : BFSGood G v L₀ ![v] ![0] where
  inj := fun _ _ _ ↦ Subsingleton.elim _ _
  mem_root := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  seeds_sub := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; fin_cases j; exact mem_closedBall_self G v L₀
  label_eq := fun j ↦ by fin_cases j; simp
  parent_uniq := fun x hx y₁ hy₁ y₂ hy₂ hadj₁ hle₁ hadj₂ hle₂ ↦ by
    let rB : (closedBall G v L₀ : Set (Fin n)) := ⟨v, mem_closedBall_self G v L₀⟩
    let xB : (closedBall G v L₀ : Set (Fin n)) := ⟨x, (Finset.mem_sdiff.mp hx).1⟩
    have h1 := (tree_pred_eq_of_adj_dist_le hT (r := rB) (x := xB) (y := ⟨y₁, hy₁⟩) hadj₁
      (by simp only [rB, xB, induce_closedBall_dist_eq]; exact hle₁)).1
    have h2 := (tree_pred_eq_of_adj_dist_le hT (r := rB) (x := xB) (y := ⟨y₂, hy₂⟩) hadj₂
      (by simp only [rB, xB, induce_closedBall_dist_eq]; exact hle₂)).1
    exact congrArg Subtype.val (h1.trans h2.symm)
  no_seed_ge := fun x hx y hyS _ ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS; fin_cases j
    have hne : x ≠ v := fun h ↦
      (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have hpos : 0 < G.dist v x := Nat.pos_of_ne_zero fun h0 ↦
      hne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (mem_closedBall.mp (Finset.mem_sdiff.mp hx).1).1)).symm
    simpa using hpos

/-- Shared rooted-tree comparison: embedding a child-closed subset `U` of a tree `T` into an
Ulam–Harris tree `ω_f` upper-bounds `treeMessageSub` by `gwTreeMsgCut`. -/
lemma treeMessageSub_le_gwTreeMsgCut_of_embed {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (ρ : V) (isGood : V → Bool) (cost : V → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (D R H : ℕ) (ω_f : List ℕ → ℕ) (isBad : List ℕ → Bool)
    (U : V → Prop) (hU_ch : ∀ x, U x → ∀ w ∈ treeChildren hT ρ x, U w)
    (code : V → List ℕ) (hlen : ∀ x, U x → (code x).length < H)
    (hcost : ∀ x, U x → cost x = 2 * ((D : ℝ) ^ R + 1))
    (hbad : ∀ x, U x → isGood x = false → isBad (code x) = true)
    (hch_map : ∀ x, U x → ∀ w ∈ treeChildren hT ρ x,
      ∃ i < ω_f (code x), code w = code x ++ [i])
    (hch_inj : ∀ x, U x → ∀ w₁ ∈ treeChildren hT ρ x, ∀ w₂ ∈ treeChildren hT ρ x,
      code w₁ = code w₂ → w₁ = w₂) :
    ∀ x : V, U x →
      treeMessageSub hT isGood cost α ρ x ≤
        gwTreeMsgCut α D R ω_f isBad (H - (code x).length) (code x) := by
  classical
  refine tree_rooted_induction hT ρ fun x ih hx ↦ ?_
  have hlen_lt := hlen x hx
  rw [treeMessageSub_eq, hcost x hx, show H - (code x).length = (H - 1 - (code x).length) + 1 by
    omega, gwTreeMsgCut_succ]
  refine add_le_add le_rfl ?_
  let g_cut (i : ℕ) := gwTreeMsgCut α D R ω_f isBad (H - 1 - (code x).length) (code x ++ [i])
  have hchild_le (w : V) (hw : w ∈ treeChildren hT ρ x) {i : ℕ} (hi : code w = code x ++ [i]) :
      treeMessageSub hT isGood cost α ρ w ≤ g_cut i := by
    have h := ih w hw (hU_ch x hx w hw)
    rw [hi, List.length_append, List.length_singleton] at h
    rwa [show H - ((code x).length + 1) = H - 1 - (code x).length by omega] at h
  cases hgood : isGood x
  · simp only [Bool.false_eq_true, ↓reduceIte, hbad x hx hgood]
    let f (w : {w // w ∈ treeChildren hT ρ x}) : ℕ := (hch_map x hx w.1 w.2).choose
    have hf_spec (w : {w // w ∈ treeChildren hT ρ x}) := (hch_map x hx w.1 w.2).choose_spec
    have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <|
      hch_inj x hx a.1 a.2 b.1 b.2
        ((hf_spec a).2.trans ((congrArg (fun i ↦ code x ++ [i]) hab).trans (hf_spec b).2.symm))
    calc ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood cost α ρ w
        = ∑ w ∈ (treeChildren hT ρ x).attach, treeMessageSub hT isGood cost α ρ w.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ w ∈ (treeChildren hT ρ x).attach, g_cut (f w) :=
          Finset.sum_le_sum fun w _ ↦ hchild_le w.1 w.2 (hf_spec w).2
      _ = ∑ i ∈ (treeChildren hT ρ x).attach.image f, g_cut i :=
          (Finset.sum_image fun _ _ _ _ h ↦ hf_inj h).symm
      _ ≤ ∑ i ∈ Finset.range (ω_f (code x)), g_cut i :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hf_spec w).1)
            (fun _ _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω_f _ _ _)
  · simp only [↓reduceIte]
    have hfold_le : (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood cost α ρ) ≤
        (Finset.range (ω_f (code x))).fold max 0 g_cut :=
      (Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _, fun w hw ↦ by
        obtain ⟨i, hi, hci⟩ := hch_map x hx w hw
        exact (hchild_le w hw hci).trans (le_fold_max_of_mem (Finset.mem_range.mpr hi))⟩
    cases hb2 : isBad (code x) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_le_mul_of_nonneg_left hfold_le hα0
    · exact ((mul_le_of_le_one_left (zero_le_fold_max _ _) hα1).trans hfold_le).trans <|
        (Finset.fold_max_le _).mpr
          ⟨Finset.sum_nonneg fun _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω_f _ _ _, fun _ hi ↦
            Finset.single_le_sum (f := g_cut)
              (fun _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω_f _ _ _) hi⟩

/-- Deterministic tree-ball domination: on `treeBallEvent v L₀` with `2 * L < L₀` and `1 ≤ D`,
`localTreeMsgY G v L D R r α ≤ gwTreeMsgCutX α D R r (L₀ + 1) (exploreForest L₀ ![v] ![0] G 0)`. -/
lemma localTreeMsgY_le_gwTreeMsgCutX_of_treeBallEvent {n L D R r L₀ : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 1 ≤ D) (hL₀ : 2 * L < L₀)
    {G : SimpleGraph (Fin n)} {v : Fin n} (hT : G ∈ treeBallEvent v L₀) :
    localTreeMsgY G v L D R r α ≤
      gwTreeMsgCutX α D R r (L₀ + 1) (exploreForest L₀ ![v] ![0] G 0) := by
  classical
  let B := closedBall G v L₀; let J := closedBall G v (2 * L)
  have hJB : J ⊆ B := closedBall_mono G v (by omega)
  have hTJ : (G.induce (J : Set (Fin n))).IsTree := ⟨connected_induce_closedBall G v (2 * L), by
    let emb : G.induce (J : Set (Fin n)) ↪g G.induce (B : Set (Fin n)) :=
      ⟨⟨fun x ↦ ⟨x.1, hJB x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
    intro _ c hc; exact hT.isAcyclic (c.map emb.toHom) (hc.map emb.injective)⟩
  have hlocalJ : localJ G v L = J := localJ_eq_closedBall_two_of_isTree G v L hTJ
  have hmemJ (x : localJ G v L) : x.1 ∈ J := hlocalJ ▸ x.2
  have hmemB (x : localJ G v L) : x.1 ∈ B := hJB (hmemJ x)
  have hTU_J : IsTreeOrUnicyclic (G.induce (localJ G v L : Set (Fin n))) :=
    (isTreeOrUnicyclic_iff_isTree_or_isUnicyclic _).mpr (Or.inl (hlocalJ ▸ hTJ))
  rw [localTreeMsgY_eq_of_isTreeOrUnicyclic G v L D R r α hTU_J]
  have hnot_cyc (ω : ContractedNode G (localJ G v L)) : isCycleNode G (localJ G v L) ω = false := by
    rw [isCycleNode_eq_false_iff]; intro _ _
    rw [cycleVerts_eq_empty_of_isTree G _ (hlocalJ ▸ hTJ)]; exact Finset.notMem_empty _
  have hBgood : BFSGood G v L₀ ![v] ![0] := bfsGood_of_treeBallEvent hT
  obtain ⟨_, huniq, hvprops, hch⟩ := exploreRun_reproduces_ball hBgood
  let st := exploreRun L₀ ![v] ![0] G; let ω_f := exploreForest L₀ ![v] ![0] G 0
  have hst_f (u : List ℕ) : st.forest 0 u = ω_f u :=
    congrFun (congrFun (exploreForest_def L₀ ![v] ![0] G).symm 0) u
  have hpre_ex (ω) := existsUnique_contractNode_of_isCycleNode_false (hnot_cyc ω)
  let pre (ω) := (hpre_ex ω).choose
  have hpre_eq (ω) : contractNode G (localJ G v L) (pre ω) = ω := (hpre_ex ω).choose_spec.1
  have hpre_node (x) : pre (contractNode G (localJ G v L) x) = x :=
    ((hpre_ex _).choose_spec.2 x rfl).symm
  have hcode_ex (x : localJ G v L) : ∃ u : List ℕ, st.vertOf 0 u = some x.1 := by
    obtain ⟨⟨j, u⟩, hju, _⟩ := huniq x.1 (hmemB x); fin_cases j; exact ⟨u, hju⟩
  let code (x : localJ G v L) := (hcode_ex x).choose
  have hcode_eq (x) : st.vertOf 0 (code x) = some x.1 := (hcode_ex x).choose_spec
  have hcode_len (x) : (code x).length = G.dist v x.1 := by
    have := (hvprops 0 (code x) x.1 (hcode_eq x)).2.1
    simpa only [Matrix.cons_val_zero, zero_add] using this.symm
  have hcode_alive (x) : ulamHarrisAlive ω_f (code x) = true :=
    (show ω_f = st.forest 0 from (funext hst_f).symm) ▸ (hvprops 0 (code x) x.1 (hcode_eq x)).2.2
  have hcode_uniq (x) {u : List ℕ} (hu : st.vertOf 0 u = some x.1) : u = code x :=
    congrArg Prod.snd
      ((huniq x.1 (hmemB x)).unique (y₁ := (0, u)) (y₂ := (0, code x)) hu (hcode_eq x))
  let ρ := contractNode G (localJ G v L) ⟨v, mem_localJ_self G v L⟩
  have hcode_root : code ⟨v, mem_localJ_self G v L⟩ = [] := by
    have := hcode_len ⟨v, mem_localJ_self G v L⟩; simpa using this
  have hnot_seed {z : Fin n} (hz : z ≠ v) : z ∉ Finset.univ.image ![v] := fun h ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; fin_cases j; exact hz hj.symm
  have hdeg_root : G.degree v ≤ ω_f [] := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_range (ω_f [])]
    have hch0 := (hch 0 [] v (hcode_root ▸ hcode_eq ⟨v, mem_localJ_self G v L⟩)
      (by simp only [SimpleGraph.dist_self]; omega)).2
    have hm (y : Fin n) (hy : y ∈ G.neighborFinset v) :=
      have hadj := (G.mem_neighborFinset v y).mp hy
      have hdy : G.dist v y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      hch0 y (Finset.mem_sdiff.mpr ⟨mem_closedBall.mpr ⟨hadj.reachable, by omega⟩,
        hnot_seed hadj.ne.symm⟩) hadj (by simp [hdy])
    refine Finset.card_le_card_of_injOn (fun y ↦ if h : y ∈ G.neighborFinset v then (hm y h).choose
        else 0) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
    · have hy' : y ∈ G.neighborFinset v := Finset.mem_coe.mp hy
      dsimp only; split_ifs
      rw [Finset.mem_coe, Finset.mem_range, ← hst_f]; exact (hm y hy').choose_spec.1
    · have hy₁' := Finset.mem_coe.mp hy₁; have hy₂' := Finset.mem_coe.mp hy₂
      dsimp only at heq; split_ifs at heq
      exact Option.some.inj ((hm y₁ hy₁').choose_spec.2.symm.trans
        ((congrArg (fun i ↦ st.vertOf 0 ([] ++ [i])) heq).trans (hm y₂ hy₂').choose_spec.2))
  have hadj_iff (ω₁ ω₂) : (contractedTree G (localJ G v L)).Adj ω₁ ω₂ ↔
      G.Adj (pre ω₁).1 (pre ω₂).1 := by
    have h1 := hpre_eq ω₁; have h2 := hpre_eq ω₂; conv_lhs => rw [← h1, ← h2]
    exact contractedTree_adj_of_not_isCycleNode (h1.symm ▸ hnot_cyc ω₁) (h2.symm ▸ hnot_cyc ω₂)
  have hdist_root (ω) : (contractedTree G (localJ G v L)).dist ρ ω = G.dist v (pre ω).1 := by
    let e : G.induce (J : Set (Fin n)) ≃g contractedTree G (localJ G v L) :=
      { toFun := fun x ↦ contractNode G (localJ G v L) ⟨x.1, hlocalJ.symm ▸ x.2⟩
        invFun := fun y ↦ ⟨(pre y).1, hmemJ (pre y)⟩
        left_inv := fun x ↦ Subtype.ext (by
          simpa using congrArg Subtype.val (hpre_node ⟨x.1, hlocalJ.symm ▸ x.2⟩))
        right_inv := fun y ↦ by dsimp only; convert hpre_eq y
        map_rel_iff' := fun {a b} ↦ by
          change (contractedTree G (localJ G v L)).Adj _ _ ↔ G.Adj a.1 b.1
          rw [hadj_iff, hpre_node, hpre_node] }
    have := e.dist_eq ⟨v, mem_closedBall_self G v (2 * L)⟩ ⟨(pre ω).1, hmemJ (pre ω)⟩
    rw [induce_closedBall_dist_eq] at this
    convert this using 1; exact congrArg ((contractedTree G (localJ G v L)).dist ρ) (hpre_eq ω).symm
  have hT_J := isTree_contractedTree G (localJ G v L) hTU_J
  have hch_map (ω : ContractedNode G (localJ G v L)) (w : ContractedNode G (localJ G v L))
      (hadj : (contractedTree G (localJ G v L)).Adj ω w)
      (hstep : (contractedTree G (localJ G v L)).dist ρ w =
        (contractedTree G (localJ G v L)).dist ρ ω + 1) :
      ∃ i < ω_f (code (pre ω)), code (pre w) = code (pre ω) ++ [i] := by
    rw [hdist_root, hdist_root] at hstep
    have hlt : G.dist v (pre ω).1 < L₀ := lt_of_le_of_lt (mem_closedBall.mp (hmemJ (pre ω))).2 hL₀
    obtain ⟨i, hi, hiv⟩ := (hch 0 (code (pre ω)) (pre ω).1 (hcode_eq (pre ω)) hlt).2 (pre w).1
      (Finset.mem_sdiff.mpr ⟨hmemB (pre w),
        hnot_seed fun h ↦ by rw [h, SimpleGraph.dist_self] at hstep; omega⟩)
      ((hadj_iff ω w).mp hadj) hstep
    exact ⟨i, (hst_f _) ▸ hi, (hcode_uniq (pre w) hiv).symm⟩
  have hcode_dist_le (ω₁ ω₂) :
      ulamHarrisTreeDist (code (pre ω₁)) (code (pre ω₂)) ≤
        (contractedTree G (localJ G v L)).dist ω₁ ω₂ :=
    ulamHarrisTreeDist_le_dist_of_child_map hT_J ρ (fun _ ↦ True) (fun _ _ _ _ _ _ ↦ trivial)
      (fun ω ↦ code (pre ω)) (fun a _ b _ hadj hstep ↦
        let ⟨i, _, hi⟩ := hch_map a b hadj hstep; ⟨i, hi⟩) trivial trivial
  have hroot := treeMessageSub_le_gwTreeMsgCut_of_embed hT_J ρ
    (contractIsGood G (localJ G v L) (highDegVerts G D) r)
    (contractCostY G (localJ G v L) (2 * ((D : ℝ) ^ R + 1))) hα0 hα1 D R (L₀ + 1) ω_f
    (gwNodeIsBad D r ω_f) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun ω ↦ code (pre ω))
    (fun ω _ ↦ by
      rw [hcode_len]; exact lt_trans (lt_of_le_of_lt (mem_closedBall.mp (hmemJ (pre ω))).2 hL₀)
        (Nat.lt_succ_self L₀))
    (fun ω _ ↦ contractCostY_of_not_isCycleNode (hnot_cyc ω))
    (fun ω _ hbad ↦ by
      obtain ⟨ω', hinit, hdist⟩ := (contractIsGood_eq_false_iff _ _ _ _ _).mp hbad
      rcases (contractIsBadInit_eq_true_iff _ _ _ _).mp hinit with hc | ⟨y, hyω, hydeg⟩
      · exact absurd hc (by simp [hnot_cyc ω'])
      · rw [gwNodeIsBad_eq_true_iff]
        refine ⟨code y, hcode_alive y, ?_, by
          rw [show y = pre ω' from by rw [← hyω, hpre_node]]
          exact (hcode_dist_le ω ω').trans hdist⟩
        have hdeg_gt := mem_highDegVerts_degree.mp hydeg
        have hdy : G.dist v y.1 < L₀ := lt_of_le_of_lt (mem_closedBall.mp (hmemJ y)).2 hL₀
        by_cases hyv : y.1 = v
        · have hcy : code y = [] := List.eq_nil_of_length_eq_zero (by rw [hcode_len, hyv]; simp)
          rw [hcy]; rw [hyv] at hdeg_gt; omega
        · have := degree_eq_forest_add_one_of_bfsGood hBgood (hcode_eq y) (hnot_seed hyv) hdy
          dsimp only [ω_f]; omega)
    (fun ω _ w hw ↦
      let ⟨hadj, hstep⟩ := (mem_treeChildren hT_J ρ ω w).mp hw; hch_map ω w hadj hstep)
    (fun _ _ w₁ _ w₂ _ hce ↦ by
      rw [← hpre_eq w₁, ← hpre_eq w₂, show pre w₁ = pre w₂ from Subtype.ext <|
        Option.some.inj ((hcode_eq (pre w₁)).symm.trans (hce ▸ hcode_eq (pre w₂)))]) ρ trivial
  rwa [hpre_node, hcode_root, List.length_nil, Nat.sub_zero, ← treeMessage_def,
    ← gwTreeMsgCutX_def] at hroot

/-- Tree-ball joint exponential tail (`eq:tree-message-joint-tail`). -/
theorem prob_treeBallEvent_localTreeMsgY_gt_le {n L D R r L₀ : ℕ} {v : Fin n} {d α t x : ℝ}
    (hd : 0 ≤ d) (hdn : d < (n : ℝ)) (hd2 : d * (d + 1) ≤ (n : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 1 ≤ D) (hL₀ : 2 * L < L₀) (ht : 0 < t)
    (hX_fin : ∀ᵐ ω ∂gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1))),
      gwTreeMsgX α D R r ω ≠ ⊤)
    (hX_int : Integrable
      (fun ω : List ℕ → ℕ ↦ Real.exp (t * (gwTreeMsgX α D R r ω).toReal))
      (gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1))))) :
    (G(Fin n, erEdgeProb d n)).real
      (treeBallEvent v L₀ ∩ {G : SimpleGraph (Fin n) | x < localTreeMsgY G v L D R r α}) ≤
      (∫ ω, Real.exp (t * (gwTreeMsgX α D R r ω).toReal)
        ∂gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1)))) * Real.exp (-t * x) := by
  let lam := Real.toNNReal (d + 1); let μ_G := G(Fin n, erEdgeProb d n)
  let μ_T := gwTreeMeasure (poissonMeasure lam)
  let A := treeBallEvent v L₀ ∩ {G : SimpleGraph (Fin n) | x < localTreeMsgY G v L D R r α}
  let g (ω : List ℕ → ℕ) := ENNReal.ofReal (Real.exp (t * gwTreeMsgCutX α D R r (L₀ + 1) ω))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_gwTreeMsgCutX α D R r (L₀ + 1))))
  refine measureReal_le_of_exp_bound (A := A) (integral_nonneg fun _ ↦ (Real.exp_pos _).le) ?_
  calc ENNReal.ofReal (Real.exp (t * x)) * μ_G A
      ≤ ∫⁻ G, g (exploreForest L₀ ![v] ![0] G 0) ∂μ_G := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono' (s := A) MeasurableSet.of_discrete fun G hG ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        dsimp only [A] at hG
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hG.2.le.trans (localTreeMsgY_le_gwTreeMsgCutX_of_treeBallEvent hα0 hα1 hD hL₀ hG.1))
          ht.le))
    _ ≤ ∫⁻ ω, g ω ∂μ_T :=
        (lintegral_exploreForest_le (fun _ hm ↦
          binomial_erEdgeProb_stochDom_poissonMeasure hd hdn hd2 hm) L₀ (seeds := ![v])
          (fun _ _ _ ↦ Subsingleton.elim _ _) ![0]
          (fun _ _ h ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (monotone_gwTreeMsgCutX hα0 hα1 D R r (L₀ + 1) (h 0)) ht.le)))
          (hg_meas.comp (measurable_pi_apply 0))).trans_eq
          (by rw [forestMeasure_def]; simpa using lintegral_prod_measure_pi μ_T hg_meas 1)
    _ ≤ ENNReal.ofReal (∫ ω, Real.exp (t * (gwTreeMsgX α D R r ω).toReal) ∂μ_T) :=
        lintegral_exp_le_ofReal_integral ht.le hX_fin hX_int fun ω ↦ by
          rw [gwTreeMsgX_def]; exact le_iSup (fun ℓ ↦ ENNReal.ofReal (gwTreeMsgCutX α D R r ℓ ω)) _

end TreeBallTail

end Papers.arxiv_2610_25391
