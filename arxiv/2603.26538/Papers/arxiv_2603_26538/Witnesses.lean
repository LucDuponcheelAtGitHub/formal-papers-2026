module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26538.Algorithms
public import Papers.arxiv_2603_26538.FindMSPs

import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses, Intended-Domain Instantiations, and Sharpness Counterexamples

This module provides unconditional, non-degenerate finite witnesses and sharpness counterexamples
for Ulrich Vogl and Markus Siegle, *Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`).

## Main definitions

* `Papers.arxiv_2603_26538.seriesParallelDiamondStDAG`: 4-vertex non-redundant series-parallel
  st-DAG witnessing `IsSeriesParallel`.
* `Papers.arxiv_2603_26538.fig1StDAG`: 10-vertex non-redundant st-DAG realizing all structural
  properties described in Figure 1 (`main.tex:180-186`) — a serial pair, a parallel set, a minimal
  complex cluster, and two larger non-minimal non-complex clusters.
* `Papers.arxiv_2603_26538.nonDisjointMSPsStDAG`: 9-vertex non-redundant st-DAG realizing the
  second clause of Definition 9 (`main.tex:318, 330-336`), where a BHSP MSP and an FHSP MSP
  overlap nontrivially and stand in immediate precedence.
* `Papers.arxiv_2603_26538.oneVertexStDAG`: 1-vertex st-DAG (`s = t`, `E = ∅`).
* `Papers.arxiv_2603_26538.redundantThreeVertexStDAG`: 3-vertex redundant st-DAG (`0 → 1 → 2`
  with redundant chord `0 → 2`).
* `Papers.arxiv_2603_26538.alg1CounterexampleStDAG`: 8-vertex non-redundant st-DAG on which the
  literal pseudocode of Algorithm 1 (`findAllMSPsLiteral`) emits a proper subsyncpoint.

## Main results

* `Papers.arxiv_2603_26538.seriesParallelDiamondStDAG_isSeriesParallel`: witnesses
  `IsSeriesParallel` via one parallel and two serial reductions.
* `Papers.arxiv_2603_26538.fig1StDAG_minComplexCluster`,
  `Papers.arxiv_2603_26538.fig1StDAG_cluster6_nonComplex_nonMin`,
  `Papers.arxiv_2603_26538.fig1StDAG_cluster8_nonComplex_nonMin`, and
  `Papers.arxiv_2603_26538.fig1StDAG_joint_nonvacuity`: unconditional non-degenerate witness for
  Definitions 1–10, Lemmas 1–4, Algorithms 1–5, and Theorem 1.
* `Papers.arxiv_2603_26538.nonDisjointMSPsStDAG_overlap_immPrecedes`: witnesses non-disjoint
  overlapping BHSP/FHSP MSPs with immediate precedence.
* `Papers.arxiv_2603_26538.oneVertexStDAG_not_sourceFSP`,
  `Papers.arxiv_2603_26538.oneVertexStDAG_falsifies_theorem1`,
  `Papers.arxiv_2603_26538.redundantThreeVertexStDAG_not_sourceFSP`,
  `Papers.arxiv_2603_26538.redundantThreeVertexStDAG_falsifies_lemma4_and_theorem1`, and
  `Papers.arxiv_2603_26538.alg1Counterexample_literal_emits_ssp`: compiling sharpness
  counterexamples supporting the formalization notes in `README.md`.
-/

public section

namespace Papers.arxiv_2603_26538

open StDAG

/-! ### Private layered-DAG helper lemmas -/

private theorem strictReaches_layer_lt {V : Type*} (D : Digraph V) (layer : V → ℕ)
    (hstep : ∀ u v, D.Adj u v → layer v = layer u + 1) {u v : V}
    (h : Relation.TransGen D.Adj u v) : layer u < layer v := by
  induction h with
  | single huv =>
    have := hstep _ _ huv
    omega
  | tail _ hbc ih =>
    have := hstep _ _ hbc
    omega

private theorem acyclic_of_layer {V : Type*} (D : Digraph V) (layer : V → ℕ)
    (hstep : ∀ u v, D.Adj u v → layer v = layer u + 1) : Relation.Acyclic D.Adj := by
  refine ⟨fun v hv ↦ ?_⟩
  have hlt := strictReaches_layer_lt D layer hstep hv
  omega

private theorem isNonRedundant_of_layer {V : Type*} [Fintype V] (G : StDAG V) (layer : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → layer v = layer u + 1) : G.IsNonRedundant := by
  rw [G.isNonRedundant_iff]
  intro ⟨u, v⟩ hred
  rcases (G.isRedundantEdge_iff_exists_mid u v).1 hred with ⟨huv, w, huw, hwv⟩
  have h1 := hstep u v huv
  have h2 := hstep u w huw
  have h3 := strictReaches_layer_lt G.digraph layer hstep hwv
  omega

private theorem isInTwins_of_predSet_const {V : Type*} [Fintype V] (G : StDAG V)
    {S : Finset V} (P : Finset V) (hcard : 2 ≤ S.card) (hP : ∀ v ∈ S, G.predSet v = P) :
    G.IsInTwins S :=
  ⟨hcard, fun u hu v hv ↦ (hP u hu).trans (hP v hv).symm⟩

private theorem isOutTwins_of_succSet_const {V : Type*} [Fintype V] (G : StDAG V)
    {P : Finset V} (S : Finset V) (hcard : 2 ≤ P.card) (hS : ∀ u ∈ P, G.succSet u = S) :
    G.IsOutTwins P :=
  ⟨hcard, fun u hu v hv ↦ (hS u hu).trans (hS v hv).symm⟩

/-! ### Witness 1: Series-parallel 4-vertex diamond (`IsSeriesParallel`) -/

private def spDiamondEdge (u v : Fin 4) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def spDiamondLayer : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

private theorem spDiamondEdge_layer :
    ∀ u v : Fin 4, spDiamondEdge u v = true → spDiamondLayer v = spDiamondLayer u + 1 := by
  decide

/-- 4-vertex non-redundant series-parallel diamond st-DAG (`0 → {1, 2} → 3`). -/
def seriesParallelDiamondStDAG : StDAG (Fin 4) where
  digraph := ⟨fun u v ↦ spDiamondEdge u v = true⟩
  s := 0
  t := 3
  acyclic := acyclic_of_layer _ spDiamondLayer spDiamondEdge_layer
  unique_source := by decide
  unique_target := by decide

private theorem spDiamond_adj (u v : Fin 4) :
    seriesParallelDiamondStDAG.Adj u v ↔ spDiamondEdge u v = true := Iff.rfl

/-- `seriesParallelDiamondStDAG` is non-redundant and nontrivial. -/
theorem seriesParallelDiamondStDAG_isNonRedundant :
    seriesParallelDiamondStDAG.IsNonRedundant ∧
    seriesParallelDiamondStDAG.s ≠ seriesParallelDiamondStDAG.t :=
  ⟨isNonRedundant_of_layer seriesParallelDiamondStDAG spDiamondLayer spDiamondEdge_layer,
    by decide⟩

/-- `seriesParallelDiamondStDAG` is genuinely series-parallel (Definition 4):
parallelly collapsing `{1, 2}` to `1`, then serially collapsing `(0, 1)` and `(0, 3)` reduces it
to a 1-vertex st-DAG. -/
theorem seriesParallelDiamondStDAG_isSeriesParallel :
    IsSeriesParallel seriesParallelDiamondStDAG := by
  have hpred1 : seriesParallelDiamondStDAG.predSet 1 = {0} := by
    ext x; simp only [mem_predSet, spDiamond_adj]; fin_cases x <;> decide
  have hpred2 : seriesParallelDiamondStDAG.predSet 2 = {0} := by
    ext x; simp only [mem_predSet, spDiamond_adj]; fin_cases x <;> decide
  have hsucc1 : seriesParallelDiamondStDAG.succSet 1 = {3} := by
    ext x; simp only [mem_succSet, spDiamond_adj]; fin_cases x <;> decide
  have hsucc2 : seriesParallelDiamondStDAG.succSet 2 = {3} := by
    ext x; simp only [mem_succSet, spDiamond_adj]; fin_cases x <;> decide
  have hK : seriesParallelDiamondStDAG.IsParallelSet ({1, 2} : Finset (Fin 4)) := by
    refine ⟨isInTwins_of_predSet_const _ {0} (by decide) (fun v hv ↦ ?_),
      isOutTwins_of_succSet_const _ {3} (by decide) (fun u hu ↦ ?_)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
  let W₁ := { x : Fin 4 // x ∉ ({1, 2} : Finset (Fin 4)) ∨ x = 1 }
  let s₁ : W₁ := ⟨0, Or.inl (by decide)⟩
  let m₁ : W₁ := ⟨1, Or.inr rfl⟩
  let t₁ : W₁ := ⟨3, Or.inl (by decide)⟩
  let G₁ : StDAG W₁ := {
    digraph := seriesParallelDiamondStDAG.parallelReduceDigraph ({1, 2} : Finset (Fin 4)) 1
    s := s₁
    t := t₁
    acyclic := acyclic_of_layer _ (fun x : W₁ ↦ spDiamondLayer x.1) (fun u v huv ↦ by
      rw [parallelReduceDigraph_adj] at huv
      exact spDiamondEdge_layer u.1 v.1 huv)
    unique_source := by
      rintro ⟨v, hv⟩
      constructor
      · intro hno
        fin_cases v
        · rfl
        · exfalso
          exact hno s₁ ((parallelReduceDigraph_adj _ _ _ _ _).2
            (show spDiamondEdge 0 1 = true by decide))
        · exfalso; exact absurd hv (by decide)
        · exfalso
          exact hno m₁ ((parallelReduceDigraph_adj _ _ _ _ _).2
            (show spDiamondEdge 1 3 = true by decide))
      · intro heq ⟨u, _⟩ h
        have hv0 : v = 0 := congrArg Subtype.val heq
        rw [parallelReduceDigraph_adj] at h
        subst hv0
        have hall : ∀ a : Fin 4, ¬ (spDiamondEdge a 0 = true) := by decide
        exact hall u h
    unique_target := by
      rintro ⟨v, hv⟩
      constructor
      · intro hno
        fin_cases v
        · exfalso
          exact hno m₁ ((parallelReduceDigraph_adj _ _ _ _ _).2
            (show spDiamondEdge 0 1 = true by decide))
        · exfalso
          exact hno t₁ ((parallelReduceDigraph_adj _ _ _ _ _).2
            (show spDiamondEdge 1 3 = true by decide))
        · exfalso; exact absurd hv (by decide)
        · rfl
      · intro heq ⟨w, _⟩ h
        have hv3 : v = 3 := congrArg Subtype.val heq
        rw [parallelReduceDigraph_adj] at h
        subst hv3
        have hall : ∀ b : Fin 4, ¬ (spDiamondEdge 3 b = true) := by decide
        exact hall w h
  }
  apply IsSeriesParallel.parallel seriesParallelDiamondStDAG ({1, 2} : Finset (Fin 4)) 1
    hK (by decide) G₁ rfl
  have hser1 : G₁.IsSerialPair s₁ m₁ := by
    refine ⟨?_, ?_⟩
    · ext ⟨x, hx⟩
      rw [mem_succSet, Finset.mem_singleton, Subtype.ext_iff]
      change (seriesParallelDiamondStDAG.parallelReduceDigraph _ _).Adj s₁ ⟨x, hx⟩ ↔ x = 1
      rw [parallelReduceDigraph_adj]
      change spDiamondEdge 0 x = true ↔ x = 1
      have hne2 : x ≠ 2 := fun h2 ↦ by subst h2; exact absurd hx (by decide)
      fin_cases x
      · decide
      · decide
      · exact absurd rfl hne2
      · decide
    · ext ⟨x, hx⟩
      rw [mem_predSet, Finset.mem_singleton, Subtype.ext_iff]
      change (seriesParallelDiamondStDAG.parallelReduceDigraph _ _).Adj ⟨x, hx⟩ m₁ ↔ x = 0
      rw [parallelReduceDigraph_adj]
      change spDiamondEdge x 1 = true ↔ x = 0
      fin_cases x <;> decide
  let W₂ := { x : W₁ // x ≠ m₁ }
  let s₂ : W₂ := ⟨s₁, by decide⟩
  let t₂ : W₂ := ⟨t₁, by decide⟩
  have hG₂_adj : ∀ a b : W₂,
      (G₁.serialReduceDigraph s₁ m₁).Adj a b ↔ a.1.1 = 0 ∧ b.1.1 = 3 := by
    rintro ⟨⟨u, hu⟩, hu'⟩ ⟨⟨v, hv⟩, hv'⟩
    rw [serialReduceDigraph_adj]
    change (⟨u, hu⟩ = s₁ ∧ (seriesParallelDiamondStDAG.parallelReduceDigraph _ _).Adj m₁ ⟨v, hv⟩) ∨
      (⟨u, hu⟩ ≠ s₁ ∧ (seriesParallelDiamondStDAG.parallelReduceDigraph _ _).Adj ⟨u, hu⟩ ⟨v, hv⟩) ↔
      u = 0 ∧ v = 3
    simp only [parallelReduceDigraph_adj, m₁, ne_eq]
    have heq0 : (⟨u, hu⟩ : W₁) = s₁ ↔ u = 0 := Subtype.ext_iff
    rw [heq0]
    change (u = 0 ∧ spDiamondEdge 1 v = true) ∨ (¬ u = 0 ∧ spDiamondEdge u v = true) ↔
      u = 0 ∧ v = 3
    have hu1 : u ≠ 1 := fun h ↦ hu' (Subtype.ext h)
    have hu2 : u ≠ 2 := fun h ↦ by subst h; exact absurd hu (by decide)
    have hv1 : v ≠ 1 := fun h ↦ hv' (Subtype.ext h)
    have hv2 : v ≠ 2 := fun h ↦ by subst h; exact absurd hv (by decide)
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl hu1 | exact absurd rfl hu2
            | exact absurd rfl hv1 | exact absurd rfl hv2 | decide
  let G₂ : StDAG W₂ := {
    digraph := G₁.serialReduceDigraph s₁ m₁
    s := s₂
    t := t₂
    acyclic := acyclic_of_layer _ (fun x : W₂ ↦ if x.1.1 = 0 then 0 else 1) (fun u v huv ↦ by
      rcases (hG₂_adj u v).1 huv with ⟨h1, h2⟩
      simp [h1, h2])
    unique_source := by
      rintro ⟨⟨v, hv⟩, hv'⟩
      constructor
      · intro hno
        fin_cases v
        · rfl
        · exfalso; exact hv' (Subtype.ext rfl)
        · exfalso; exact absurd hv (by decide)
        · exfalso; exact hno s₂ ((hG₂_adj s₂ ⟨⟨3, hv⟩, hv'⟩).2 ⟨rfl, rfl⟩)
      · intro heq u h
        have hv0 : v = 0 := congrArg (fun z : W₂ ↦ z.1.1) heq
        have h3 : v = 3 := ((hG₂_adj u ⟨⟨v, hv⟩, hv'⟩).1 h).2
        rw [hv0] at h3
        exact absurd h3 (by decide)
    unique_target := by
      rintro ⟨⟨v, hv⟩, hv'⟩
      constructor
      · intro hno
        fin_cases v
        · exfalso; exact hno t₂ ((hG₂_adj ⟨⟨0, hv⟩, hv'⟩ t₂).2 ⟨rfl, rfl⟩)
        · exfalso; exact hv' (Subtype.ext rfl)
        · exfalso; exact absurd hv (by decide)
        · rfl
      · intro heq w h
        have hv3 : v = 3 := congrArg (fun z : W₂ ↦ z.1.1) heq
        have h0 : v = 0 := ((hG₂_adj ⟨⟨v, hv⟩, hv'⟩ w).1 h).1
        rw [hv3] at h0
        exact absurd h0 (by decide)
  }
  apply IsSeriesParallel.serial G₁ s₁ m₁ hser1 G₂ rfl
  have hser2 : G₂.IsSerialPair s₂ t₂ := by
    refine ⟨?_, ?_⟩
    · ext ⟨⟨x, hx⟩, hx'⟩
      rw [mem_succSet, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      change (G₁.serialReduceDigraph s₁ m₁).Adj s₂ ⟨⟨x, hx⟩, hx'⟩ ↔ x = 3
      rw [hG₂_adj]
      simp [s₂, s₁]
    · ext ⟨⟨x, hx⟩, hx'⟩
      rw [mem_predSet, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      change (G₁.serialReduceDigraph s₁ m₁).Adj ⟨⟨x, hx⟩, hx'⟩ t₂ ↔ x = 0
      rw [hG₂_adj]
      simp [t₂, t₁]
  let W₃ := { x : W₂ // x ≠ t₂ }
  let s₃ : W₃ := ⟨s₂, by decide⟩
  have huniq : ∀ x : W₃, x = s₃ := by
    rintro ⟨⟨⟨v, hv⟩, hv'⟩, hv''⟩
    fin_cases v
    · rfl
    · exfalso; exact hv' (Subtype.ext rfl)
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact hv'' (Subtype.ext (Subtype.ext rfl))
  have hno_G₃ : ∀ a b : W₃, ¬ (G₂.serialReduceDigraph s₂ t₂).Adj a b := by
    intro a b hab
    rw [serialReduceDigraph_adj] at hab
    have ha : a = s₃ := huniq a
    have hb : b = s₃ := huniq b
    subst ha hb
    rcases hab with ⟨_, h⟩ | ⟨hne, _⟩
    · have h0 := ((hG₂_adj t₂ s₂).1 h).1
      exact absurd h0 (by decide)
    · exact hne rfl
  let G₃ : StDAG W₃ := {
    digraph := G₂.serialReduceDigraph s₂ t₂
    s := s₃
    t := s₃
    acyclic := ⟨fun _ h ↦ by
      have hgen : ∀ {a b : W₃}, Relation.TransGen (G₂.serialReduceDigraph s₂ t₂).Adj a b →
          False := by
        intro a b h'
        induction h' with
        | single hab => exact hno_G₃ _ _ hab
        | tail _ hbc _ => exact hno_G₃ _ _ hbc
      exact hgen h⟩
    unique_source := fun v ↦ ⟨fun _ ↦ huniq v, fun _ u ↦ hno_G₃ u v⟩
    unique_target := fun v ↦ ⟨fun _ ↦ huniq v, fun _ w ↦ hno_G₃ v w⟩
  }
  apply IsSeriesParallel.serial G₂ s₂ t₂ hser2 G₃ rfl
  apply IsSeriesParallel.single G₃
  have : Unique W₃ := ⟨⟨s₃⟩, huniq⟩
  exact Fintype.card_unique

/-! ### Witness 2: 10-vertex st-DAG realizing Figure 1 (`main.tex:180-186`) -/

/-- Edge predicate for the 10-vertex st-DAG realizing the caption of Figure 1 (`main.tex:183-185`),
with paper labels `1..10` shifted to `Fin 10` (`0..9`):
`0 → {1,2,3}`, `1 → {4,5}`, `2 → 5`, `3 → 6`, `{4,5,6} → {7,8}`, `{7,8} → 9`. -/
private def fig1Edge (u v : Fin 10) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (u == 1 && (v == 4 || v == 5)) ||
  (u == 2 && v == 5) ||
  (u == 3 && v == 6) ||
  ((u == 4 || u == 5 || u == 6) && (v == 7 || v == 8)) ||
  ((u == 7 || u == 8) && v == 9)

private def fig1Layer : Fin 10 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 4

private theorem fig1Edge_layer :
    ∀ u v : Fin 10, fig1Edge u v = true → fig1Layer v = fig1Layer u + 1 := by
  decide

/-- 10-vertex non-redundant st-DAG realizing every property described in Figure 1
(`main.tex:180-186`), with `s = 0` (paper vertex `1`) and `t = 9` (paper vertex `10`). -/
def fig1StDAG : StDAG (Fin 10) where
  digraph := ⟨fun u v ↦ fig1Edge u v = true⟩
  s := 0
  t := 9
  acyclic := acyclic_of_layer _ fig1Layer fig1Edge_layer
  unique_source := by decide
  unique_target := by decide

private theorem fig1_adj (u v : Fin 10) : fig1StDAG.Adj u v ↔ fig1Edge u v = true := Iff.rfl
private theorem fig1_s : fig1StDAG.s = 0 := rfl
private theorem fig1_t : fig1StDAG.t = 9 := rfl

/-- `fig1StDAG` is non-redundant and nontrivial (`s ≠ t`). -/
theorem fig1StDAG_isNonRedundant :
    fig1StDAG.IsNonRedundant ∧ fig1StDAG.s ≠ fig1StDAG.t :=
  ⟨isNonRedundant_of_layer fig1StDAG fig1Layer fig1Edge_layer, by decide⟩

private theorem fig1_pred_1 : fig1StDAG.predSet 1 = {0} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_pred_2 : fig1StDAG.predSet 2 = {0} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_pred_3 : fig1StDAG.predSet 3 = {0} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_pred_6 : fig1StDAG.predSet 6 = {3} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_pred_7 : fig1StDAG.predSet 7 = {4, 5, 6} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_pred_8 : fig1StDAG.predSet 8 = {4, 5, 6} := by
  ext x; simp only [mem_predSet, fig1_adj]; fin_cases x <;> decide

private theorem fig1_succ_3 : fig1StDAG.succSet 3 = {6} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_succ_4 : fig1StDAG.succSet 4 = {7, 8} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_succ_5 : fig1StDAG.succSet 5 = {7, 8} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_succ_6 : fig1StDAG.succSet 6 = {7, 8} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_succ_7 : fig1StDAG.succSet 7 = {9} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide
private theorem fig1_succ_8 : fig1StDAG.succSet 8 = {9} := by
  ext x; simp only [mem_succSet, fig1_adj]; fin_cases x <;> decide

/-- Paper vertices 4 and 7 (`3` and `6` in `Fin 10`) form a serial pair in `fig1StDAG`. -/
theorem fig1StDAG_serialPair : fig1StDAG.IsSerialPair 3 6 :=
  ⟨fig1_succ_3, fig1_pred_6⟩

/-- Paper vertices 8 and 9 (`7` and `8` in `Fin 10`) form a parallel set in `fig1StDAG`. -/
theorem fig1StDAG_parallelSet : fig1StDAG.IsParallelSet ({7, 8} : Finset (Fin 10)) := by
  refine ⟨isInTwins_of_predSet_const _ {4, 5, 6} (by decide) (fun v hv ↦ ?_),
    isOutTwins_of_succSet_const _ {9} (by decide) (fun u hu ↦ ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact fig1_pred_7
    · exact fig1_pred_8
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact fig1_succ_7
    · exact fig1_succ_8

private theorem fig1StDAG_entry_minCluster :
    fig1StDAG.entrySet ({1, 2, 4, 5} : Finset (Fin 10)) = {1, 2} := by
  ext v
  simp only [mem_entrySet, fig1_adj, fig1_s]
  fin_cases v <;> decide

private theorem fig1StDAG_exit_minCluster :
    fig1StDAG.exitSet ({1, 2, 4, 5} : Finset (Fin 10)) = {4, 5} := by
  ext v
  simp only [mem_exitSet, fig1_adj, fig1_t]
  fin_cases v <;> decide

/-- Paper vertex set `{2, 3, 5, 6}` (`{1, 2, 4, 5}` in `Fin 10`) is a minimal complex cluster
in `fig1StDAG` (`main.tex:183`). -/
theorem fig1StDAG_minComplexCluster :
    fig1StDAG.IsMinimalCluster ({1, 2, 4, 5} : Finset (Fin 10)) ∧
    fig1StDAG.IsComplexCluster ({1, 2, 4, 5} : Finset (Fin 10)) := by
  have hC : fig1StDAG.IsCluster ({1, 2, 4, 5} : Finset (Fin 10)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [fig1StDAG_entry_minCluster, fig1StDAG_exit_minCluster]; decide
    · rw [fig1StDAG_entry_minCluster]
      refine isInTwins_of_predSet_const _ {0} (by decide) (fun v hv ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact fig1_pred_1
      · exact fig1_pred_2
    · rw [fig1StDAG_exit_minCluster]
      refine isOutTwins_of_succSet_const _ {7, 8} (by decide) (fun u hu ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact fig1_succ_4
      · exact fig1_succ_5
  have hmin : fig1StDAG.IsMinimalCluster ({1, 2, 4, 5} : Finset (Fin 10)) :=
    hC.isMinimalCluster_of_card_eq_four (by decide)
  have hcomp : fig1StDAG.IsComplexCluster ({1, 2, 4, 5} : Finset (Fin 10)) := by
    refine ⟨hC, fun u hu v hv hser ↦ ?_, fun K hK hpar ↦ ?_⟩
    · have h1 := Finset.ext_iff.1 hser.succ_eq
      have h2 := Finset.ext_iff.1 hser.pred_eq
      have hsub : ∀ x ∈ ({1, 2, 4, 5} : Finset (Fin 10)),
          x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 := by decide
      rcases hsub u hu with rfl | rfl | rfl | rfl <;>
        rcases hsub v hv with rfl | rfl | rfl | rfl
      · exact absurd ((h1 1).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 2).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 5).1 (by simp [fig1_adj, fig1Edge])) (by decide)
      · exact absurd ((h1 4).1 (by simp [fig1_adj, fig1Edge])) (by decide)
      · exact absurd ((h1 1).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 2).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 4).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h2 1).1 (by simp [fig1_adj, fig1Edge])) (by decide)
      · exact absurd ((h1 1).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 2).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 4).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 5).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 1).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 2).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 4).2 (by decide)) (by simp [fig1_adj, fig1Edge])
      · exact absurd ((h1 5).2 (by decide)) (by simp [fig1_adj, fig1Edge])
    · have h1lt : 1 < K.card := by have := hpar.inTwins.two_le_card; omega
      rcases Finset.one_lt_card.1 h1lt with ⟨a, ha, b, hb, hab⟩
      have hpa := Finset.ext_iff.1 (hpar.inTwins.predSet_eq a ha b hb)
      have hsa := Finset.ext_iff.1 (hpar.outTwins.succSet_eq a ha b hb)
      have hsub : ∀ x ∈ ({1, 2, 4, 5} : Finset (Fin 10)),
          x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 := by decide
      rcases hsub a (hK ha) with rfl | rfl | rfl | rfl <;>
        rcases hsub b (hK hb) with rfl | rfl | rfl | rfl
      · exact hab rfl
      · exact absurd ((hsa 4).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hsa 4).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact hab rfl
      · exact absurd ((hpa 0).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact hab rfl
      · exact absurd ((hpa 2).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 0).2 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact absurd ((hpa 2).1 (by simp [fig1_adj, fig1Edge]))
          (by simp [fig1_adj, fig1Edge])
      · exact hab rfl
  exact ⟨hmin, hcomp⟩

/-- Paper vertex set `{2, 3, 4, 5, 6, 7}` (`{1, 2, 3, 4, 5, 6}` in `Fin 10`) is a cluster that
is neither complex (it contains serial pair `(3, 6)`) nor minimal (it properly contains cluster
`{1, 2, 4, 5}`) (`main.tex:184`). -/
theorem fig1StDAG_cluster6_nonComplex_nonMin :
    fig1StDAG.IsCluster ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) ∧
    ¬ fig1StDAG.IsComplexCluster ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) ∧
    ¬ fig1StDAG.IsMinimalCluster ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) := by
  have hA : fig1StDAG.entrySet ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) = {1, 2, 3} := by
    ext v; simp only [mem_entrySet, fig1_adj, fig1_s]; fin_cases v <;> decide
  have hB : fig1StDAG.exitSet ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) = {4, 5, 6} := by
    ext v; simp only [mem_exitSet, fig1_adj, fig1_t]; fin_cases v <;> decide
  have hC : fig1StDAG.IsCluster ({1, 2, 3, 4, 5, 6} : Finset (Fin 10)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hB]; decide
    · rw [hA]
      refine isInTwins_of_predSet_const _ {0} (by decide) (fun v hv ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact fig1_pred_1
      · exact fig1_pred_2
      · exact fig1_pred_3
    · rw [hB]
      refine isOutTwins_of_succSet_const _ {7, 8} (by decide) (fun u hu ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact fig1_succ_4
      · exact fig1_succ_5
      · exact fig1_succ_6
  refine ⟨hC, ?_, ?_⟩
  · intro hcomp
    exact hcomp.no_serial 3 (by decide) 6 (by decide) fig1StDAG_serialPair
  · intro hmin
    exact hmin.minimal ({1, 2, 4, 5} : Finset (Fin 10)) (by decide)
      fig1StDAG_minComplexCluster.1.isCluster

/-- Paper vertex set `{2, 3, 4, 5, 6, 7, 8, 9}` (`{1, 2, 3, 4, 5, 6, 7, 8}` in `Fin 10`) is a
cluster that is neither complex (it contains parallel set `{7, 8}` and serial pair `(3, 6)`)
nor minimal (it properly contains cluster `{1, 2, 4, 5}`) (`main.tex:184`). -/
theorem fig1StDAG_cluster8_nonComplex_nonMin :
    fig1StDAG.IsCluster ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) ∧
    ¬ fig1StDAG.IsComplexCluster ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) ∧
    ¬ fig1StDAG.IsMinimalCluster ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) := by
  have hA : fig1StDAG.entrySet ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) = {1, 2, 3} := by
    ext v; simp only [mem_entrySet, fig1_adj, fig1_s]; fin_cases v <;> decide
  have hB : fig1StDAG.exitSet ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) = {7, 8} := by
    ext v; simp only [mem_exitSet, fig1_adj, fig1_t]; fin_cases v <;> decide
  have hC : fig1StDAG.IsCluster ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hB]; decide
    · rw [hA]
      refine isInTwins_of_predSet_const _ {0} (by decide) (fun v hv ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact fig1_pred_1
      · exact fig1_pred_2
      · exact fig1_pred_3
    · rw [hB]
      refine isOutTwins_of_succSet_const _ {9} (by decide) (fun u hu ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact fig1_succ_7
      · exact fig1_succ_8
  refine ⟨hC, ?_, ?_⟩
  · intro hcomp
    exact hcomp.no_parallel ({7, 8} : Finset (Fin 10)) (by decide) fig1StDAG_parallelSet
  · intro hmin
    exact hmin.minimal ({1, 2, 4, 5} : Finset (Fin 10)) (by decide)
      fig1StDAG_minComplexCluster.1.isCluster

/-- Unconditional joint-hypothesis non-vacuity witness on `fig1StDAG`: simultaneously
instantiates Lemmas 1–4, Algorithm 4 completeness on the minimal complex cluster `{1, 2, 4, 5}`,
and Theorem 1's runtime bound. -/
theorem fig1StDAG_joint_nonvacuity :
    fig1StDAG.IsNonRedundant ∧
    fig1StDAG.s ≠ fig1StDAG.t ∧
    fig1StDAG.IsFSP fig1StDAG.sourceOutEdges ∧
    fig1StDAG.IsFSP fig1StDAG.targetInEdges ∧
    (fig1StDAG.closedCheckTimed ({1, 2} : Finset (Fin 10)) ({4, 5} : Finset (Fin 10))).ret =
      true ∧
    fig1StDAG.betweenVerts ({1, 2} : Finset (Fin 10)) ({4, 5} : Finset (Fin 10)) =
      {1, 2, 4, 5} ∧
    (fig1StDAG.findAllMinClustersTimed).time ≤
      30 * fig1StDAG.maxSyncpointWidth * 10 ^ 2 * 2 ^ fig1StDAG.mspCount := by
  have ⟨hnr, hst⟩ := fig1StDAG_isNonRedundant
  have hfe := fig1StDAG.lemma_sp_front_end hnr hst
  have hcc := fig1StDAG.closedCheckTimed_complete hnr fig1StDAG_minComplexCluster.1.isCluster
  rw [fig1StDAG_entry_minCluster, fig1StDAG_exit_minCluster] at hcc
  have hthm := fig1StDAG.theorem_complexity hnr hst
  simp only [Fintype.card_fin] at hthm
  exact ⟨hnr, hst, hfe.1, hfe.2, hcc.2, hcc.1.symm, hthm⟩

/-! ### Witness 3: Non-disjoint overlapping BHSP/FHSP MSPs (`main.tex:318, 330-336`) -/

/-- Edge predicate for a 9-vertex layered st-DAG containing a BHSP MSP
`X = {1, 2} × {4, 5, 6}` and an FHSP MSP `Y = {1, 2, 3} × {4, 5}` that overlap on
`{1, 2} × {4, 5}` and satisfy `X ⇝ⁱ Y` via the second clause of Definition 9. -/
private def nonDisjEdge (u v : Fin 9) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  ((u == 1 || u == 2) && (v == 4 || v == 5 || v == 6)) ||
  (u == 3 && (v == 4 || v == 5 || v == 7)) ||
  ((u == 4 || u == 5 || u == 6 || u == 7) && v == 8)

private def nonDisjLayer : Fin 9 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 3

private theorem nonDisjEdge_layer :
    ∀ u v : Fin 9, nonDisjEdge u v = true → nonDisjLayer v = nonDisjLayer u + 1 := by
  decide

/-- 9-vertex non-redundant st-DAG exhibiting two non-disjoint MSPs `X` (BHSP) and `Y` (FHSP)
with `X ⇝ⁱ Y` via the second bullet of Definition 9 (`main.tex:318, 330-336`). -/
def nonDisjointMSPsStDAG : StDAG (Fin 9) where
  digraph := ⟨fun u v ↦ nonDisjEdge u v = true⟩
  s := 0
  t := 8
  acyclic := acyclic_of_layer _ nonDisjLayer nonDisjEdge_layer
  unique_source := by decide
  unique_target := by decide

private theorem nonDisj_adj (u v : Fin 9) :
    nonDisjointMSPsStDAG.Adj u v ↔ nonDisjEdge u v = true := Iff.rfl

private theorem nonDisj_succ_1 : nonDisjointMSPsStDAG.succSet 1 = {4, 5, 6} := by
  ext x; simp only [mem_succSet, nonDisj_adj]; fin_cases x <;> decide
private theorem nonDisj_succ_2 : nonDisjointMSPsStDAG.succSet 2 = {4, 5, 6} := by
  ext x; simp only [mem_succSet, nonDisj_adj]; fin_cases x <;> decide
private theorem nonDisj_pred_4 : nonDisjointMSPsStDAG.predSet 4 = {1, 2, 3} := by
  ext x; simp only [mem_predSet, nonDisj_adj]; fin_cases x <;> decide
private theorem nonDisj_pred_5 : nonDisjointMSPsStDAG.predSet 5 = {1, 2, 3} := by
  ext x; simp only [mem_predSet, nonDisj_adj]; fin_cases x <;> decide

/-- Witness of non-disjoint overlapping MSPs `X` (BHSP) and `Y` (FHSP) in immediate precedence
(second clause of Definition 9, Figure 4, `main.tex:318, 330-336`). -/
theorem nonDisjointMSPsStDAG_overlap_immPrecedes :
    nonDisjointMSPsStDAG.IsNonRedundant ∧
    nonDisjointMSPsStDAG.s ≠ nonDisjointMSPsStDAG.t ∧
    let X : Finset (Fin 9 × Fin 9) := ({1, 2} : Finset (Fin 9)) ×ˢ ({4, 5, 6} : Finset (Fin 9))
    let Y : Finset (Fin 9 × Fin 9) := ({1, 2, 3} : Finset (Fin 9)) ×ˢ ({4, 5} : Finset (Fin 9))
    nonDisjointMSPsStDAG.IsBHSP X ∧
    nonDisjointMSPsStDAG.IsFHSP Y ∧
    (X ∩ Y).Nonempty ∧
    ∃ (hX : nonDisjointMSPsStDAG.IsMSP X) (hY : nonDisjointMSPsStDAG.IsMSP Y),
      nonDisjointMSPsStDAG.mspImmPrecedes ⟨X, hX⟩ ⟨Y, hY⟩ := by
  set X : Finset (Fin 9 × Fin 9) := ({1, 2} : Finset (Fin 9)) ×ˢ ({4, 5, 6} : Finset (Fin 9))
  set Y : Finset (Fin 9 × Fin 9) := ({1, 2, 3} : Finset (Fin 9)) ×ˢ ({4, 5} : Finset (Fin 9))
  have hX_out : nonDisjointMSPsStDAG.outEdgesOf ({1, 2} : Finset (Fin 9)) = X := by
    ext ⟨u, v⟩
    simp only [mem_outEdgesOf, X, Finset.mem_product, nonDisj_adj]
    revert u v; decide
  have hY_in : nonDisjointMSPsStDAG.inEdgesOf ({4, 5} : Finset (Fin 9)) = Y := by
    ext ⟨u, v⟩
    simp only [mem_inEdgesOf, Y, Finset.mem_product, nonDisj_adj]
    revert u v; decide
  have hSX : startVerts X = {1, 2} := by
    ext u; simp only [mem_startVerts, X, Finset.mem_product]; revert u; decide
  have hEX : endVerts X = {4, 5, 6} := by
    ext v; simp only [mem_endVerts, X, Finset.mem_product]; revert v; decide
  have hSY : startVerts Y = {1, 2, 3} := by
    ext u; simp only [mem_startVerts, Y, Finset.mem_product]; revert u; decide
  have hEY : endVerts Y = {4, 5} := by
    ext v; simp only [mem_endVerts, Y, Finset.mem_product]; revert v; decide
  have hnotInX : ¬ nonDisjointMSPsStDAG.IsInTwins (endVerts X) := by
    rw [hEX]
    intro h
    have h46 := Finset.ext_iff.1 (h.predSet_eq 4 (by decide) 6 (by decide)) 3
    simp only [mem_predSet, nonDisj_adj] at h46
    exact absurd (h46.1 (by decide)) (by decide)
  have hnotOutY : ¬ nonDisjointMSPsStDAG.IsOutTwins (startVerts Y) := by
    rw [hSY]
    intro h
    have h13 := Finset.ext_iff.1 (h.succSet_eq 1 (by decide) 3 (by decide)) 6
    simp only [mem_succSet, nonDisj_adj] at h13
    exact absurd (h13.1 (by decide)) (by decide)
  have hX_bhsp : nonDisjointMSPsStDAG.IsBHSP X := by
    have hsuccX : ∀ u ∈ startVerts X, nonDisjointMSPsStDAG.succSet u = endVerts X := by
      rw [hSX, hEX]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact nonDisj_succ_1
      · exact nonDisj_succ_2
    refine ⟨⟨⟨(1, 4), by decide⟩, fun ⟨u, v⟩ huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩,
      ⟨Or.inr (isOutTwins_of_succSet_const _ (endVerts X) (by rw [hSX]; decide) hsuccX), hsuccX⟩,
      ?_, by rw [hSX]; decide⟩
    · rw [mem_edgeFinset]
      have hall : ∀ a b : Fin 9, (a, b) ∈ X → nonDisjEdge a b = true := by decide
      exact hall u v huv
    · rw [hSX] at hu; rw [hEX] at hv
      exact Finset.mem_product.2 ⟨hu, hv⟩
    · intro hA
      rcases hA.card_one_or_inTwins with hc | hin
      · rw [hEX] at hc; simp at hc
      · exact hnotInX hin
  have hY_fhsp : nonDisjointMSPsStDAG.IsFHSP Y := by
    have hpredY : ∀ v ∈ endVerts Y, nonDisjointMSPsStDAG.predSet v = startVerts Y := by
      rw [hEY, hSY]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact nonDisj_pred_4
      · exact nonDisj_pred_5
    refine ⟨⟨⟨(1, 4), by decide⟩, fun ⟨u, v⟩ huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩,
      ⟨Or.inr (isInTwins_of_predSet_const _ (startVerts Y) (by rw [hEY]; decide) hpredY), hpredY⟩,
      ?_, by rw [hEY]; decide⟩
    · rw [mem_edgeFinset]
      have hall : ∀ a b : Fin 9, (a, b) ∈ Y → nonDisjEdge a b = true := by decide
      exact hall u v huv
    · rw [hSY] at hu; rw [hEY] at hv
      exact Finset.mem_product.2 ⟨hu, hv⟩
    · intro hB
      rcases hB.card_one_or_outTwins with hc | hout
      · rw [hSY] at hc; simp at hc
      · exact hnotOutY hout
  have hP12_cls : ({1, 2} : Finset (Fin 9)) ∈ nonDisjointMSPsStDAG.outTwinClasses := by
    rw [mem_outTwinClasses]
    refine ⟨⟨1, ?_⟩, by decide⟩
    ext u
    simp only [mem_outTwinClass]
    constructor
    · intro h
      have h' := Finset.ext_iff.1 h
      fin_cases u
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · decide
      · decide
      · exact absurd ((h' 6).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 4).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rfl
      · rw [nonDisj_succ_2, nonDisj_succ_1]
  have hS45_cls : ({4, 5} : Finset (Fin 9)) ∈ nonDisjointMSPsStDAG.inTwinClasses := by
    rw [mem_inTwinClasses]
    refine ⟨⟨4, ?_⟩, by decide⟩
    ext v
    simp only [mem_inTwinClass]
    constructor
    · intro h
      have h' := Finset.ext_iff.1 h
      fin_cases v
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · decide
      · decide
      · exact absurd ((h' 3).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
      · exact absurd ((h' 1).2 (by simp [nonDisj_adj, nonDisjEdge]))
          (by simp [nonDisj_adj, nonDisjEdge])
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rfl
      · rw [nonDisj_pred_5, nonDisj_pred_4]
  have hX_msp : nonDisjointMSPsStDAG.IsMSP X := by
    rw [← mem_findAllMSPs_iff_isMSP, mem_findAllMSPs]
    refine Or.inl ⟨{1, 2}, hP12_cls, ?_, hX_out⟩
    rw [hX_out]
    exact Or.inr hnotInX
  have hY_msp : nonDisjointMSPsStDAG.IsMSP Y := by
    rw [← mem_findAllMSPs_iff_isMSP, mem_findAllMSPs]
    refine Or.inr (Or.inl ⟨{4, 5}, hS45_cls, ?_, hY_in⟩)
    rw [hY_in]
    exact Or.inr hnotOutY
  have hov : (X ∩ Y).Nonempty := ⟨(1, 4), by decide⟩
  have hne : X ≠ Y := by
    intro heq
    have h16 : (1, 6) ∈ Y := heq ▸ (by decide : (1, 6) ∈ X)
    exact absurd h16 (by decide)
  refine ⟨isNonRedundant_of_layer nonDisjointMSPsStDAG nonDisjLayer nonDisjEdge_layer,
    by decide, hX_bhsp, hY_fhsp, hov, hX_msp, hY_msp, ?_⟩
  rw [nonDisjointMSPsStDAG.mspImmPrecedes_iff]
  exact ⟨fun h ↦ hne (congrArg Subtype.val h),
    Or.inr ⟨⟨(1, 4), show (1, 4) ∈ X by decide, show (1, 4) ∈ Y by decide⟩,
      hX_bhsp, hY_fhsp⟩⟩

/-! ### Sharpness Counterexample 1: 1-vertex st-DAG (`s = t`, Lemmas 3 & 4) -/

/-- The 1-vertex st-DAG (`V = {0}`, `E = ∅`, `s = t = 0`), explicitly admitted by
`main.tex:132`. -/
def oneVertexStDAG : StDAG (Fin 1) where
  digraph := ⟨fun _ _ ↦ False⟩
  s := 0
  t := 0
  acyclic := ⟨fun _ h ↦ by
    have hgen : ∀ {a b : Fin 1}, Relation.TransGen (fun _ _ : Fin 1 ↦ False) a b → False := by
      intro a b h'
      induction h' with
      | single hab => exact hab
      | tail _ hbc _ => exact hbc
    exact hgen h⟩
  unique_source := fun v ↦ ⟨fun _ ↦ Fin.eq_zero v, fun _ _ h ↦ h⟩
  unique_target := fun v ↦ ⟨fun _ ↦ Fin.eq_zero v, fun _ _ h ↦ h⟩

/-- Sharpness of `G.s ≠ G.t` in Lemmas 3 and 4 (`main.tex:228-231, 345-347`):
on `oneVertexStDAG` (`s = t`, `E = ∅`), `IsNonRedundant` holds, yet neither `sourceOutEdges` nor
`targetInEdges` is an FSP (both are empty, violating Definition 7 nonemptiness), and the MSP set
`V^M` is empty so `G^M` has no source or target MSP. -/
theorem oneVertexStDAG_not_sourceFSP :
    oneVertexStDAG.IsNonRedundant ∧
    ¬ oneVertexStDAG.IsFSP oneVertexStDAG.sourceOutEdges ∧
    ¬ oneVertexStDAG.IsFSP oneVertexStDAG.targetInEdges ∧
    oneVertexStDAG.mspCount = 0 ∧
    IsEmpty oneVertexStDAG.MSP := by
  classical
  have hnr : oneVertexStDAG.IsNonRedundant := by
    rw [oneVertexStDAG.isNonRedundant_iff]
    exact fun _ h ↦ h.adj
  have hnoS : ¬ oneVertexStDAG.IsFSP oneVertexStDAG.sourceOutEdges := by
    intro h
    rcases h.block.nonempty with ⟨e, he⟩
    exact ((oneVertexStDAG.mem_sourceOutEdges e).1 he).2
  have hnoT : ¬ oneVertexStDAG.IsFSP oneVertexStDAG.targetInEdges := by
    intro h
    rcases h.block.nonempty with ⟨e, he⟩
    exact ((oneVertexStDAG.mem_targetInEdges e).1 he).2
  have hempty : IsEmpty oneVertexStDAG.MSP := ⟨fun X ↦ by
    rcases (oneVertexStDAG.isSyncpoint_iff X.1).1 X.2.isSyncpoint with hf | hfh | hbh
    · rcases hf.block.nonempty with ⟨e, he⟩
      exact (oneVertexStDAG.mem_edgeFinset e).1 (hf.block.subset_edges he)
    · rcases hfh.block.nonempty with ⟨e, he⟩
      exact (oneVertexStDAG.mem_edgeFinset e).1 (hfh.block.subset_edges he)
    · rcases hbh.block.nonempty with ⟨e, he⟩
      exact (oneVertexStDAG.mem_edgeFinset e).1 (hbh.block.subset_edges he)⟩
  let _ : Fintype oneVertexStDAG.MSP := Fintype.ofFinite oneVertexStDAG.MSP
  have hcnt : oneVertexStDAG.mspCount = 0 := by
    rw [← oneVertexStDAG.card_msp_eq_mspCount]
    exact Fintype.card_eq_zero
  exact ⟨hnr, hnoS, hnoT, hcnt, hempty⟩

/-- Sharpness of `G.s ≠ G.t` in Theorem 1 (`thm:complexity`, `main.tex:655-665`):
on `oneVertexStDAG` (`s = t`, `E = ∅`), `IsNonRedundant` holds, yet `maxSyncpointWidth = 0` so
the `30 * k * n² * 2^N` bound evaluates to `0` while `(findAllMinClustersTimed).time > 0`. -/
theorem oneVertexStDAG_falsifies_theorem1 :
    oneVertexStDAG.IsNonRedundant ∧
    30 * oneVertexStDAG.maxSyncpointWidth * (Fintype.card (Fin 1)) ^ 2 *
      2 ^ oneVertexStDAG.mspCount < (oneVertexStDAG.findAllMinClustersTimed).time := by
  have ⟨hnr, _, _, _, hempty⟩ := oneVertexStDAG_not_sourceFSP
  have hk0 : oneVertexStDAG.maxSyncpointWidth = 0 :=
    oneVertexStDAG.maxSyncpointWidth_eq_zero_of_isEmpty hempty
  have htime_pos : 0 < (oneVertexStDAG.findAllMinClustersTimed).time :=
    oneVertexStDAG.findAllMinClustersTimed_time_pos
  refine ⟨hnr, ?_⟩
  rw [hk0]
  simpa using htime_pos

/-! ### Sharpness Counterexample 2: Redundant 3-vertex st-DAG (Lemma 3) -/

private def red3Edge (u v : Fin 3) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (u == 1 && v == 2)

private theorem red3Edge_lt : ∀ u v : Fin 3, red3Edge u v = true → u.1 < v.1 := by
  decide

/-- 3-vertex st-DAG (`0 → 1`, `1 → 2`, and redundant chord `0 → 2`). -/
def redundantThreeVertexStDAG : StDAG (Fin 3) where
  digraph := ⟨fun u v ↦ red3Edge u v = true⟩
  s := 0
  t := 2
  acyclic := ⟨fun v hv ↦ by
    have hlt : ∀ {a b : Fin 3}, Relation.TransGen (fun x y ↦ red3Edge x y = true) a b →
        a.1 < b.1 := by
      intro a b h
      induction h with
      | single hab => exact red3Edge_lt _ _ hab
      | tail _ hbc ih => exact lt_trans ih (red3Edge_lt _ _ hbc)
    exact lt_irrefl _ (hlt hv)⟩
  unique_source := by decide
  unique_target := by decide

private theorem red3_adj (u v : Fin 3) :
    redundantThreeVertexStDAG.Adj u v ↔ red3Edge u v = true := Iff.rfl

/-- Sharpness of the standing non-redundancy assumption (`main.tex:142`) in Lemma 3
(`main.tex:228-231`): on `redundantThreeVertexStDAG`, `s ≠ t` holds, edge `(0, 2)` is redundant,
and neither `sourceOutEdges` nor `targetInEdges` is an FSP. -/
theorem redundantThreeVertexStDAG_not_sourceFSP :
    redundantThreeVertexStDAG.s ≠ redundantThreeVertexStDAG.t ∧
    ¬ redundantThreeVertexStDAG.IsNonRedundant ∧
    ¬ redundantThreeVertexStDAG.IsFSP redundantThreeVertexStDAG.sourceOutEdges ∧
    ¬ redundantThreeVertexStDAG.IsFSP redundantThreeVertexStDAG.targetInEdges := by
  have hred : ¬ redundantThreeVertexStDAG.IsNonRedundant := by
    rw [redundantThreeVertexStDAG.isNonRedundant_iff]
    intro hnr
    refine hnr (0, 2) ((redundantThreeVertexStDAG.isRedundantEdge_iff_exists_mid 0 2).2 ?_)
    exact ⟨show red3Edge 0 2 = true by decide, 1,
      show red3Edge 0 1 = true by decide,
      .single (show red3Edge 1 2 = true by decide)⟩
  have hnoS : ¬ redundantThreeVertexStDAG.IsFSP redundantThreeVertexStDAG.sourceOutEdges := by
    intro h
    have h1 : (1 : Fin 3) ∈ endVerts redundantThreeVertexStDAG.sourceOutEdges :=
      (mem_endVerts _ 1).2 ⟨0, (redundantThreeVertexStDAG.mem_sourceOutEdges (0, 1)).2
        ⟨rfl, show red3Edge 0 1 = true by decide⟩⟩
    have h2 : (2 : Fin 3) ∈ endVerts redundantThreeVertexStDAG.sourceOutEdges :=
      (mem_endVerts _ 2).2 ⟨0, (redundantThreeVertexStDAG.mem_sourceOutEdges (0, 2)).2
        ⟨rfl, show red3Edge 0 2 = true by decide⟩⟩
    have hp := h.condA.predSet_eq 1 h1
    have hp2 := h.condA.predSet_eq 2 h2
    have heq : redundantThreeVertexStDAG.predSet 1 = redundantThreeVertexStDAG.predSet 2 :=
      hp.trans hp2.symm
    have hmem := Finset.ext_iff.1 heq 1
    simp only [mem_predSet, red3_adj] at hmem
    exact absurd (hmem.2 (by decide)) (by decide)
  have hnoT : ¬ redundantThreeVertexStDAG.IsFSP redundantThreeVertexStDAG.targetInEdges := by
    intro h
    have h0 : (0 : Fin 3) ∈ startVerts redundantThreeVertexStDAG.targetInEdges :=
      (mem_startVerts _ 0).2 ⟨2, (redundantThreeVertexStDAG.mem_targetInEdges (0, 2)).2
        ⟨rfl, show red3Edge 0 2 = true by decide⟩⟩
    have h1 : (1 : Fin 3) ∈ startVerts redundantThreeVertexStDAG.targetInEdges :=
      (mem_startVerts _ 1).2 ⟨2, (redundantThreeVertexStDAG.mem_targetInEdges (1, 2)).2
        ⟨rfl, show red3Edge 1 2 = true by decide⟩⟩
    have hs0 := h.condB.succSet_eq 0 h0
    have hs1 := h.condB.succSet_eq 1 h1
    have heq : redundantThreeVertexStDAG.succSet 0 = redundantThreeVertexStDAG.succSet 1 :=
      hs0.trans hs1.symm
    have hmem := Finset.ext_iff.1 heq 1
    simp only [mem_succSet, red3_adj] at hmem
    exact absurd (hmem.1 (by decide)) (by decide)
  exact ⟨by decide, hred, hnoS, hnoT⟩

/-- Sharpness of the standing non-redundancy assumption (`main.tex:142`) in Lemma 4
(`main.tex:345-347`) and Theorem 1 (`thm:complexity`, `main.tex:655-665`): on
`redundantThreeVertexStDAG`, `s ≠ t` holds, yet `V^M = ∅` (`mspCount = 0`, `IsEmpty MSP`) and
`maxSyncpointWidth = 0`, so `G^M` is not an st-DAG and Theorem 1's bound evaluates to `0` while
`(findAllMinClustersTimed).time > 0`. -/
theorem redundantThreeVertexStDAG_falsifies_lemma4_and_theorem1 :
    redundantThreeVertexStDAG.s ≠ redundantThreeVertexStDAG.t ∧
    ¬ redundantThreeVertexStDAG.IsNonRedundant ∧
    redundantThreeVertexStDAG.mspCount = 0 ∧
    IsEmpty redundantThreeVertexStDAG.MSP ∧
    30 * redundantThreeVertexStDAG.maxSyncpointWidth * (Fintype.card (Fin 3)) ^ 2 *
      2 ^ redundantThreeVertexStDAG.mspCount <
      (redundantThreeVertexStDAG.findAllMinClustersTimed).time := by
  classical
  have hempty : IsEmpty redundantThreeVertexStDAG.MSP := ⟨fun X ↦ by
    have hsp := X.2.isSyncpoint
    rcases hsp.block.nonempty with ⟨⟨u, v⟩, huv⟩
    have hadj : red3Edge u v = true :=
      (redundantThreeVertexStDAG.mem_edgeFinset (u, v)).1 (hsp.block.subset_edges huv)
    have hu : u ∈ startVerts X.1 := (mem_startVerts X.1 u).2 ⟨v, huv⟩
    have hv : v ∈ endVerts X.1 := (mem_endVerts X.1 v).2 ⟨u, huv⟩
    have hpred_eq : ∀ a b : Fin 3,
        redundantThreeVertexStDAG.predSet a = redundantThreeVertexStDAG.predSet b →
        a = b := by
      intro a b h
      have hmem : ∀ k : Fin 3, k ∈ redundantThreeVertexStDAG.predSet a ↔
          k ∈ redundantThreeVertexStDAG.predSet b := fun k ↦ Finset.ext_iff.1 h k
      fin_cases a <;> fin_cases b <;>
        first | rfl | (have h0 := hmem 0; have h1 := hmem 1
                       simp [mem_predSet, red3_adj, red3Edge] at h0 h1)
    have hsucc_eq : ∀ a b : Fin 3,
        redundantThreeVertexStDAG.succSet a = redundantThreeVertexStDAG.succSet b →
        a = b := by
      intro a b h
      have hmem : ∀ k : Fin 3, k ∈ redundantThreeVertexStDAG.succSet a ↔
          k ∈ redundantThreeVertexStDAG.succSet b := fun k ↦ Finset.ext_iff.1 h k
      fin_cases a <;> fin_cases b <;>
        first | rfl | (have h1 := hmem 1; have h2 := hmem 2
                       simp [mem_succSet, red3_adj, red3Edge] at h1 h2)
    have hno_in : ¬ redundantThreeVertexStDAG.IsInTwins (endVerts X.1) := by
      intro htw
      rcases Finset.one_lt_card.1 (Nat.lt_of_lt_of_le Nat.one_lt_two htw.two_le_card) with
        ⟨a, ha, b, hb, hab⟩
      exact hab (hpred_eq a b (htw.predSet_eq a ha b hb))
    have hno_out : ¬ redundantThreeVertexStDAG.IsOutTwins (startVerts X.1) := by
      intro htw
      rcases Finset.one_lt_card.1 (Nat.lt_of_lt_of_le Nat.one_lt_two htw.two_le_card) with
        ⟨a, ha, b, hb, hab⟩
      exact hab (hsucc_eq a b (htw.succSet_eq a ha b hb))
    have hcard_S : ∀ w ∈ endVerts X.1, redundantThreeVertexStDAG.SyncCondA X.1 →
        endVerts X.1 = {w} := by
      intro w hw hA
      rcases hA.card_one_or_inTwins with h1 | htw
      · rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
        rw [hz] at hw ⊢
        simpa using (Finset.mem_singleton.1 hw).symm
      · exact absurd htw hno_in
    have hcard_P : ∀ w ∈ startVerts X.1, redundantThreeVertexStDAG.SyncCondB X.1 →
        startVerts X.1 = {w} := by
      intro w hw hB
      rcases hB.card_one_or_outTwins with h1 | htw
      · rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
        rw [hz] at hw ⊢
        simpa using (Finset.mem_singleton.1 hw).symm
      · exact absurd htw hno_out
    rcases (redundantThreeVertexStDAG.isSyncpoint_iff X.1).1 hsp with hF | hFH | hBH
    · have hS := hcard_S v hv hF.condA
      have hP := hcard_P u hu hF.condB
      have hpv := hF.condA.predSet_eq v hv
      have hsu := hF.condB.succSet_eq u hu
      rw [hP] at hpv
      rw [hS] at hsu
      fin_cases u <;> fin_cases v
      all_goals try exact absurd hadj (by decide)
      · have hmem := Finset.ext_iff.1 hsu 2
        simp only [mem_succSet, red3_adj, red3Edge, Finset.mem_singleton] at hmem
        exact absurd (hmem.1 (by decide)) (by decide)
      · have hmem := Finset.ext_iff.1 hpv 1
        simp only [mem_predSet, red3_adj, red3Edge, Finset.mem_singleton] at hmem
        exact absurd (hmem.1 (by decide)) (by decide)
      · have hmem := Finset.ext_iff.1 hpv 0
        simp only [mem_predSet, red3_adj, red3Edge, Finset.mem_singleton] at hmem
        exact absurd (hmem.1 (by decide)) (by decide)
    · have hS := hcard_S v hv hFH.condA
      have h2 := hFH.two_le_endVerts
      rw [hS, Finset.card_singleton] at h2
      omega
    · have hP := hcard_P u hu hBH.condB
      have h2 := hBH.two_le_startVerts
      rw [hP, Finset.card_singleton] at h2
      omega⟩
  let _ : Fintype redundantThreeVertexStDAG.MSP := Fintype.ofFinite redundantThreeVertexStDAG.MSP
  have hcnt : redundantThreeVertexStDAG.mspCount = 0 := by
    rw [← redundantThreeVertexStDAG.card_msp_eq_mspCount]
    exact Fintype.card_eq_zero
  have hk0 : redundantThreeVertexStDAG.maxSyncpointWidth = 0 :=
    redundantThreeVertexStDAG.maxSyncpointWidth_eq_zero_of_isEmpty hempty
  have htime_pos : 0 < (redundantThreeVertexStDAG.findAllMinClustersTimed).time :=
    redundantThreeVertexStDAG.findAllMinClustersTimed_time_pos
  have ⟨hst, hred, _, _⟩ := redundantThreeVertexStDAG_not_sourceFSP
  refine ⟨hst, hred, hcnt, hempty, ?_⟩
  rw [hk0]
  simpa using htime_pos

/-! ### Sharpness Counterexample 3: Algorithm 1 (`alg:findMSPs`, `main.tex:271-306`) -/

/-- Edge predicate for an 8-vertex non-redundant st-DAG on which the literal pseudocode of
Algorithm 1 (`findAllMSPsLiteral`) emits the proper subsyncpoint `{1, 2} × {4, 5}` inside the
BHSP `{1, 2} × {4, 5, 6}`:
`0 → {1,2,3}`, `{1,2} → {4,5,6}`, `3 → 6`, `{4,5,6} → 7`. -/
private def alg1Edge (u v : Fin 8) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  ((u == 1 || u == 2) && (v == 4 || v == 5 || v == 6)) ||
  (u == 3 && v == 6) ||
  ((u == 4 || u == 5 || u == 6) && v == 7)

private def alg1Layer : Fin 8 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3

private theorem alg1Edge_layer :
    ∀ u v : Fin 8, alg1Edge u v = true → alg1Layer v = alg1Layer u + 1 := by
  decide

/-- 8-vertex non-redundant st-DAG witnessing that literal Algorithm 1 (`alg:findMSPs`,
`main.tex:297`) emits a proper subsyncpoint, while repaired `findAllMSPs` rejects it. -/
def alg1CounterexampleStDAG : StDAG (Fin 8) where
  digraph := ⟨fun u v ↦ alg1Edge u v = true⟩
  s := 0
  t := 7
  acyclic := acyclic_of_layer _ alg1Layer alg1Edge_layer
  unique_source := by decide
  unique_target := by decide

private theorem alg1_adj (u v : Fin 8) :
    alg1CounterexampleStDAG.Adj u v ↔ alg1Edge u v = true := Iff.rfl

private theorem alg1_pred_4 : alg1CounterexampleStDAG.predSet 4 = {1, 2} := by
  ext x; simp only [mem_predSet, alg1_adj]; fin_cases x <;> decide
private theorem alg1_pred_5 : alg1CounterexampleStDAG.predSet 5 = {1, 2} := by
  ext x; simp only [mem_predSet, alg1_adj]; fin_cases x <;> decide
private theorem alg1_succ_1 : alg1CounterexampleStDAG.succSet 1 = {4, 5, 6} := by
  ext x; simp only [mem_succSet, alg1_adj]; fin_cases x <;> decide
private theorem alg1_succ_2 : alg1CounterexampleStDAG.succSet 2 = {4, 5, 6} := by
  ext x; simp only [mem_succSet, alg1_adj]; fin_cases x <;> decide

/-- Counterexample to the literal `else` branch of Algorithm 1 (`alg:findMSPs`,
`main.tex:296-298`): on the 8-vertex non-redundant st-DAG `alg1CounterexampleStDAG`, the edge set
`X = {1, 2} × {4, 5}` is emitted by `findAllMSPsLiteral`, even though `X` is a proper
subsyncpoint (`IsSSP X`, `¬ IsMSP X`) of the BHSP `Y = {1, 2} × {4, 5, 6}`. The repaired
`findAllMSPs` excludes `X`. -/
theorem alg1Counterexample_literal_emits_ssp :
    alg1CounterexampleStDAG.IsNonRedundant ∧
    alg1CounterexampleStDAG.s ≠ alg1CounterexampleStDAG.t ∧
    let X : Finset (Fin 8 × Fin 8) := ({1, 2} : Finset (Fin 8)) ×ˢ ({4, 5} : Finset (Fin 8))
    X ∈ alg1CounterexampleStDAG.findAllMSPsLiteral ∧
    alg1CounterexampleStDAG.IsFHSP X ∧
    alg1CounterexampleStDAG.IsSSP X ∧
    ¬ alg1CounterexampleStDAG.IsMSP X ∧
    X ∉ alg1CounterexampleStDAG.findAllMSPs := by
  set X : Finset (Fin 8 × Fin 8) := ({1, 2} : Finset (Fin 8)) ×ˢ ({4, 5} : Finset (Fin 8))
  set Y : Finset (Fin 8 × Fin 8) := ({1, 2} : Finset (Fin 8)) ×ˢ ({4, 5, 6} : Finset (Fin 8))
  have hX_in : alg1CounterexampleStDAG.inEdgesOf ({4, 5} : Finset (Fin 8)) = X := by
    ext ⟨u, v⟩
    simp only [mem_inEdgesOf, X, Finset.mem_product, alg1_adj]
    revert u v; decide
  have hSX : startVerts X = {1, 2} := by
    ext u; simp only [mem_startVerts, X, Finset.mem_product]; revert u; decide
  have hEX : endVerts X = {4, 5} := by
    ext v; simp only [mem_endVerts, X, Finset.mem_product]; revert v; decide
  have hSY : startVerts Y = {1, 2} := by
    ext u; simp only [mem_startVerts, Y, Finset.mem_product]; revert u; decide
  have hEY : endVerts Y = {4, 5, 6} := by
    ext v; simp only [mem_endVerts, Y, Finset.mem_product]; revert v; decide
  have hS45_cls : ({4, 5} : Finset (Fin 8)) ∈ alg1CounterexampleStDAG.inTwinClasses := by
    rw [mem_inTwinClasses]
    refine ⟨⟨4, ?_⟩, by decide⟩
    ext v
    simp only [mem_inTwinClass]
    constructor
    · intro h
      have h' := Finset.ext_iff.1 h
      fin_cases v
      · exact absurd ((h' 1).2 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
      · exact absurd ((h' 1).2 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
      · exact absurd ((h' 1).2 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
      · exact absurd ((h' 1).2 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
      · decide
      · decide
      · exact absurd ((h' 3).1 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
      · exact absurd ((h' 1).2 (by simp [alg1_adj, alg1Edge]))
          (by simp [alg1_adj, alg1Edge])
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rfl
      · rw [alg1_pred_5, alg1_pred_4]
  have hmem_lit : X ∈ alg1CounterexampleStDAG.findAllMSPsLiteral := by
    rw [mem_findAllMSPsLiteral]
    exact Or.inr (Or.inl ⟨{4, 5}, hS45_cls, hX_in⟩)
  have hX_fhsp : alg1CounterexampleStDAG.IsFHSP X := by
    have hpredX : ∀ v ∈ endVerts X, alg1CounterexampleStDAG.predSet v = startVerts X := by
      rw [hEX, hSX]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact alg1_pred_4
      · exact alg1_pred_5
    refine ⟨⟨⟨(1, 4), by decide⟩, fun ⟨u, v⟩ huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩,
      ⟨Or.inr (isInTwins_of_predSet_const _ (startVerts X) (by rw [hEX]; decide) hpredX), hpredX⟩,
      ?_, by rw [hEX]; decide⟩
    · rw [mem_edgeFinset]
      have hall : ∀ a b : Fin 8, (a, b) ∈ X → alg1Edge a b = true := by decide
      exact hall u v huv
    · rw [hSX] at hu; rw [hEX] at hv
      exact Finset.mem_product.2 ⟨hu, hv⟩
    · intro hB
      have hs1 := Finset.ext_iff.1 (hB.succSet_eq 1 (by rw [hSX]; decide)) 6
      rw [hEX] at hs1
      simp only [mem_succSet, alg1_adj] at hs1
      exact absurd (hs1.1 (by decide)) (by decide)
  have hY_bhsp : alg1CounterexampleStDAG.IsBHSP Y := by
    have hsuccY : ∀ u ∈ startVerts Y, alg1CounterexampleStDAG.succSet u = endVerts Y := by
      rw [hSY, hEY]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact alg1_succ_1
      · exact alg1_succ_2
    refine ⟨⟨⟨(1, 4), by decide⟩, fun ⟨u, v⟩ huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩,
      ⟨Or.inr (isOutTwins_of_succSet_const _ (endVerts Y) (by rw [hSY]; decide) hsuccY), hsuccY⟩,
      ?_, by rw [hSY]; decide⟩
    · rw [mem_edgeFinset]
      have hall : ∀ a b : Fin 8, (a, b) ∈ Y → alg1Edge a b = true := by decide
      exact hall u v huv
    · rw [hSY] at hu; rw [hEY] at hv
      exact Finset.mem_product.2 ⟨hu, hv⟩
    · intro hA
      have hp4 := hA.predSet_eq 4 (by rw [hEY]; decide)
      have hp6 := hA.predSet_eq 6 (by rw [hEY]; decide)
      have hmem := Finset.ext_iff.1 (hp4.trans hp6.symm) 3
      simp only [mem_predSet, alg1_adj] at hmem
      exact absurd (hmem.2 (by decide)) (by decide)
  have hX_ssub_Y : X ⊂ Y := by decide
  have hX_sync : alg1CounterexampleStDAG.IsSyncpoint X :=
    (alg1CounterexampleStDAG.isSyncpoint_iff X).2 (Or.inr (Or.inl hX_fhsp))
  have hY_sync : alg1CounterexampleStDAG.IsSyncpoint Y :=
    (alg1CounterexampleStDAG.isSyncpoint_iff Y).2 (Or.inr (Or.inr hY_bhsp))
  have hX_ssp : alg1CounterexampleStDAG.IsSSP X := ⟨hX_sync, Y, hY_sync, hX_ssub_Y⟩
  have hX_not_msp : ¬ alg1CounterexampleStDAG.IsMSP X :=
    fun hm ↦ hm.maximal Y hY_sync hX_ssub_Y
  have hX_not_rep : X ∉ alg1CounterexampleStDAG.findAllMSPs := by
    rw [mem_findAllMSPs_iff_isMSP]
    exact hX_not_msp
  exact ⟨isNonRedundant_of_layer alg1CounterexampleStDAG alg1Layer alg1Edge_layer,
    by decide, hmem_lit, hX_fhsp, hX_ssp, hX_not_msp, hX_not_rep⟩

end Papers.arxiv_2603_26538
