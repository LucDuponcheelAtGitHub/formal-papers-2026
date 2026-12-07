module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import Papers.arxiv_2603_00210.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Universal NP-Hardness of Clustering (Sections 3.3–3.5)

This module formalizes Sections 3.3, 3.4, and 3.5 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Reduction I (`κ`-COLORING `≤_p` UCP, Section 3.3)**:
  - `graphDist_isMetricInstanceOn` (`lem:coloring_metric`, `main.tex:452`): `{0, 1, 2}` graph
    distance is a metric.
  - `uConf`, `polyTimeVerifiable_uConf` (`main.tex:467`): fixed conflict utility `U_conf` and
    Assumption 3.2 verification.
  - `coloring_correspondence` (`lem:coloring_corr`, `main.tex:471`): cluster-color correspondence.
  - `polyTimeReducible_ChromaticNumber_ucpDecision_uConf`, `ucpDecision_uConf_npHard`
    (`thm:ucp_nphard_coloring`, `main.tex:485`).
- **Reduction II (X3C `≤_p` UCP via metric `k`-median, Section 3.4)**:
  - `polyTimeReducible_x3c_metricKMedian`, `metricKMedian_npHard`
    (`thm:metric_kmedian_x3c`, `main.tex:520`).
  - `uMed`, `polyTimeVerifiable_uMed` (`main.tex:530`): fixed `k`-median utility `U_med` and
    Assumption 3.2 verification.
  - `polyTimeReducible_metricKMedian_ucpDecision_uMed`, `polyTimeReducible_x3c_ucpDecision_uMed`,
    `ucpDecision_uMed_npHard` (`cor:ucp_nphard_x3c`, `main.tex:534`).
- **Unified Hardness and Algorithmic Consequences (Section 3.5)**:
  - `ucp_universal_npComplete` (`thm:ucp_npcomplete`, `main.tex:547`).
  - `global_optima_intractable_of_npHard`, `global_optima_intractable`
    (`cor:global_intractable`, `main.tex:557`).
  - `structural_necessity_of_heuristics`, `structural_necessity_of_heuristics_uConf_uMed`
    (`cor:heuristics`, `main.tex:562`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Polynomial-Time List Extrema and `{0, 1, 2}` Graph-Metric Realization -/

/-- Polynomial-time minimum of a nonempty rational list `l : List ℚ` (defaulting to `0` on `[]`). -/
def listMinRat (l : List ℚ) : ℚ :=
  (l.find? fun q ↦ l.all fun r ↦ decide (q ≤ r)).getD 0

/-- Polynomial-time maximum of a nonempty rational list `l : List ℚ` (defaulting to `0` on `[]`). -/
def listMaxRat (l : List ℚ) : ℚ :=
  (l.find? fun q ↦ l.all fun r ↦ decide (r ≤ q)).getD 0

@[fun_prop]
theorem computableInPolyTime_listMinRat :
    ComputableInPolyTime listMinRat (encList encRat) encRat := by
  unfold listMinRat
  refine optionGetDWithInput (findWithInput id' ?_) (const 0)
  exact allWithInput (fst _ _) (rat_le' ((snd _ _).comp (fst _ _)) (snd _ _))

@[fun_prop]
theorem computableInPolyTime_listMaxRat :
    ComputableInPolyTime listMaxRat (encList encRat) encRat := by
  unfold listMaxRat
  refine optionGetDWithInput (findWithInput id' ?_) (const 0)
  exact allWithInput (fst _ _) (rat_le' (snd _ _) ((snd _ _).comp (fst _ _)))

/-- `listMinRat (l.map f)` computes `s.inf' hs f` whenever `l` has the same elements as `s`. -/
theorem listMinRat_map_eq_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {l : List α} (hmem : ∀ x : α, x ∈ l ↔ x ∈ s) (f : α → ℚ) :
    listMinRat (l.map f) = s.inf' hs f := by
  obtain ⟨c₀, hc₀, hmin⟩ := exists_mem_eq_inf' hs f
  have hc₀_l : f c₀ ∈ l.map f := List.mem_map.mpr ⟨c₀, (hmem c₀).mpr hc₀, rfl⟩
  have hall_c₀ : ((l.map f).all fun r ↦ decide (f c₀ ≤ r)) = true := by
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    rw [decide_eq_true_eq, ← hmin]
    exact inf'_le f ((hmem z).mp hz)
  have hnone : ((l.map f).find? fun q ↦ (l.map f).all fun r ↦ decide (q ≤ r)) ≠ none := by
    intro hn
    have := (List.find?_eq_none.mp hn) (f c₀) hc₀_l
    exact absurd hall_c₀ this
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hnone
  have hq_mem : q ∈ l.map f := List.mem_of_find?_eq_some hq
  have hq_all : ((l.map f).all fun r ↦ decide (q ≤ r)) = true :=
    (List.find?_eq_some_iff_append.mp hq).1
  rw [List.all_eq_true] at hq_all
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq_mem
  have hle1 : s.inf' hs f ≤ f z := inf'_le f ((hmem z).mp hz)
  have hle2 : f z ≤ s.inf' hs f := by
    rw [hmin]
    exact of_decide_eq_true (hq_all (f c₀) hc₀_l)
  unfold listMinRat
  rw [hq, Option.getD_some]
  exact le_antisymm hle2 hle1

/-- `listMaxRat (l.map f)` computes `s.sup' hs f` whenever `l` has the same elements as `s`. -/
theorem listMaxRat_map_eq_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {l : List α} (hmem : ∀ x : α, x ∈ l ↔ x ∈ s) (f : α → ℚ) :
    listMaxRat (l.map f) = s.sup' hs f := by
  obtain ⟨c₀, hc₀, hmax⟩ := exists_mem_eq_sup' hs f
  have hc₀_l : f c₀ ∈ l.map f := List.mem_map.mpr ⟨c₀, (hmem c₀).mpr hc₀, rfl⟩
  have hall_c₀ : ((l.map f).all fun r ↦ decide (r ≤ f c₀)) = true := by
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    rw [decide_eq_true_eq, ← hmax]
    exact le_sup' f ((hmem z).mp hz)
  have hnone : ((l.map f).find? fun q ↦ (l.map f).all fun r ↦ decide (r ≤ q)) ≠ none := by
    intro hn
    have := (List.find?_eq_none.mp hn) (f c₀) hc₀_l
    exact absurd hall_c₀ this
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hnone
  have hq_mem : q ∈ l.map f := List.mem_of_find?_eq_some hq
  have hq_all : ((l.map f).all fun r ↦ decide (r ≤ q)) = true :=
    (List.find?_eq_some_iff_append.mp hq).1
  rw [List.all_eq_true] at hq_all
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq_mem
  have hle1 : f z ≤ s.sup' hs f := le_sup' f ((hmem z).mp hz)
  have hle2 : s.sup' hs f ≤ f z := by
    rw [hmax]
    exact of_decide_eq_true (hq_all (f c₀) hc₀_l)
  unfold listMaxRat
  rw [hq, Option.getD_some]
  exact le_antisymm hle1 hle2

private lemma sum_map_range_rat (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- **Lemma 3.8 (`lem:coloring_metric`, `main.tex:452`) — Metric Realizability**:
for every simple graph `G` on `V`, the `{0, 1, 2}` adjacency distance `graphDist G` is a metric
instance. -/
theorem graphDist_isMetricInstanceOn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMetricInstanceOn (graphDist (R := ℚ) G) :=
  ⟨graphDist_nonneg G, graphDist_eq_zero_iff G, graphDist_symm G, graphDist_triangle G⟩

/-- Explicit `{0, 1, 2}` distance matrix of a `Cslib.Complexity.Graph` over its deduplicated
declared vertex list `V = distinctNatList G.vertices`. -/
def graphMetricMatrix (G : Graph) : List (List ℚ) :=
  let V := distinctNatList G.vertices
  (List.range V.length).map fun i ↦
    (List.range V.length).map fun j ↦
      if decide (i = j) then (0 : ℚ)
      else if G.adjBool (V.getD i 0) (V.getD j 0) then 1
      else 2

@[fun_prop]
theorem computableInPolyTime_graphMetricMatrix :
    ComputableInPolyTime graphMetricMatrix encGraph (encList (encList encRat)) := by
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV : ComputableInPolyTime (fun G : Graph ↦ distinctNatList G.vertices)
      encGraph (encList encNat) :=
    computableInPolyTime_distinctNatList.comp hverts
  have hn : ComputableInPolyTime (fun G : Graph ↦ (distinctNatList G.vertices).length)
      encGraph encUnary :=
    (length_list encNat).comp hV
  unfold graphMetricMatrix
  refine mapWithInput (ComputableInPolyTime.range.comp hn) ?_
  refine mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encGraph encUnary) encUnary) encGraph := (fst _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := snd _ _
  have hVq := hV.comp hG
  exact ite' (decide_eq' hi hj) (const 0)
    (ite' (Graph.computableInPolyTime_adjBool_comp hG
      (listGetDWithInput hVq hi 0) (listGetDWithInput hVq hj 0))
      (const 1) (const 2))

/-- Equivalence between `Fin (distinctNatList G.vertices).length` and `{v // v ∈ G.vertices}`. -/
def graphVertexEquiv (G : Graph) :
    Fin (distinctNatList G.vertices).length ≃ {v // v ∈ G.vertices} :=
  ((nodup_distinctNatList G.vertices).getEquiv _).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_distinctNatList)

theorem graphVertexEquiv_val (G : Graph) (i : Fin (distinctNatList G.vertices).length) :
    ((graphVertexEquiv G i : {v // v ∈ G.vertices}) : ℕ) =
      (distinctNatList G.vertices).getD i.1 0 := by
  change (distinctNatList G.vertices)[i.1] = (distinctNatList G.vertices).getD i.1 0
  exact (List.getD_eq_getElem (distinctNatList G.vertices) 0 i.2).symm

/-- Entry `(i, j)` of `graphMetricMatrix G` equals `graphDist G.induced` under `graphVertexEquiv G`.
-/
theorem distEntry_graphMetricMatrix (G : Graph)
    (i j : Fin (distinctNatList G.vertices).length) :
    distEntry (graphMetricMatrix G) i.1 j.1 =
      graphDist (R := ℚ) G.induced (graphVertexEquiv G i) (graphVertexEquiv G j) := by
  unfold graphMetricMatrix
  rw [distEntry_eq_getD, graphDist_eq_ite]
  dsimp only []
  have hrow :
      ((List.range (distinctNatList G.vertices).length).map fun k ↦
        (List.range (distinctNatList G.vertices).length).map fun l ↦
          if decide (k = l) then (0 : ℚ)
          else if G.adjBool ((distinctNatList G.vertices).getD k 0)
              ((distinctNatList G.vertices).getD l 0) then 1
          else 2).getD i.1 [] =
      (List.range (distinctNatList G.vertices).length).map fun l ↦
        if decide (i.1 = l) then (0 : ℚ)
        else if G.adjBool ((distinctNatList G.vertices).getD i.1 0)
            ((distinctNatList G.vertices).getD l 0) then 1
        else 2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
    rfl
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
    Option.map_some, Option.getD_some]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have heq_v : graphVertexEquiv G i ≠ graphVertexEquiv G j :=
      fun h ↦ hij ((graphVertexEquiv G).injective h)
    have hadj_iff :
        G.adjBool ((distinctNatList G.vertices).getD i.1 0)
          ((distinctNatList G.vertices).getD j.1 0) = true ↔
        G.induced.Adj (graphVertexEquiv G i) (graphVertexEquiv G j) := by
      rw [Graph.adjBool_eq_true_iff, ← graphVertexEquiv_val G i, ← graphVertexEquiv_val G j]
      rfl
    simp only [decide_eq_false hij_val, Bool.false_eq_true, ↓reduceIte, heq_v]
    by_cases hadj : G.induced.Adj (graphVertexEquiv G i) (graphVertexEquiv G j)
    · rw [hadj_iff.mpr hadj]
      simp only [hadj, reduceIte]
    · have hfalse : G.adjBool ((distinctNatList G.vertices).getD i.1 0)
          ((distinctNatList G.vertices).getD j.1 0) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hadj (hadj_iff.mp ht)
      rw [hfalse]
      split_ifs with h1 h2 <;> simp_all

/-- `graphMetricMatrix G` always satisfies `IsMetricMatrix`. -/
theorem isMetricMatrix_graphMetricMatrix (G : Graph) :
    IsMetricMatrix (distinctNatList G.vertices).length (graphMetricMatrix G) := by
  have hm := graphDist_isMetricInstanceOn G.induced
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · rw [distEntry_graphMetricMatrix]; exact hm.1 _ _
  · rw [distEntry_graphMetricMatrix, hm.2.1]; exact (graphVertexEquiv G).injective.eq_iff
  · rw [distEntry_graphMetricMatrix, distEntry_graphMetricMatrix]; exact hm.2.2.1 _ _
  · rw [distEntry_graphMetricMatrix, distEntry_graphMetricMatrix, distEntry_graphMetricMatrix]
    exact hm.2.2.2 _ _ _

/-- Transport of `Finpartition`s across an equivalence `e : V₁ ≃ V₂`. -/
def finpartitionEquiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (P : Finpartition (univ : Finset V₁)) : Finpartition (univ : Finset V₂) where
  parts := P.parts.image fun C ↦ C.map e.toEmbedding
  supIndep := by
    apply Set.PairwiseDisjoint.supIndep
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    rcases hA with ⟨C₁, hC₁, rfl⟩
    rcases hB with ⟨C₂, hC₂, rfl⟩
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ hAB ?_
    obtain ⟨x₁, hx₁, rfl⟩ := mem_map.mp hy1
    obtain ⟨x₂, hx₂, hxEq⟩ := mem_map.mp hy2
    have hxx : x₁ = x₂ := e.toEmbedding.injective hxEq.symm
    subst hxx
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hC₁ hC₂ fun h ↦ hne (congrArg _ h)) hx₁ hx₂
  sup_parts := by
    ext y
    simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_map,
      Equiv.coe_toEmbedding, mem_univ, iff_true]
    have hx : e.symm y ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ _
    rw [sup_eq_biUnion, mem_biUnion] at hx
    rcases hx with ⟨C, hC, hxC⟩
    exact ⟨C, hC, e.symm y, hxC, e.apply_symm_apply y⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, map_eq_empty]
    rintro ⟨C, hC, rfl⟩
    exact P.bot_notMem hC

theorem finpartitionEquiv_mem_kPartitions {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) {k : ℕ} {P : Finpartition (univ : Finset V₁)}
    (hP : P ∈ kPartitions V₁ k) :
    finpartitionEquiv e P ∈ kPartitions V₂ k := by
  rw [mem_kPartitions_iff] at hP ⊢
  dsimp [finpartitionEquiv]
  have hinj : Function.Injective (fun C : Finset V₁ ↦ C.map e.toEmbedding) := by
    intro C₁ C₂ h
    dsimp only at h
    ext x
    exact ⟨fun hx ↦ by
      have hm : e x ∈ C₂.map e.toEmbedding := by rw [← h]; exact mem_map_of_mem e.toEmbedding hx
      simpa using hm,
      fun hx ↦ by
        have hm : e x ∈ C₁.map e.toEmbedding := by rw [h]; exact mem_map_of_mem e.toEmbedding hx
        simpa using hm⟩
  rw [card_image_of_injective _ hinj, hP]

theorem conflictPairs_map_equiv {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (d₂ : V₂ → V₂ → ℚ) (C : Finset V₁) :
    conflictPairs (fun x y ↦ d₂ (e x) (e y)) C = conflictPairs d₂ (C.map e.toEmbedding) := by
  rw [conflictPairs_eq_card_filter, conflictPairs_eq_card_filter]
  refine Finset.card_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_
  · intro s hs
    rcases (@Finset.mem_filter _ _ _ _).mp hs with ⟨hs2, u, hus, v, hvs, huv, hd⟩
    rcases mem_powersetCard.mp hs2 with ⟨hsC, hscard⟩
    refine (@Finset.mem_filter _ _ _ _).mpr
      ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr hsC, (card_map _).trans hscard⟩,
        e u, mem_map_of_mem _ hus, e v, mem_map_of_mem _ hvs, e.injective.ne huv, hd⟩
  · intro s₁ _ s₂ _ hEq
    ext x
    exact ⟨fun hx ↦ by
      have hm : e x ∈ s₂.map e.toEmbedding := by rw [← hEq]; exact mem_map_of_mem e.toEmbedding hx
      simpa using hm,
      fun hx ↦ by
        have hm : e x ∈ s₁.map e.toEmbedding := by rw [hEq]; exact mem_map_of_mem e.toEmbedding hx
        simpa using hm⟩
  · intro t ht
    rcases (@Finset.mem_filter _ _ _ _).mp ht with ⟨ht2, u₂, hu₂, v₂, hv₂, huv₂, hd₂⟩
    rcases mem_powersetCard.mp ht2 with ⟨htC, htcard⟩
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · refine (@Finset.mem_filter _ _ _ _).mpr
        ⟨mem_powersetCard.mpr ⟨?_, (card_map _).trans htcard⟩, e.symm u₂, mem_map_of_mem _ hu₂,
          e.symm v₂, mem_map_of_mem _ hv₂, e.symm.injective.ne huv₂, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := mem_map.mp (htC hy)
        simpa using hz
      · simpa using hd₂
    · ext y
      simp only [mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
        have hxz : x = e.symm z := hzx.symm
        subst hxz
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

theorem conflictUtility_finpartitionEquiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (d₂ : V₂ → V₂ → ℚ)
    (P : Finpartition (univ : Finset V₁)) :
    conflictUtility (finpartitionEquiv e P) d₂ =
      conflictUtility P (fun x y ↦ d₂ (e x) (e y)) := by
  rw [conflictUtility_eq_neg_sum, conflictUtility_eq_neg_sum]
  unfold finpartitionEquiv
  have hinj : Function.Injective (fun C : Finset V₁ ↦ C.map e.toEmbedding) := by
    intro C₁ C₂ h
    dsimp only at h
    ext x
    exact ⟨fun hx ↦ by
      have hm : e x ∈ C₂.map e.toEmbedding := by rw [← h]; exact mem_map_of_mem e.toEmbedding hx
      simpa using hm,
      fun hx ↦ by
        have hm : e x ∈ C₁.map e.toEmbedding := by rw [h]; exact mem_map_of_mem e.toEmbedding hx
        simpa using hm⟩
  rw [sum_image fun C₁ _ C₂ _ h ↦ hinj h]
  congr 2
  exact sum_congr rfl fun C _ ↦ (conflictPairs_map_equiv e d₂ C).symm

/-! ### 2. Reduction I: `κ`-COLORING `≤_p` UCP (`main.tex:432–495`) -/

/-- Fixed conflict utility `U_conf(Π; d) = - ∑_{C ∈ Π} |{{i, j} ⊆ C : d(i, j) = 1}|`
(`main.tex:467`). -/
def uConf : PartitionUtilityFamily :=
  fun P d ↦ (conflictUtility P d : ℚ)

private def uConfEvalCode (p : UCPInput × List ℕ) : ℚ :=
  let n := p.1.n
  let dist := p.1.dist
  let assign := p.2
  (((List.range n).map fun u ↦
    ((List.range n).map fun v ↦
      if decide (u < v) && decide (assign.getD u 0 = assign.getD v 0) &&
          (decide (distEntry dist u v = 1) || decide (distEntry dist v u = 1))
        then (-1 : ℚ) else 0).sum).sum)

private lemma conflictPairs_eq_ordered_sum {V : Type*} [LinearOrder V]
    (d : V → V → ℚ) (C : Finset V) :
    (conflictPairs d C : ℚ) =
      ∑ u ∈ C, ∑ v ∈ C,
        if u < v ∧ (d u v = 1 ∨ d v u = 1) then (1 : ℚ) else 0 := by
  let S_ord : Finset (V × V) :=
    (C ×ˢ C).filter fun q ↦ q.1 < q.2 ∧ (d q.1 q.2 = 1 ∨ d q.2 q.1 = 1)
  have hcard_eq : conflictPairs d C = S_ord.card := by
    rw [conflictPairs_eq_card_filter]
    refine Finset.card_bij (fun e he ↦ ?_) ?_ ?_ ?_
    · have hne : e.Nonempty := card_pos.mp (by
        have := (mem_powersetCard.mp (mem_filter.mp he).1).2; omega)
      exact (e.min' hne, e.max' hne)
    · intro e he
      rcases mem_filter.mp he with ⟨he2, u, hue, v, hve, huv, hd⟩
      rcases mem_powersetCard.mp he2 with ⟨heC, hecard⟩
      have hne : e.Nonempty := ⟨u, hue⟩
      set a := e.min' hne
      set b := e.max' hne
      have haC : a ∈ C := heC (min'_mem e hne)
      have hbC : b ∈ C := heC (max'_mem e hne)
      have hab_lt : a < b := by
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact (min'_le e u hue).trans_lt (hlt.trans_le (le_max' e v hve))
        · exact (huv rfl).elim
        · exact (min'_le e v hve).trans_lt (hgt.trans_le (le_max' e u hue))
      have he_eq : e = {a, b} :=
        (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨min'_mem e hne, singleton_subset_iff.mpr (max'_mem e hne)⟩)
          (by rw [hecard, card_pair hab_lt.ne])).symm
      rw [he_eq] at hue hve
      simp only [mem_insert, mem_singleton] at hue hve
      have hd_ab : d a b = 1 ∨ d b a = 1 := by
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact (huv rfl).elim
        · exact Or.inl hd
        · exact Or.inr hd
        · exact (huv rfl).elim
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haC, hbC⟩, hab_lt, hd_ab⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have hc₁ := (mem_powersetCard.mp (mem_filter.mp he₁).1).2
      have hc₂ := (mem_powersetCard.mp (mem_filter.mp he₂).1).2
      have hne₁ : e₁.Nonempty := card_pos.mp (by omega)
      have hne₂ : e₂.Nonempty := card_pos.mp (by omega)
      have ha : e₁.min' hne₁ = e₂.min' hne₂ := (Prod.mk.inj hEq).1
      have hb : e₁.max' hne₁ = e₂.max' hne₂ := (Prod.mk.inj hEq).2
      have hlt₁ : e₁.min' hne₁ < e₁.max' hne₁ := by
        by_contra hge
        have heq_mm : e₁.min' hne₁ = e₁.max' hne₁ :=
          le_antisymm (min'_le _ _ (max'_mem _ _)) (le_of_not_gt hge)
        have hsub : e₁ ⊆ {e₁.min' hne₁} := fun z hz ↦
          mem_singleton.mpr (le_antisymm ((le_max' _ _ hz).trans_eq heq_mm.symm) (min'_le _ _ hz))
        have := card_le_card hsub
        rw [hc₁, card_singleton] at this
        omega
      have he₁_pair : e₁ = {e₁.min' hne₁, e₁.max' hne₁} :=
        (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨min'_mem _ _, singleton_subset_iff.mpr (max'_mem _ _)⟩)
          (by rw [hc₁, card_pair hlt₁.ne])).symm
      have hlt₂ : e₂.min' hne₂ < e₂.max' hne₂ := by rwa [← ha, ← hb]
      have he₂_pair : e₂ = {e₂.min' hne₂, e₂.max' hne₂} :=
        (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨min'_mem _ _, singleton_subset_iff.mpr (max'_mem _ _)⟩)
          (by rw [hc₂, card_pair hlt₂.ne])).symm
      rw [he₁_pair, he₂_pair, ha, hb]
    · intro q hq
      rcases q with ⟨a, b⟩
      simp only [S_ord, mem_filter, mem_product] at hq
      rcases hq with ⟨⟨haC, hbC⟩, hab, hd_ab⟩
      refine ⟨{a, b}, ?_, ?_⟩
      · refine mem_filter.mpr
          ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hbC⟩, card_pair hab.ne⟩, ?_⟩
        rcases hd_ab with h1 | h2
        · exact ⟨a, mem_insert_self a {b}, b, mem_insert_of_mem (mem_singleton_self b), hab.ne, h1⟩
        · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), a, mem_insert_self a {b},
            hab.ne.symm, h2⟩
      · have hne : ({a, b} : Finset V).Nonempty := insert_nonempty a {b}
        have hmin : ({a, b} : Finset V).min' hne = a :=
          le_antisymm (min'_le _ a (mem_insert_self a {b}))
            (le_min' _ _ _ fun z hz ↦ by
              rcases mem_insert.mp hz with rfl | hzb
              · exact le_rfl
              · rw [mem_singleton.mp hzb]; exact hab.le)
        have hmax : ({a, b} : Finset V).max' hne = b :=
          le_antisymm (max'_le _ _ _ fun z hz ↦ by
              rcases mem_insert.mp hz with rfl | hzb
              · exact hab.le
              · rw [mem_singleton.mp hzb])
            (le_max' _ b (mem_insert_of_mem (mem_singleton_self b)))
        exact Prod.ext hmin hmax
  rw [hcard_eq]
  have hsum_prod : (S_ord.card : ℚ) =
      ∑ q ∈ C ×ˢ C, if q.1 < q.2 ∧ (d q.1 q.2 = 1 ∨ d q.2 q.1 = 1) then (1 : ℚ) else 0 := by
    rw [← sum_filter]
    simp [S_ord]
  rw [hsum_prod, sum_product]

/-- `uConf` satisfies Assumption 3.2 (`PolyTimeVerifiable uConf`, `main.tex:469`). -/
theorem polyTimeVerifiable_uConf : PolyTimeVerifiable uConf := by
  let E := encPair encUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
  have hn : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.n) E encUnary :=
    encUCPInput_n_polyTime hx
  have hdist : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.dist)
      E (encList (encList encRat)) := encUCPInput_dist_polyTime hx
  have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) := snd _ _
  have hpoly : ComputableInPolyTime uConfEvalCode E encRat := by
    unfold uConfEvalCode
    refine computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hn) ?_)
    refine computableInPolyTime_rat_listSum'
      (mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_)
    let E₂ := encPair (encPair E encUnary) encUnary
    have hp₀ : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.1) E₂ E :=
      (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.2) E₂ encUnary :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.2) E₂ encUnary :=
      snd _ _
    have hlt := binary_lt' (unary_to_binary.comp hu) (unary_to_binary.comp hv)
    have hsame := decide_eq'
      (listGetDWithInput (hasg.comp hp₀) hu 0)
      (listGetDWithInput (hasg.comp hp₀) hv 0)
    have hd1 := rat_eq' (computableInPolyTime_distEntry_unary (hdist.comp hp₀) hu hv) (const 1)
    have hd2 := rat_eq' (computableInPolyTime_distEntry_unary (hdist.comp hp₀) hv hu) (const 1)
    exact ite' (bool_and' (bool_and' hlt hsame) (bool_or' hd1 hd2)) (const (-1)) (const 0)
  refine ⟨uConfEvalCode, hpoly, fun x assign h ↦ ?_⟩
  set P := partitionOfAssign h
  unfold uConfEvalCode uConf
  dsimp only
  rw [conflictUtility_eq_neg_sum, sum_map_range_rat, ← Fin.sum_univ_eq_sum_range]
  have dinner : ∀ u : Fin x.n,
      ((List.range x.n).map fun v ↦
        if decide (u.1 < v) && decide (assign.getD u.1 0 = assign.getD v 0) &&
            (decide (distEntry x.dist u.1 v = 1) || decide (distEntry x.dist v u.1 = 1))
          then (-1 : ℚ) else 0).sum =
      ∑ v : Fin x.n,
        if u.1 < v.1 ∧ assign.getD u.1 0 = assign.getD v.1 0 ∧
            (ucpDist x u v = 1 ∨ ucpDist x v u = 1)
          then (-1 : ℚ) else 0 := by
    intro u
    rw [sum_map_range_rat, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hcond : u.1 < v.1 ∧ assign.getD u.1 0 = assign.getD v.1 0 ∧
        (ucpDist x u v = 1 ∨ ucpDist x v u = 1)
    · have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = assign.getD v.1 0) &&
          (decide (distEntry x.dist u.1 v.1 = 1) ||
            decide (distEntry x.dist v.1 u.1 = 1))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
      rw [hb]
      simp only [hcond]
      norm_num
    · have hb : (decide (u.1 < v.1) && decide (assign.getD u.1 0 = assign.getD v.1 0) &&
          (decide (distEntry x.dist u.1 v.1 = 1) ||
            decide (distEntry x.dist v.1 u.1 = 1))) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
        exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
      rw [hb]
      simp only [hcond, Bool.false_eq_true]
  rw [sum_congr rfl fun u _ ↦ dinner u]
  have hpart_u : ∀ u : Fin x.n, ∀ v : Fin x.n,
      (assign.getD u.1 0 = assign.getD v.1 0) ↔ ∃ C ∈ P.parts, u ∈ C ∧ v ∈ C := by
    intro u v
    constructor
    · intro heq
      refine ⟨univ.filter fun j : Fin x.n ↦ assign.getD j.1 0 = assign.getD v.1 0, ?_,
        mem_filter.mpr ⟨mem_univ u, heq⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
      simp only [P, partitionOfAssign_parts]
      exact mem_image.mpr ⟨assign.getD v.1 0, mem_range.mpr (h.2.2.2.1 v.1 v.2), rfl⟩
    · rintro ⟨C, hCP, huC, hvC⟩
      simp only [P, partitionOfAssign_parts] at hCP
      obtain ⟨a, _, rfl⟩ := mem_image.mp hCP
      exact (mem_filter.mp huC).2.trans (mem_filter.mp hvC).2.symm
  rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sum, ← sum_neg_distrib]
  rw [sum_parts P]
  refine sum_congr rfl fun C hCP ↦ ?_
  rw [conflictPairs_eq_ordered_sum (ucpDist x) C, ← sum_neg_distrib]
  refine sum_congr rfl fun u huC ↦ ?_
  rw [← sum_neg_distrib, sum_parts P]
  have hother : ∀ D ∈ P.parts, D ≠ C →
      ∑ v ∈ D, (if u.1 < v.1 ∧ assign.getD u.1 0 = assign.getD v.1 0 ∧
          (ucpDist x u v = 1 ∨ ucpDist x v u = 1) then (-1 : ℚ) else 0) = 0 := by
    intro D hDP hDC
    refine sum_eq_zero fun v hvD ↦ ?_
    split_ifs with hcond
    · exfalso
      obtain ⟨_, hsame, _⟩ := hcond
      obtain ⟨B, hBP, huB, hvB⟩ := (hpart_u u v).mp hsame
      have hBC : B = C := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint hBP hCP hne) huB huC
      have hBD : B = D := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint hBP hDP hne) hvB hvD
      exact hDC (hBD.symm.trans hBC)
    · rfl
  rw [← add_sum_erase _ _ hCP, sum_eq_zero fun D hD ↦
    hother D (mem_erase.mp hD).2 (mem_erase.mp hD).1, add_zero]
  refine sum_congr rfl fun v hvC ↦ ?_
  have hsame : assign.getD u.1 0 = assign.getD v.1 0 := (hpart_u u v).mpr ⟨C, hCP, huC, hvC⟩
  by_cases hcond : u < v ∧ (ucpDist x u v = 1 ∨ ucpDist x v u = 1)
  · have hcond' : u.1 < v.1 ∧ assign.getD u.1 0 = assign.getD v.1 0 ∧
        (ucpDist x u v = 1 ∨ ucpDist x v u = 1) := ⟨hcond.1, hsame, hcond.2⟩
    simp only [hcond, hcond']
    norm_num
  · have hcond' : ¬(u.1 < v.1 ∧ assign.getD u.1 0 = assign.getD v.1 0 ∧
        (ucpDist x u v = 1 ∨ ucpDist x v u = 1)) := fun h' ↦ hcond ⟨h'.1, h'.2.2⟩
    simp only [hcond, hcond']
    norm_num

/-- **Lemma 3.9 (`lem:coloring_corr`, `main.tex:471`) — Cluster–Color Correspondence**:
for `k ≤ Fintype.card V`, a simple graph `G` is `k`-colorable if and only if there exists a
`k`-partition `Π` of `V` with `0 ≤ conflictUtility Π (graphDist G)`. -/
theorem coloring_correspondence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.Colorable k ↔
      ∃ P ∈ kPartitions V k, (0 : ℚ) ≤ (conflictUtility P (graphDist (R := ℚ) G) : ℚ) := by
  rw [colorable_iff_exists_kPartition_conflictUtility_nonneg (R := ℚ) G hk]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  exact_mod_cast Iff.rfl

private def ucpYesConf : UCPInput := ⟨1, [[0]], 1, 0⟩

private def ucpNoConf : UCPInput := ⟨2, [[0, 1], [1, 0]], 1, 0⟩

private lemma isMetricMatrix_one_zero : IsMetricMatrix 1 [[0]] := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim l 0]; simp

private lemma ucpYesConf_mem : ucpYesConf ∈ UCPDecision uConf := by
  unfold ucpYesConf
  rw [mem_ucpDecision_iff]
  dsimp only
  obtain ⟨P, hP⟩ := (nonempty_kPartitions_iff (V := Fin 1) (k := 1)).mpr
    (Or.inr ⟨by decide, by decide⟩)
  refine ⟨isMetricMatrix_one_zero, by decide, by decide, P, hP, ?_⟩
  have h0 : ∑ C ∈ P.parts, conflictPairs (ucpDist ⟨1, [[0]], 1, 0⟩) C = 0 := by
    refine sum_eq_zero fun C _ ↦ (conflictPairs_eq_zero_iff _ _).mpr fun u _ v _ huv _ ↦ ?_
    exact (huv (Subsingleton.elim u v)).elim
  unfold uConf
  rw [conflictUtility_eq_neg_sum, h0]
  norm_num

private lemma ucpNoConf_notMem : ucpNoConf ∉ UCPDecision uConf := by
  unfold ucpNoConf
  rw [mem_ucpDecision_iff]
  dsimp only
  rintro ⟨_, _, _, P, hPk, hge⟩
  have hcard1 : P.parts.card = 1 := mem_kPartitions_iff.mp hPk
  obtain ⟨C, hC_eq⟩ := card_eq_one.mp hcard1
  have hCuniv : C = univ := by
    have hsup := P.sup_parts
    rw [hC_eq, sup_singleton, id_eq] at hsup
    exact hsup
  have hpair : (conflictPairs (ucpDist ⟨2, [[0, 1], [1, 0]], 1, 0⟩) univ : ℚ) = 1 := by
    rw [conflictPairs_eq_ordered_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ucpDist_eq_distEntry]
  have hval : uConf P (ucpDist ⟨2, [[0, 1], [1, 0]], 1, 0⟩) = -1 := by
    unfold uConf
    rw [conflictUtility_eq_neg_sum, hC_eq, sum_singleton, hCuniv]
    push_cast
    rw [hpair]
  rw [hval] at hge
  norm_num at hge

/-- Polynomial-time reduction from `Cslib.Complexity.ChromaticNumber` to `UCPDecision uConf`
(`main.tex:491`). -/
def fromChromaticNumber (x : ChromaticNumberInstance) : UCPInput :=
  let n := (distinctNatList x.graph.vertices).length
  if decide (n = 0) then ucpYesConf
  else if decide (x.colors = 0) then ucpNoConf
  else if decide (n < x.colors) then ucpYesConf
  else ⟨n, graphMetricMatrix x.graph, x.colors, 0⟩

theorem computableInPolyTime_fromChromaticNumber :
    ComputableInPolyTime fromChromaticNumber encChromaticNumber encUCPInput := by
  have hG : ComputableInPolyTime ChromaticNumberInstance.graph encChromaticNumber encGraph :=
    by fun_prop
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hk : ComputableInPolyTime ChromaticNumberInstance.colors encChromaticNumber encNat :=
    by fun_prop
  have hV : ComputableInPolyTime
      (fun x : ChromaticNumberInstance ↦ distinctNatList x.graph.vertices)
      encChromaticNumber (encList encNat) :=
    computableInPolyTime_distinctNatList.comp (hverts.comp hG)
  have hn : ComputableInPolyTime
      (fun x : ChromaticNumberInstance ↦ (distinctNatList x.graph.vertices).length)
      encChromaticNumber encUnary :=
    (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn
  unfold fromChromaticNumber
  exact ite' (decide_eq' hn (const 0)) (const ucpYesConf)
    (ite' (decide_eq' hk (const 0)) (const ucpNoConf)
      (ite' (binary_lt' hn_bin hk) (const ucpYesConf)
        (encUCPInput_mk_polyTime hn (computableInPolyTime_graphMetricMatrix.comp hG) hk
          (const 0))))

/-- **Theorem 3.10 (`thm:ucp_nphard_coloring`, `main.tex:485`) — Polynomial-Time Reduction from
`κ`-COLORING to `UCPDecision uConf`**. -/
theorem polyTimeReducible_ChromaticNumber_ucpDecision_uConf :
    PolyTimeReducible encChromaticNumber encUCPInput ChromaticNumber (UCPDecision uConf) := by
  refine ⟨fromChromaticNumber, computableInPolyTime_fromChromaticNumber, fun x ↦ ?_⟩
  rcases x with ⟨G, k⟩
  change G.induced.Colorable k ↔ fromChromaticNumber ⟨G, k⟩ ∈ UCPDecision uConf
  set n := (distinctNatList G.vertices).length
  have hcard_V : Fintype.card {v // v ∈ G.vertices} = n :=
    Fintype.card_congr (graphVertexEquiv G).symm |>.trans (Fintype.card_fin n)
  unfold fromChromaticNumber
  dsimp only
  by_cases hn0 : n = 0
  · simp only [show (distinctNatList G.vertices).length = 0 from hn0, decide_true, ↓reduceIte]
    have hempty : IsEmpty {v // v ∈ G.vertices} :=
      Fintype.card_eq_zero_iff.mp (hcard_V.trans hn0)
    have hcol : G.induced.Colorable k :=
      ⟨SimpleGraph.Coloring.mk (fun v ↦ isEmptyElim v) fun {v _} _ ↦ isEmptyElim v⟩
    exact ⟨fun _ ↦ ucpYesConf_mem, fun _ ↦ hcol⟩
  · simp only [show ¬(distinctNatList G.vertices).length = 0 from hn0, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [decide_true, ↓reduceIte]
      have hne_V : Nonempty {v // v ∈ G.vertices} :=
        Fintype.card_pos_iff.mp (by omega)
      have hnot_col : ¬G.induced.Colorable 0 := by
        rintro ⟨c⟩
        exact Fin.elim0 (c (Classical.arbitrary _))
      exact ⟨fun h ↦ (hnot_col h).elim, fun h ↦ (ucpNoConf_notMem h).elim⟩
    · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : n < k
      · simp only [show (distinctNatList G.vertices).length < k from hgt, decide_true, ↓reduceIte]
        have hcol : G.induced.Colorable k := by
          refine ⟨SimpleGraph.Coloring.mk
            (fun v ↦ ⟨((graphVertexEquiv G).symm v).1,
              ((graphVertexEquiv G).symm v).2.trans hgt⟩) ?_⟩
          intro u v hadj heq
          exact hadj.ne ((graphVertexEquiv G).symm.injective (Fin.ext (Fin.mk.inj heq)))
        exact ⟨fun _ ↦ ucpYesConf_mem, fun _ ↦ hcol⟩
      · simp only [show ¬(distinctNatList G.vertices).length < k from hgt, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        have hk1 : 1 ≤ k := by omega
        have hkle : k ≤ n := by omega
        rw [coloring_correspondence G.induced (hcard_V ▸ hkle)]
        constructor
        · rintro ⟨P, hPk, hge⟩
          refine ⟨isMetricMatrix_graphMetricMatrix G, hk1, hkle,
            finpartitionEquiv (graphVertexEquiv G).symm P,
            finpartitionEquiv_mem_kPartitions (graphVertexEquiv G).symm hPk, ?_⟩
          dsimp [uConf]
          rw [conflictUtility_finpartitionEquiv]
          have hd_eq : (fun x y : {v // v ∈ G.vertices} ↦
              ucpDist ⟨n, graphMetricMatrix G, k, 0⟩
                ((graphVertexEquiv G).symm x) ((graphVertexEquiv G).symm y)) =
              graphDist (R := ℚ) G.induced := by
            funext x y
            rw [ucpDist_eq_distEntry, distEntry_graphMetricMatrix]
            simp
          rwa [hd_eq]
        · rintro ⟨_, _, _, P, hPk, hge⟩
          refine ⟨finpartitionEquiv (graphVertexEquiv G) P,
            finpartitionEquiv_mem_kPartitions (graphVertexEquiv G) hPk, ?_⟩
          rw [conflictUtility_finpartitionEquiv]
          have hd_eq : (fun i j : Fin n ↦
              graphDist (R := ℚ) G.induced (graphVertexEquiv G i) (graphVertexEquiv G j)) =
              ucpDist ⟨n, graphMetricMatrix G, k, 0⟩ := by
            funext i j
            exact (distEntry_graphMetricMatrix G i j).symm
          rwa [hd_eq]

/-- **Theorem 3.10 (`thm:ucp_nphard_coloring`, `main.tex:485`) — NP-Hardness via `κ`-COLORING**:
`UCPDecision` is `NP`-hard even when the utility is fixed to `uConf`. -/
theorem ucpDecision_uConf_npHard : NPHard encUCPInput (UCPDecision uConf) :=
  Cslib.Complexity.ChromaticNumber_npHard.trans polyTimeReducible_ChromaticNumber_ucpDecision_uConf

/-! ### 3. Reduction II: X3C `≤_p` UCP via Metric `k`-Median (`main.tex:497–543`) -/

/-- **Theorem 3.14 (`thm:metric_kmedian_x3c`, `main.tex:520`)**: polynomial-time reduction from
Exact Cover by 3-Sets (`ThreeExactCover`) to `MetricKMedian`. -/
public theorem polyTimeReducible_x3c_metricKMedian :
    PolyTimeReducible (encList (encList encNat)) encMetricKMedian ThreeExactCover MetricKMedian :=
  polyTimeReducible_ThreeExactCover_MetricKMedian

/-- **Theorem 3.14 (`thm:metric_kmedian_x3c`, `main.tex:520`)**: `MetricKMedian` is `NP`-hard. -/
public theorem metricKMedian_npHard : NPHard encMetricKMedian MetricKMedian :=
  MetricKMedian_npHard

/-- Fixed `k`-median utility `U_med(Π; d) := - Cost_med(Π; d)` (`main.tex:530`). -/
@[expose]
def uMed : PartitionUtilityFamily :=
  fun P d ↦ - kMedianCost d P

/-- Explicit negated-cost expression for `uMed`. -/
theorem uMed_eq_neg_kMedianCost {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (d : Fin n → Fin n → ℚ) : uMed P d = - kMedianCost d P := rfl

private def uMedCandCost (dist : List (List ℚ)) (assign : List ℕ) (n a c : ℕ) : ℚ :=
  ((List.range n).map fun i ↦
    if decide (assign.getD i 0 = a) then distEntry dist i c else 0).sum

private def uMedClusterCost (dist : List (List ℚ)) (assign : List ℕ) (n a : ℕ) : ℚ :=
  listMinRat (((List.range n).filter fun c ↦ decide (assign.getD c 0 = a)).map
    (uMedCandCost dist assign n a))

private def uMedEvalCode (p : UCPInput × List ℕ) : ℚ :=
  - (((List.range p.1.n).filter fun a ↦ decide (a < p.1.k)).map
      (uMedClusterCost p.1.dist p.2 p.1.n)).sum

/-- `uMed` satisfies Assumption 3.2 (`PolyTimeVerifiable uMed`, `main.tex:530`). -/
theorem polyTimeVerifiable_uMed : PolyTimeVerifiable uMed := by
  let E := encPair encUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
  have hn : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.n) E encUnary :=
    encUCPInput_n_polyTime hx
  have hk : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.k) E encNat :=
    encUCPInput_k_polyTime hx
  have hdist : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.dist)
      E (encList (encList encRat)) := encUCPInput_dist_polyTime hx
  have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) := snd _ _
  have hpoly : ComputableInPolyTime uMedEvalCode E encRat := by
    unfold uMedEvalCode uMedClusterCost uMedCandCost
    refine rat_neg' (computableInPolyTime_rat_listSum' ?_)
    have hclusters : ComputableInPolyTime
        (fun p : UCPInput × List ℕ ↦ (List.range p.1.n).filter fun a ↦ decide (a < p.1.k))
        E (encList encUnary) :=
      filterWithInput (ComputableInPolyTime.range.comp hn)
        (binary_lt' (unary_to_binary.comp (snd _ _)) (hk.comp (fst _ _)))
    refine mapWithInput hclusters ?_
    let E₁ := encPair E encUnary
    have hp₁ : ComputableInPolyTime (fun q : (UCPInput × List ℕ) × ℕ ↦ q.1) E₁ E := fst _ _
    have ha₁ : ComputableInPolyTime (fun q : (UCPInput × List ℕ) × ℕ ↦ q.2) E₁ encUnary := snd _ _
    have hcands : ComputableInPolyTime
        (fun q : (UCPInput × List ℕ) × ℕ ↦
          (List.range q.1.1.n).filter fun c ↦ decide (q.1.2.getD c 0 = q.2))
        E₁ (encList encUnary) :=
      filterWithInput (ComputableInPolyTime.range.comp (hn.comp hp₁))
        (decide_eq'
          (listGetDWithInput (hasg.comp (hp₁.comp (fst _ _))) (snd _ _) 0)
          (unary_to_binary.comp (ha₁.comp (fst _ _))))
    refine computableInPolyTime_listMinRat.comp (mapWithInput hcands ?_)
    let E₂ := encPair E₁ encUnary
    have hp₂ : ComputableInPolyTime (fun r : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ r.1.1) E₂ E :=
      hp₁.comp (fst _ _)
    have ha₂ : ComputableInPolyTime (fun r : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ r.1.2) E₂ encUnary :=
      ha₁.comp (fst _ _)
    have hc₂ : ComputableInPolyTime (fun r : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ r.2) E₂ encUnary :=
      snd _ _
    refine computableInPolyTime_rat_listSum'
      (mapWithInput (ComputableInPolyTime.range.comp (hn.comp hp₂)) ?_)
    let E₃ := encPair E₂ encUnary
    have hp₃ : ComputableInPolyTime (fun s : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1)
        E₃ E := hp₂.comp (fst _ _)
    have ha₃ : ComputableInPolyTime (fun s : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
        E₃ encUnary := ha₂.comp (fst _ _)
    have hc₃ : ComputableInPolyTime (fun s : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2)
        E₃ encUnary := hc₂.comp (fst _ _)
    have hi₃ : ComputableInPolyTime (fun s : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.2)
        E₃ encUnary := snd _ _
    exact ite'
      (decide_eq' (listGetDWithInput (hasg.comp hp₃) hi₃ 0) (unary_to_binary.comp ha₃))
      (computableInPolyTime_distEntry_unary (hdist.comp hp₃) hi₃ hc₃)
      (const 0)
  refine ⟨uMedEvalCode, hpoly, fun x assign h ↦ ?_⟩
  set P := partitionOfAssign h
  unfold uMedEvalCode uMedClusterCost uMedCandCost uMed
  dsimp only
  rw [kMedianCost_eq_sum_attach]
  congr 1
  have hrange_k : ((List.range x.n).filter fun a ↦ decide (a < x.k)) = List.range x.k := by
    have hkle : x.k ≤ x.n := h.2.1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkle
    rw [hd, List.range_add, List.filter_append]
    have h1 : ((List.range x.k).filter fun a ↦ decide (a < x.k)) = List.range x.k :=
      List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (List.mem_range.mp ha)
    have h2 : (((List.range d).map (x.k + ·)).filter fun a ↦ decide (a < x.k)) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        simp
    rw [h1, h2, List.append_nil]
  rw [hrange_k, sum_map_range_rat]
  let clusterOf (a : ℕ) : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = a
  have hne_cl : ∀ a < x.k, (clusterOf a).Nonempty := by
    intro a ha
    obtain ⟨i, hi, heq⟩ := h.2.2.2.2 a ha
    exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
  let gPart (C : Finset (Fin x.n)) : ℚ :=
    if hC : C.Nonempty then C.inf' hC (fun c ↦ ∑ i ∈ C, ucpDist x i c) else 0
  have hattach_eq : ∑ C ∈ P.parts.attach,
      C.1.inf' (P.nonempty_of_mem_parts C.2) (fun c ↦ ∑ i ∈ C.1, ucpDist x i c) =
      ∑ C ∈ P.parts, gPart C := by
    rw [← sum_attach P.parts gPart]
    refine sum_congr rfl fun C _ ↦ ?_
    simp [gPart, P.nonempty_of_mem_parts C.2]
  rw [hattach_eq]
  have hinj : Set.InjOn clusterOf (Finset.range x.k : Set ℕ) := by
    intro a₁ ha₁ a₂ _ hEq
    obtain ⟨i, hi, heq1⟩ := h.2.2.2.2 a₁ (Finset.mem_range.mp ha₁)
    have hm1 : (⟨i, hi⟩ : Fin x.n) ∈ clusterOf a₁ := mem_filter.mpr ⟨mem_univ _, heq1⟩
    have hm2 : (⟨i, hi⟩ : Fin x.n) ∈ clusterOf a₂ := by rw [← hEq]; exact hm1
    exact heq1.symm.trans (mem_filter.mp hm2).2
  change _ = ∑ C ∈ (Finset.range x.k).image clusterOf, gPart C
  rw [sum_image hinj]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha_lt : a < x.k := Finset.mem_range.mp ha
  dsimp only [gPart]
  simp only [hne_cl a ha_lt, ↓reduceDIte]
  let lFin : List (Fin x.n) := (List.finRange x.n).filter fun c ↦ decide (assign.getD c.1 0 = a)
  have hlFin_mem : ∀ c : Fin x.n, c ∈ lFin ↔ c ∈ clusterOf a := by
    intro c
    simp [lFin, clusterOf]
  have hlist_eq :
      (((List.range x.n).filter fun c ↦ decide (assign.getD c 0 = a)).map fun c ↦
        ((List.range x.n).map fun i ↦
          if decide (assign.getD i 0 = a) then distEntry x.dist i c else 0).sum) =
      lFin.map (fun c : Fin x.n ↦ ∑ i ∈ clusterOf a, ucpDist x i c) := by
    have hrange_fin : List.range x.n = (List.finRange x.n).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [hrange_fin, List.filter_map, List.map_map]
    dsimp only [lFin]
    refine List.map_congr_left fun c _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [← hrange_fin, sum_map_range_rat, ← Fin.sum_univ_eq_sum_range, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [ucpDist_eq_distEntry]
  rw [hlist_eq, listMinRat_map_eq_inf' (hne_cl a ha_lt) hlFin_mem]

private def ucpYesMed : UCPInput := ⟨1, [[0]], 1, 0⟩

private def ucpNoMed : UCPInput := ⟨1, [[0]], 1, 1⟩

private lemma ucpYesMed_mem : ucpYesMed ∈ UCPDecision uMed := by
  unfold ucpYesMed
  rw [mem_ucpDecision_iff]
  dsimp only
  obtain ⟨P, hP⟩ := (nonempty_kPartitions_iff (V := Fin 1) (k := 1)).mpr
    (Or.inr ⟨by decide, by decide⟩)
  refine ⟨isMetricMatrix_one_zero, by decide, by decide, P, hP, ?_⟩
  have h0 : kMedianCost (ucpDist ⟨1, [[0]], 1, 0⟩) P = 0 := by
    rw [kMedianCost_eq_sum_attach]
    refine sum_eq_zero fun C _ ↦ le_antisymm ?_ ?_
    · obtain ⟨c, hc⟩ := P.nonempty_of_mem_parts C.2
      refine (inf'_le (fun m ↦ ∑ i ∈ C.1, ucpDist ⟨1, [[0]], 1, 0⟩ i m) hc).trans ?_
      refine le_of_eq (sum_eq_zero fun i _ ↦ ?_)
      rw [Subsingleton.elim i 0, Subsingleton.elim c 0]
      simp [ucpDist_eq_distEntry]
    · rw [le_inf'_iff]
      intro c _
      exact sum_nonneg fun i _ ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim c 0]
        simp [ucpDist_eq_distEntry]
  unfold uMed
  rw [h0]
  norm_num

private lemma ucpNoMed_notMem : ucpNoMed ∉ UCPDecision uMed := by
  rintro ⟨hmet, _, _, P, _, hge⟩
  have hcost_nn : 0 ≤ kMedianCost (ucpDist ucpNoMed) P := by
    rw [kMedianCost_eq_sum_attach]
    refine sum_nonneg fun C _ ↦ ?_
    rw [le_inf'_iff]
    intro c _
    exact sum_nonneg fun i _ ↦ hmet.1 i c
  have : uMed P (ucpDist ucpNoMed) ≤ 0 := by
    unfold uMed; linarith
  have hT : (1 : ℚ) ≤ 0 := hge.trans this
  norm_num at hT

/-- Polynomial-time reduction `(V, d, k, B) ↦ (V, d, k, T = -B)` from `MetricKMedian` to
`UCPDecision uMed` (`main.tex:532`). -/
def fromMetricKMedian (x : MetricKMedianInstance) : UCPInput :=
  if !isMetricMatrixBool x.n x.dist then ucpNoMed
  else if decide (x.n = 0) then
    if decide (x.k = 0) && decide (0 ≤ x.bound) then ucpYesMed else ucpNoMed
  else if decide (1 ≤ x.k) && decide (x.k ≤ x.n) then
    ⟨x.n, x.dist, x.k, -x.bound⟩
  else ucpNoMed

theorem computableInPolyTime_fromMetricKMedian :
    ComputableInPolyTime fromMetricKMedian encMetricKMedian encUCPInput := by
  have hn : ComputableInPolyTime MetricKMedianInstance.n encMetricKMedian encUnary := by fun_prop
  have hn_bin := unary_to_binary.comp hn
  have hdist : ComputableInPolyTime MetricKMedianInstance.dist
      encMetricKMedian (encList (encList encRat)) := by fun_prop
  have hk : ComputableInPolyTime MetricKMedianInstance.k encMetricKMedian encNat := by fun_prop
  have hB : ComputableInPolyTime MetricKMedianInstance.bound encMetricKMedian encRat := by fun_prop
  have hmet := computableInPolyTime_isMetricMatrixBool.comp (hn.prod hdist)
  unfold fromMetricKMedian
  exact ite' (bool_not.comp hmet) (const ucpNoMed)
    (ite' (decide_eq' hn (const 0))
      (ite' (bool_and' (decide_eq' hk (const 0)) (rat_le' (const 0) hB))
        (const ucpYesMed) (const ucpNoMed))
      (ite' (bool_and' (binary_le' (const 1) hk) (binary_le' hk hn_bin))
        (encUCPInput_mk_polyTime hn hdist hk (rat_neg' hB))
        (const ucpNoMed)))

/-- **Corollary 3.15 (`cor:ucp_nphard_x3c`, `main.tex:534`)**: `MetricKMedian` reduces in
polynomial time to `UCPDecision uMed`. -/
theorem polyTimeReducible_metricKMedian_ucpDecision_uMed :
    PolyTimeReducible encMetricKMedian encUCPInput MetricKMedian (UCPDecision uMed) := by
  refine ⟨fromMetricKMedian, computableInPolyTime_fromMetricKMedian, fun x ↦ ?_⟩
  unfold fromMetricKMedian
  by_cases hmet_b : isMetricMatrixBool x.n x.dist = true
  · have hmet : IsMetricMatrix x.n x.dist := (isMetricMatrixBool_eq_true_iff x.n x.dist).mp hmet_b
    simp only [hmet_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : x.n = 0
    · simp only [decide_eq_true hn0, ↓reduceIte]
      by_cases hkb : x.k = 0 ∧ 0 ≤ x.bound
      · simp only [decide_eq_true hkb.1, decide_eq_true hkb.2, Bool.and_self, ↓reduceIte]
        refine ⟨fun _ ↦ ucpYesMed_mem, fun _ ↦ ⟨hmet, ?_⟩⟩
        have hemp : (univ : Finset (Fin x.n)) = ⊥ :=
          card_eq_zero.mp (by rw [card_univ, Fintype.card_fin, hn0])
        let P : Finpartition (univ : Finset (Fin x.n)) := (Finpartition.empty _).copy hemp.symm
        have hPparts : P.parts = ∅ := by simp [P]
        have hattach : P.parts.attach = ∅ :=
          card_eq_zero.mp (by rw [card_attach, hPparts, card_empty])
        refine ⟨P, by rw [hPparts, card_empty, hkb.1], ?_⟩
        rw [hattach, sum_empty]
        exact hkb.2
      · have hkb_f : (decide (x.k = 0) && decide (0 ≤ x.bound)) = false := by
          rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hkb ht
        simp only [hkb_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ⟨_, P, hPk, hcost⟩ ↦ ?_, fun h ↦ (ucpNoMed_notMem h).elim⟩
        have hPparts : P.parts = ∅ := by
          by_contra hne
          obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.mpr hne
          obtain ⟨i, _⟩ := P.nonempty_of_mem_parts hC
          exact Fin.elim0 (hn0 ▸ i)
        have hk0 : x.k = 0 := by rw [← hPk, hPparts, card_empty]
        have hattach : P.parts.attach = ∅ :=
          card_eq_zero.mp (by rw [card_attach, hPparts, card_empty])
        rw [hattach, sum_empty] at hcost
        exact (hkb ⟨hk0, hcost⟩).elim
    · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hkr : 1 ≤ x.k ∧ x.k ≤ x.n
      · simp only [decide_eq_true hkr.1, decide_eq_true hkr.2, Bool.and_self, ↓reduceIte]
        have hd_eq : ucpDist ⟨x.n, x.dist, x.k, -x.bound⟩ =
            fun i j : Fin x.n ↦ distEntry x.dist i.1 j.1 := by
          ext i j
          exact ucpDist_eq_distEntry _ i j
        constructor
        · rintro ⟨_, P, hPcard, hcost⟩
          refine ⟨hmet, hkr.1, hkr.2, P, mem_kPartitions_iff.mpr hPcard, ?_⟩
          dsimp only [uMed]
          rw [hd_eq, kMedianCost_eq_sum_attach]
          exact neg_le_neg hcost
        · rintro ⟨_, _, _, P, hPk, hge⟩
          refine ⟨hmet, P, mem_kPartitions_iff.mp hPk, ?_⟩
          dsimp only [uMed] at hge
          rw [hd_eq, kMedianCost_eq_sum_attach] at hge
          linarith
      · have hkr_f : (decide (1 ≤ x.k) && decide (x.k ≤ x.n)) = false := by
          rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hkr ht
        simp only [hkr_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ⟨_, P, hPcard, _⟩ ↦ ?_, fun h ↦ (ucpNoMed_notMem h).elim⟩
        have hne : (kPartitions (Fin x.n) x.k).Nonempty := ⟨P, mem_kPartitions_iff.mpr hPcard⟩
        rcases (nonempty_kPartitions_iff (V := Fin x.n) (k := x.k)).mp hne with
            ⟨_, hc0⟩ | ⟨hk1, hkle⟩
        · rw [Fintype.card_fin] at hc0; exact (hn0 hc0).elim
        · rw [Fintype.card_fin] at hkle; exact (hkr ⟨hk1, hkle⟩).elim
  · have hmet_f : isMetricMatrixBool x.n x.dist = false := Bool.eq_false_iff.mpr hmet_b
    simp only [hmet_f, Bool.not_false, ↓reduceIte]
    have hnot_met : ¬IsMetricMatrix x.n x.dist :=
      fun h ↦ hmet_b ((isMetricMatrixBool_eq_true_iff x.n x.dist).mpr h)
    exact ⟨fun hx ↦ (hnot_met hx.1).elim, fun h ↦ (ucpNoMed_notMem h).elim⟩

/-- Direct polynomial-time reduction from `ThreeExactCover` (`X3C`) to `UCPDecision uMed`. -/
theorem polyTimeReducible_x3c_ucpDecision_uMed :
    PolyTimeReducible (encList (encList encNat)) encUCPInput ThreeExactCover (UCPDecision uMed) :=
  polyTimeReducible_x3c_metricKMedian.trans polyTimeReducible_metricKMedian_ucpDecision_uMed

/-- **Corollary 3.15 (`cor:ucp_nphard_x3c`, `main.tex:534`) — NP-Hardness via X3C**:
`UCPDecision` is `NP`-hard even when the utility is fixed to `uMed`. -/
theorem ucpDecision_uMed_npHard : NPHard encUCPInput (UCPDecision uMed) :=
  metricKMedian_npHard.trans polyTimeReducible_metricKMedian_ucpDecision_uMed

/-! ### 4. Unified Hardness Theorem and Algorithmic Consequences (`main.tex:545–566`) -/

/-- `UCPDecision uConf` is `NP`-complete. -/
theorem ucpDecision_uConf_npComplete : NPComplete encUCPInput (UCPDecision uConf) :=
  ⟨ucpDecision_mem_NP polyTimeVerifiable_uConf, ucpDecision_uConf_npHard⟩

/-- `UCPDecision uMed` is `NP`-complete. -/
theorem ucpDecision_uMed_npComplete : NPComplete encUCPInput (UCPDecision uMed) :=
  ⟨ucpDecision_mem_NP polyTimeVerifiable_uMed, ucpDecision_uMed_npHard⟩

/-- **Theorem 3.16 (`thm:ucp_npcomplete`, `main.tex:547`) — Universal NP-Hardness of Clustering**:
under Assumption 3.2 (`PolyTimeVerifiable U`), `UCPDecision U ∈ NP`; moreover, `UCPDecision` is
`NP`-complete already when fixed to `uConf` and independently when fixed to `uMed`. -/
theorem ucp_universal_npComplete :
    (∀ U : PartitionUtilityFamily, PolyTimeVerifiable U → UCPDecision U ∈ NP encUCPInput) ∧
    NPComplete encUCPInput (UCPDecision uConf) ∧
    NPComplete encUCPInput (UCPDecision uMed) :=
  ⟨fun _ hU ↦ ucpDecision_mem_NP hU, ucpDecision_uConf_npComplete, ucpDecision_uMed_npComplete⟩

/-- Predicate asserting that `alg : UCPInput → List ℕ` returns a valid globally optimal
`k`-partition attaining `optUCP` on every valid metric input `(n, dist, k)` (`1 ≤ k ≤ n`). -/
def SolvesOptUCP (U : PartitionUtilityFamily) (alg : UCPInput → List ℕ) : Prop :=
  ∀ x : UCPInput, IsMetricMatrix x.n x.dist → ∀ (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n),
    ∃ hval : IsValidKAssign x.n x.k (alg x),
      U (partitionOfAssign hval) (ucpDist x) =
        optUCP (ucpDist x) x.k U hk1 (by simpa [Fintype.card_fin] using hkle)

/-- Any polynomial-time global optimizer for an `NP`-complete `PolyTimeVerifiable` utility `U`
collapses `P = NP`. -/
theorem P_eq_NP_of_polyTime_solvesOptUCP {U : PartitionUtilityFamily}
    (hver : PolyTimeVerifiable U) (hnpc : NPComplete encUCPInput (UCPDecision U))
    {alg : UCPInput → List ℕ} (halg : ComputableInPolyTime alg encUCPInput (encList encNat))
    (hopt : SolvesOptUCP U alg) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨evalCode, heval_poly, heval_spec⟩ := hver
  let decider (x : UCPInput) : Bool :=
    isMetricMatrixBool x.n x.dist &&
    decide (1 ≤ x.k) && decide (x.k ≤ x.n) &&
    decide (x.threshold ≤ evalCode (x, alg x))
  have hdec_poly : ComputableInPolyTime decider encUCPInput encBool := by
    have hn := encUCPInput_n_polyTime id'
    have hn_bin := unary_to_binary.comp hn
    have hdist := encUCPInput_dist_polyTime id'
    have hk := encUCPInput_k_polyTime id'
    have hT := encUCPInput_threshold_polyTime id'
    have hmet := computableInPolyTime_isMetricMatrixBool.comp (hn.prod hdist)
    exact bool_and'
      (bool_and' (bool_and' hmet (binary_le' (const 1) hk)) (binary_le' hk hn_bin))
      (rat_le' hT (heval_poly.comp (id'.prod halg)))
  have hmem_P : UCPDecision U ∈ P encUCPInput := by
    refine ⟨decider, hdec_poly, fun x ↦ ?_⟩
    dsimp only [decider]
    simp only [Bool.and_eq_true, isMetricMatrixBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hmet, hk1, hkle, hex⟩
      obtain ⟨hval, heq_opt⟩ := hopt x hmet hk1 hkle
      rw [heval_spec x (alg x) hval, heq_opt]
      refine ⟨⟨⟨hmet, hk1⟩, hkle⟩, ?_⟩
      exact (le_optUCP_iff (ucpDist x) U hk1 (by simpa [Fintype.card_fin] using hkle)
        x.threshold).mpr hex
    · rintro ⟨⟨⟨hmet, hk1⟩, hkle⟩, hT⟩
      obtain ⟨hval, heq_opt⟩ := hopt x hmet hk1 hkle
      rw [heval_spec x (alg x) hval, heq_opt] at hT
      exact ⟨hmet, hk1, hkle,
        (le_optUCP_iff (ucpDist x) U hk1 (by simpa [Fintype.card_fin] using hkle)
          x.threshold).mp hT⟩
  exact hnpc.P_eq_NP_of_mem_P hmem_P enc

/-- General form of Corollary 3.17: unless `P = NP`, no polynomial-time algorithm computes a
globally optimal `k`-partition on all metric instances for any `NP`-hard `PolyTimeVerifiable`
utility `U`. -/
theorem global_optima_intractable_of_npHard
    (hPneNP : ¬∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc)
    {U : PartitionUtilityFamily}
    (hver : PolyTimeVerifiable U) (hhard : NPHard encUCPInput (UCPDecision U)) :
    ¬∃ alg : UCPInput → List ℕ,
      ComputableInPolyTime alg encUCPInput (encList encNat) ∧ SolvesOptUCP U alg :=
  fun ⟨_, halg, hopt⟩ ↦
    hPneNP fun enc ↦
      P_eq_NP_of_polyTime_solvesOptUCP hver ⟨ucpDecision_mem_NP hver, hhard⟩ halg hopt enc

/-- **Corollary 3.17 (`cor:global_intractable`, `main.tex:557`) — Intractability of Global Optima**:
unless `P = NP`, no polynomial-time algorithm returns a globally optimal `k`-partition attaining
`optUCP` on all metric instances for `uConf`, for `uMed`, or uniformly across all
polynomial-time verifiable utilities. -/
theorem global_optima_intractable
    (hPneNP : ¬∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc) :
    (¬∃ alg : UCPInput → List ℕ,
      ComputableInPolyTime alg encUCPInput (encList encNat) ∧ SolvesOptUCP uConf alg) ∧
    (¬∃ alg : UCPInput → List ℕ,
      ComputableInPolyTime alg encUCPInput (encList encNat) ∧ SolvesOptUCP uMed alg) :=
  ⟨global_optima_intractable_of_npHard hPneNP polyTimeVerifiable_uConf ucpDecision_uConf_npHard,
   global_optima_intractable_of_npHard hPneNP polyTimeVerifiable_uMed ucpDecision_uMed_npHard⟩

/-- **Corollary 3.18 (`cor:heuristics`, `main.tex:562`) — Structural Necessity of Heuristics**:
unless `P = NP`, for any `PolyTimeVerifiable` utility `U` whose `UCPDecision U` is `NP`-hard, every
polynomial-time clustering procedure `alg : UCPInput → List ℕ` fails on at least one valid metric
instance either to output a valid `k`-partition or to attain the global optimum `optUCP`
(necessitating approximation, local search, or restricted model assumptions). -/
theorem structural_necessity_of_heuristics
    (hPneNP : ¬∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc)
    {U : PartitionUtilityFamily}
    (hver : PolyTimeVerifiable U) (hhard : NPHard encUCPInput (UCPDecision U))
    (alg : UCPInput → List ℕ)
    (halg : ComputableInPolyTime alg encUCPInput (encList encNat)) :
    ∃ (x : UCPInput) (_ : IsMetricMatrix x.n x.dist) (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n),
      ∀ hval : IsValidKAssign x.n x.k (alg x),
        U (partitionOfAssign hval) (ucpDist x) <
          optUCP (ucpDist x) x.k U hk1 (by simpa [Fintype.card_fin] using hkle) := by
  by_contra hall
  push Not at hall
  refine global_optima_intractable_of_npHard hPneNP hver hhard ⟨alg, halg, fun x hmet hk1 hkle ↦ ?_⟩
  obtain ⟨hval, hge⟩ := hall x hmet hk1 hkle
  refine ⟨hval, le_antisymm ?_ hge⟩
  exact le_optUCP (ucpDist x) U hk1 (by simpa [Fintype.card_fin] using hkle)
    (partitionOfAssign_mem_kPartitions hval)

/-- Instantiation of `structural_necessity_of_heuristics` for the two universal fixed utilities
`uConf` and `uMed`. -/
theorem structural_necessity_of_heuristics_uConf_uMed
    (hPneNP : ¬∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc)
    (alg : UCPInput → List ℕ)
    (halg : ComputableInPolyTime alg encUCPInput (encList encNat)) :
    (∃ (x : UCPInput) (_ : IsMetricMatrix x.n x.dist) (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n),
      ∀ hval : IsValidKAssign x.n x.k (alg x),
        uConf (partitionOfAssign hval) (ucpDist x) <
          optUCP (ucpDist x) x.k uConf hk1 (by simpa [Fintype.card_fin] using hkle)) ∧
    (∃ (x : UCPInput) (_ : IsMetricMatrix x.n x.dist) (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n),
      ∀ hval : IsValidKAssign x.n x.k (alg x),
        uMed (partitionOfAssign hval) (ucpDist x) <
          optUCP (ucpDist x) x.k uMed hk1 (by simpa [Fintype.card_fin] using hkle)) :=
  ⟨structural_necessity_of_heuristics hPneNP polyTimeVerifiable_uConf ucpDecision_uConf_npHard
      alg halg,
   structural_necessity_of_heuristics hPneNP polyTimeVerifiable_uMed ucpDecision_uMed_npHard
      alg halg⟩

/-! ### 5. Non-Degenerate `K₃` Graph-Metric Witness (`n = 3`) -/

/-- Non-degenerate witness on `K₃` (`Fin 3`, `(⊤ : SimpleGraph (Fin 3))`): `K₃` is `3`-colorable
(`0 ≤ optUCP ... 3 uConf`) and not `2`-colorable (`optUCP ... 2 uConf < 0`). -/
theorem k3_conflictUtility_nonvacuous :
    IsMetricInstanceOn (graphDist (R := ℚ) (⊤ : SimpleGraph (Fin 3))) ∧
    optUCP (graphDist (R := ℚ) (⊤ : SimpleGraph (Fin 3))) 2
      (fun P d ↦ (conflictUtility P d : ℚ)) (by decide) (by decide) < 0 ∧
    (0 : ℚ) ≤ optUCP (graphDist (R := ℚ) (⊤ : SimpleGraph (Fin 3))) 3
      (fun P d ↦ (conflictUtility P d : ℚ)) (by decide) (by decide) := by
  refine ⟨graphDist_isMetricInstanceOn (⊤ : SimpleGraph (Fin 3)), ?_, ?_⟩
  · by_contra hge
    push Not at hge
    rw [le_optUCP_iff] at hge
    have hcol : (⊤ : SimpleGraph (Fin 3)).Colorable 2 :=
      (coloring_correspondence (⊤ : SimpleGraph (Fin 3)) (by decide)).mpr hge
    have hlt := hcol.chromaticNumber_le
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin] at hlt
    norm_num at hlt
  · rw [le_optUCP_iff]
    exact (coloring_correspondence (⊤ : SimpleGraph (Fin 3)) (by decide)).mp
      ((⊤ : SimpleGraph (Fin 3)).colorable_of_fintype)

end Papers.arxiv_2603_00210
