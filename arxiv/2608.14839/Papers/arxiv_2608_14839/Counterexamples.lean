module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14839.Examples

/-!
# Formalization Notes Counterexamples on Finite Graphs

This module formalizes concrete, machine-checked finite graph counterexamples demonstrating why
two unguarded statements in `arXiv:2608.14839v1` require the sharpened hypotheses formalized in
`EdgeLifting` and `SteepestDescent`:

1. **Counterexample to `\label{lem:adjacency-in-K}` on the 4-vertex diamond graph $D_4$ (`Fin 4`)**:
   With $\mu = (1/2, 0, 0, 1/2)$ and $\nu = (0, 1/2, 1/2, 0)$, the canonical tree flows
   $K_3 = \mathsf{k}[T_3]$ and $K_4 = \mathsf{k}[T_4]$ form a $1$-face (`IsAdjacentVertex`) of
   $\mathcal{K}(D_4, \mu, \nu)$ whose sum contains an opposing $2$-cycle on $\{1, 2\}$, while
   $\mathsf{k}^{-1}[K_3] = \{T_3\}$ and $\mathsf{k}^{-1}[K_4] = \{T_4\}$ have no adjacent spanning
   trees in $\mathbb{T}(D_4)$.
2. **Counterexample to `\label{lem:descent-step}`,
   and `\label{thm:steepest-descent-empirical}` on a 5-vertex chorded cycle $G_5$ (`Fin 5`)**:
   With Dirac measures $\mu = \delta_0$ and $\nu = \delta_3$, the suboptimal spanning tree
   $T_0$ with edge set $\{\{0, 1\}, \{1, 2\}, \{2, 3\}, \{1, 4\}\}$ has cost
   $\mathcal{W}_{T_0}(\mu, \nu) = 3 > 2 = \mathcal{W}_{G_5}(\mu, \nu)$, yet every neighbor
   $S \sim T_0$ in $\mathbb{T}(G_5)$ has cost $\mathcal{W}_S(\mu, \nu) \ge 3$, so no strictly
   cost-decreasing walk in $\mathbb{T}(G_5)$ from $T_0$ can reach the optimum.

## Main declarations

- `Papers.arxiv_2608_14839.diamondGraph`
- `Papers.arxiv_2608_14839.counterexample_adjacency_in_K`
- `Papers.arxiv_2608_14839.fiveVertexTrapGraph`
- `Papers.arxiv_2608_14839.counterexample_descent_step_and_empirical`
-/

@[expose] public section

open Convex MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. Counterexample to `\label{lem:adjacency-in-K}` on the Diamond Graph $D_4$ (`Fin 4`) -/

section DiamondAdjacencyCounterexample

/-- The 4-vertex diamond graph $D_4$ on `Fin 4` ($K_4$ minus edge $\{0, 3\}$). -/
def diamondGraph : SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)}

instance : DecidableRel diamondGraph.Adj := fun a b ↦ by
  unfold diamondGraph
  rw [fromEdgeSet_adj]
  infer_instance

/-- `diamondGraph` is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected := by
  have h01 : diamondGraph.Adj 0 1 := by decide
  have h12 : diamondGraph.Adj 1 2 := by decide
  have h23 : diamondGraph.Adj 2 3 := by decide
  refine Connected.mk fun u v ↦ ?_
  fin_cases u <;> fin_cases v
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl 1
  · exact h12.reachable
  · exact h12.reachable.trans h23.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact h12.symm.reachable
  · exact Reachable.refl 2
  · exact h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).symm
  · exact (h12.reachable.trans h23.reachable).symm
  · exact h23.symm.reachable
  · exact Reachable.refl 3

/-- Source probability weight vector $\mu = (1/2, 0, 0, 1/2)$ on `Fin 4`. -/
noncomputable def diaMu : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]

/-- Target probability weight vector $\nu = (0, 1/2, 1/2, 0)$ on `Fin 4`. -/
noncomputable def diaNu : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 0]

theorem isWeightVec_diaMu : IsWeightVec diaMu := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [diaMu]
  · simp [diaMu, Fin.sum_univ_four]
    norm_num

theorem isWeightVec_diaNu : IsWeightVec diaNu := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [diaNu]
  · simp [diaNu, Fin.sum_univ_four]
    norm_num

/-- Star tree $T_3 = \{\{0, 2\}, \{1, 2\}, \{2, 3\}\}$ of `diamondGraph`. -/
def diaTree₃ : SpanningTree diamondGraph :=
  ⟨{s(0, 2), s(1, 2), s(2, 3)}, by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> decide
    · let E : Set (Sym2 (Fin 4)) := ({s(0, 2), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4)))
      let H := fromEdgeSet E
      have h02 : H.Adj 0 2 := by simp [H, E, fromEdgeSet_adj]
      have h12 : H.Adj 1 2 := by simp [H, E, fromEdgeSet_adj]
      have h23 : H.Adj 2 3 := by simp [H, E, fromEdgeSet_adj]
      refine Connected.mk fun u v ↦ ?_
      fin_cases u <;> fin_cases v <;> dsimp
      · exact Reachable.refl 0
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
      · exact h12.reachable.trans h02.symm.reachable
      · exact Reachable.refl 1
      · exact h12.reachable
      · exact h12.reachable.trans h23.reachable
      · exact h02.symm.reachable
      · exact h12.symm.reachable
      · exact Reachable.refl 2
      · exact h23.reachable
      · exact h23.symm.reachable.trans h02.symm.reachable
      · exact h23.symm.reachable.trans h12.symm.reachable
      · exact h23.symm.reachable
      · exact Reachable.refl 3
    · have h0 : (fromEdgeSet (∅ : Set (Sym2 (Fin 4)))).IsAcyclic := isAcyclic_fromEdgeSet_empty
      have h1 : (fromEdgeSet (insert s(2, 0) (∅ : Set (Sym2 (Fin 4))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h0 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h2 : (fromEdgeSet (insert s(2, 1)
          (insert s(2, 0) (∅ : Set (Sym2 (Fin 4)))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h1 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h3 : (fromEdgeSet (insert s(2, 3)
          (insert s(2, 1) (insert s(2, 0) (∅ : Set (Sym2 (Fin 4))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h2 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have heq : (({s(0, 2), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) =
          insert s(2, 3) (insert s(2, 1) (insert s(2, 0) (∅ : Set (Sym2 (Fin 4))))) := by
        ext e; induction e using Sym2.inductionOn with
        | _ a b => fin_cases a <;> fin_cases b <;> decide
      rwa [heq]⟩

/-- Star tree $T_4 = \{\{0, 1\}, \{1, 2\}, \{1, 3\}\}$ of `diamondGraph`. -/
def diaTree₄ : SpanningTree diamondGraph :=
  ⟨{s(0, 1), s(1, 2), s(1, 3)}, by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> decide
    · let E : Set (Sym2 (Fin 4)) := ({s(0, 1), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4)))
      let H := fromEdgeSet E
      have h01 : H.Adj 0 1 := by simp [H, E, fromEdgeSet_adj]
      have h12 : H.Adj 1 2 := by simp [H, E, fromEdgeSet_adj]
      have h13 : H.Adj 1 3 := by simp [H, E, fromEdgeSet_adj]
      refine Connected.mk fun u v ↦ ?_
      fin_cases u <;> fin_cases v <;> dsimp
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h01.symm.reachable
      · exact Reachable.refl 1
      · exact h12.reachable
      · exact h13.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact Reachable.refl 2
      · exact h12.symm.reachable.trans h13.reachable
      · exact h13.symm.reachable.trans h01.symm.reachable
      · exact h13.symm.reachable
      · exact h13.symm.reachable.trans h12.reachable
      · exact Reachable.refl 3
    · have h0 : (fromEdgeSet (∅ : Set (Sym2 (Fin 4)))).IsAcyclic := isAcyclic_fromEdgeSet_empty
      have h1 : (fromEdgeSet (insert s(1, 0) (∅ : Set (Sym2 (Fin 4))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h0 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h2 : (fromEdgeSet (insert s(1, 2)
          (insert s(1, 0) (∅ : Set (Sym2 (Fin 4)))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h1 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h3 : (fromEdgeSet (insert s(1, 3)
          (insert s(1, 2) (insert s(1, 0) (∅ : Set (Sym2 (Fin 4))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h2 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have heq : (({s(0, 1), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) =
          insert s(1, 3) (insert s(1, 2) (insert s(1, 0) (∅ : Set (Sym2 (Fin 4))))) := by
        ext e; induction e using Sym2.inductionOn with
        | _ a b => fin_cases a <;> fin_cases b <;> decide
      rwa [heq]⟩

/-- Canonical tree flow of `diaTree₃`: `1/2` on `(0, 2)`, `(2, 1)`, and `(3, 2)`. -/
theorem canonicalTreeFlow_diaTree₃ :
    canonicalTreeFlow diamondGraph diaMu diaNu diaTree₃ =
      fun d : diamondGraph.Dart ↦
        if (d.fst = 0 ∧ d.snd = 2) ∨ (d.fst = 2 ∧ d.snd = 1) ∨ (d.fst = 3 ∧ d.snd = 2) then
          (1 / 2 : ℝ)
        else 0 := by
  let J : diamondGraph.Dart → ℝ := fun d ↦
    if (d.fst = 0 ∧ d.snd = 2) ∨ (d.fst = 2 ∧ d.snd = 1) ∨ (d.fst = 3 ∧ d.snd = 2) then
      (1 / 2 : ℝ)
    else 0
  have hadj02 : diamondGraph.Adj 0 2 := by decide
  have hadj21 : diamondGraph.Adj 2 1 := by decide
  have hadj32 : diamondGraph.Adj 3 2 := by decide
  symm
  refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset diamondGraph ⟨?_, ?_⟩ ?_ ?_
  · intro d; dsimp [J]; split_ifs <;> norm_num
  · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
      simp [diaMu, diaNu, Fin.sum_univ_four, hadj02, hadj21, hadj32]
  · intro d hd
    dsimp [J] at hd
    split_ifs at hd with h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : s(d.fst, d.snd) = s(0, 2) := by rw [h1, h2]
        rw [heq]; simp [diaTree₃]
      · have heq : s(d.fst, d.snd) = s(1, 2) := by rw [h1, h2, Sym2.eq_swap]
        rw [heq]; simp [diaTree₃]
      · have heq : s(d.fst, d.snd) = s(2, 3) := by rw [h1, h2, Sym2.eq_swap]
        rw [heq]; simp [diaTree₃]
    · exact absurd rfl hd
  · intro d; dsimp [J, Dart.symm]; fin_cases d <;> norm_num

/-- Canonical tree flow of `diaTree₄`: `1/2` on `(0, 1)`, `(1, 2)`, and `(3, 1)`. -/
theorem canonicalTreeFlow_diaTree₄ :
    canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄ =
      fun d : diamondGraph.Dart ↦
        if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 2) ∨ (d.fst = 3 ∧ d.snd = 1) then
          (1 / 2 : ℝ)
        else 0 := by
  let J : diamondGraph.Dart → ℝ := fun d ↦
    if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 2) ∨ (d.fst = 3 ∧ d.snd = 1) then
      (1 / 2 : ℝ)
    else 0
  have hadj01 : diamondGraph.Adj 0 1 := by decide
  have hadj12 : diamondGraph.Adj 1 2 := by decide
  have hadj31 : diamondGraph.Adj 3 1 := by decide
  symm
  refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset diamondGraph ⟨?_, ?_⟩ ?_ ?_
  · intro d; dsimp [J]; split_ifs <;> norm_num
  · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
      simp [diaMu, diaNu, Fin.sum_univ_four, hadj01, hadj12, hadj31]
  · intro d hd
    dsimp [J] at hd
    split_ifs at hd with h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : s(d.fst, d.snd) = s(0, 1) := by rw [h1, h2]
        rw [heq]; simp [diaTree₄]
      · have heq : s(d.fst, d.snd) = s(1, 2) := by rw [h1, h2]
        rw [heq]; simp [diaTree₄]
      · have heq : s(d.fst, d.snd) = s(1, 3) := by rw [h1, h2, Sym2.eq_swap]
        rw [heq]; simp [diaTree₄]
    · exact absurd rfl hd
  · intro d; dsimp [J, Dart.symm]; fin_cases d <;> norm_num

/-- **Counterexample to `\label{lem:adjacency-in-K}` (`arXiv:2608.14839v1`, Section 3)**:
on the 4-vertex connected diamond graph `diamondGraph` with probability weight vectors
`diaMu = (1/2, 0, 0, 1/2)` and `diaNu = (0, 1/2, 1/2, 0)`, the canonical tree flows
`K₃ = canonicalTreeFlow diamondGraph diaMu diaNu diaTree₃` and
`K₄ = canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄` form an edge (`1`-face) of
`flowPolytope diamondGraph diaMu diaNu`, yet there is no spanning tree `T'` with
`canonicalTreeFlow diamondGraph diaMu diaNu T' = K₄` and
`(stateGraph diamondGraph).Adj diaTree₃ T'`.
-/
theorem counterexample_adjacency_in_K :
    let K₃ := canonicalTreeFlow diamondGraph diaMu diaNu diaTree₃
    let K₄ := canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄
    IsAdjacentVertex (flowPolytope diamondGraph diaMu diaNu) K₃ K₄ ∧
    ¬ ∃ T' : SpanningTree diamondGraph,
      canonicalTreeFlow diamondGraph diaMu diaNu T' = K₄ ∧
      (stateGraph diamondGraph).Adj diaTree₃ T' := by
  intro K₃ K₄
  have hK₃_ext : K₃ ∈ (flowPolytope diamondGraph diaMu diaNu).extremePoints ℝ :=
    canonicalTreeFlow_mem_extremePoints diamondGraph isWeightVec_diaMu isWeightVec_diaNu diaTree₃
  have hK₄_ext : K₄ ∈ (flowPolytope diamondGraph diaMu diaNu).extremePoints ℝ :=
    canonicalTreeFlow_mem_extremePoints diamondGraph isWeightVec_diaMu isWeightVec_diaNu diaTree₄
  have hK₃_ne_K₄ : K₃ ≠ K₄ := by
    intro heq
    have hval := congrFun heq ⟨(2, 1), by decide⟩
    dsimp [K₃, K₄] at hval
    rw [canonicalTreeFlow_diaTree₃, canonicalTreeFlow_diaTree₄] at hval
    norm_num at hval
  have hmax_le : ∀ K ∈ flowPolytope diamondGraph diaMu diaNu,
      K ⟨(2, 1), by decide⟩ + K ⟨(1, 2), by decide⟩ ≤ (1 / 2 : ℝ) := by
    intro K hK
    have htree_le : ∀ T : SpanningTree diamondGraph,
        canonicalTreeFlow diamondGraph diaMu diaNu T ⟨(2, 1), by decide⟩ +
          canonicalTreeFlow diamondGraph diaMu diaNu T ⟨(1, 2), by decide⟩ ≤ (1 / 2 : ℝ) := by
      intro T
      by_cases h12 : s(1, 2) ∈ T.1
      · have h21 : s((⟨(2, 1), by decide⟩ : diamondGraph.Dart).fst,
            (⟨(2, 1), by decide⟩ : diamondGraph.Dart).snd) ∈ T.1 := by
          simpa [Sym2.eq_swap] using h12
        have hpos := canonicalTreeFlow_add_symm diamondGraph isWeightVec_diaMu isWeightVec_diaNu T
          ⟨(2, 1), by decide⟩ h21
        have hdiff := canonicalTreeFlow_sub_symm diamondGraph isWeightVec_diaMu isWeightVec_diaNu T
          ⟨(2, 1), by decide⟩ h21
        have hsymm_dart :
            (⟨(2, 1), by decide⟩ : diamondGraph.Dart).symm = ⟨(1, 2), by decide⟩ := rfl
        rw [hsymm_dart] at hpos hdiff
        dsimp at hpos hdiff
        have hsum_abs : ∀ S : Finset (Fin 4), (2 : Fin 4) ∈ S → (1 : Fin 4) ∉ S →
            |∑ z ∈ S, (diaMu z - diaNu z)| ≤ (1 / 2 : ℝ) := by
          intro S h2S h1S
          have h0 : (0 : Fin 4) ∈ S ∨ (0 : Fin 4) ∉ S := Classical.em _
          have h3' : (3 : Fin 4) ∈ S ∨ (3 : Fin 4) ∉ S := Classical.em _
          have hrewrite : ∑ z ∈ S, (diaMu z - diaNu z) =
              ∑ z : Fin 4, if z ∈ S then (diaMu z - diaNu z) else 0 := by
            simp
          have hsplit : ∑ z ∈ S, (diaMu z - diaNu z) =
              (if (0 : Fin 4) ∈ S then (1 / 2 : ℝ) else 0) +
              (if (1 : Fin 4) ∈ S then -(1 / 2 : ℝ) else 0) +
              (if (2 : Fin 4) ∈ S then -(1 / 2 : ℝ) else 0) +
              (if (3 : Fin 4) ∈ S then (1 / 2 : ℝ) else 0) := by
            rw [hrewrite, Fin.sum_univ_four]
            simp [diaMu, diaNu]
          rw [hsplit]
          rcases h0 with a | a <;> rcases h3' with d | d <;>
            simp [a, h1S, h2S, d]
        have h2_edgeSide : (2 : Fin 4) ∈ (treeGraph diamondGraph T).edgeSide 2 1 := by
          simp only [SimpleGraph.mem_edgeSide]
          exact Reachable.refl 2
        have h1_not_edgeSide : (1 : Fin 4) ∉ (treeGraph diamondGraph T).edgeSide 2 1 := by
          intro h1m
          have hbr : (treeGraph diamondGraph T).IsBridge s(2, 1) :=
            isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph diamondGraph T).isAcyclic
              ((treeGraph_adj_iff diamondGraph).mpr h21)
          rw [SimpleGraph.isBridge_iff] at hbr
          exact hbr (SimpleGraph.mem_edgeSide.mp h1m)
        have habs_le :=
          hsum_abs ((treeGraph diamondGraph T).edgeSide 2 1) h2_edgeSide h1_not_edgeSide
        rw [abs_le] at habs_le
        rcases le_total 0 (∑ z ∈ (treeGraph diamondGraph T).edgeSide 2 1, (diaMu z - diaNu z)) with
          hs | hs
        · rw [abs_of_nonneg hs] at hpos
          linarith
        · rw [abs_of_nonpos hs] at hpos
          linarith
      · have h0a := canonicalTreeFlow_apply_of_notMem diamondGraph (μ := diaMu) (ν := diaNu)
          (e := ⟨(2, 1), by decide⟩) (by simpa [Sym2.eq_swap] using h12)
        have h0b := canonicalTreeFlow_apply_of_notMem diamondGraph (μ := diaMu) (ν := diaNu)
          (e := ⟨(1, 2), by decide⟩) h12
        rw [h0a, h0b]
        norm_num
    rw [mem_flowPolytope_iff, mem_convexHull_iff] at hK
    refine hK {K : diamondGraph.Dart → ℝ |
        K ⟨(2, 1), by decide⟩ + K ⟨(1, 2), by decide⟩ ≤ (1 / 2 : ℝ)} ?_ ?_
    · rintro _ ⟨T, rfl⟩
      exact htree_le T
    · intro x hx y hy a b ha hb hab
      change a * x ⟨(2, 1), by decide⟩ + b * y ⟨(2, 1), by decide⟩ +
        (a * x ⟨(1, 2), by decide⟩ + b * y ⟨(1, 2), by decide⟩) ≤ 1 / 2
      have hx' : x ⟨(2, 1), by decide⟩ + x ⟨(1, 2), by decide⟩ ≤ 1 / 2 := hx
      have hy' : y ⟨(2, 1), by decide⟩ + y ⟨(1, 2), by decide⟩ ≤ 1 / 2 := hy
      nlinarith
  have hK₃_val : K₃ ⟨(2, 1), by decide⟩ + K₃ ⟨(1, 2), by decide⟩ = 1 / 2 := by
    dsimp [K₃]; rw [canonicalTreeFlow_diaTree₃]; norm_num
  have hK₄_val : K₄ ⟨(2, 1), by decide⟩ + K₄ ⟨(1, 2), by decide⟩ = 1 / 2 := by
    dsimp [K₄]; rw [canonicalTreeFlow_diaTree₄]; norm_num
  have hseg_sub : segment ℝ K₃ K₄ ⊆
      flowPolytope diamondGraph diaMu diaNu ∩
        {K : diamondGraph.Dart → ℝ |
          K ⟨(2, 1), by decide⟩ + K ⟨(1, 2), by decide⟩ = 1 / 2} := by
    intro K hK
    rcases hK with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_flowPolytope diamondGraph diaMu diaNu)
      (extremePoints_subset hK₃_ext) (extremePoints_subset hK₄_ext) ha hb hab, ?_⟩
    change a * K₃ ⟨(2, 1), by decide⟩ + b * K₄ ⟨(2, 1), by decide⟩ +
      (a * K₃ ⟨(1, 2), by decide⟩ + b * K₄ ⟨(1, 2), by decide⟩) = 1 / 2
    linear_combination (1 / 2 : ℝ) * hab + a * hK₃_val + b * hK₄_val
  let d₂₁ : diamondGraph.Dart := ⟨(2, 1), by decide⟩
  let d₁₂ : diamondGraph.Dart := ⟨(1, 2), by decide⟩
  let l : StrongDual ℝ (diamondGraph.Dart → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : diamondGraph.Dart ↦ ℝ) d₂₁ +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : diamondGraph.Dart ↦ ℝ) d₁₂
  let F : Set (diamondGraph.Dart → ℝ) :=
    flowPolytope diamondGraph diaMu diaNu ∩ {X : diamondGraph.Dart → ℝ | l X = 1 / 2}
  have hF_face : IsFace (flowPolytope diamondGraph diaMu diaNu) F := by
    rintro ⟨x₀, hx₀P, hx₀eq⟩
    refine ⟨l, Subset.antisymm ?_ ?_⟩
    · rintro X ⟨hXP, hXeq⟩
      refine ⟨hXP, fun Y hYP ↦ ?_⟩
      have hY_le : l Y ≤ 1 / 2 := hmax_le Y hYP
      have hX_eq : l X = 1 / 2 := hXeq
      linarith
    · rintro X ⟨hXP, hXmax⟩
      refine ⟨hXP, le_antisymm (hmax_le X hXP) ?_⟩
      have hx₀_le := hXmax x₀ hx₀P
      have hx₀_eq : l x₀ = 1 / 2 := hx₀eq
      linarith
  have heq_seg : F = segment ℝ K₃ K₄ := by
    refine Set.Subset.antisymm (fun K ⟨hK_poly, hK_eq⟩ ↦ ?_) hseg_sub
    have hface_ext : ∀ E ∈ (flowPolytope diamondGraph diaMu diaNu).extremePoints ℝ,
        E ⟨(2, 1), by decide⟩ + E ⟨(1, 2), by decide⟩ = 1 / 2 → E = K₃ ∨ E = K₄ := by
      intro E hE_ext hE_val
      rw [extremePoints_flowPolytope_eq_range diamondGraph isWeightVec_diaMu isWeightVec_diaNu]
        at hE_ext
      obtain ⟨T, rfl⟩ := hE_ext
      have h12_mem : s(1, 2) ∈ T.1 := by
        by_contra h12_not
        have h0a := canonicalTreeFlow_apply_of_notMem diamondGraph (μ := diaMu) (ν := diaNu)
          (e := ⟨(2, 1), by decide⟩) (by simpa [Sym2.eq_swap] using h12_not)
        have h0b := canonicalTreeFlow_apply_of_notMem diamondGraph (μ := diaMu) (ν := diaNu)
          (e := ⟨(1, 2), by decide⟩) h12_not
        rw [h0a, h0b] at hE_val
        norm_num at hE_val
      have hT_card : T.1.card = 3 := by
        have h := T.2.card_add_one; simp at h; omega
      have h0_split : s(0, 1) ∈ T.1 ∨ s(0, 2) ∈ T.1 := by
        by_contra hnone
        push Not at hnone
        have hsub : T.1 ⊆ ({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
          intro e he
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hab_adj : diamondGraph.Adj a b := T.2.1 he
            fin_cases a <;> fin_cases b <;>
              first
              | exact absurd hab_adj (by decide)
              | exact absurd he hnone.1
              | exact absurd (by rwa [Sym2.eq_swap] at he) hnone.1
              | exact absurd he hnone.2
              | exact absurd (by rwa [Sym2.eq_swap] at he) hnone.2
              | decide
        have hall : T.1 = ({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hT_card]; decide)
        have h13 : s(1, 3) ∈ T.1 := by rw [hall]; simp
        have h23 : s(2, 3) ∈ T.1 := by rw [hall]; simp
        have hbr := isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph diamondGraph T).isAcyclic
          ((treeGraph_adj_iff diamondGraph).mpr h12_mem)
        have hmem := (isBridge_iff_forall_walk_mem_edges.mp hbr)
          (Walk.cons ((treeGraph_adj_iff diamondGraph).mpr h13)
            (Walk.cons ((treeGraph_adj_iff diamondGraph).mpr h23).symm Walk.nil))
        simp only [Walk.edges, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false, Dart.edge_mk] at hmem
        revert hmem; decide
      have h3_split : s(1, 3) ∈ T.1 ∨ s(2, 3) ∈ T.1 := by
        by_contra hnone
        push Not at hnone
        have hsub : T.1 ⊆ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) := by
          intro e he
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hab_adj : diamondGraph.Adj a b := T.2.1 he
            fin_cases a <;> fin_cases b <;>
              first
              | exact absurd hab_adj (by decide)
              | exact absurd he hnone.1
              | exact absurd (by rwa [Sym2.eq_swap] at he) hnone.1
              | exact absurd he hnone.2
              | exact absurd (by rwa [Sym2.eq_swap] at he) hnone.2
              | decide
        have hall : T.1 = ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hT_card]; decide)
        have h01 : s(0, 1) ∈ T.1 := by rw [hall]; simp
        have h02 : s(0, 2) ∈ T.1 := by rw [hall]; simp
        have hbr := isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph diamondGraph T).isAcyclic
          ((treeGraph_adj_iff diamondGraph).mpr h12_mem)
        have hmem := (isBridge_iff_forall_walk_mem_edges.mp hbr)
          (Walk.cons ((treeGraph_adj_iff diamondGraph).mpr h01).symm
            (Walk.cons ((treeGraph_adj_iff diamondGraph).mpr h02) Walk.nil))
        simp only [Walk.edges, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false, Dart.edge_mk] at hmem
        revert hmem; decide
      rcases h0_split with h01 | h02 <;> rcases h3_split with h13 | h23
      · right
        have hTeq : T = diaTree₄ := by
          apply Subtype.ext
          symm
          refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by simp [diaTree₄, hT_card])
          simp only [diaTree₄, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        rw [hTeq]
      · exfalso
        have hTeq : T.1 = {s(0, 1), s(1, 2), s(2, 3)} := by
          symm
          refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by rw [hT_card]; decide)
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hadj01 : diamondGraph.Adj 0 1 := by decide
        have hadj32 : diamondGraph.Adj 3 2 := by decide
        let T1 : SpanningTree diamondGraph := ⟨{s(0, 1), s(1, 2), s(2, 3)}, hTeq ▸ T.2⟩
        have hflow1 : canonicalTreeFlow diamondGraph diaMu diaNu T1 =
            fun d : diamondGraph.Dart ↦
              if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 3 ∧ d.snd = 2) then (1 / 2 : ℝ) else 0 := by
          symm
          refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset diamondGraph
            ⟨fun d ↦ by dsimp; split_ifs <;> norm_num, ?_⟩ ?_ ?_
          · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
              simp [diaMu, diaNu, Fin.sum_univ_four, hadj01, hadj32]
          · intro d hd; dsimp at hd; split_ifs at hd with h
            · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [show s(d.fst, d.snd) = s(0, 1) by rw [h1, h2]]; simp [T1]
              · rw [show s(d.fst, d.snd) = s(2, 3) by rw [h1, h2, Sym2.eq_swap]]; simp [T1]
            · exact absurd rfl hd
          · intro d; dsimp [Dart.symm]; fin_cases d <;> norm_num
        have hT_eq_T1 : T = T1 := Subtype.ext hTeq
        rw [hT_eq_T1, hflow1] at hE_val
        norm_num at hE_val
      · exfalso
        have hTeq : T.1 = {s(0, 2), s(1, 2), s(1, 3)} := by
          symm
          refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by rw [hT_card]; decide)
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hadj02 : diamondGraph.Adj 0 2 := by decide
        have hadj31 : diamondGraph.Adj 3 1 := by decide
        let T2 : SpanningTree diamondGraph := ⟨{s(0, 2), s(1, 2), s(1, 3)}, hTeq ▸ T.2⟩
        have hflow2 : canonicalTreeFlow diamondGraph diaMu diaNu T2 =
            fun d : diamondGraph.Dart ↦
              if (d.fst = 0 ∧ d.snd = 2) ∨ (d.fst = 3 ∧ d.snd = 1) then (1 / 2 : ℝ) else 0 := by
          symm
          refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset diamondGraph
            ⟨fun d ↦ by dsimp; split_ifs <;> norm_num, ?_⟩ ?_ ?_
          · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
              simp [diaMu, diaNu, Fin.sum_univ_four, hadj02, hadj31]
          · intro d hd; dsimp at hd; split_ifs at hd with h
            · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [show s(d.fst, d.snd) = s(0, 2) by rw [h1, h2]]; simp [T2]
              · rw [show s(d.fst, d.snd) = s(1, 3) by rw [h1, h2, Sym2.eq_swap]]; simp [T2]
            · exact absurd rfl hd
          · intro d; dsimp [Dart.symm]; fin_cases d <;> norm_num
        have hT_eq_T2 : T = T2 := Subtype.ext hTeq
        rw [hT_eq_T2, hflow2] at hE_val
        norm_num at hE_val
      · left
        have hTeq : T = diaTree₃ := by
          apply Subtype.ext
          symm
          refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by simp [diaTree₃, hT_card])
          simp only [diaTree₃, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        rw [hTeq]
    have hF_poly : IsPolytope F :=
      (isPolytope_flowPolytope diamondGraph diaMu diaNu).of_isFace hF_face
    have hK_mem_F : K ∈ F := ⟨hK_poly, hK_eq⟩
    rw [hF_poly.convexHull_extremePoints] at hK_mem_F
    have hF_ext_sub : F.extremePoints ℝ ⊆ {K₃, K₄} := by
      intro E hE
      have hE_pair : E ∈ (flowPolytope diamondGraph diaMu diaNu).extremePoints ℝ ∩ F := by
        rwa [← hF_face.extremePoints_eq]
      rcases hface_ext E hE_pair.1 hE_pair.2.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hconv_sub : convexHull ℝ (F.extremePoints ℝ) ⊆ segment ℝ K₃ K₄ :=
      convexHull_min (fun E hE ↦ by
        rcases hF_ext_sub hE with rfl | rfl
        · exact left_mem_segment ℝ K₃ K₄
        · exact right_mem_segment ℝ K₃ K₄) (convex_segment K₃ K₄)
    exact hconv_sub hK_mem_F
  have hseg_face : IsFace (flowPolytope diamondGraph diaMu diaNu) (segment ℝ K₃ K₄) := by
    rw [← heq_seg]
    exact hF_face
  have hspan_seg : vectorSpan ℝ (segment ℝ K₃ K₄) = Submodule.span ℝ ({K₄ - K₃} : Set _) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [vsub_eq_sub]
      obtain ⟨a, b, _, _, hab, rfl⟩ := hx
      obtain ⟨c, d, _, _, hcd, rfl⟩ := hy
      have hdiff : (a • K₃ + b • K₄) - (c • K₃ + d • K₄) = (b - d) • (K₄ - K₃) := by
        have ha : a = 1 - b := by linarith
        have hc : c = 1 - d := by linarith
        rw [ha, hc]
        module
      rw [hdiff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ K₃ K₄) (left_mem_segment ℝ K₃ K₄)
  have hdim_seg : affineDim (segment ℝ K₃ K₄) = 1 := by
    rw [affineDim_def, hspan_seg, finrank_span_singleton (sub_ne_zero.mpr hK₃_ne_K₄.symm)]
  refine ⟨⟨hK₃_ext, hK₄_ext, hK₃_ne_K₄, hseg_face, ⟨K₃, left_mem_segment ℝ K₃ K₄⟩, hdim_seg⟩, ?_⟩
  rintro ⟨T', hT'_flow, hadj_T⟩
  have hT'_eq : T' = diaTree₄ := by
    have hsupp_sub :
        flowSupportEdges diamondGraph (canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄) ⊆
          T'.1 :=
      (fiber_canonicalTreeFlow_eq diamondGraph isWeightVec_diaMu isWeightVec_diaNu diaTree₄ T').mp
        hT'_flow
    have hcard : T'.1.card = 3 := by
      have h := T'.2.card_add_one; simp at h; omega
    have h01_supp : s(0, 1) ∈
        flowSupportEdges diamondGraph (canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄) :=
      (mem_flowSupportEdges_iff diamondGraph).mpr
        ⟨⟨(0, 1), by decide⟩, by rw [canonicalTreeFlow_diaTree₄]; norm_num, rfl⟩
    have h12_supp : s(1, 2) ∈
        flowSupportEdges diamondGraph (canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄) :=
      (mem_flowSupportEdges_iff diamondGraph).mpr
        ⟨⟨(1, 2), by decide⟩, by rw [canonicalTreeFlow_diaTree₄]; norm_num, rfl⟩
    have h13_supp : s(1, 3) ∈
        flowSupportEdges diamondGraph (canonicalTreeFlow diamondGraph diaMu diaNu diaTree₄) :=
      (mem_flowSupportEdges_iff diamondGraph).mpr
        ⟨⟨(3, 1), by decide⟩, by rw [canonicalTreeFlow_diaTree₄]; norm_num, Sym2.eq_swap⟩
    apply Subtype.ext
    symm
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by simp [diaTree₄, hcard])
    simp only [diaTree₄, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hsupp_sub h01_supp
    · exact hsupp_sub h12_supp
    · exact hsupp_sub h13_supp
  rcases hT'_eq with rfl
  obtain ⟨e, he_mem, f, _, _, hf_not, hT_eq⟩ := (stateGraph_adj_iff diamondGraph).mp hadj_T
  have hcard_inter : (diaTree₃.1 ∩ diaTree₄.1).card = 1 := by
    have hinter : diaTree₃.1 ∩ diaTree₄.1 = {s(1, 2)} := by
      ext g
      induction g using Sym2.inductionOn with
      | _ a b => fin_cases a <;> fin_cases b <;> decide
    rw [hinter]; simp
  have hcard_inter' : (diaTree₃.1 ∩ diaTree₄.1).card = 2 := by
    have hinter : diaTree₃.1 ∩ diaTree₄.1 = diaTree₃.1 \ {e} := by
      ext g
      have hg4 : g ∈ diaTree₄.1 ↔ g ∈ (diaTree₄.1 : Set (Sym2 (Fin 4))) := Iff.rfl
      rw [Finset.mem_inter, hg4, hT_eq]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hg3, rfl | hg⟩
        · exact absurd hg3 hf_not
        · exact hg
      · rintro ⟨hg3, hne⟩
        exact ⟨hg3, Or.inr ⟨hg3, hne⟩⟩
    rw [hinter, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_mem),
      Finset.card_singleton]
    have hc3 : diaTree₃.1.card = 3 := by decide
    omega
  omega

end DiamondAdjacencyCounterexample

/-! ### 2. Counterexample to `\label{lem:descent-step}` and `\label{thm:steepest-descent-empirical}`
-/

section FiveVertexPlateauCounterexample

/-- The 5-vertex connected simple graph $G_5$ on `Fin 5` formed by the 5-cycle
`0 - 1 - 2 - 3 - 4 - 0` together with the chord `{1, 4}`. -/
def fiveVertexTrapGraph : SimpleGraph (Fin 5) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4)}

instance : DecidableRel fiveVertexTrapGraph.Adj := fun a b ↦ by
  unfold fiveVertexTrapGraph
  rw [fromEdgeSet_adj]
  infer_instance

/-- `fiveVertexTrapGraph` is connected. -/
theorem connected_fiveVertexTrapGraph : fiveVertexTrapGraph.Connected := by
  have h01 : fiveVertexTrapGraph.Adj 0 1 := by decide
  have h12 : fiveVertexTrapGraph.Adj 1 2 := by decide
  have h23 : fiveVertexTrapGraph.Adj 2 3 := by decide
  have h34 : fiveVertexTrapGraph.Adj 3 4 := by decide
  have to0 : ∀ u : Fin 5, fiveVertexTrapGraph.Reachable u 0 := fun u ↦ by
    fin_cases u <;> dsimp
    · exact Reachable.refl 0
    · exact h01.symm.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h23.symm.reachable.trans (h12.symm.reachable.trans h01.symm.reachable)
    · exact h34.symm.reachable.trans
        (h23.symm.reachable.trans (h12.symm.reachable.trans h01.symm.reachable))
  exact Connected.mk fun u v ↦ (to0 u).trans (to0 v).symm

/-- Source Dirac probability weight vector $\mu = \delta_0 = (1, 0, 0, 0, 0)$ on `Fin 5`. -/
noncomputable def trapMu : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

/-- Target Dirac probability weight vector $\nu = \delta_3 = (0, 0, 0, 1, 0)$ on `Fin 5`. -/
noncomputable def trapNu : Fin 5 → ℝ := ![0, 0, 0, 1, 0]

theorem isWeightVec_trapMu : IsWeightVec trapMu := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [trapMu]
  · simp [trapMu, Fin.sum_univ_succ]

theorem isWeightVec_trapNu : IsWeightVec trapNu := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [trapNu]
  · simp [trapNu, Fin.sum_univ_succ]

/-- Suboptimal spanning tree $T_0 = \{\{0, 1\}, \{1, 2\}, \{2, 3\}, \{1, 4\}\}$ of
`fiveVertexTrapGraph` with transport cost `3`. -/
def trapTree₀ : SpanningTree fiveVertexTrapGraph :=
  ⟨{s(0, 1), s(1, 2), s(2, 3), s(1, 4)}, by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · let E : Set (Sym2 (Fin 5)) :=
        ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))
      let H := fromEdgeSet E
      have h01 : H.Adj 0 1 := by simp [H, E, fromEdgeSet_adj]
      have h12 : H.Adj 1 2 := by simp [H, E, fromEdgeSet_adj]
      have h23 : H.Adj 2 3 := by simp [H, E, fromEdgeSet_adj]
      have h14 : H.Adj 1 4 := by simp [H, E, fromEdgeSet_adj]
      have to1 : ∀ u : Fin 5, H.Reachable u 1 := fun u ↦ by
        fin_cases u <;> dsimp
        · exact h01.reachable
        · exact Reachable.refl 1
        · exact h12.symm.reachable
        · exact h23.symm.reachable.trans h12.symm.reachable
        · exact h14.symm.reachable
      exact Connected.mk fun u v ↦ (to1 u).trans (to1 v).symm
    · have h0 : (fromEdgeSet (∅ : Set (Sym2 (Fin 5)))).IsAcyclic := isAcyclic_fromEdgeSet_empty
      have h1 : (fromEdgeSet (insert s(1, 0) (∅ : Set (Sym2 (Fin 5))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h0 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h2 : (fromEdgeSet (insert s(1, 2)
          (insert s(1, 0) (∅ : Set (Sym2 (Fin 5)))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h1 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h3 : (fromEdgeSet (insert s(2, 3)
          (insert s(1, 2) (insert s(1, 0) (∅ : Set (Sym2 (Fin 5))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h2 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h4 : (fromEdgeSet (insert s(1, 4) (insert s(2, 3)
          (insert s(1, 2) (insert s(1, 0) (∅ : Set (Sym2 (Fin 5)))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h3 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have heq :
          (({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) :
            Set (Sym2 (Fin 5))) =
          insert s(1, 4) (insert s(2, 3)
            (insert s(1, 2) (insert s(1, 0) (∅ : Set (Sym2 (Fin 5)))))) := by
        ext e; induction e using Sym2.inductionOn with
        | _ a b => fin_cases a <;> fin_cases b <;> decide
      rwa [heq]⟩

/-- Optimal spanning tree $T_\star = \{\{0, 4\}, \{4, 3\}, \{1, 2\}, \{2, 3\}\}$ of
`fiveVertexTrapGraph` with transport cost `2`. -/
def trapTreeStar : SpanningTree fiveVertexTrapGraph :=
  ⟨{s(0, 4), s(4, 3), s(1, 2), s(2, 3)}, by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · let E : Set (Sym2 (Fin 5)) :=
        ({s(0, 4), s(4, 3), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 5)))
      let H := fromEdgeSet E
      have h04 : H.Adj 0 4 := by simp [H, E, fromEdgeSet_adj]
      have h43 : H.Adj 4 3 := by simp [H, E, fromEdgeSet_adj]
      have h12 : H.Adj 1 2 := by simp [H, E, fromEdgeSet_adj]
      have h23 : H.Adj 2 3 := by simp [H, E, fromEdgeSet_adj]
      have to3 : ∀ u : Fin 5, H.Reachable u 3 := fun u ↦ by
        fin_cases u <;> dsimp
        · exact h04.reachable.trans h43.reachable
        · exact h12.reachable.trans h23.reachable
        · exact h23.reachable
        · exact Reachable.refl 3
        · exact h43.reachable
      exact Connected.mk fun u v ↦ (to3 u).trans (to3 v).symm
    · have h0 : (fromEdgeSet (∅ : Set (Sym2 (Fin 5)))).IsAcyclic := isAcyclic_fromEdgeSet_empty
      have h1 : (fromEdgeSet (insert s(3, 4) (∅ : Set (Sym2 (Fin 5))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h0 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h2 : (fromEdgeSet (insert s(4, 0)
          (insert s(3, 4) (∅ : Set (Sym2 (Fin 5)))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h1 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h3 : (fromEdgeSet (insert s(3, 2)
          (insert s(4, 0) (insert s(3, 4) (∅ : Set (Sym2 (Fin 5))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h2 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have h4 : (fromEdgeSet (insert s(2, 1) (insert s(3, 2)
          (insert s(4, 0) (insert s(3, 4) (∅ : Set (Sym2 (Fin 5)))))))).IsAcyclic :=
        isAcyclic_fromEdgeSet_insert_leaf h3 (by decide) (fun z ↦ by fin_cases z <;> decide)
      have heq :
          (({s(0, 4), s(4, 3), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 5))) :
            Set (Sym2 (Fin 5))) =
          insert s(2, 1) (insert s(3, 2)
            (insert s(4, 0) (insert s(3, 4) (∅ : Set (Sym2 (Fin 5)))))) := by
        ext e; induction e using Sym2.inductionOn with
        | _ a b => fin_cases a <;> fin_cases b <;> decide
      rwa [heq]⟩

/-- Transport cost of `trapTree₀` is `3`. -/
theorem treeTransportDist_trapTree₀ :
    treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ = 3 := by
  let J : fiveVertexTrapGraph.Dart → ℝ := fun d ↦
    if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 2) ∨ (d.fst = 2 ∧ d.snd = 3) then 1 else 0
  have hadj01 : fiveVertexTrapGraph.Adj 0 1 := by decide
  have hadj12 : fiveVertexTrapGraph.Adj 1 2 := by decide
  have hadj23 : fiveVertexTrapGraph.Adj 2 3 := by decide
  have hflow : canonicalTreeFlow fiveVertexTrapGraph trapMu trapNu trapTree₀ = J := by
    symm
    refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset fiveVertexTrapGraph
      ⟨fun d ↦ by dsimp [J]; split_ifs <;> norm_num, ?_⟩ ?_ ?_
    · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
        simp [trapMu, trapNu, Fin.sum_univ_succ, J, hadj01, hadj12, hadj23]
    · intro d hd
      by_cases h : (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 2) ∨ (d.fst = 2 ∧ d.snd = 3)
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show s(d.fst, d.snd) = s(0, 1) by rw [h1, h2]]; simp [trapTree₀]
        · rw [show s(d.fst, d.snd) = s(1, 2) by rw [h1, h2]]; simp [trapTree₀]
        · rw [show s(d.fst, d.snd) = s(2, 3) by rw [h1, h2]]; simp [trapTree₀]
      · simp [J, h] at hd
    · intro d; dsimp [J, Dart.symm]; fin_cases d <;> norm_num
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist fiveVertexTrapGraph
    isWeightVec_trapMu isWeightVec_trapNu trapTree₀, hflow, sum_dart_eq]
  simp [Fin.sum_univ_succ, J, hadj01, hadj12, hadj23]
  norm_num

/-- Transport cost of `trapTreeStar` is `2`. -/
theorem treeTransportDist_trapTreeStar :
    treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTreeStar = 2 := by
  let J : fiveVertexTrapGraph.Dart → ℝ := fun d ↦
    if (d.fst = 0 ∧ d.snd = 4) ∨ (d.fst = 4 ∧ d.snd = 3) then 1 else 0
  have hadj04 : fiveVertexTrapGraph.Adj 0 4 := by decide
  have hadj43 : fiveVertexTrapGraph.Adj 4 3 := by decide
  have hflow : canonicalTreeFlow fiveVertexTrapGraph trapMu trapNu trapTreeStar = J := by
    symm
    refine eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset fiveVertexTrapGraph
      ⟨fun d ↦ by dsimp [J]; split_ifs <;> norm_num, ?_⟩ ?_ ?_
    · ext v; rw [biOrientedIncidence_apply, sum_dart_eq]; fin_cases v <;>
        simp [trapMu, trapNu, Fin.sum_univ_succ, J, hadj04, hadj43]
    · intro d hd
      by_cases h : (d.fst = 0 ∧ d.snd = 4) ∨ (d.fst = 4 ∧ d.snd = 3)
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show s(d.fst, d.snd) = s(0, 4) by rw [h1, h2]]; simp [trapTreeStar]
        · rw [show s(d.fst, d.snd) = s(4, 3) by rw [h1, h2]]; simp [trapTreeStar]
      · simp [J, h] at hd
    · intro d; dsimp [J, Dart.symm]; fin_cases d <;> norm_num
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist fiveVertexTrapGraph
    isWeightVec_trapMu isWeightVec_trapNu trapTreeStar, hflow, sum_dart_eq]
  simp [Fin.sum_univ_succ, J, hadj04, hadj43]
  norm_num

/-- A walk in `stateGraph G` along which `cost` strictly decreases at every step, modeling the
unmodified greedy descent algorithm claimed in `\label{thm:steepest-descent-convergence}` and
`\label{thm:steepest-descent-empirical}` of `arXiv:2608.14839v1`. -/
inductive IsStrictDescentWalk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cost : SpanningTree G → ℝ) :
    ∀ {T₁ T₂ : SpanningTree G}, (stateGraph G).Walk T₁ T₂ → Prop
  | nil (T : SpanningTree G) : IsStrictDescentWalk G cost .nil
  | cons {T₁ T₂ T₃ : SpanningTree G} {p : (stateGraph G).Walk T₂ T₃}
      (hadj : (stateGraph G).Adj T₁ T₂) (hlt : cost T₂ < cost T₁)
      (hp : IsStrictDescentWalk G cost p) :
      IsStrictDescentWalk G cost (.cons hadj p)

/-- **Counterexample to `\label{lem:descent-step}`,
and `\label{thm:steepest-descent-empirical}` (`arXiv:2608.14839v1`, Sections 1 and 5)**:
on the connected 5-vertex graph `fiveVertexTrapGraph` with Dirac empirical probability measures
`trapMu = δ_0` and `trapNu = δ_3`, `trapTree₀` is strictly suboptimal
(`graphTransportDist fiveVertexTrapGraph trapMu trapNu ≤ 2 < 3`), yet every neighbor
`S` of `trapTree₀` in `stateGraph fiveVertexTrapGraph` satisfies
`3 ≤ treeTransportDist fiveVertexTrapGraph trapMu trapNu S`. Consequently, no strictly
decreasing walk in `stateGraph fiveVertexTrapGraph` starting at `trapTree₀` can reach
`graphTransportDist fiveVertexTrapGraph trapMu trapNu`. -/
theorem counterexample_descent_step_and_empirical :
    fiveVertexTrapGraph.graphTransportDist trapMu trapNu <
      treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ ∧
    (∀ S : SpanningTree fiveVertexTrapGraph,
      (stateGraph fiveVertexTrapGraph).Adj trapTree₀ S →
      treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ ≤
        treeTransportDist fiveVertexTrapGraph trapMu trapNu S) ∧
    ¬ ∃ (Tm : SpanningTree fiveVertexTrapGraph)
        (p : (stateGraph fiveVertexTrapGraph).Walk trapTree₀ Tm),
      IsStrictDescentWalk fiveVertexTrapGraph
        (treeTransportDist fiveVertexTrapGraph trapMu trapNu) p ∧
      treeTransportDist fiveVertexTrapGraph trapMu trapNu Tm =
        fiveVertexTrapGraph.graphTransportDist trapMu trapNu := by
  have hopt_le : fiveVertexTrapGraph.graphTransportDist trapMu trapNu ≤ 2 := by
    rw [← treeTransportDist_trapTreeStar]
    exact graphTransportDist_le_treeTransportDist fiveVertexTrapGraph
      isWeightVec_trapMu isWeightVec_trapNu trapTreeStar
  have hT₀_val : treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ = 3 :=
    treeTransportDist_trapTree₀
  have hstrict_subopt : fiveVertexTrapGraph.graphTransportDist trapMu trapNu <
      treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ := by
    linarith
  have hno_drop : ∀ S : SpanningTree fiveVertexTrapGraph,
      (stateGraph fiveVertexTrapGraph).Adj trapTree₀ S →
      treeTransportDist fiveVertexTrapGraph trapMu trapNu trapTree₀ ≤
        treeTransportDist fiveVertexTrapGraph trapMu trapNu S := by
    intro S hadj
    rw [hT₀_val]
    obtain ⟨e, _, f, hf_mem, _, hf_not, hS_eq⟩ :=
      (stateGraph_adj_iff fiveVertexTrapGraph).mp hadj
    have hf_edge : f ∈ fiveVertexTrapGraph.edgeSet := S.2.1 hf_mem
    rw [← sum_canonicalTreeFlow_eq_treeTransportDist fiveVertexTrapGraph
      isWeightVec_trapMu isWeightVec_trapNu S]
    have hfeas := isFeasibleFlow_canonicalTreeFlow fiveVertexTrapGraph
      isWeightVec_trapMu isWeightVec_trapNu S
    have hf_cases : f = s(0, 4) ∨ f = s(3, 4) := by
      have hf_mem_set : f ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4)} :
          Set (Sym2 (Fin 5))) :=
        (by simpa [fiveVertexTrapGraph] using hf_edge :
          (f = s(0, 1) ∨ f = s(1, 2) ∨ f = s(2, 3) ∨ f = s(3, 4) ∨ f = s(4, 0) ∨ f = s(1, 4)) ∧
            ¬f.IsDiag).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf_mem_set
      rcases hf_mem_set with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by unfold trapTree₀; decide) hf_not
      · exact absurd (by unfold trapTree₀; decide) hf_not
      · exact absurd (by unfold trapTree₀; decide) hf_not
      · exact Or.inr rfl
      · exact Or.inl (Sym2.eq_swap)
      · exact absurd (by unfold trapTree₀; decide) hf_not
    let φ : Fin 5 → ℝ := if f = s(0, 4) then ![3, 2, 1, 0, 3] else ![3, 2, 1, 0, 1]
    have hlip_S : ∀ d : fiveVertexTrapGraph.Dart,
        canonicalTreeFlow fiveVertexTrapGraph trapMu trapNu S d ≠ 0 →
        φ d.fst - φ d.snd ≤ 1 := by
      intro d hd
      have hdS : s(d.fst, d.snd) ∈ S.1 := by
        by_contra hn
        exact hd (canonicalTreeFlow_apply_of_notMem fiveVertexTrapGraph hn)
      have hdS' : s(d.fst, d.snd) ∈ (S.1 : Set (Sym2 (Fin 5))) := hdS
      rw [hS_eq, Set.mem_insert_iff, Set.mem_sdiff] at hdS'
      have hpb : ∀ {u v : Fin 5}, s(u, v) = s(d.fst, d.snd) →
          |φ u - φ v| ≤ 1 → φ d.fst - φ d.snd ≤ 1 := by
        intro u v huv hb
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rw [abs_le] at hb <;> linarith
      rcases hf_cases with rfl | rfl
      · have hφ : φ = ![3, 2, 1, 0, 3] := by simp [φ]
        rcases hdS' with hf_eq | ⟨hm, _⟩
        · exact hpb hf_eq.symm (by rw [hφ]; simp)
        · change s(d.fst, d.snd) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
          · exact hpb h.symm (by rw [hφ]; simp)
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
      · have hφ : φ = ![3, 2, 1, 0, 1] := by simp [φ]
        rcases hdS' with hf_eq | ⟨hm, _⟩
        · exact hpb hf_eq.symm (by rw [hφ]; simp)
        · change s(d.fst, d.snd) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
          · exact hpb h.symm (by rw [hφ]; simp)
          · exact hpb h.symm (by rw [hφ]; simp; norm_num)
    have hdual : ∑ v : Fin 5, φ v * (trapMu - trapNu) v = 3 := by
      rcases hf_cases with rfl | rfl
      · have hφ : φ = ![3, 2, 1, 0, 3] := by simp [φ]
        rw [hφ]
        simp [trapMu, trapNu, Pi.sub_apply, Fin.sum_univ_succ]
      · have hφ : φ = ![3, 2, 1, 0, 1] := by simp [φ]
        rw [hφ]
        simp [trapMu, trapNu, Pi.sub_apply, Fin.sum_univ_succ]
    rw [← hdual, ← hfeas.incidence_eq, sum_mul_biOrientedIncidence]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hd0 : canonicalTreeFlow fiveVertexTrapGraph trapMu trapNu S d = 0
    · simp [hd0]
    · have hnn := canonicalTreeFlow_nonneg fiveVertexTrapGraph trapMu trapNu S d
      nlinarith [hlip_S d hd0]
  refine ⟨hstrict_subopt, hno_drop, ?_⟩
  rintro ⟨Tm, p, hp, hTm_opt⟩
  cases hp with
  | nil => linarith
  | cons hadj hlt _ => linarith [hno_drop _ hadj]

end FiveVertexPlateauCounterexample

end Papers.arxiv_2608_14839
