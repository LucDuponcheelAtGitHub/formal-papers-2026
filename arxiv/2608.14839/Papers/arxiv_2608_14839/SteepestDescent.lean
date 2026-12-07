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

public import Papers.arxiv_2608_14839.Connectivity

import Mathlib.Topology.Order.Compact

/-!
# Basins, Absence of Suboptimal Local Minima, and Steepest Descent Convergence

This module formalizes Sections 4 and 5 (`\label{sec:no-local-minima}` and
`\label{sec:steepest-descent}`) of Chung and Robertson (`arXiv:2608.14839v1`):

1. **Vertex boundaries and basins in the state graph**:
   `stateGraphBoundary` and `IsBasin` define the vertex boundary $\partial X$ and constant-level
   basins of a functional on $\mathbb{T}(G)$.
2. **Polytope and truncated-flow polyhedron edge descent**:
   `exists_isAdjacentVertex_lt_sum_flowPolytope` proves that every nonoptimal vertex $K_0$ of
   $\mathcal{K}(\mu, \nu)$ admits an adjacent vertex $K_1$ with strictly smaller cost
   $\mathbf{1}^\top K_1 < \mathbf{1}^\top K_0$, and
   `exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope` proves unconditionally (via linear edge
   descent on the truncated feasible-flow polytope $\{J \ge 0 \mid B J = \mu - \nu,\;
   \mathbf{1}^\top J \le |V|\}$) that $K_1$ can always be chosen so that $K_0 + K_1$ contains no
   opposing $2$-cycles or directed cycles.
3. **Unconditional absence of suboptimal basins and strict local minima**:
   `eq_graphTransportDist_of_isBasin` and `treeTransportDist_eq_of_forall_adj_lt` prove
   unconditionally that every basin and every strict neighborhood minimizer of
   $T \mapsto \mathcal{W}_T(\mu, \nu)$ on $\mathbb{T}(G)$ is a global minimizer achieving
   $\mathcal{W}_G(\mu, \nu)$.
4. **Monotone steepest descent and discrete measure step bounds**:
   `exists_plateau_descent_step`, `minImprovementGap`,
   `exists_monotone_descent_walk_convergence`, `le_minImprovementGap_of_int_sub`, and
   `exists_monotone_descent_walk_discrete` establish unconditional convergence to
   $\mathcal{W}_G(\mu, \nu)$ in at most $k \le (|V| - 1) / \delta(\mu, \nu)$ strict descent steps
   and total walk length $p.\mathrm{length} \le |V| \cdot k$, with $\delta(\mu, \nu) \ge \alpha$
   whenever $\mu \ne \nu$ and $\mu - \nu \in \alpha\mathbb{Z}^V$.

## Main declarations

- `Papers.arxiv_2608_14839.stateGraphBoundary`
- `Papers.arxiv_2608_14839.IsBasin`
- `Papers.arxiv_2608_14839.exists_isAdjacentVertex_lt_sum_flowPolytope`
- `Papers.arxiv_2608_14839.exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope`
- `Papers.arxiv_2608_14839.exists_plateau_descent_step`
- `Papers.arxiv_2608_14839.eq_graphTransportDist_of_isBasin`
- `Papers.arxiv_2608_14839.treeTransportDist_eq_of_forall_adj_lt`
- `Papers.arxiv_2608_14839.minImprovementGap`
- `Papers.arxiv_2608_14839.IsMonotoneDescentWalk`
- `Papers.arxiv_2608_14839.exists_monotone_descent_walk_convergence`
- `Papers.arxiv_2608_14839.le_minImprovementGap_of_int_sub`
- `Papers.arxiv_2608_14839.exists_monotone_descent_walk_discrete`

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839v1`, Sections 4–5):
  - `\label{def:basin}`: `stateGraphBoundary`, `IsBasin`.
  - `\label{lem:edge-descent-polytope}`: `exists_isAdjacentVertex_lt_sum_flowPolytope`,
    `exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope`.
  - `\label{thm:no-isolated-basins}`, `\label{thm:intro-basins}`:
    `eq_graphTransportDist_of_isBasin`.
  - `\label{thm:isolated-vertex-minimizers}`: `treeTransportDist_eq_of_forall_adj_lt`.
  - `\label{lem:descent-step}`: `exists_plateau_descent_step`.
  - `\label{thm:steepest-descent-convergence}`: `minImprovementGap`, `IsMonotoneDescentWalk`,
    `exists_monotone_descent_walk_convergence`.
  - `\label{lem:rational-measures-gap}`: `exists_int_mul_treeTransportDist`,
    `le_minImprovementGap_of_int_sub`.
  - `\label{thm:steepest-descent-empirical}`: `exists_monotone_descent_walk_discrete`.

## Formalization Notes

- `\label{lem:descent-step}`, and
  `\label{thm:steepest-descent-empirical}` (`version_05.tex`,
  lines 510–512 and 840–884): because `\label{lem:adjacency-in-K}` requires neutral fiber
  traversal within $\mathsf{k}^{-1}[K_0]$ before crossing to $\mathsf{k}^{-1}[K_1]$, a suboptimal
  spanning tree can sit on a constant-cost plateau with no strictly improving immediate neighbor
  (refuted in `Counterexamples.lean`). Replacing strict every-step descent with bounded-length
  plateau-plus-descent walks (`p.length ≤ |V| * k` with `k ≤ (|V| - 1) / δ`) repairs Lemma 5.1,
  Theorem 5.2, and Theorem 1.6 unconditionally, while Theorems 1.5, 4.2, and 4.3 hold
  unconditionally verbatim as stated in the paper. See `README.md#formalization-notes`.
-/

@[expose] public section

open Convex MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. State Graph Basins and Cycle-Free Polyhedron Edge Descent -/

section BasinsAndEdgeDescent

variable {V : Type*} (G : SimpleGraph V)

/-- The vertex boundary `\partial X` of a subset `X` of spanning trees in `stateGraph G`. -/
def stateGraphBoundary (X : Set (SpanningTree G)) : Set (SpanningTree G) :=
  {S : SpanningTree G | S ∉ X ∧ ∃ T ∈ X, (stateGraph G).Adj S T}

/-- Definitional unfolding of `stateGraphBoundary`. -/
theorem stateGraphBoundary_def (X : Set (SpanningTree G)) :
    stateGraphBoundary G X = {S : SpanningTree G | S ∉ X ∧ ∃ T ∈ X, (stateGraph G).Adj S T} :=
  rfl

/-- Membership characterization for `stateGraphBoundary`. -/
@[simp, grind =]
theorem mem_stateGraphBoundary_iff {X : Set (SpanningTree G)} {S : SpanningTree G} :
    S ∈ stateGraphBoundary G X ↔ S ∉ X ∧ ∃ T ∈ X, (stateGraph G).Adj S T :=
  Iff.rfl

/-- A nonempty set `X` of spanning trees is a **basin** of `g : SpanningTree G → ℝ` on
`stateGraph G` at level `c` if `(stateGraph G).induce X` is connected,
`g` equals `c` on `X`, and `g` is strictly greater than `c` on `stateGraphBoundary G X`. -/
structure IsBasin (g : SpanningTree G → ℝ) (X : Set (SpanningTree G)) (c : ℝ) : Prop where
  nonempty : X.Nonempty
  connected : ((stateGraph G).induce X).Connected
  eq_on : ∀ T ∈ X, g T = c
  gt_boundary : ∀ S ∈ stateGraphBoundary G X, c < g S

/-- **Edge descent at nonoptimal vertices**: if `K₀` is an
extreme point of `flowPolytope G μ ν` with `graphTransportDist G μ ν < ∑ e, K₀ e`, then there
exists an adjacent vertex `K₁` of `flowPolytope G μ ν` with `∑ e, K₁ e < ∑ e, K₀ e`. -/
theorem exists_isAdjacentVertex_lt_sum_flowPolytope [Fintype V] [Fintype G.Dart]
    (hconn : G.Connected) {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K₀ : G.Dart → ℝ} (hK₀_ext : K₀ ∈ (flowPolytope G μ ν).extremePoints ℝ)
    (hK₀_gt : graphTransportDist G μ ν < ∑ e : G.Dart, K₀ e) :
    ∃ K₁ : G.Dart → ℝ, IsAdjacentVertex (flowPolytope G μ ν) K₀ K₁ ∧
      ∑ e : G.Dart, K₁ e < ∑ e : G.Dart, K₀ e := by
  obtain ⟨T_star, hT_star⟩ := exists_treeTransportDist_eq_graphTransportDist G hconn hμ hν
  let costLin : (G.Dart → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun K ↦ ∑ e : G.Dart, K e
      map_add' := fun K₁ K₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r K ↦ by simp [Finset.mul_sum] }
  have hlt : costLin (canonicalTreeFlow G μ ν T_star) < costLin K₀ := by
    change ∑ e : G.Dart, canonicalTreeFlow G μ ν T_star e < ∑ e : G.Dart, K₀ e
    rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T_star, hT_star]
    exact hK₀_gt
  exact (isPolytope_flowPolytope G μ ν).exists_isAdjacentVertex_lt_linear
    hK₀_ext (canonicalTreeFlow_mem_flowPolytope G μ ν T_star) costLin hlt

private def truncatedFlowPolyhedron [Fintype V] [Fintype G.Dart] (μ ν : V → ℝ) :
    Set (G.Dart → ℝ) :=
  {J : G.Dart → ℝ | IsFeasibleFlow G μ ν J ∧ ∑ d : G.Dart, J d ≤ (Fintype.card V : ℝ)}

private lemma sum_le_card_sub_one_of_mem_flowPolytope [Fintype V] [Fintype G.Dart]
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K : G.Dart → ℝ} (hK : K ∈ flowPolytope G μ ν) :
    ∑ d : G.Dart, K d ≤ (Fintype.card V : ℝ) - 1 := by
  let costLin : (G.Dart → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun J ↦ ∑ d : G.Dart, J d
      map_add' := fun J₁ J₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r J ↦ by simp [Finset.mul_sum] }
  have hconv : Convex ℝ {J : G.Dart → ℝ | costLin J ≤ (Fintype.card V : ℝ) - 1} :=
    (convex_Iic ((Fintype.card V : ℝ) - 1)).linear_preimage costLin
  refine convexHull_min (fun _ hmem ↦ ?_) hconv hK
  obtain ⟨T, rfl⟩ := hmem
  change ∑ d : G.Dart, canonicalTreeFlow G μ ν T d ≤ (Fintype.card V : ℝ) - 1
  rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  exact treeTransportDist_le_card_sub_one G hμ hν T

private lemma flowPolytope_subset_truncatedFlowPolyhedron [Fintype V] [Fintype G.Dart]
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    flowPolytope G μ ν ⊆ truncatedFlowPolyhedron G μ ν := by
  intro K hK
  refine ⟨isFeasibleFlow_of_mem_flowPolytope G hμ hν hK, ?_⟩
  have hle := sum_le_card_sub_one_of_mem_flowPolytope G hμ hν hK
  linarith

private lemma isPolytope_truncatedFlowPolyhedron [Fintype V] [Fintype G.Dart]
    (hconn : G.Connected) {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    IsPolytope (truncatedFlowPolyhedron G μ ν) := by
  classical
  let projDart (e : G.Dart) : StrongDual ℝ (G.Dart → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Dart ↦ ℝ) e
  let incCLM (v : V) : StrongDual ℝ (G.Dart → ℝ) :=
    ∑ e : G.Dart,
      (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) • projDart e
  let sumCLM : StrongDual ℝ (G.Dart → ℝ) := ∑ e : G.Dart, projDart e
  let Idx := G.Dart ⊕ V ⊕ V ⊕ Unit
  let l₀ : Idx → StrongDual ℝ (G.Dart → ℝ)
    | Sum.inl d => -projDart d
    | Sum.inr (Sum.inl v) => incCLM v
    | Sum.inr (Sum.inr (Sum.inl v)) => -incCLM v
    | Sum.inr (Sum.inr (Sum.inr ())) => sumCLM
  let c₀ : Idx → ℝ
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl v) => μ v - ν v
    | Sum.inr (Sum.inr (Sum.inl v)) => -(μ v - ν v)
    | Sum.inr (Sum.inr (Sum.inr ())) => (Fintype.card V : ℝ)
  have hinc_eval : ∀ (v : V) (J : G.Dart → ℝ), incCLM v J = biOrientedIncidence G J v := by
    intro v J
    simp only [incCLM, sum_apply, smul_apply,
      projDart, ContinuousLinearMap.proj_apply, smul_eq_mul, biOrientedIncidence_apply]
  have hsum_eval : ∀ J : G.Dart → ℝ, sumCLM J = ∑ e : G.Dart, J e := by
    intro J
    simp [sumCLM, projDart]
  let ev := Fintype.equivFin Idx
  let l : Fin (Fintype.card Idx) → StrongDual ℝ (G.Dart → ℝ) := fun i ↦ l₀ (ev.symm i)
  let c : Fin (Fintype.card Idx) → ℝ := fun i ↦ c₀ (ev.symm i)
  have hP_eq : truncatedFlowPolyhedron G μ ν =
      ⋂ i : Fin (Fintype.card Idx), (l i).supportingHalfspace (c i) := by
    ext J
    simp only [truncatedFlowPolyhedron, Set.mem_ofPred_eq, Set.mem_iInter,
      ContinuousLinearMap.mem_supportingHalfspace_iff]
    constructor
    · rintro ⟨hfeas, hsum⟩ i
      rcases h : ev.symm i with d | v | v | ⟨⟩
      · simp only [l, c, h, l₀, c₀, neg_apply, projDart,
          ContinuousLinearMap.proj_apply]
        linarith [hfeas.nonneg d]
      · simp only [l, c, h, l₀, c₀, hinc_eval]
        have hv := congrFun hfeas.incidence_eq v
        simp only [Pi.sub_apply] at hv
        linarith
      · simp only [l, c, h, l₀, c₀, neg_apply, hinc_eval]
        have hv := congrFun hfeas.incidence_eq v
        simp only [Pi.sub_apply] at hv
        linarith
      · simp only [l, c, h, l₀, c₀, hsum_eval]
        exact hsum
    · intro hall
      have hidx : ∀ idx : Idx, l₀ idx J ≤ c₀ idx := fun idx ↦ by
        simpa [l, c] using hall (ev idx)
      refine ⟨⟨fun d ↦ ?_, ?_⟩, ?_⟩
      · have hd := hidx (Sum.inl d)
        simp only [l₀, c₀, neg_apply, projDart,
          ContinuousLinearMap.proj_apply] at hd
        linarith
      · ext v
        have hv1 := hidx (Sum.inr (Sum.inl v))
        have hv2 := hidx (Sum.inr (Sum.inr (Sum.inl v)))
        simp only [l₀, c₀, neg_apply, hinc_eval] at hv1 hv2
        simp only [Pi.sub_apply]
        linarith
      · simpa [l₀, c₀, hsum_eval] using hidx (Sum.inr (Sum.inr (Sum.inr ())))
  have hclosed : IsClosed (truncatedFlowPolyhedron G μ ν) := by
    rw [hP_eq]
    exact isClosed_iInter fun i ↦ (l i).isClosed_supportingHalfspace (c i)
  have hbox_compact :
      IsCompact (Set.pi Set.univ fun _ : G.Dart ↦ Set.Icc (0 : ℝ) (Fintype.card V : ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcompact : IsCompact (truncatedFlowPolyhedron G μ ν) := by
    refine hbox_compact.of_isClosed_subset hclosed fun J hJ d _ ↦ ⟨hJ.1.nonneg d, ?_⟩
    exact (Finset.single_le_sum (fun e _ ↦ hJ.1.nonneg e) (Finset.mem_univ d)).trans hJ.2
  have hne : (truncatedFlowPolyhedron G μ ν).Nonempty :=
    (nonempty_flowPolytope G hconn μ ν).mono (flowPolytope_subset_truncatedFlowPolyhedron G hμ hν)
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcompact, _, l, c, hP_eq⟩)).2

private lemma canonicalTreeFlow_mem_extremePoints_truncatedFlowPolyhedron
    [Fintype V] [Fintype G.Dart] {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) :
    canonicalTreeFlow G μ ν T ∈ (truncatedFlowPolyhedron G μ ν).extremePoints ℝ := by
  classical
  refine ⟨flowPolytope_subset_truncatedFlowPolyhedron G hμ hν
    (canonicalTreeFlow_mem_flowPolytope G μ ν T), ?_⟩
  intro K₁ hK₁ K₂ hK₂ hopen
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  let K := canonicalTreeFlow G μ ν T
  let D : Finset G.Dart := Finset.univ.filter (fun e : G.Dart ↦ 0 < K e)
  have hD_forest : IsOrientedForest G D := by
    refine ⟨fun d hd hsym ↦ ?_, ?_⟩
    · have hdpos : 0 < canonicalTreeFlow G μ ν T d := (Finset.mem_filter.mp hd).2
      have hsympos : 0 < canonicalTreeFlow G μ ν T d.symm := (Finset.mem_filter.mp hsym).2
      have hdT : s(d.fst, d.snd) ∈ T.1 := by
        by_contra hn
        rw [canonicalTreeFlow_apply_of_notMem G hn] at hdpos
        exact lt_irrefl 0 hdpos
      have hdiff := canonicalTreeFlow_sub_symm G hμ hν T d hdT
      have hadd := canonicalTreeFlow_add_symm G hμ hν T d hdT
      rcases le_total 0 (∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (μ z - ν z)) with hs | hs
      · rw [abs_of_nonneg hs] at hadd; linarith
      · rw [abs_of_nonpos hs] at hadd; linarith
    · refine (isTree_treeGraph G T).isAcyclic.anti (fromEdgeSet_mono ?_)
      intro e he
      have he_mem : e ∈ flowSupportEdges G K := by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact (mem_flowSupportEdges_iff G).mpr ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
      exact Finset.mem_coe.mpr (flowSupportEdges_canonicalTreeFlow_subset G μ ν T he_mem)
  have hsupp_diff : ∀ d : G.Dart, d ∉ D → (K₁ - K₂) d = 0 := by
    intro d hd
    have hKd_le : K d ≤ 0 :=
      not_lt.mp fun hpos ↦ hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hpos⟩)
    have hKd0 : K d = 0 := le_antisymm hKd_le (canonicalTreeFlow_nonneg G μ ν T d)
    have hval : a * K₁ d + b * K₂ d = 0 := by
      simpa [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hKd0] using congrFun hcomb d
    have hK₁0 : K₁ d = 0 := by nlinarith [hK₁.1.nonneg d, hK₂.1.nonneg d]
    have hK₂0 : K₂ d = 0 := by nlinarith [hK₁.1.nonneg d, hK₂.1.nonneg d]
    simp [hK₁0, hK₂0]
  have hB_diff : biOrientedIncidence G (K₁ - K₂) = 0 := by
    rw [map_sub, hK₁.1.incidence_eq, hK₂.1.incidence_eq, sub_self]
  have hdiff0 : K₁ - K₂ = 0 :=
    eq_zero_of_biOrientedIncidence_eq_zero_of_isOrientedForest G
      D.card rfl hD_forest hsupp_diff hB_diff
  have hK₁K₂ : K₁ = K₂ := sub_eq_zero.mp hdiff0
  rw [← hcomb, ← hK₁K₂, ← add_smul, hab, one_smul]

private lemma exists_pm_mem_truncatedFlowPolyhedron_of_slack [Fintype V] [Fintype G.Dart]
    {μ ν : V → ℝ} {J W : G.Dart → ℝ} (hJ : IsFeasibleFlow G μ ν J)
    (hslack : ∑ d : G.Dart, J d < (Fintype.card V : ℝ))
    (hBW : biOrientedIncidence G W = 0)
    (hWsupp : ∀ d : G.Dart, W d ≠ 0 → 0 < J d) :
    ∃ ε : ℝ, 0 < ε ∧ J + ε • W ∈ truncatedFlowPolyhedron G μ ν ∧
      J - ε • W ∈ truncatedFlowPolyhedron G μ ν := by
  classical
  let D_W : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ W d ≠ 0)
  by_cases hD : D_W.Nonempty
  · let ε₁ : ℝ := (1 / 2 : ℝ) * D_W.inf' hD (fun d ↦ J d / |W d|)
    have hε₁_pos : 0 < ε₁ := by
      refine mul_pos (by norm_num) ((Finset.lt_inf'_iff hD).mpr fun d hd ↦ ?_)
      have hWnz : W d ≠ 0 := (Finset.mem_filter.mp hd).2
      exact div_pos (hWsupp d hWnz) (abs_pos.mpr hWnz)
    let S_W : ℝ := ∑ d : G.Dart, |W d|
    have hSW_pos : 0 < S_W := by
      obtain ⟨d₀, hd₀⟩ := hD
      exact lt_of_lt_of_le (abs_pos.mpr (Finset.mem_filter.mp hd₀).2)
        (Finset.single_le_sum (fun d _ ↦ abs_nonneg (W d)) (Finset.mem_univ d₀))
    let gap : ℝ := (Fintype.card V : ℝ) - ∑ d : G.Dart, J d
    have hgap_pos : 0 < gap := sub_pos.mpr hslack
    let ε₂ : ℝ := (1 / 2 : ℝ) * (gap / S_W)
    have hε₂_pos : 0 < ε₂ := mul_pos (by norm_num) (div_pos hgap_pos hSW_pos)
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    have hmem_s : ∀ s : ℝ, |s| ≤ ε → J + s • W ∈ truncatedFlowPolyhedron G μ ν := by
      intro s hs
      have hs₁ : |s| ≤ ε₁ := hs.trans (min_le_left _ _)
      have hs₂ : |s| ≤ ε₂ := hs.trans (min_le_right _ _)
      refine ⟨⟨fun d ↦ ?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hW0 : W d = 0
        · simp [hW0, hJ.nonneg d]
        · have hdD : d ∈ D_W := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hW0⟩
          have hinf_le : D_W.inf' hD (fun e ↦ J e / |W e|) ≤ J d / |W d| := Finset.inf'_le _ hdD
          have habs_pos : 0 < |W d| := abs_pos.mpr hW0
          have hbd : |s| * |W d| ≤ (1 / 2 : ℝ) * J d := by
            calc |s| * |W d| ≤ ε₁ * |W d| := mul_le_mul_of_nonneg_right hs₁ habs_pos.le
              _ = (1 / 2 : ℝ) * (D_W.inf' hD (fun e ↦ J e / |W e|) * |W d|) := by
                dsimp [ε₁]; ring
              _ ≤ (1 / 2 : ℝ) * ((J d / |W d|) * |W d|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hinf_le habs_pos.le) (by norm_num)
              _ = (1 / 2 : ℝ) * J d := by rw [div_mul_cancel₀ _ habs_pos.ne']
          have hneg_abs := neg_abs_le (s * W d)
          rw [abs_mul] at hneg_abs
          linarith [hJ.nonneg d]
      · rw [map_add, map_smul, hJ.incidence_eq, hBW, smul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
        have hsum_sW : ∑ d : G.Dart, s * W d ≤ (1 / 2 : ℝ) * gap := by
          calc ∑ d : G.Dart, s * W d
              ≤ ∑ d : G.Dart, |s * W d| := Finset.sum_le_sum fun d _ ↦ le_abs_self _
            _ = |s| * S_W := by simp_rw [abs_mul]; rw [← Finset.mul_sum]
            _ ≤ ε₂ * S_W := mul_le_mul_of_nonneg_right hs₂ hSW_pos.le
            _ = (1 / 2 : ℝ) * gap := by dsimp [ε₂]; rw [mul_assoc, div_mul_cancel₀ _ hSW_pos.ne']
        dsimp [gap] at hsum_sW
        linarith
    refine ⟨ε, hε_pos, hmem_s ε (by rw [abs_of_pos hε_pos]), ?_⟩
    have hsub_eq : J - ε • W = J + (-ε) • W := by ext d; simp [sub_eq_add_neg]
    rw [hsub_eq]
    exact hmem_s (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hW0 : W = 0 := by
      ext d
      by_contra hnz
      have : d ∈ D_W := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hnz⟩
      rw [hD] at this
      exact Finset.notMem_empty d this
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · rw [hW0, smul_zero, add_zero]; exact ⟨hJ, hslack.le⟩
    · rw [hW0, smul_zero, sub_zero]; exact ⟨hJ, hslack.le⟩

private lemma biOrientedIncidence_twoCycle [Fintype V] [DecidableEq G.Dart] (d₀ : G.Dart) :
    biOrientedIncidence G (fun e : G.Dart ↦ if e = d₀ ∨ e = d₀.symm then (1 : ℝ) else 0) = 0 := by
  classical
  let _ : Fintype G.Dart := finDart G
  ext v
  rw [biOrientedIncidence_apply, Pi.zero_apply]
  have hd₀_ne : d₀ ≠ d₀.symm := fun h ↦
    G.ne_of_adj d₀.adj (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hpull : ∀ e : G.Dart,
      (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
        (if e = d₀ ∨ e = d₀.symm then 1 else 0) =
      if e = d₀ ∨ e = d₀.symm then
        (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) else 0 := by
    intro e; split_ifs <;> ring
  simp_rw [hpull, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun e : G.Dart ↦ e = d₀ ∨ e = d₀.symm) = {d₀, d₀.symm} := by
    ext e; simp
  rw [hfilt, Finset.sum_pair hd₀_ne]
  have hfst_ne : d₀.fst ≠ d₀.snd := G.ne_of_adj d₀.adj
  by_cases h1 : d₀.fst = v <;> by_cases h2 : d₀.snd = v
  · exact False.elim (hfst_ne (h1.trans h2.symm))
  · simp [Dart.symm, h1, h2]
  · simp [Dart.symm, h1, h2]
  · simp [Dart.symm, h1, h2]

private lemma walk_dart_incidence_sum_sd [DecidableEq V] (v : V) {a b : V} (r : G.Walk a b) :
    (r.darts.map fun d : G.Dart ↦
      (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0)).sum =
      (if a = v then (1 : ℝ) else 0) - (if b = v then 1 else 0) := by
  induction r with
  | nil => simp
  | cons _ _ ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma biOrientedIncidence_dirCycle [Fintype V] [DecidableEq G.Dart]
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    biOrientedIncidence G (fun e : G.Dart ↦ if e ∈ p.darts then (1 : ℝ) else 0) = 0 := by
  classical
  let _ : Fintype G.Dart := finDart G
  ext v
  rw [biOrientedIncidence_apply, Pi.zero_apply]
  have hnodup : p.darts.Nodup := hp.isTrail.edges_nodup.of_map Dart.edge
  have hpull : ∀ e : G.Dart,
      (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
        (if e ∈ p.darts then 1 else 0) =
      if e ∈ p.darts.toFinset then
        ((if e.fst = v then (1 : ℝ) else 0) - (if e.snd = v then 1 else 0)) else 0 := by
    intro e
    have hmem_iff : e ∈ p.darts.toFinset ↔ e ∈ p.darts := List.mem_toFinset
    by_cases hm : e ∈ p.darts
    · have hm' : e ∈ p.darts.toFinset := hmem_iff.mpr hm
      have hne : e.fst ≠ e.snd := G.ne_of_adj e.adj
      by_cases h1 : e.fst = v <;> by_cases h2 : e.snd = v
      · exact False.elim (hne (h1.trans h2.symm))
      · simp [hm, hm', h1, h2]
      · simp [hm, hm', h1, h2]
      · simp [hm, hm', h1, h2]
    · have hm' : e ∉ p.darts.toFinset := fun h ↦ hm (hmem_iff.mp h)
      simp [hm, hm']
  simp_rw [hpull]
  rw [Finset.sum_ite_mem, Finset.univ_inter, List.sum_toFinset _ hnodup,
    walk_dart_incidence_sum_sd G v p, sub_self]

private lemma no_cycles_of_mem_extremePoints_truncatedFlowPolyhedron [Fintype V] [Fintype G.Dart]
    {μ ν : V → ℝ} {J : G.Dart → ℝ}
    (hJ_ext : J ∈ (truncatedFlowPolyhedron G μ ν).extremePoints ℝ)
    (hslack : ∑ d : G.Dart, J d < (Fintype.card V : ℝ)) :
    (∀ d : G.Dart, J d = 0 ∨ J d.symm = 0) ∧
      (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < J d) := by
  classical
  have hJ_feas : IsFeasibleFlow G μ ν J := hJ_ext.1.1
  have hzero_of_pert : ∀ W : G.Dart → ℝ,
      biOrientedIncidence G W = 0 → (∀ d : G.Dart, W d ≠ 0 → 0 < J d) → W = 0 := by
    intro W hBW hWsupp
    obtain ⟨ε, hε_pos, hplus, hminus⟩ :=
      exists_pm_mem_truncatedFlowPolyhedron_of_slack G hJ_feas hslack hBW hWsupp
    have hopen : J ∈ openSegment ℝ (J + ε • W) (J - ε • W) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have heq : J + ε • W = J := hJ_ext.2 hplus hminus hopen
    ext d
    have hd := congrFun heq d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd ⊢
    have hmul0 : ε * W d = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hε_pos.ne'
  refine ⟨fun d₀ ↦ ?_, fun u p hp hall ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    have hd1 : 0 < J d₀ := lt_of_le_of_ne (hJ_feas.nonneg d₀) (Ne.symm hboth.1)
    have hd2 : 0 < J d₀.symm := lt_of_le_of_ne (hJ_feas.nonneg d₀.symm) (Ne.symm hboth.2)
    let W : G.Dart → ℝ := fun e ↦ if e = d₀ ∨ e = d₀.symm then 1 else 0
    have hW0 : W = 0 := hzero_of_pert W (biOrientedIncidence_twoCycle G d₀) fun e he ↦ by
      dsimp [W] at he
      split_ifs at he with hor
      · rcases hor with rfl | rfl <;> assumption
      · exact False.elim (he rfl)
    have h1 : W d₀ = 0 := congrFun hW0 d₀
    simp [W] at h1
  · let W : G.Dart → ℝ := fun e ↦ if e ∈ p.darts then 1 else 0
    have hW0 : W = 0 := hzero_of_pert W (biOrientedIncidence_dirCycle G hp) fun e he ↦ by
      dsimp [W] at he
      split_ifs at he with hm
      · exact hall e hm
      · exact False.elim (he rfl)
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ =>
      have h1 : W ⟨(_, _), hadj⟩ = 0 := congrFun hW0 ⟨(_, _), hadj⟩
      simp [W] at h1

/-- **Cycle-free improving polytope edge existence**: at every suboptimal vertex `K₀` of
`flowPolytope G μ ν`, there exists an adjacent vertex `K₁` of `flowPolytope G μ ν` with strictly
smaller total flow cost `∑ e, K₁ e < ∑ e, K₀ e` whose sum `K₀ + K₁` contains no opposing
2-cycles and no positive directed cycles. -/
theorem exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope [Fintype V] [Fintype G.Dart]
    (hconn : G.Connected) {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K₀ : G.Dart → ℝ} (hK₀_ext : K₀ ∈ (flowPolytope G μ ν).extremePoints ℝ)
    (hK₀_gt : graphTransportDist G μ ν < ∑ e : G.Dart, K₀ e) :
    ∃ K₁ : G.Dart → ℝ, IsAdjacentVertex (flowPolytope G μ ν) K₀ K₁ ∧
      ∑ e : G.Dart, K₁ e < ∑ e : G.Dart, K₀ e ∧
      (∀ d : G.Dart, (K₀ + K₁) d = 0 ∨ (K₀ + K₁) d.symm = 0) ∧
      (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < (K₀ + K₁) d) := by
  classical
  let P := truncatedFlowPolyhedron G μ ν
  have hP_poly : IsPolytope P := isPolytope_truncatedFlowPolyhedron G hconn hμ hν
  have hsub : flowPolytope G μ ν ⊆ P := flowPolytope_subset_truncatedFlowPolyhedron G hμ hν
  obtain ⟨T₀, hT₀_eq⟩ := (extremePoints_flowPolytope_eq_range G hμ hν) ▸ hK₀_ext
  have hK₀_extP : K₀ ∈ P.extremePoints ℝ :=
    hT₀_eq ▸ canonicalTreeFlow_mem_extremePoints_truncatedFlowPolyhedron G hμ hν T₀
  obtain ⟨T_star, hT_star⟩ := exists_treeTransportDist_eq_graphTransportDist G hconn hμ hν
  let costLin : (G.Dart → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun J ↦ ∑ e : G.Dart, J e
      map_add' := fun J₁ J₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r J ↦ by simp [Finset.mul_sum] }
  have hK_star_P : canonicalTreeFlow G μ ν T_star ∈ P :=
    hsub (canonicalTreeFlow_mem_flowPolytope G μ ν T_star)
  have hlt_star : costLin (canonicalTreeFlow G μ ν T_star) < costLin K₀ := by
    change ∑ e : G.Dart, canonicalTreeFlow G μ ν T_star e < ∑ e : G.Dart, K₀ e
    rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T_star, hT_star]
    exact hK₀_gt
  obtain ⟨K₁, hadjP, hlt_K⟩ :=
    hP_poly.exists_isAdjacentVertex_lt_linear hK₀_extP hK_star_P costLin hlt_star
  change ∑ e : G.Dart, K₁ e < ∑ e : G.Dart, K₀ e at hlt_K
  have hK₀_le : ∑ e : G.Dart, K₀ e ≤ (Fintype.card V : ℝ) - 1 :=
    sum_le_card_sub_one_of_mem_flowPolytope G hμ hν hK₀_ext.1
  have hK₀_slack : ∑ e : G.Dart, K₀ e < (Fintype.card V : ℝ) := by linarith
  have hK₁_slack : ∑ e : G.Dart, K₁ e < (Fintype.card V : ℝ) := by linarith
  have hK₀_nocyc := no_cycles_of_mem_extremePoints_truncatedFlowPolyhedron G hK₀_extP hK₀_slack
  have hK₁_nocyc := no_cycles_of_mem_extremePoints_truncatedFlowPolyhedron G hadjP.2.1 hK₁_slack
  have hK₁_mem_flow : K₁ ∈ flowPolytope G μ ν :=
    mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle G hconn hμ hν
      hadjP.2.1.1.1 hK₁_nocyc.1 hK₁_nocyc.2
  have hK₁_ext_flow : K₁ ∈ (flowPolytope G μ ν).extremePoints ℝ :=
    ⟨hK₁_mem_flow, fun x hx y hy hopen ↦ hadjP.2.1.2 (hsub hx) (hsub hy) hopen⟩
  have hfaceP : IsFace P (segment ℝ K₀ K₁) := hadjP.isEdge.1
  have hface_flow : IsFace (flowPolytope G μ ν) (segment ℝ K₀ K₁) := by
    rw [(isPolytope_flowPolytope G μ ν).isFace_iff_convex_and_isExtreme]
    refine ⟨convex_segment K₀ K₁,
      ⟨(convex_flowPolytope G μ ν).segment_subset hK₀_ext.1 hK₁_mem_flow,
        fun x hx y hy z hz hopen ↦
          hfaceP.isExtreme.left_mem_of_mem_openSegment (hsub hx) (hsub hy) hz hopen⟩⟩
  have hadj_flow : IsAdjacentVertex (flowPolytope G μ ν) K₀ K₁ :=
    ⟨hK₀_ext, hK₁_ext_flow, hadjP.ne, hface_flow, hadjP.isEdge.2.1, hadjP.isEdge.2.2⟩
  let Kmid : G.Dart → ℝ := (1 / 2 : ℝ) • (K₀ + K₁)
  have hKmid_open : Kmid ∈ openSegment ℝ K₀ K₁ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [Kmid, smul_add]⟩
  have hKmid_P : Kmid ∈ P := hfaceP.subset (openSegment_subset_segment ℝ K₀ K₁ hKmid_open)
  have hKmid_slack : ∑ d : G.Dart, Kmid d < (Fintype.card V : ℝ) := by
    simp only [Kmid, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    linarith
  have hprop_diff : ∀ W : G.Dart → ℝ,
      biOrientedIncidence G W = 0 → (∀ d : G.Dart, W d ≠ 0 → 0 < Kmid d) →
      ∃ t : ℝ, W = t • (K₀ - K₁) := by
    intro W hBW hWsupp
    obtain ⟨ε, hε_pos, hplus, hminus⟩ :=
      exists_pm_mem_truncatedFlowPolyhedron_of_slack G hKmid_P.1 hKmid_slack hBW hWsupp
    have hmid_combo : (1 / 2 : ℝ) • (Kmid + ε • W) + (1 / 2 : ℝ) • (Kmid - ε • W) = Kmid := by
      module
    have hplus_seg : Kmid + ε • W ∈ segment ℝ K₀ K₁ := by
      refine hfaceP.mem_left_of_open_combo hplus hminus (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12, hmid_combo]
      exact openSegment_subset_segment ℝ K₀ K₁ hKmid_open
    obtain ⟨a, b, _, _, hab, hseg_eq⟩ := hplus_seg
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at hseg_eq
    refine ⟨(1 / 2 - b) / ε, ?_⟩
    have hW_eq : ε • W = (1 / 2 - b) • (K₀ - K₁) := by
      ext d
      have hd := congrFun hseg_eq d
      simp only [Kmid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
      linarith
    calc W = ε⁻¹ • (ε • W) := by rw [smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      _ = ε⁻¹ • ((1 / 2 - b) • (K₀ - K₁)) := by rw [hW_eq]
      _ = ((1 / 2 - b) / ε) • (K₀ - K₁) := by simp only [smul_smul, div_eq_inv_mul]
  have hK₀_feas : IsFeasibleFlow G μ ν K₀ := hK₀_extP.1.1
  have hK₁_feas : IsFeasibleFlow G μ ν K₁ := hadjP.2.1.1.1
  refine ⟨K₁, hadj_flow, hlt_K, fun d₀ ↦ ?_, fun u p hp hall ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    have hd1 : 0 < (K₀ + K₁) d₀ :=
      lt_of_le_of_ne (add_nonneg (hK₀_feas.nonneg d₀) (hK₁_feas.nonneg d₀)) (Ne.symm hboth.1)
    have hd2 : 0 < (K₀ + K₁) d₀.symm :=
      lt_of_le_of_ne (add_nonneg (hK₀_feas.nonneg d₀.symm) (hK₁_feas.nonneg d₀.symm))
        (Ne.symm hboth.2)
    let W : G.Dart → ℝ := fun e ↦ if e = d₀ ∨ e = d₀.symm then 1 else 0
    obtain ⟨t, ht⟩ := hprop_diff W (biOrientedIncidence_twoCycle G d₀) fun e he ↦ by
      dsimp [W] at he
      split_ifs at he with hor
      · simp only [Kmid, Pi.smul_apply, smul_eq_mul]
        rcases hor with rfl | rfl <;> linarith
      · exact False.elim (he rfl)
    have hWd₀ : t * (K₀ d₀ - K₁ d₀) = 1 := by
      simpa [W] using (congrFun ht d₀).symm
    have hWsym : t * (K₀ d₀.symm - K₁ d₀.symm) = 1 := by
      simpa [W] using (congrFun ht d₀.symm).symm
    have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at hWd₀
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have h1 : 0 < K₁ d₀ := by nlinarith [hK₀_feas.nonneg d₀]
      have h2 : 0 < K₁ d₀.symm := by nlinarith [hK₀_feas.nonneg d₀.symm]
      rcases hK₁_nocyc.1 d₀ with h0 | h0 <;> linarith
    · have h1 : 0 < K₀ d₀ := by nlinarith [hK₁_feas.nonneg d₀]
      have h2 : 0 < K₀ d₀.symm := by nlinarith [hK₁_feas.nonneg d₀.symm]
      rcases hK₀_nocyc.1 d₀ with h0 | h0 <;> linarith
  · let W : G.Dart → ℝ := fun e ↦ if e ∈ p.darts then 1 else 0
    obtain ⟨t, ht⟩ := hprop_diff W (biOrientedIncidence_dirCycle G hp) fun e he ↦ by
      dsimp [W] at he
      split_ifs at he with hm
      · have hpos := hall e hm
        simp only [Kmid, Pi.smul_apply, smul_eq_mul]
        linarith
      · exact False.elim (he rfl)
    have hex_d₀ : ∃ d₀ : G.Dart, d₀ ∈ p.darts := by
      cases p with
      | nil => exact False.elim (hp.ne_nil rfl)
      | cons hadj _ => exact ⟨⟨(_, _), hadj⟩, List.mem_cons_self⟩
    obtain ⟨d₀, hd₀⟩ := hex_d₀
    have hWd₀ : t * (K₀ d₀ - K₁ d₀) = 1 := by
      simpa [W, hd₀] using (congrFun ht d₀).symm
    have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at hWd₀
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · refine hK₁_nocyc.2 u p hp fun d hd ↦ ?_
      have hWd : t * (K₀ d - K₁ d) = 1 := by simpa [W, hd] using (congrFun ht d).symm
      nlinarith [hK₀_feas.nonneg d]
    · refine hK₀_nocyc.2 u p hp fun d hd ↦ ?_
      have hWd : t * (K₀ d - K₁ d) = 1 := by simpa [W, hd] using (congrFun ht d).symm
      nlinarith [hK₁_feas.nonneg d]

/-- **Plateau-plus-descent step (repaired `\label{lem:descent-step}`)**: for any suboptimal
spanning tree `T` (`graphTransportDist G μ ν < treeTransportDist G μ ν T`), there exist spanning
trees `S₁, S₂` and a walk `w` from `T` to `S₁` of length at most `Fintype.card V - 1` along which
`treeTransportDist G μ ν` remains equal to `treeTransportDist G μ ν T`, followed by an edge
`(stateGraph G).Adj S₁ S₂` with `treeTransportDist G μ ν S₂ < treeTransportDist G μ ν T`. -/
theorem exists_plateau_descent_step [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {T : SpanningTree G} (hT_gt : graphTransportDist G μ ν < treeTransportDist G μ ν T) :
    ∃ (S₁ S₂ : SpanningTree G) (w : (stateGraph G).Walk T S₁),
      w.length ≤ Fintype.card V - 1 ∧
      (∀ W ∈ w.support, treeTransportDist G μ ν W = treeTransportDist G μ ν T) ∧
      (stateGraph G).Adj S₁ S₂ ∧
      treeTransportDist G μ ν S₂ < treeTransportDist G μ ν T := by
  classical
  let _ : Fintype G.Dart := finDart G
  let K₀ : G.Dart → ℝ := canonicalTreeFlow G μ ν T
  have hK₀_gt : graphTransportDist G μ ν < ∑ e : G.Dart, K₀ e := by
    rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
    exact hT_gt
  obtain ⟨K₁, hadj_K, hlt_K, hno2, hnodir⟩ :=
    exists_cycleFree_isAdjacentVertex_lt_sum_flowPolytope G hconn hμ hν
      (canonicalTreeFlow_mem_extremePoints G hμ hν T) hK₀_gt
  obtain ⟨S₁, S₂, hT_mem, hS₁_mem, wf, hwf_len, hS₁_eq, hS₂_eq, hadj_S⟩ :=
    exists_fiber_walk_then_adj_of_isAdjacentVertex G hconn hμ hν hadj_K hno2 hnodir rfl
  let emb : ((stateGraph G).induce (treesContaining G (flowSupportEdges G K₀))) →g stateGraph G :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  refine ⟨S₁, S₂, wf.map emb, by simpa using hwf_len, fun W hW ↦ ?_, hadj_S, ?_⟩
  · rw [Walk.support_map, List.mem_map] at hW
    obtain ⟨X, _, rfl⟩ := hW
    have hX_flow : canonicalTreeFlow G μ ν X.1 = K₀ :=
      (fiber_canonicalTreeFlow_eq G hμ hν T X.1).mpr X.2
    change treeTransportDist G μ ν X.1 = treeTransportDist G μ ν T
    rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν X.1, hX_flow,
      sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  · rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν S₂, hS₂_eq,
      ← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
    exact hlt_K

/-- **Absence of suboptimal basins**:
every basin `X` of `T ↦ treeTransportDist G μ ν T` on `stateGraph G` at level `c` satisfies
`c = graphTransportDist G μ ν`. -/
theorem eq_graphTransportDist_of_isBasin [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {X : Set (SpanningTree G)} {c : ℝ}
    (hbasin : IsBasin G (treeTransportDist G μ ν) X c) :
    c = graphTransportDist G μ ν := by
  obtain ⟨T₀, hT₀_mem⟩ := hbasin.nonempty
  have hT₀_val : treeTransportDist G μ ν T₀ = c := hbasin.eq_on T₀ hT₀_mem
  have hle_c : graphTransportDist G μ ν ≤ c :=
    hT₀_val ▸ graphTransportDist_le_treeTransportDist G hμ hν T₀
  refine le_antisymm ?_ hle_c
  by_contra hlt_c
  push Not at hlt_c
  obtain ⟨S₁, S₂, w, _, hw_eq, hadj_S, hS₂_lt⟩ :=
    exists_plateau_descent_step G hconn hμ hν (hT₀_val.symm ▸ hlt_c)
  let w' : (stateGraph G).Walk T₀ S₂ := w.append (Walk.cons hadj_S Walk.nil)
  have hw'_le : ∀ W ∈ w'.support, treeTransportDist G μ ν W ≤ c := by
    intro W hW
    rw [Walk.support_append] at hW
    rcases List.mem_append.mp hW with h1 | h2
    · rw [hw_eq W h1, hT₀_val]
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at h2
      rcases List.mem_singleton.mp h2 with rfl
      linarith
  have hS₂_notMem : S₂ ∉ X := fun hS₂_mem ↦ by
    have h1 := hbasin.eq_on S₂ hS₂_mem
    linarith
  have hexit : ∀ {A B : SpanningTree G} (q : (stateGraph G).Walk A B),
      A ∈ X → B ∉ X → (∀ W ∈ q.support, treeTransportDist G μ ν W ≤ c) → False := by
    intro A B q
    induction q with
    | nil => intro hA hB _; exact hB hA
    | @cons U V' Z huv q_rest ih =>
      intro hU hZ hsupp
      by_cases hV' : V' ∈ X
      · exact ih hV' hZ fun W hW ↦ hsupp W (List.mem_cons_of_mem U hW)
      · have hbd : V' ∈ stateGraphBoundary G X := ⟨hV', U, hU, huv.symm⟩
        have hgt := hbasin.gt_boundary V' hbd
        have hle := hsupp V' (List.mem_cons_of_mem U (Walk.start_mem_support q_rest))
        linarith
  exact hexit w' hT₀_mem hS₂_notMem hw'_le

/-- **Absence of strict suboptimal local minima**:
if `T₀` has strictly smaller transport cost than every neighbor `S ~ T₀` in `stateGraph G`,
then `treeTransportDist G μ ν T₀ = graphTransportDist G μ ν`. -/
theorem treeTransportDist_eq_of_forall_adj_lt [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {T₀ : SpanningTree G}
    (hstrict : ∀ S : SpanningTree G, (stateGraph G).Adj T₀ S →
      treeTransportDist G μ ν T₀ < treeTransportDist G μ ν S) :
    treeTransportDist G μ ν T₀ = graphTransportDist G μ ν := by
  refine eq_graphTransportDist_of_isBasin G hconn hμ hν
    ⟨⟨T₀, Set.mem_singleton T₀⟩, ?_, fun T hT ↦ by rw [Set.mem_singleton_iff.mp hT], ?_⟩
  · refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact SimpleGraph.Reachable.refl _
  · intro S ⟨_, T, hT_eq, hadj⟩
    rw [Set.mem_singleton_iff.mp hT_eq] at hadj
    exact hstrict S hadj.symm

end BasinsAndEdgeDescent

/-! ### 2. Monotone Steepest Descent Convergence and Discrete Step Bounds -/

section SteepestDescentConvergence

variable {V : Type*} (G : SimpleGraph V)

/-- Minimum positive improvement gap `\delta(\mu, \nu) > 0` between spanning trees with distinct
transport costs (defaulting to `1` when all spanning trees have equal transport cost). -/
noncomputable def minImprovementGap [Fintype V] (μ ν : V → ℝ) : ℝ := by
  classical
  let vals : Finset ℝ := Finset.univ.image (fun T : SpanningTree G ↦ treeTransportDist G μ ν T)
  let diffs : Finset ℝ := vals.offDiag.image (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
  exact if h : diffs.Nonempty then diffs.inf' h id else 1

/-- Positivity of `minImprovementGap G μ ν`. -/
theorem minImprovementGap_pos [Fintype V] (μ ν : V → ℝ) : 0 < minImprovementGap G μ ν := by
  classical
  unfold minImprovementGap
  dsimp only
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
  · exact zero_lt_one

/-- Lower bound
`minImprovementGap G μ ν ≤ |treeTransportDist G μ ν T₁ - treeTransportDist G μ ν T₂|`
for any two spanning trees `T₁, T₂` with distinct transport costs. -/
theorem minImprovementGap_le_abs_sub [Fintype V] {μ ν : V → ℝ} {T₁ T₂ : SpanningTree G}
    (hne : treeTransportDist G μ ν T₁ ≠ treeTransportDist G μ ν T₂) :
    minImprovementGap G μ ν ≤ |treeTransportDist G μ ν T₁ - treeTransportDist G μ ν T₂| := by
  classical
  unfold minImprovementGap
  dsimp only
  have hmem_off :
      (treeTransportDist G μ ν T₁, treeTransportDist G μ ν T₂) ∈
        (Finset.univ.image (fun T : SpanningTree G ↦ treeTransportDist G μ ν T)).offDiag :=
    Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ T₁),
       Finset.mem_image_of_mem _ (Finset.mem_univ T₂), hne⟩
  have hmem :
      |treeTransportDist G μ ν T₁ - treeTransportDist G μ ν T₂| ∈
        (Finset.univ.image (fun T : SpanningTree G ↦ treeTransportDist G μ ν T)).offDiag.image
          (fun p : ℝ × ℝ ↦ |p.1 - p.2|) :=
    Finset.mem_image_of_mem _ hmem_off
  split_ifs with h
  · exact Finset.inf'_le id hmem
  · exact False.elim (h ⟨_, hmem⟩)

/-- A walk in `stateGraph G` along which `g` is monotone non-increasing, tracking the number `k`
of strict descent edges `g V' < g U`. -/
inductive IsMonotoneDescentWalk (g : SpanningTree G → ℝ) :
    {S T : SpanningTree G} → (stateGraph G).Walk S T → ℕ → Prop
  | nil (T : SpanningTree G) :
      IsMonotoneDescentWalk g SimpleGraph.Walk.nil 0
  | cons_eq {U V' W : SpanningTree G} {k : ℕ} (h : (stateGraph G).Adj U V')
      (heq : g V' = g U) (p : (stateGraph G).Walk V' W) :
      IsMonotoneDescentWalk g p k → IsMonotoneDescentWalk g (SimpleGraph.Walk.cons h p) k
  | cons_lt {U V' W : SpanningTree G} {k : ℕ} (h : (stateGraph G).Adj U V')
      (hlt : g V' < g U) (p : (stateGraph G).Walk V' W) :
      IsMonotoneDescentWalk g p k → IsMonotoneDescentWalk g (SimpleGraph.Walk.cons h p) (k + 1)

/-- Each strict descent step reduces `treeTransportDist G μ ν` by at least `minImprovementGap`. -/
theorem IsMonotoneDescentWalk.mul_minImprovementGap_le [Fintype V] {μ ν : V → ℝ}
    {S T : SpanningTree G} {p : (stateGraph G).Walk S T} {k : ℕ}
    (hp : IsMonotoneDescentWalk G (treeTransportDist G μ ν) p k) :
    (k : ℝ) * minImprovementGap G μ ν ≤ treeTransportDist G μ ν S - treeTransportDist G μ ν T := by
  induction hp with
  | nil _ => simp
  | cons_eq _ heq _ _ ih => linarith
  | @cons_lt U V' W k _ hlt _ _ ih =>
    have hgap : minImprovementGap G μ ν ≤
        treeTransportDist G μ ν U - treeTransportDist G μ ν V' := by
      have h1 := minImprovementGap_le_abs_sub G (ne_of_gt hlt)
      rwa [abs_of_pos (sub_pos.mpr hlt)] at h1
    push_cast
    linarith

private lemma isMonotoneDescentWalk_append_const {g : SpanningTree G → ℝ} {c : ℝ}
    {U S₁ S₂ Tₘ : SpanningTree G} {k : ℕ}
    (q : (stateGraph G).Walk U S₁) (hq : ∀ Z ∈ q.support, g Z = c)
    (hadj : (stateGraph G).Adj S₁ S₂) (hS₂ : g S₂ < c)
    (p_rest : (stateGraph G).Walk S₂ Tₘ) (hp_rest : IsMonotoneDescentWalk G g p_rest k) :
    IsMonotoneDescentWalk G g (q.append (Walk.cons hadj p_rest)) (k + 1) := by
  induction q with
  | @nil u =>
    have hu : g u = c := hq u (Walk.start_mem_support _)
    exact IsMonotoneDescentWalk.cons_lt hadj (hu ▸ hS₂) p_rest hp_rest
  | @cons X Y Z hxy q_tail ih =>
    have hX : g X = c := hq X (Walk.start_mem_support _)
    have hY : g Y = c := hq Y (List.mem_cons_of_mem X (Walk.start_mem_support _))
    exact IsMonotoneDescentWalk.cons_eq hxy (hY.trans hX.symm)
      (q_tail.append (Walk.cons hadj p_rest))
      (ih (fun B hB ↦ hq B (List.mem_cons_of_mem X hB)) hadj)

/-- **Monotone steepest descent convergence (repaired `\label{thm:steepest-descent-convergence}`)**:
for any initial spanning tree `T`, there exist an optimal spanning tree `Tₘ`, a monotone walk
`p : (stateGraph G).Walk T Tₘ`, and a strict-descent step count `k` satisfying
`p.length ≤ Fintype.card V * k`,
`(k : ℝ) ≤ (Fintype.card V - 1 : ℝ) / minImprovementGap G μ ν`, and
`treeTransportDist G μ ν Tₘ = graphTransportDist G μ ν`. -/
theorem exists_monotone_descent_walk_convergence [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) :
    ∃ (Tₘ : SpanningTree G) (p : (stateGraph G).Walk T Tₘ) (k : ℕ),
      IsMonotoneDescentWalk G (treeTransportDist G μ ν) p k ∧
      p.length ≤ Fintype.card V * k ∧
      (k : ℝ) ≤ (Fintype.card V - 1 : ℝ) / minImprovementGap G μ ν ∧
      treeTransportDist G μ ν Tₘ = graphTransportDist G μ ν := by
  classical
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hex_walk : ∀ (N : ℕ) (A : SpanningTree G),
      (Finset.univ.filter (fun S : SpanningTree G ↦
        treeTransportDist G μ ν S < treeTransportDist G μ ν A)).card = N →
      ∃ (Tₘ : SpanningTree G) (p : (stateGraph G).Walk A Tₘ) (k : ℕ),
        IsMonotoneDescentWalk G (treeTransportDist G μ ν) p k ∧
        p.length ≤ Fintype.card V * k ∧
        treeTransportDist G μ ν Tₘ = graphTransportDist G μ ν := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro A hN
      by_cases hopt : treeTransportDist G μ ν A = graphTransportDist G μ ν
      · exact ⟨A, Walk.nil, 0, IsMonotoneDescentWalk.nil A, by simp, hopt⟩
      · have hgt : graphTransportDist G μ ν < treeTransportDist G μ ν A :=
          lt_of_le_of_ne (graphTransportDist_le_treeTransportDist G hμ hν A) (Ne.symm hopt)
        obtain ⟨S₁, S₂, w, hw_len, hw_eq, hadj_S, hS₂_lt⟩ :=
          exists_plateau_descent_step G hconn hμ hν hgt
        have hcard_lt :
            (Finset.univ.filter (fun S : SpanningTree G ↦
              treeTransportDist G μ ν S < treeTransportDist G μ ν S₂)).card < N := by
          rw [← hN]
          refine Finset.card_lt_card ⟨fun S hS ↦ ?_, fun hsub ↦ ?_⟩
          · have hlt := (Finset.mem_filter.mp hS).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hlt.trans hS₂_lt⟩
          · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ S₂, hS₂_lt⟩)
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        obtain ⟨Tₘ, p_rest, k_rest, hp_rest, hlen_rest, hTₘ_opt⟩ := ih _ hcard_lt S₂ rfl
        have hlen_tot :
            (w.append (Walk.cons hadj_S p_rest)).length ≤ Fintype.card V * (k_rest + 1) := by
          simp only [Walk.length_append, Walk.length_cons, Nat.mul_succ]
          omega
        exact ⟨Tₘ, w.append (Walk.cons hadj_S p_rest), k_rest + 1,
          isMonotoneDescentWalk_append_const G w hw_eq hadj_S hS₂_lt p_rest hp_rest,
          hlen_tot, hTₘ_opt⟩
  obtain ⟨Tₘ, p, k, hp, hlen, hTₘ_opt⟩ := hex_walk _ T rfl
  refine ⟨Tₘ, p, k, hp, hlen, ?_, hTₘ_opt⟩
  have hmul := hp.mul_minImprovementGap_le G
  have hT_le : treeTransportDist G μ ν T ≤ (Fintype.card V - 1 : ℝ) :=
    treeTransportDist_le_card_sub_one G hμ hν T
  have hTₘ_nn : 0 ≤ treeTransportDist G μ ν Tₘ := treeTransportDist_nonneg G hμ hν Tₘ
  rw [le_div_iff₀ (minImprovementGap_pos G μ ν)]
  linarith

/-- **Integrality of tree transport distances (`\label{lem:rational-measures-gap}` helper)**:
if `0 ≤ α` and `μ - ν ∈ α ℤ^V`, then `treeTransportDist G μ ν T` is a natural-number multiple
of `α` for every spanning tree `T`. -/
theorem exists_int_mul_treeTransportDist [Fintype V] {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) {α : ℝ} (hα : 0 ≤ α)
    (hdisc : ∀ x : V, ∃ k : ℤ, μ x - ν x = (k : ℝ) * α) (T : SpanningTree G) :
    ∃ m : ℕ, treeTransportDist G μ ν T = (m : ℝ) * α := by
  classical
  let _ : Fintype G.Dart := finDart G
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  choose k hk using hdisc
  have hdart : ∀ d : G.Dart, ∃ m : ℕ, canonicalTreeFlow G μ ν T d = (m : ℝ) * α := by
    intro d
    by_cases he : s(d.fst, d.snd) ∈ T.1
    · rw [canonicalTreeFlow_apply_of_mem G he]
      let K_int : ℤ := ∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, k z
      have hsum_eq : ∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (μ z - ν z) = (K_int : ℝ) * α := by
        have h1 : ∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (μ z - ν z) =
            ∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (k z : ℝ) * α :=
          Finset.sum_congr rfl fun z _ ↦ hk z
        rw [h1, ← Finset.sum_mul, Int.cast_sum]
      rw [hsum_eq]
      by_cases hK_le : K_int ≤ 0
      · refine ⟨0, ?_⟩
        rw [Nat.cast_zero, zero_mul, max_eq_right]
        exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hK_le) hα
      · have hK_nonneg : 0 ≤ K_int := le_of_not_ge hK_le
        refine ⟨K_int.toNat, ?_⟩
        have hcast : ((K_int.toNat : ℕ) : ℝ) = (K_int : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hK_nonneg
        rw [hcast, max_eq_left]
        exact mul_nonneg (by exact_mod_cast hK_nonneg) hα
    · exact ⟨0, by rw [canonicalTreeFlow_apply_of_notMem G he, Nat.cast_zero, zero_mul]⟩
  choose m hm using hdart
  refine ⟨∑ d : G.Dart, m d, ?_⟩
  simp_rw [hm, ← Finset.sum_mul, Nat.cast_sum]

/-- **Gap lower bound for discrete measures**:
if `μ ≠ ν`, `0 < α`, and `μ - ν ∈ α ℤ^V`, then `α ≤ minImprovementGap G μ ν`. -/
theorem le_minImprovementGap_of_int_sub [Fintype V] {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (hne : μ ≠ ν) {α : ℝ} (hα : 0 < α)
    (hdisc : ∀ x : V, ∃ k : ℤ, μ x - ν x = (k : ℝ) * α) :
    α ≤ minImprovementGap G μ ν := by
  have hα_le_one : α ≤ 1 := by
    obtain ⟨x, hx_ne⟩ := Function.ne_iff.mp hne
    obtain ⟨k, hk⟩ := hdisc x
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hx_ne
      have h0 : μ x - ν x = 0 := by simp [hk, hk0]
      linarith
    have h1_le_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk_ne
    have hμ_le1 : μ x ≤ 1 := by
      rw [← hμ.sum_eq_one]
      exact Finset.single_le_sum (fun z _ ↦ hμ.nonneg z) (Finset.mem_univ x)
    have hν_le1 : ν x ≤ 1 := by
      rw [← hν.sum_eq_one]
      exact Finset.single_le_sum (fun z _ ↦ hν.nonneg z) (Finset.mem_univ x)
    have habs_diff_le1 : |μ x - ν x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hμ.nonneg x], by linarith [hν.nonneg x]⟩
    have hα_le_abs : α ≤ |μ x - ν x| := by
      rw [hk, abs_mul, abs_of_pos hα]
      nlinarith
    exact hα_le_abs.trans habs_diff_le1
  have hpair_ge : ∀ T₁ T₂ : SpanningTree G,
      treeTransportDist G μ ν T₁ ≠ treeTransportDist G μ ν T₂ →
      α ≤ |treeTransportDist G μ ν T₁ - treeTransportDist G μ ν T₂| := by
    intro T₁ T₂ hne_T
    obtain ⟨m₁, hm₁⟩ := exists_int_mul_treeTransportDist G hμ hν hα.le hdisc T₁
    obtain ⟨m₂, hm₂⟩ := exists_int_mul_treeTransportDist G hμ hν hα.le hdisc T₂
    have hm_ne : m₁ ≠ m₂ := fun heq ↦ hne_T (by rw [hm₁, hm₂, heq])
    rw [hm₁, hm₂]
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by nlinarith)]
      nlinarith
    · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by nlinarith)]
      nlinarith
  unfold minImprovementGap
  dsimp only
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨T₁, hT₁_u, hT₁⟩ := Finset.mem_image.mp hp1
    obtain ⟨T₂, hT₂_u, hT₂⟩ := Finset.mem_image.mp hp2
    clear hT₁_u hT₂_u h hp hd hp1 hp2
    rw [← hT₁, ← hT₂] at hpne ⊢
    exact hpair_ge T₁ T₂ hpne
  · exact hα_le_one

/-- **Polynomial convergence for discrete measures
(repaired `\label{thm:steepest-descent-empirical}`)**:
if `0 < α` and `μ - ν ∈ α ℤ^V`, then from any initial spanning tree `T`, monotone steepest descent
reaches an optimal spanning tree `Tₘ` in `k` strict descent steps with
`p.length ≤ Fintype.card V * k` and `(k : ℝ) ≤ (Fintype.card V - 1) / α`. -/
theorem exists_monotone_descent_walk_discrete [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {α : ℝ} (hα : 0 < α) (hdisc : ∀ x : V, ∃ k : ℤ, μ x - ν x = (k : ℝ) * α)
    (T : SpanningTree G) :
    ∃ (Tₘ : SpanningTree G) (p : (stateGraph G).Walk T Tₘ) (k : ℕ),
      IsMonotoneDescentWalk G (treeTransportDist G μ ν) p k ∧
      p.length ≤ Fintype.card V * k ∧
      (k : ℝ) ≤ (Fintype.card V - 1 : ℝ) / α ∧
      treeTransportDist G μ ν Tₘ = graphTransportDist G μ ν := by
  have hcard_ge : (1 : ℝ) ≤ Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    exact_mod_cast hpos
  by_cases hne : μ = ν
  · subst hne
    have hzero_tree : ∀ S : SpanningTree G, treeTransportDist G μ μ S = 0 := by
      intro S
      let _ : Fintype G.Dart := finDart G
      rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hμ S]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases he : s(e.fst, e.snd) ∈ S.1
      · rw [canonicalTreeFlow_apply_of_mem G he]
        simp
      · exact canonicalTreeFlow_apply_of_notMem G he
    obtain ⟨T_star, hT_star⟩ := exists_treeTransportDist_eq_graphTransportDist G hconn hμ hμ
    have hopt_zero : graphTransportDist G μ μ = 0 := by
      rw [← hT_star, hzero_tree T_star]
    exact ⟨T, Walk.nil, 0, IsMonotoneDescentWalk.nil T, by simp,
      by simpa using div_nonneg (by linarith : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1) hα.le,
      by rw [hzero_tree T, hopt_zero]⟩
  · obtain ⟨Tₘ, p, k, hp, hlen, hk_le, hTₘ_opt⟩ :=
      exists_monotone_descent_walk_convergence G hconn hμ hν T
    refine ⟨Tₘ, p, k, hp, hlen, hk_le.trans ?_, hTₘ_opt⟩
    exact div_le_div_of_nonneg_left (by linarith) hα
      (le_minImprovementGap_of_int_sub G hμ hν hne hα hdisc)

end SteepestDescentConvergence

end Papers.arxiv_2608_14839
