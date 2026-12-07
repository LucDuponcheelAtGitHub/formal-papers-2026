module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.MinCostFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_19417.BfsBipartization
public import Papers.arxiv_2603_19417.GraphTransform
public import Papers.arxiv_2603_19417.MilpBipartization
public import TauCeti.Combinatorics.Network.Excess
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Applications to Circuit Splitting, Linear Programming, and Network Flows

This module formalizes the three application models in Sections 1 and 3.1--3.2 of
Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM*
(`arXiv:2603.19417v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19417».circuitResistorsGraphProblem`,
  `Papers.«arxiv-2603.19417».circuitResistorsGraphProblem_ones_eq`,
  `Papers.«arxiv-2603.19417».circuitKclFeasible_iff_sum_eq_zero`,
  `Papers.«arxiv-2603.19417».exists_circuitResistors_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».circuitOptimalCurrent`,
  `Papers.«arxiv-2603.19417».circuitOptimalCurrent_unique`,
  `Papers.«arxiv-2603.19417».circuitSplitTwoBlock`,
  `Papers.«arxiv-2603.19417».circuitSplitTwoBlock_isFeasible_equiv`,
  `Papers.«arxiv-2603.19417».circuitSplitTwoBlock_isOptimal_iff`,
  `Papers.«arxiv-2603.19417».circuitSplitTwoBlock_other_splits_iff`,
  `Papers.«arxiv-2603.19417».circuitSplit_concrete_witness`: Example 1 resistive triangle
  circuit, closed-form unique minimum-power current, all three edge-split two-block
  formulations, and the Fig. 2 numerical witness.
- `Papers.«arxiv-2603.19417».GenericLpFeasible`,
  `Papers.«arxiv-2603.19417».GenericLpOptimal`,
  `Papers.«arxiv-2603.19417».naiveLpTwoBlockProblem`,
  `Papers.«arxiv-2603.19417».naiveLpTwoBlockProblem_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».naiveLpTwoBlockProblem_isOptimal_iff`,
  `Papers.«arxiv-2603.19417».coClusterStep`, `Papers.«arxiv-2603.19417».coClusterLoop`,
  `Papers.«arxiv-2603.19417».coClusterLoop_deterministic`,
  `Papers.«arxiv-2603.19417».coClusteredLp_eq_genericLp_iff`,
  `Papers.«arxiv-2603.19417».enlightHardMBP`,
  `Papers.«arxiv-2603.19417».enlightHard_milp_separates_all_vars`,
  `Papers.«arxiv-2603.19417».enlightHard_bfs_mixes_vars_and_constraints`: generic LP, naive
  two-block reformulation, deterministic co-clustering heuristic with slack augmentation, and the
  `enlight_hard` MILP-vs-BFS bipartition comparison (`main.tex` Section 3.1).
- `Papers.«arxiv-2603.19417».networkFlowGeneralMBP`,
  `Papers.«arxiv-2603.19417».networkFlowGeneralMBP_isFeasible_iff_excessFlow`,
  `Papers.«arxiv-2603.19417».networkFlowGeneralMBP_isOptimal_iff`,
  `Papers.«arxiv-2603.19417».networkFlowMBP`,
  `Papers.«arxiv-2603.19417».networkFlowMBP_eq_networkFlowGeneralMBP`,
  `Papers.«arxiv-2603.19417».networkFlowMBP_isFeasible_iff_excessFlow`,
  `Papers.«arxiv-2603.19417».networkFlowMBP_isOptimal_iff_isMinCost`,
  `Papers.«arxiv-2603.19417».networkDualHypergraph`,
  `Papers.«arxiv-2603.19417».networkFlow_dualHypergraph_equiv`,
  `Papers.«arxiv-2603.19417».equalityLp_admm_reduces_to_alm`,
  `Papers.«arxiv-2603.19417».incidence_gram_nondiagonal_witness`,
  `Papers.«arxiv-2603.19417».cycleUnion_connected_and_degree_ge_two`: network flow MBP
  formulation for general arc costs $c_{ij}(f_{ij})$ (`main.tex` Example 2) and its linear-cost
  specialization (`main.tex` Section 3.2), equivalence with `TauCeti.ExcessFlow` /
  `TauCeti.ExcessFlow.IsMinCost`, dual hypergraph isomorphism, equality-LP ALM reduction with
  Hessian $\rho A^\top A$, and connectedness plus $\deg \ge 2$ for cycles with extra edges.

## Source correspondence

- `main.tex` Example 1, Fig. 1--2, and Eq. (1) (lines 122--190):
  `circuitResistorsGraphProblem`, `circuitKclFeasible_iff_sum_eq_zero`,
  `circuitOptimalCurrent_unique`, `circuitSplitTwoBlock`, `circuitSplitTwoBlock_isOptimal_iff`,
  `circuitSplitTwoBlock_other_splits_iff`, `circuitSplit_concrete_witness`.
- `main.tex` Section 3.1, Eq. (23), Eq. (24), and `enlight_hard`
  (lines 931--989): `naiveLpTwoBlockProblem`, `naiveLpTwoBlockProblem_isOptimal_iff`,
  `coClusterStep`, `coClusterLoop`, `coClusteredLp_eq_genericLp_iff`, `enlightHardMBP`,
  `enlightHard_milp_separates_all_vars`, `enlightHard_bfs_mixes_vars_and_constraints`.
- `main.tex` Example 2 Eq. (7) (lines 358--373) and Section 3.2
  (lines 1025--1050): `networkFlowGeneralMBP`, `networkFlowGeneralMBP_isFeasible_iff_excessFlow`,
  `networkFlowGeneralMBP_isOptimal_iff`, `networkFlowMBP`,
  `networkFlowMBP_eq_networkFlowGeneralMBP`, `networkFlowMBP_isFeasible_iff_excessFlow`,
  `networkFlowMBP_isOptimal_iff_isMinCost`, `networkFlow_dualHypergraph_equiv`,
  `equalityLp_admm_reduces_to_alm`, `incidence_gram_nondiagonal_witness`,
  `cycleUnion_connected_and_degree_ge_two`.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace Matrix

/-! ### Example 1: Triangle Resistive Circuit and Edge-Split Formulations -/

section CircuitExample

/-- Weighted 3-node resistive triangle `GraphProblem` (`main.tex` Fig. 1, lines 122--126),
minimizing $\sum_{i=0}^{2} R_i I_i^2$ subject to Kirchhoff's Current Law
$I_0 - I_2 = J_0$, $I_1 - I_0 = J_1$, $I_2 - I_1 = J_2$. -/
noncomputable def circuitResistorsGraphProblem (R J : Fin 3 → ℝ) :
    GraphProblem (Fin 3) (SimpleGraph.completeGraph (Fin 3)) (fun _ ↦ ℝ) (fun _ ↦ ℝ) where
  f i x := R i * x ^ 2
  g _ _ := 0
  Q e v :=
    if (e : Sym2 (Fin 3)) = s(0, 2) then
      if v = 0 then LinearMap.id else if v = 2 then -LinearMap.id else 0
    else if (e : Sym2 (Fin 3)) = s(0, 1) then
      if v = 1 then LinearMap.id else if v = 0 then -LinearMap.id else 0
    else
      if v = 2 then LinearMap.id else if v = 1 then -LinearMap.id else 0
  b e :=
    if (e : Sym2 (Fin 3)) = s(0, 2) then J 0
    else if (e : Sym2 (Fin 3)) = s(0, 1) then J 1
    else J 2

@[simp]
theorem circuitResistorsGraphProblem_f (R J : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    (circuitResistorsGraphProblem R J).f i x = R i * x ^ 2 := by rfl

@[simp]
theorem circuitResistorsGraphProblem_g (R J : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    (circuitResistorsGraphProblem R J).g i x = 0 := by rfl

/-- When all three resistances equal `1`, `circuitResistorsGraphProblem` coincides with
`kclTriangleGraphProblem`. -/
theorem circuitResistorsGraphProblem_ones_eq (J : Fin 3 → ℝ) :
    circuitResistorsGraphProblem (fun _ ↦ 1) J = kclTriangleGraphProblem J := by
  have hf : (circuitResistorsGraphProblem (fun _ ↦ 1) J).f =
      (kclTriangleGraphProblem J).f := by
    funext i x; change (1 : ℝ) * x ^ 2 = x ^ 2; exact one_mul (x ^ 2)
  have hg : (circuitResistorsGraphProblem (fun _ ↦ 1) J).g =
      (kclTriangleGraphProblem J).g := rfl
  have hQ : (circuitResistorsGraphProblem (fun _ ↦ 1) J).Q =
      (kclTriangleGraphProblem J).Q := rfl
  have hb : (circuitResistorsGraphProblem (fun _ ↦ 1) J).b =
      (kclTriangleGraphProblem J).b := rfl
  cases hgp : kclTriangleGraphProblem J
  cases hgp' : circuitResistorsGraphProblem (fun _ ↦ 1) J
  rw [hgp, hgp'] at hf hg hQ hb
  congr

/-- Explicit characterization of primal feasibility in `circuitResistorsGraphProblem R J` by the
three Kirchhoff Current Law equations. -/
theorem circuitResistorsGraphProblem_isFeasible_iff (R J I : Fin 3 → ℝ) :
    (circuitResistorsGraphProblem R J).IsFeasible I ↔
      I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2 := by
  rw [GraphProblem.isFeasible_iff]
  refine ⟨fun ⟨hEdge, _⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have hm := GraphProblem.isEdgeFeasible_def (circuitResistorsGraphProblem R J) I ▸ hEdge
    have e02 := hm ⟨s(0, 2), by decide⟩ 0 2 rfl
    have e01 := hm ⟨s(0, 1), by decide⟩ 0 1 rfl
    have e12 := hm ⟨s(1, 2), by decide⟩ 1 2 rfl
    have hneq1 : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2) := by decide
    have hneq2 : (s(1, 2) : Sym2 (Fin 3)) ≠ s(0, 2) := by decide
    have hneq3 : (s(1, 2) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
    simp only [circuitResistorsGraphProblem, ↓reduceIte, hneq1, hneq2, hneq3] at e02 e01 e12
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h20, h01, h12, ↓reduceIte, LinearMap.id_coe, id_eq, LinearMap.neg_apply]
      at e02 e01 e12
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨GraphProblem.isEdgeFeasible_of_adj _ I fun i j hij ↦ ?_, fun _ ↦ EReal.zero_ne_top⟩
    have hneq : i ≠ j := hij.ne
    fin_cases i <;> fin_cases j <;>
      simp [circuitResistorsGraphProblem, Sym2.eq_swap] at hneq ⊢ <;> linarith

/-- Kirchhoff's Current Law in the triangle circuit is feasible if and only if the external
injection currents satisfy $J_0 + J_1 + J_2 = 0$. -/
theorem circuitKclFeasible_iff_sum_eq_zero (J : Fin 3 → ℝ) :
    (∃ I : Fin 3 → ℝ, I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2) ↔
      J 0 + J 1 + J 2 = 0 := by
  refine ⟨fun ⟨_, h0, h1, h2⟩ ↦ by linarith, fun hsum ↦ ⟨![0, J 1, -J 0], ?_⟩⟩
  refine ⟨by simp, by simp, ?_⟩
  simp; linarith

/-- Link between `circuitResistorsGraphProblem.IsFeasible` existence and `J 0 + J 1 + J 2 = 0`. -/
theorem exists_circuitResistors_isFeasible_iff (R J : Fin 3 → ℝ) :
    (∃ I : Fin 3 → ℝ, (circuitResistorsGraphProblem R J).IsFeasible I) ↔
      J 0 + J 1 + J 2 = 0 := by
  simp_rw [circuitResistorsGraphProblem_isFeasible_iff]
  exact circuitKclFeasible_iff_sum_eq_zero J

/-- Closed-form unique minimum-power current vector $I^*$ (`main.tex` Fig. 1) for positive
resistances $R_i > 0$. -/
noncomputable def circuitOptimalCurrent (R J : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2),
    ((R 2 + R 0) * J 1 + R 2 * J 0) / (R 0 + R 1 + R 2),
    ((R 1 + R 0) * (-J 0) - R 1 * J 1) / (R 0 + R 1 + R 2)]

@[simp]
theorem circuitOptimalCurrent_zero (R J : Fin 3 → ℝ) :
    circuitOptimalCurrent R J 0 = (R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2) := by rfl

/-- Exact power-dissipation identity for feasible currents relative to `circuitOptimalCurrent`. -/
private lemma circuit_power_completion (R J I : Fin 3 → ℝ)
    (hR_sum : R 0 + R 1 + R 2 ≠ 0)
    (hfeas : I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2) :
    ∑ i : Fin 3, R i * (I i) ^ 2 =
      ∑ i : Fin 3, R i * (circuitOptimalCurrent R J i) ^ 2 +
        (R 0 + R 1 + R 2) * (I 0 - circuitOptimalCurrent R J 0) ^ 2 := by
  set Istar := circuitOptimalCurrent R J
  have hI1 : I 1 = I 0 + J 1 := by linarith [hfeas.2.1]
  have hI2 : I 2 = I 0 - J 0 := by linarith [hfeas.1]
  have hs0 : Istar 0 = (R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2) := rfl
  have hs1 : Istar 1 = Istar 0 + J 1 := by
    change ((R 2 + R 0) * J 1 + R 2 * J 0) / (R 0 + R 1 + R 2) =
      (R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2) + J 1
    field_simp; ring
  have hs2 : Istar 2 = Istar 0 - J 0 := by
    change ((R 1 + R 0) * (-J 0) - R 1 * J 1) / (R 0 + R 1 + R 2) =
      (R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2) - J 0
    field_simp; ring
  simp only [Fin.sum_univ_three, hI1, hI2, hs1, hs2]
  have hlin : R 0 * Istar 0 + R 1 * (Istar 0 + J 1) + R 2 * (Istar 0 - J 0) = 0 := by
    rw [hs0]; field_simp; ring
  have hdiff :
      (R 0 * (I 0) ^ 2 + R 1 * (I 0 + J 1) ^ 2 + R 2 * (I 0 - J 0) ^ 2) -
        (R 0 * (Istar 0) ^ 2 + R 1 * (Istar 0 + J 1) ^ 2 + R 2 * (Istar 0 - J 0) ^ 2 +
          (R 0 + R 1 + R 2) * (I 0 - Istar 0) ^ 2) =
        2 * (I 0 - Istar 0) *
          (R 0 * Istar 0 + R 1 * (Istar 0 + J 1) + R 2 * (Istar 0 - J 0)) := by ring
  rw [hlin, mul_zero] at hdiff
  linarith

/-- When all three resistances are positive (`∀ i, 0 < R i`) and `J 0 + J 1 + J 2 = 0`,
`circuitOptimalCurrent R J` is the unique global minimizer of $\sum_i R_i I_i^2$ subject to KCL
and is globally optimal for `circuitResistorsGraphProblem R J`. -/
theorem circuitOptimalCurrent_unique {R J : Fin 3 → ℝ} (hR : ∀ i, 0 < R i)
    (hJ : J 0 + J 1 + J 2 = 0) :
    (circuitResistorsGraphProblem R J).IsOptimal (circuitOptimalCurrent R J) ∧
      (∀ I : Fin 3 → ℝ, I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2 →
        ∑ i : Fin 3, R i * (circuitOptimalCurrent R J i) ^ 2 ≤ ∑ i : Fin 3, R i * (I i) ^ 2 ∧
        (∑ i : Fin 3, R i * (I i) ^ 2 = ∑ i : Fin 3, R i * (circuitOptimalCurrent R J i) ^ 2 →
          I = circuitOptimalCurrent R J)) := by
  have hR_sum_pos : 0 < R 0 + R 1 + R 2 := add_pos (add_pos (hR 0) (hR 1)) (hR 2)
  have hR_sum_ne : R 0 + R 1 + R 2 ≠ 0 := ne_of_gt hR_sum_pos
  have hs0 : circuitOptimalCurrent R J 0 = (R 2 * J 0 - R 1 * J 1) / (R 0 + R 1 + R 2) := rfl
  have hs1 : circuitOptimalCurrent R J 1 =
      ((R 2 + R 0) * J 1 + R 2 * J 0) / (R 0 + R 1 + R 2) := rfl
  have hs2 : circuitOptimalCurrent R J 2 =
      ((R 1 + R 0) * (-J 0) - R 1 * J 1) / (R 0 + R 1 + R 2) := rfl
  have hJ2 : J 2 = -(J 0 + J 1) := by linarith
  have hstar_kcl :
      circuitOptimalCurrent R J 0 - circuitOptimalCurrent R J 2 = J 0 ∧
        circuitOptimalCurrent R J 1 - circuitOptimalCurrent R J 0 = J 1 ∧
        circuitOptimalCurrent R J 2 - circuitOptimalCurrent R J 1 = J 2 := by
    rw [hs0, hs1, hs2, hJ2]
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  have hmin : ∀ I : Fin 3 → ℝ, I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2 →
      ∑ i : Fin 3, R i * (circuitOptimalCurrent R J i) ^ 2 ≤ ∑ i : Fin 3, R i * (I i) ^ 2 ∧
      (∑ i : Fin 3, R i * (I i) ^ 2 = ∑ i : Fin 3, R i * (circuitOptimalCurrent R J i) ^ 2 →
        I = circuitOptimalCurrent R J) := by
    intro I hI
    have hcomp := circuit_power_completion R J I hR_sum_ne hI
    refine ⟨by nlinarith [sq_nonneg (I 0 - circuitOptimalCurrent R J 0)], fun heq ↦ ?_⟩
    have hsq0 : (R 0 + R 1 + R 2) * (I 0 - circuitOptimalCurrent R J 0) ^ 2 = 0 := by linarith
    have hI0 : I 0 = circuitOptimalCurrent R J 0 := by
      rcases mul_eq_zero.mp hsq0 with h | h
      · exact False.elim (hR_sum_ne h)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    funext k; fin_cases k
    · exact hI0
    · change I 1 = circuitOptimalCurrent R J 1; linarith [hI.2.1, hstar_kcl.2.1]
    · change I 2 = circuitOptimalCurrent R J 2; linarith [hI.1, hstar_kcl.1]
  have hstar_feas := (circuitResistorsGraphProblem_isFeasible_iff R J _).mpr hstar_kcl
  refine ⟨(GraphProblem.isOptimal_iff _ _).mpr
    ⟨((GraphProblem.isFeasible_iff _ _).mp hstar_feas).1, fun I' hI' ↦ ?_⟩, hmin⟩
  have hkcl' := (circuitResistorsGraphProblem_isFeasible_iff R J I').mp
    ((GraphProblem.isFeasible_iff _ _).mpr ⟨hI', fun _ ↦ EReal.zero_ne_top⟩)
  rw [GraphProblem.objective_def, GraphProblem.objective_def]
  simp only [circuitResistorsGraphProblem_f, circuitResistorsGraphProblem_g, add_zero]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa [Fin.sum_univ_three] using (hmin I' hkcl').1

/-- Constraint matrix `A = [[1,0],[1,0],[0,1],[0,1]]` of Eq. (1). -/
def circuitSplitMatA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 0 | 2, 1 | 3, 1 => 1
    | _, _ => 0

/-- Constraint matrix `B = [[-1,0],[0,-1],[-1,0],[0,-1]]` of Eq. (1). -/
def circuitSplitMatB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 0 | 3, 1 => -1
    | _, _ => 0

/-- Two-block reformulation Eq. (1) (`main.tex` lines 140--165) splitting the
first KCL constraint via auxiliary variable $z = I_0$, with $x = (z, I_1)$ and $z_{blk} = (I_0,
I_2)$. -/
noncomputable def circuitSplitTwoBlock (R J : Fin 3 → ℝ) :
    TwoBlockProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 4)) where
  f x := R 1 * (x.ofLp 1) ^ 2
  h z := R 0 * (z.ofLp 0) ^ 2 + R 2 * (z.ofLp 1) ^ 2
  X := Set.univ
  Z := Set.univ
  A := circuitSplitMatA.toEuclideanLin
  B := circuitSplitMatB.toEuclideanLin
  b := WithLp.toLp 2 ![0, J 0, J 1, -J 2]

theorem circuitSplitTwoBlock_objective (R J : Fin 3 → ℝ)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    (circuitSplitTwoBlock R J).objective x z =
      R 0 * (z.ofLp 0) ^ 2 + R 1 * (x.ofLp 1) ^ 2 + R 2 * (z.ofLp 1) ^ 2 := by
  rw [TwoBlockProblem.objective_apply]
  change R 1 * (x.ofLp 1) ^ 2 + (R 0 * (z.ofLp 0) ^ 2 + R 2 * (z.ofLp 1) ^ 2) = _
  ring

/-- Characterization of feasibility in Eq. (1) (`circuitSplitTwoBlock`). -/
theorem circuitSplitTwoBlock_isFeasible_iff (R J : Fin 3 → ℝ)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    (circuitSplitTwoBlock R J).IsFeasible x z ↔
      x.ofLp 0 - z.ofLp 0 = 0 ∧
        x.ofLp 0 - z.ofLp 1 = J 0 ∧
        x.ofLp 1 - z.ofLp 0 = J 1 ∧
        x.ofLp 1 - z.ofLp 1 = -J 2 := by
  rw [TwoBlockProblem.isFeasible_iff]
  change (circuitSplitMatA.toEuclideanLin x + circuitSplitMatB.toEuclideanLin z =
      WithLp.toLp 2 ![0, J 0, J 1, -J 2] ∧ True ∧ True) ↔ _
  have hrow : ∀ i : Fin 4,
      (circuitSplitMatA.toEuclideanLin x + circuitSplitMatB.toEuclideanLin z).ofLp i =
        match i with
        | 0 => x.ofLp 0 - z.ofLp 0
        | 1 => x.ofLp 0 - z.ofLp 1
        | 2 => x.ofLp 1 - z.ofLp 0
        | 3 => x.ofLp 1 - z.ofLp 1 := fun i ↦ by
    change (circuitSplitMatA *ᵥ x.ofLp) i + (circuitSplitMatB *ᵥ z.ofLp) i = _
    fin_cases i <;>
      simp [circuitSplitMatA, circuitSplitMatB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hvec : (circuitSplitMatA.toEuclideanLin x + circuitSplitMatB.toEuclideanLin z =
      WithLp.toLp 2 ![0, J 0, J 1, -J 2]) ↔
      ∀ i : Fin 4,
        (circuitSplitMatA.toEuclideanLin x + circuitSplitMatB.toEuclideanLin z).ofLp i =
          (![0, J 0, J 1, -J 2] : Fin 4 → ℝ) i := by
    rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
  rw [hvec, and_true, and_true]
  refine ⟨fun h ↦ ⟨(hrow 0).symm.trans (h 0), (hrow 1).symm.trans (h 1),
    (hrow 2).symm.trans (h 2), (hrow 3).symm.trans (h 3)⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  rw [hrow i]; fin_cases i <;> assumption

/-- Eliminating auxiliary variable $z_{aux} = I_0$ yields an exact feasibility equivalence
between Eq. (1) and `circuitResistorsGraphProblem R J`. -/
theorem circuitSplitTwoBlock_isFeasible_equiv (R J : Fin 3 → ℝ) (I : Fin 3 → ℝ) :
    (∃ z_aux : ℝ,
      (circuitSplitTwoBlock R J).IsFeasible
        (WithLp.toLp 2 ![z_aux, I 1]) (WithLp.toLp 2 ![I 0, I 2])) ↔
      (circuitResistorsGraphProblem R J).IsFeasible I := by
  simp_rw [circuitSplitTwoBlock_isFeasible_iff, circuitResistorsGraphProblem_isFeasible_iff]
  constructor
  · rintro ⟨z, hz, h1, h2, h3⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨I 0, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact global optimality equivalence between Eq. (1)
(`circuitSplitTwoBlock`) and `circuitResistorsGraphProblem` (`main.tex` lines 139--167). -/
theorem circuitSplitTwoBlock_isOptimal_iff (R J : Fin 3 → ℝ)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    (circuitSplitTwoBlock R J).IsOptimal x z ↔
      x.ofLp 0 = z.ofLp 0 ∧
        (circuitResistorsGraphProblem R J).IsOptimal ![z.ofLp 0, x.ofLp 1, z.ofLp 1] := by
  let I : Fin 3 → ℝ := ![z.ofLp 0, x.ofLp 1, z.ofLp 1]
  have hfeas_iff :
      (circuitSplitTwoBlock R J).IsFeasible x z ↔
        x.ofLp 0 = z.ofLp 0 ∧ (circuitResistorsGraphProblem R J).IsFeasible I := by
    rw [circuitSplitTwoBlock_isFeasible_iff, circuitResistorsGraphProblem_isFeasible_iff]
    change _ ↔ _ ∧ (z.ofLp 0 - z.ofLp 1 = J 0 ∧ x.ofLp 1 - z.ofLp 0 = J 1 ∧
      z.ofLp 1 - x.ofLp 1 = J 2)
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨hz, h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hobj_eq : ∀ (x' z' : EuclideanSpace ℝ (Fin 2)),
      (((circuitSplitTwoBlock R J).objective x' z' : ℝ) : EReal) =
        (circuitResistorsGraphProblem R J).objective ![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] := by
    intro x' z'
    rw [circuitSplitTwoBlock_objective, GraphProblem.objective_def, Fin.sum_univ_three]
    have ha0 : (![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] : Fin 3 → ℝ) 0 = z'.ofLp 0 := rfl
    have ha1 : (![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] : Fin 3 → ℝ) 1 = x'.ofLp 1 := rfl
    have ha2 : (![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] : Fin 3 → ℝ) 2 = z'.ofLp 1 := rfl
    simp only [circuitResistorsGraphProblem_f, circuitResistorsGraphProblem_g, add_zero,
      ha0, ha1, ha2]
    rw [← EReal.coe_add, ← EReal.coe_add]
  rw [TwoBlockProblem.isOptimal_iff, GraphProblem.isOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hxz, hgp_feas⟩ := hfeas_iff.mp hfeas
    refine ⟨hxz, ((GraphProblem.isFeasible_iff _ _).mp hgp_feas).1, fun I' hI' ↦ ?_⟩
    have hkcl := (circuitResistorsGraphProblem_isFeasible_iff R J I').mp
      ((GraphProblem.isFeasible_iff _ _).mpr ⟨hI', fun _ ↦ EReal.zero_ne_top⟩)
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![I' 0, I' 1]
    let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![I' 0, I' 2]
    have hxz_feas' : (circuitSplitTwoBlock R J).IsFeasible x' z' := by
      rw [circuitSplitTwoBlock_isFeasible_iff]
      simp only [x', z', Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨sub_self _, hkcl.1, hkcl.2.1, by linarith [hkcl.2.2]⟩
    have hI'_eq : ![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] = I' := by
      ext k; fin_cases k <;> simp [x', z']
    rw [← hobj_eq x z, ← hI'_eq, ← hobj_eq x' z', EReal.coe_le_coe_iff]
    exact hmin x' z' hxz_feas'
  · rintro ⟨hxz, hEdge, hmin⟩
    have hgp_feas : (circuitResistorsGraphProblem R J).IsFeasible I :=
      (GraphProblem.isFeasible_iff _ _).mpr ⟨hEdge, fun _ ↦ EReal.zero_ne_top⟩
    refine ⟨hfeas_iff.mpr ⟨hxz, hgp_feas⟩, fun x' z' hfeas' ↦ ?_⟩
    have hfeas'' := (circuitSplitTwoBlock_isFeasible_iff R J x' z').mp hfeas'
    have hkcl' : (circuitResistorsGraphProblem R J).IsFeasible
        ![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1] := by
      rw [circuitResistorsGraphProblem_isFeasible_iff]
      change z'.ofLp 0 - z'.ofLp 1 = J 0 ∧ x'.ofLp 1 - z'.ofLp 0 = J 1 ∧
        z'.ofLp 1 - x'.ofLp 1 = J 2
      exact ⟨by linarith [hfeas''.1, hfeas''.2.1], hfeas''.2.2.1, by linarith [hfeas''.2.2.2]⟩
    have hle := hmin ![z'.ofLp 0, x'.ofLp 1, z'.ofLp 1]
      ((GraphProblem.isFeasible_iff _ _).mp hkcl').1
    rwa [← hobj_eq x z, ← hobj_eq x' z', EReal.coe_le_coe_iff] at hle

/-- Algebraic equivalence of the other two edge-splitting choices (`main.tex` line 167):
splitting the second constraint via $z = I_1$ or the third via $z = I_2$. -/
theorem circuitSplitTwoBlock_other_splits_iff (J I : Fin 3 → ℝ) :
    ((∃ z : ℝ, z - I 1 = 0 ∧ z - I 0 = J 1 ∧ I 0 - I 2 = J 0 ∧ I 2 - I 1 = J 2) ↔
      (I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2)) ∧
    ((∃ z : ℝ, z - I 2 = 0 ∧ z - I 1 = J 2 ∧ I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1) ↔
      (I 0 - I 2 = J 0 ∧ I 1 - I 0 = J 1 ∧ I 2 - I 1 = J 2)) :=
  ⟨⟨fun ⟨z, hz, h1, h0, h2⟩ ↦ ⟨h0, by linarith, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨I 1, sub_self _, h1, h0, h2⟩⟩,
   ⟨fun ⟨z, hz, h2, h0, h1⟩ ↦ ⟨h0, h1, by linarith⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨I 2, sub_self _, h2, h0, h1⟩⟩⟩

/-- Concrete witness for Fig. 2 (`main.tex` line 189) with resistances
$(R_1, R_2, R_3) = (10^{-6}, 10^2, 10^8)$ and injections $(J_1, J_2, J_3) = (-50, 100, -50)$:
both the graph formulation and `circuitSplitTwoBlock` attain their unique global minimum. -/
theorem circuitSplit_concrete_witness :
    let R : Fin 3 → ℝ := ![1e-6, 1e2, 1e8]
    let J : Fin 3 → ℝ := ![-50, 100, -50]
    let Istar := circuitOptimalCurrent R J
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Istar 0, Istar 1]
    let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Istar 0, Istar 2]
    J 0 + J 1 + J 2 = 0 ∧
      (circuitResistorsGraphProblem R J).IsOptimal Istar ∧
      (circuitSplitTwoBlock R J).IsOptimal xStar zStar := by
  intro R J Istar xStar zStar
  have hR : ∀ i, 0 < R i := fun i ↦ by fin_cases i <;> norm_num [R]
  have hJ : J 0 + J 1 + J 2 = 0 := by norm_num [J]
  have hIstar_eq : ![zStar.ofLp 0, xStar.ofLp 1, zStar.ofLp 1] = Istar := by
    ext k; fin_cases k <;> simp [xStar, zStar]
  refine ⟨hJ, (circuitOptimalCurrent_unique hR hJ).1,
    (circuitSplitTwoBlock_isOptimal_iff R J xStar zStar).mpr ⟨rfl, ?_⟩⟩
  rw [hIstar_eq]
  exact (circuitOptimalCurrent_unique hR hJ).1

end CircuitExample

/-! ### Section 3.1: Generic Linear Program, Co-Clustering, and `enlight_hard` -/

section GenericLPAndCoClustering

/-- Generic linear program Eq. (23) (`main.tex` line 934) feasibility predicate:
$\underline{b} \le A x \le \overline{b}$ and $l \le x \le u$. -/
def GenericLpFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lb ub : Fin m → ℝ) (l u x : Fin n → ℝ) : Prop :=
  (∀ i, lb i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ ub i) ∧ ∀ j, l j ≤ x j ∧ x j ≤ u j

/-- Global optimality in the generic linear program Eq. (23). -/
def GenericLpOptimal {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (lb ub : Fin m → ℝ) (l u x : Fin n → ℝ) : Prop :=
  GenericLpFeasible A lb ub l u x ∧
    ∀ x', GenericLpFeasible A lb ub l u x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- Naive slack-variable two-block reformulation Eq. (24) (`main.tex` line 938) of the
generic linear program Eq. (23): $\min_{x, z} \{c^\top x \mid A x - z = 0, x \in [l, u],
z \in [\underline{b}, \overline{b}]\}$. -/
noncomputable def naiveLpTwoBlockProblem {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (lb ub : Fin m → ℝ) (l u : Fin n → ℝ) :
    TwoBlockProblem (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m)) where
  f x := c ⬝ᵥ x.ofLp
  h _ := 0
  X := { x | ∀ j, l j ≤ x.ofLp j ∧ x.ofLp j ≤ u j }
  Z := { z | ∀ i, lb i ≤ z.ofLp i ∧ z.ofLp i ≤ ub i }
  A := A.toEuclideanLin
  B := -LinearMap.id
  b := 0

theorem naiveLpTwoBlockProblem_objective {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (lb ub : Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    (naiveLpTwoBlockProblem c A lb ub l u).objective x z = c ⬝ᵥ x.ofLp := by
  rw [TwoBlockProblem.objective_apply]
  change c ⬝ᵥ x.ofLp + 0 = c ⬝ᵥ x.ofLp
  exact add_zero _

/-- Exact feasibility equivalence between Eq. (23) and Eq. (24). -/
theorem naiveLpTwoBlockProblem_isFeasible_iff {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (lb ub : Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    (naiveLpTwoBlockProblem c A lb ub l u).IsFeasible x z ↔
      z.ofLp = A *ᵥ x.ofLp ∧ GenericLpFeasible A lb ub l u x.ofLp := by
  rw [TwoBlockProblem.isFeasible_iff]
  change (A.toEuclideanLin x + (-z) = 0 ∧ x ∈ (naiveLpTwoBlockProblem c A lb ub l u).X ∧
      z ∈ (naiveLpTwoBlockProblem c A lb ub l u).Z) ↔ _
  have hAx : A.toEuclideanLin x + (-z) = 0 ↔ z.ofLp = A *ᵥ x.ofLp := by
    rw [← sub_eq_add_neg, sub_eq_zero, ← (WithLp.ofLp_injective 2).eq_iff]
    change A *ᵥ x.ofLp = z.ofLp ↔ z.ofLp = A *ᵥ x.ofLp
    exact eq_comm
  have hX : x ∈ (naiveLpTwoBlockProblem c A lb ub l u).X ↔
      ∀ j, l j ≤ x.ofLp j ∧ x.ofLp j ≤ u j := Iff.rfl
  have hZ : z ∈ (naiveLpTwoBlockProblem c A lb ub l u).Z ↔
      ∀ i, lb i ≤ z.ofLp i ∧ z.ofLp i ≤ ub i := Iff.rfl
  rw [hAx, hX, hZ]
  exact ⟨fun ⟨heq, hx, hz⟩ ↦ ⟨heq, ⟨fun i ↦ heq ▸ hz i, hx⟩⟩,
    fun ⟨heq, ⟨hAxb, hx⟩⟩ ↦ ⟨heq, hx, fun i ↦ heq.symm ▸ hAxb i⟩⟩

/-- Exact global optimality equivalence between the generic LP Eq. (23) and
Eq. (24) (`main.tex` lines 934--938). -/
theorem naiveLpTwoBlockProblem_isOptimal_iff {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (lb ub : Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    (naiveLpTwoBlockProblem c A lb ub l u).IsOptimal x z ↔
      z.ofLp = A *ᵥ x.ofLp ∧ GenericLpOptimal c A lb ub l u x.ofLp := by
  rw [TwoBlockProblem.isOptimal_iff, GenericLpOptimal]
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hz, hx_feas⟩ := (naiveLpTwoBlockProblem_isFeasible_iff c A lb ub l u x z).mp hfeas
    refine ⟨hz, hx_feas, fun x' hx' ↦ ?_⟩
    have hfeas' : (naiveLpTwoBlockProblem c A lb ub l u).IsFeasible
        (WithLp.toLp 2 x') (WithLp.toLp 2 (A *ᵥ x')) :=
      (naiveLpTwoBlockProblem_isFeasible_iff c A lb ub l u _ _).mpr ⟨rfl, hx'⟩
    have hle := hmin (WithLp.toLp 2 x') (WithLp.toLp 2 (A *ᵥ x')) hfeas'
    rwa [naiveLpTwoBlockProblem_objective, naiveLpTwoBlockProblem_objective] at hle
  · rintro ⟨hz, hx_feas, hmin⟩
    refine ⟨(naiveLpTwoBlockProblem_isFeasible_iff c A lb ub l u x z).mpr ⟨hz, hx_feas⟩,
      fun x' z' hfeas' ↦ ?_⟩
    obtain ⟨_, hx'_feas⟩ := (naiveLpTwoBlockProblem_isFeasible_iff c A lb ub l u x' z').mp hfeas'
    rw [naiveLpTwoBlockProblem_objective, naiveLpTwoBlockProblem_objective]
    exact hmin x'.ofLp hx'_feas

/-- Deterministic cluster assignment selecting the smallest `Fin k` index maximizing `score`
(`main.tex` line 947: "breaking ties toward smaller cluster indices"). -/
def argmaxCluster {k : ℕ} [NeZero k] (score : Fin k → ℕ) : Fin k :=
  (List.finRange k).foldl (fun a b ↦ if score b > score a then b
    else if score b = score a then min a b else a) ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- Initial cyclic column assignment `j ↦ j.val % k` (`main.tex` line 945). -/
def coClusterInitCols (n k : ℕ) [NeZero k] : Fin n → Fin k :=
  fun j ↦ ⟨j.val % k, Nat.mod_lt j.val (Nat.pos_of_ne_zero (NeZero.ne k))⟩

/-- Initial row cluster assignment placing all rows in cluster `0` (`main.tex` line 945). -/
def coClusterInitRows (m k : ℕ) [NeZero k] : Fin m → Fin k :=
  fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- One alternating co-clustering pass (`main.tex` line 947): update row clusters using
incident column cluster counts, then column clusters using updated row cluster counts, breaking
ties toward smaller `Fin k` indices. -/
def coClusterStep {m n k : ℕ} [NeZero k] (support : Fin m → Fin n → Bool)
    (state : (Fin m → Fin k) × (Fin n → Fin k)) : (Fin m → Fin k) × (Fin n → Fin k) :=
  let colClus := state.2
  let rowClus' : Fin m → Fin k := fun i ↦
    argmaxCluster fun c ↦
      (Finset.univ.filter fun j : Fin n ↦ support i j = true ∧ colClus j = c).card
  let colClus' : Fin n → Fin k := fun j ↦
    argmaxCluster fun c ↦
      (Finset.univ.filter fun i : Fin m ↦ support i j = true ∧ rowClus' i = c).card
  (rowClus', colClus')

/-- Executable co-clustering heuristic running `iters` alternating passes from
`(coClusterInitRows m k, coClusterInitCols n k)` (`main.tex` lines 943--949). -/
def coClusterLoop {m n k : ℕ} [NeZero k] (support : Fin m → Fin n → Bool) (iters : ℕ) :
    (Fin m → Fin k) × (Fin n → Fin k) :=
  Nat.iterate (coClusterStep support) iters (coClusterInitRows m k, coClusterInitCols n k)

/-- Determinism and total assignment well-typedness of `coClusterLoop`. -/
theorem coClusterLoop_deterministic {m n k : ℕ} [NeZero k] (support : Fin m → Fin n → Bool)
    (iters : ℕ) :
    coClusterLoop (k := k) support (iters + 1) =
        coClusterStep support (coClusterLoop (k := k) support iters) ∧
      (∀ r₁ r₂, r₁ = coClusterLoop (k := k) support iters →
        r₂ = coClusterLoop (k := k) support iters → r₁ = r₂) :=
  ⟨Function.iterate_succ_apply' (coClusterStep support) iters _, fun _ _ h₁ h₂ ↦ h₁.trans h₂.symm⟩

/-- Exact equivalence between the slack-augmented co-clustered block decomposition (`main.tex`
line 948) and Eq. (23). -/
theorem coClusteredLp_eq_genericLp_iff {m n k : ℕ} (rowClus : Fin m → Fin k)
    (colClus : Fin n → Fin k) (A : Matrix (Fin m) (Fin n) ℝ)
    (lb ub : Fin m → ℝ) (l u x : Fin n → ℝ) :
    (∃ s : Fin m → ℝ,
      (∀ p : Fin k, ∀ i ∈ Finset.univ.filter (fun i ↦ rowClus i = p),
        ∑ c : Fin k, ∑ j ∈ Finset.univ.filter (fun j ↦ colClus j = c), A i j * x j - s i = 0) ∧
      (∀ i, lb i ≤ s i ∧ s i ≤ ub i) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j)) ↔
      GenericLpFeasible A lb ub l u x := by
  have hfiber : ∀ i : Fin m,
      ∑ c : Fin k, ∑ j ∈ Finset.univ.filter (fun j ↦ colClus j = c), A i j * x j = (A *ᵥ x) i :=
    fun i ↦ by
      rw [Matrix.mulVec]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ A i j * x j)
  constructor
  · rintro ⟨s, hrow, hs, hx⟩
    refine ⟨fun i ↦ ?_, hx⟩
    have heq := hrow (rowClus i) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
    rw [hfiber i, sub_eq_zero] at heq
    rw [heq]
    exact hs i
  · rintro ⟨hAx, hx⟩
    refine ⟨A *ᵥ x, fun p i _ ↦ ?_, hAx, hx⟩
    rw [hfiber i, sub_self]

/-- Support family of the 4-block, 4-constraint `enlight_hard` decomposition (`main.tex` lines
951, 974--988): $C_1 = \{0, 1\}$, $C_2 = \{0, 1, 2\}$, $C_3 = \{2, 3\}$, $C_4 = \{0, 2, 3\}$. -/
def enlightHardSupport : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 1, 2}
  | 2 => {2, 3}
  | 3 => {0, 2, 3}

/-- The `enlight_hard` 4-block `MultiblockProblem` (`main.tex` Section 3.1, lines 951--988). -/
noncomputable def enlightHardMBP {X Y : Fin 4 → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ c, AddCommGroup (Y c)] [∀ c, Module ℝ (Y c)]
    (f : ∀ i, X i → ℝ) (g : ∀ i, X i → EReal)
    (A : ∀ c i, X i →ₗ[ℝ] Y c) (b : ∀ c, Y c) :
    MultiblockProblem (Fin 4) (Fin 4) X Y where
  f := f
  g := g
  S := enlightHardSupport
  card_S_ge_two := fun c ↦ by fin_cases c <;> decide
  A := A
  b := b

@[simp]
theorem enlightHardMBP_S {X Y : Fin 4 → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ c, AddCommGroup (Y c)] [∀ c, Module ℝ (Y c)]
    (f : ∀ i, X i → ℝ) (g : ∀ i, X i → EReal)
    (A : ∀ c i, X i →ₗ[ℝ] Y c) (b : ∀ c, Y c) :
    (enlightHardMBP f g A b).S = enlightHardSupport := by rfl

/-- Under the MILP assignment placing all variable blocks on the left (`false`) and all star
constraint nodes `C_2`, `C_4` on the right (`true`), `milpPointOfColor` places every original
variable block `Sum.inl i` in `leftPart`, every star constraint node `Sum.inr c` in `rightPart`,
and every subdivided pairwise edge node (`C_1 = {0, 1}`, `C_3 = {2, 3}`) in `rightPart` without
subdividing any star edge (`main.tex` lines 986--988). -/
theorem enlightHard_milp_separates_all_vars {X Y : Fin 4 → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ c, AddCommGroup (Y c)] [∀ c, Module ℝ (Y c)]
    (f : ∀ i, X i → ℝ) (g : ∀ i, X i → EReal)
    (A : ∀ c i, X i →ₗ[ℝ] Y c) (b : ∀ c, Y c) :
    let G := (enlightHardMBP f g A b).constructedGraph
    let cSep : StarNode (enlightHardMBP f g A b) → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
    let m := milpPointOfColor G cSep
    m.IsBinaryFeasible ∧
      (bipartiteConstructedGraph G m.toEdgeMap).IsBipartiteWith
        (leftPart m.toVertexColor m.toEdgeMap) (rightPart m.toVertexColor m.toEdgeMap) ∧
      (∀ i : Fin 4, Sum.inl (Sum.inl i) ∈ leftPart m.toVertexColor m.toEdgeMap) ∧
      (∀ c : { k : Fin 4 // 2 < ((enlightHardMBP f g A b).S k).card },
        Sum.inl (Sum.inr c) ∈ rightPart m.toVertexColor m.toEdgeMap) ∧
      (∀ (e : G.edgeSet) (he : (m.toEdgeMap e).1 = true),
        Sum.inr ⟨e, he⟩ ∈ rightPart m.toVertexColor m.toEdgeMap) ∧
      (∀ e : G.edgeSet, ∀ c, Sum.inr c ∈ (e : Sym2 (StarNode (enlightHardMBP f g A b))) →
        (m.toEdgeMap e).1 = false) := by
  intro G cSep m
  have hm_feas := milpPointOfColor_isBinaryFeasible G cSep
  have hcol : m.toVertexColor = cSep := milpPointOfColor_toVertexColor G cSep
  refine ⟨hm_feas, hm_feas.isBipartiteWith, fun i ↦ by simp [hcol, cSep],
    fun c ↦ by simp [hcol, cSep], fun e he ↦ ?_, fun e c hc ↦ ?_⟩
  · have hm_eb : IsEdgeBipartization G m.toVertexColor m.toEdgeMap := hm_feas.isEdgeBipartization
    rw [mem_rightPart_iff, subdivSide_inr]
    rcases (enlightHardMBP f g A b).constructedGraph_edge_dichotomy e with
      ⟨i, j, _, heq⟩ | ⟨c₀, i, _, heq⟩
    · have hspec := ((isEdgeBipartization_def G _ _ ▸ hm_eb) e (Sum.inl i) (Sum.inl j) heq).2 he
      rw [hspec.2, hcol]; simp [cSep]
    · have hspec := ((isEdgeBipartization_def G _ _ ▸ hm_eb) e (Sum.inl i) (Sum.inr c₀) heq).2 he
      exact False.elim (Bool.false_ne_true (by simpa [hcol, cSep] using hspec.1))
  · by_contra htrue
    have he1 : (m.toEdgeMap e).1 = true := Bool.eq_true_of_not_eq_false htrue
    have hm_eb := hm_feas.isEdgeBipartization
    obtain ⟨i, heq⟩ : ∃ i,
        (e : Sym2 (StarNode (enlightHardMBP f g A b))) = s(Sum.inl i, Sum.inr c) := by
      rcases (enlightHardMBP f g A b).constructedGraph_edge_dichotomy e with
        ⟨i, j, _, heq⟩ | ⟨c₀, i, _, heq⟩
      · rw [heq, Sym2.mem_iff] at hc
        exact False.elim (hc.elim Sum.inr_ne_inl Sum.inr_ne_inl)
      · rw [heq, Sym2.mem_iff] at hc
        rcases hc with h | h
        · exact False.elim (Sum.inr_ne_inl h)
        · cases Sum.inr.inj h; exact ⟨i, heq⟩
    have hspec := ((isEdgeBipartization_def G _ _ ▸ hm_eb) e (Sum.inl i) (Sum.inr c) heq).2 he1
    exact Bool.false_ne_true (by simpa [hcol, cSep] using hspec.1)

/-- Abstract 6-vertex graph of `enlight_hard` (`0..3` for variable blocks, `4` for `C_2`,
`5` for `C_4`), used to transport Algorithm 2 (`bfsBipartize`). -/
private def enlightHardFin6Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(2, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(2, 5) ∨ s(u, v) = s(3, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance instDecidableEnlightHardFin6Adj : DecidableRel enlightHardFin6Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Contrast for `enlight_hard` (`main.tex` lines 986--988, Fig. 7(b)): running Algorithm 2
(`bfsBipartize`) places variable block `0` in `leftPart` (`false`) while placing adjacent
neighbor variable `1` (`Sum.inl 1`) and adjacent star constraint node `C_2` (`Sum.inr c2`) in
`rightPart` (`true`), mixing variable and constraint nodes across sides. -/
theorem enlightHard_bfs_mixes_vars_and_constraints {X Y : Fin 4 → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ c, AddCommGroup (Y c)] [∀ c, Module ℝ (Y c)]
    (f : ∀ i, X i → ℝ) (g : ∀ i, X i → EReal)
    (A : ∀ c i, X i →ₗ[ℝ] Y c) (b : ∀ c, Y c) :
    let mbp := enlightHardMBP f g A b
    let G := mbp.constructedGraph
    let c2 : { k : Fin 4 // 2 < (mbp.S k).card } := ⟨1, by rw [enlightHardMBP_S]; decide⟩
    let c4 : { k : Fin 4 // 2 < (mbp.S k).card } := ⟨3, by rw [enlightHardMBP_S]; decide⟩
    let verts : List (StarNode mbp) :=
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr c2, Sum.inr c4]
    let nbrs : StarNode mbp → List (StarNode mbp) :=
      fun u ↦ verts.filter (fun w ↦ decide (G.Adj u w))
    (bipartiteConstructedGraph G (bfsEdgeMap G verts nbrs)).IsFullBipartition
      (leftPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs))
      (rightPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs)) ∧
      Sum.inl (Sum.inl 0) ∈ leftPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs) ∧
      Sum.inl (Sum.inl 1) ∈ rightPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs) ∧
      Sum.inl (Sum.inr c2) ∈ rightPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs) := by
  intro mbp G c2 c4 verts nbrs
  have hverts : ∀ v : StarNode mbp, v ∈ verts := by
    rintro (i | ⟨k, hk⟩)
    · fin_cases i <;> simp [verts]
    · have hk' : 2 < (enlightHardSupport k).card := hk
      fin_cases k
      · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 0).card) hk')
      · simp [verts, c2]
      · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 2).card) hk')
      · simp [verts, c4]
  have hnbr : ∀ u w : StarNode mbp, w ∈ nbrs u ↔ G.Adj u w := fun u w ↦ by
    simp [nbrs, hverts w]
  have hpart := isFullBipartition_bfs G verts hverts nbrs hnbr
  let to6 : StarNode mbp → Fin 6
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inl 3 => 3
    | Sum.inr ⟨1, _⟩ => 4
    | Sum.inr ⟨3, _⟩ => 5
  let from6 : Fin 6 → StarNode mbp
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inl 3
    | 4 => Sum.inr c2
    | 5 => Sum.inr c4
  have hS : mbp.S = enlightHardSupport := enlightHardMBP_S f g A b
  let eIso : G ≃g enlightHardFin6Graph :=
    { toFun := to6
      invFun := from6
      left_inv := fun
        | Sum.inl i => by fin_cases i <;> rfl
        | Sum.inr ⟨0, hk⟩ => False.elim ((by decide : ¬ 2 < (enlightHardSupport 0).card) hk)
        | Sum.inr ⟨1, _⟩ => rfl
        | Sum.inr ⟨2, hk⟩ => False.elim ((by decide : ¬ 2 < (enlightHardSupport 2).card) hk)
        | Sum.inr ⟨3, _⟩ => rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl
      map_rel_iff' := by
        intro u v
        rcases u with i | ⟨k, hk⟩ <;> rcases v with j | ⟨l, hl⟩
        · rw [mbp.constructedGraph_adj_inl_inl_finset]
          have hS' : (i ≠ j ∧ ∃ k, mbp.S k = {i, j}) ↔
              (i ≠ j ∧ ∃ k, enlightHardSupport k = {i, j}) := by rw [hS]
          rw [hS']
          change enlightHardFin6Graph.Adj (to6 (Sum.inl i)) (to6 (Sum.inl j)) ↔ _
          fin_cases i <;> fin_cases j <;> dsimp only [to6] <;> decide
        · rw [mbp.constructedGraph_adj_inl_inr]
          have hk' : 2 < (enlightHardSupport l).card := by rw [← hS]; exact hl
          have hmem : i ∈ mbp.S l ↔ i ∈ enlightHardSupport l := by rw [hS]
          rw [hmem]
          fin_cases l
          · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 0).card) hk')
          · change enlightHardFin6Graph.Adj (to6 (Sum.inl i)) 4 ↔ _
            fin_cases i <;> dsimp only [to6] <;> decide
          · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 2).card) hk')
          · change enlightHardFin6Graph.Adj (to6 (Sum.inl i)) 5 ↔ _
            fin_cases i <;> dsimp only [to6] <;> decide
        · rw [mbp.constructedGraph_adj_inr_inl]
          have hk' : 2 < (enlightHardSupport k).card := by rw [← hS]; exact hk
          have hmem : j ∈ mbp.S k ↔ j ∈ enlightHardSupport k := by rw [hS]
          rw [hmem]
          fin_cases k
          · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 0).card) hk')
          · change enlightHardFin6Graph.Adj 4 (to6 (Sum.inl j)) ↔ _
            fin_cases j <;> dsimp only [to6] <;> decide
          · exact False.elim ((by decide : ¬ 2 < (enlightHardSupport 2).card) hk')
          · change enlightHardFin6Graph.Adj 5 (to6 (Sum.inl j)) ↔ _
            fin_cases j <;> dsimp only [to6] <;> decide
        · have hnot : ¬ G.Adj (Sum.inr ⟨k, hk⟩) (Sum.inr ⟨l, hl⟩) :=
            mbp.constructedGraph_adj_inr_inr _ _
          simp only [hnot, iff_false]
          have hk' : 2 < (enlightHardSupport k).card := by rw [← hS]; exact hk
          have hl' : 2 < (enlightHardSupport l).card := by rw [← hS]; exact hl
          have h0_lt : ¬ 2 < (enlightHardSupport 0).card := by decide
          have h2_lt : ¬ 2 < (enlightHardSupport 2).card := by decide
          fin_cases k
          · exact False.elim (h0_lt hk')
          · fin_cases l
            · exact False.elim (h0_lt hl')
            · dsimp only [to6]; simp [enlightHardFin6Graph]
            · exact False.elim (h2_lt hl')
            · dsimp only [to6]; simp [enlightHardFin6Graph]
          · exact False.elim (h2_lt hk')
          · fin_cases l
            · exact False.elim (h0_lt hl')
            · dsimp only [to6]; simp [enlightHardFin6Graph]
            · exact False.elim (h2_lt hl')
            · dsimp only [to6]; simp [enlightHardFin6Graph] }
  let verts6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  let nbrs6 : Fin 6 → List (Fin 6) :=
    fun u ↦ verts6.filter (fun w ↦ decide (enlightHardFin6Graph.Adj u w))
  have hverts_eq : verts6 = verts.map eIso := rfl
  have hnbr_eq : ∀ u : StarNode mbp, nbrs6 (eIso u) = (nbrs u).map eIso := fun u ↦ by
    simp only [nbrs6, nbrs, hverts_eq, List.filter_map]
    congr 1
    refine List.filter_congr fun w _ ↦ ?_
    change decide (enlightHardFin6Graph.Adj (eIso u) (eIso w)) = decide (G.Adj u w)
    simp [eIso.map_rel_iff]
  have hbfs : ∀ v, bfsColor G verts nbrs v =
      bfsColor enlightHardFin6Graph verts6 nbrs6 (eIso v) :=
    fun v ↦ bfsColor_map eIso verts verts6 nbrs nbrs6 hverts_eq hnbr_eq v
  have hstep_run : bfsColor enlightHardFin6Graph verts6 nbrs6 0 = false ∧
      bfsColor enlightHardFin6Graph verts6 nbrs6 1 = true ∧
      bfsColor enlightHardFin6Graph verts6 nbrs6 4 = true := by
    let stInit : BfsState enlightHardFin6Graph := BfsState.init enlightHardFin6Graph
    let st0 : BfsState enlightHardFin6Graph :=
      { stInit with color := Function.update stInit.color 0 (some false) }
    have hstep : ∀ {k : Fin 6} {st : BfsState enlightHardFin6Graph} {acc : List (Fin 6)},
        enlightHardFin6Graph.Adj 0 k → st.color k = none →
        bfsVisitStep 0 false k st acc =
          ({ st with color := Function.update st.color k (some true) }, acc ++ [k]) :=
      fun hk hc ↦ bfsVisitStep_of_adj_none hk hc
    let c1 := Function.update st0.color 1 (some true)
    let c14 := Function.update c1 4 (some true)
    let stAfter0 : BfsState enlightHardFin6Graph :=
      { st0 with color := Function.update c14 5 (some true) }
    have hvisit0 : bfsVisitNeighbors 0 false [1, 4, 5] st0 [] = (stAfter0, [1, 4, 5]) := by
      have s1 := hstep (k := 1) (st := st0) (acc := []) (by decide)
        (by simp [st0, stInit])
      have s4 := hstep (k := 4) (st := { st0 with color := c1 }) (acc := [1]) (by decide)
        (by simp [c1, st0, stInit])
      have s5 := hstep (k := 5) (st := { st0 with color := c14 }) (acc := [1, 4]) (by decide)
        (by simp [c14, c1, st0, stInit])
      rw [bfsVisitNeighbors_cons, s1]
      dsimp only [List.nil_append]
      rw [bfsVisitNeighbors_cons, s4]
      dsimp only [List.cons_append, List.nil_append]
      rw [bfsVisitNeighbors_cons, s5, bfsVisitNeighbors_nil]
      rfl
    have hq0_eq : bfsQueueLoop nbrs6 [0] st0 = bfsQueueLoop nbrs6 [1, 4, 5] stAfter0 := by
      rw [bfsQueueLoop_cons]
      simp only [show st0.color 0 = some false by simp [st0], Option.getD_some,
        show nbrs6 0 = [1, 4, 5] by decide, hvisit0, List.nil_append]
    have hcol_aux : ∀ v : Fin 6, (stAfter0.color v).isSome = true →
        (bfsBipartize enlightHardFin6Graph verts6 nbrs6).color v = stAfter0.color v := by
      intro v hv
      have hq := bfsQueueLoop_color_isSome nbrs6 v [1, 4, 5] stAfter0 hv
      have ho := (bfsOuterLoop_color_isSome (nbrs := nbrs6) (vs := [1, 2, 3, 4, 5])
        (s := true) hq.1).2
      have hb_eq : bfsBipartize enlightHardFin6Graph verts6 nbrs6 =
          bfsOuterLoop nbrs6 [1, 2, 3, 4, 5] true (bfsQueueLoop nbrs6 [0] st0) := by
        rw [bfsBipartize_def, show verts6 = [0, 1, 2, 3, 4, 5] from rfl, bfsOuterLoop_cons]
        simp only [BfsState.init_color]
        rfl
      rw [hb_eq, hq0_eq, ho, hq.2]
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [bfsColor_def, hcol_aux _ (by simp [stAfter0, c14, c1, st0, stInit])]
        simp [stAfter0, c14, c1, st0, stInit]
  refine ⟨hpart, ?_, ?_, ?_⟩
  · rw [mem_leftPart_iff, subdivSide_inl, hbfs]; exact hstep_run.1
  · rw [mem_rightPart_iff, subdivSide_inl, hbfs]; exact hstep_run.2.1
  · rw [mem_rightPart_iff, subdivSide_inl, hbfs]; exact hstep_run.2.2

end GenericLPAndCoClustering

/-! ### Example 2 & Section 3.2: Network Flow MBP, Dual Hypergraph, ALM, and Cycles -/

section NetworkFlowSection

/-- Directed arc type `Σ x y, Q x y` of a finite quiver / `TauCeti.Network`. -/
abbrev NetworkArc {V : Type*} (Q : V → V → Type*) : Type _ := Σ x y, Q x y

/-- Nodal incidence support `S i` of arcs entering or leaving node `i` in `Q`. -/
noncomputable def networkNodeIncidentArcs {V : Type*} [DecidableEq V] [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] (i : V) : Finset (NetworkArc Q) :=
  Finset.univ.filter (fun a ↦ a.1 = i ∨ a.2.1 = i)

/-- Membership characterization for `networkNodeIncidentArcs Q i`. -/
theorem mem_networkNodeIncidentArcs_iff {V : Type*} [DecidableEq V] [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] (i : V) (a : NetworkArc Q) :
    a ∈ networkNodeIncidentArcs Q i ↔ a.1 = i ∨ a.2.1 = i := by
  classical simp [networkNodeIncidentArcs]

/-- Any two distinct incident arcs at node `i` certify `2 ≤ (networkNodeIncidentArcs Q i).card`. -/
theorem two_le_card_networkNodeIncidentArcs {V : Type*} [DecidableEq V] [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] {i : V} {a₁ a₂ : NetworkArc Q}
    (hne : a₁ ≠ a₂) (h₁ : a₁.1 = i ∨ a₁.2.1 = i) (h₂ : a₂.1 = i ∨ a₂.2.1 = i) :
    2 ≤ (networkNodeIncidentArcs Q i).card := by
  classical
  rw [← Finset.card_pair hne]
  exact Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨(mem_networkNodeIncidentArcs_iff Q i a₁).mpr h₁,
      Finset.singleton_subset_iff.mpr ((mem_networkNodeIncidentArcs_iff Q i a₂).mpr h₂)⟩)

/-- Signed nodal incidence linear map $A^i_a : \mathbb{R} \to \mathbb{R}$ for Eq. (7)
(`main.tex` line 364): `+x` if $a$ is outgoing ($a.1 = i$), `-x` if $a$ is incoming
($a.2.1 = i$), `0` on loops or non-incident arcs. -/
def networkIncidenceMap {V : Type*} [DecidableEq V] {Q : V → V → Type*} (i : V)
    (a : NetworkArc Q) : ℝ →ₗ[ℝ] ℝ :=
  if a.1 = i ∧ a.2.1 = i then 0
  else if a.1 = i then LinearMap.id
  else if a.2.1 = i then -LinearMap.id
  else 0

/-- Multiblock Problem (`MultiblockProblem`) formulation of Example 2 Eq. (7)
(`main.tex` lines 358--373) on a canonical `TauCeti.Network ℝ V` (`lo ≤ hi`, specializing to
`0 ≤ u` via `TauCeti.Network.ofCapacity`), with arc flow variables $f_a \in [lo_a, hi_a]$, general
arc transportation cost $\sum_a c_a(f_a)$, and nodal balance
$\sum_{j \in O(i)} f_{ij} - \sum_{j \in I(i)} f_{ji} = b_i$ whenever every node has at least 2
incident arcs. -/
noncomputable def networkFlowGeneralMBP {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (cost : ∀ ⦃x y : V⦄, N.Hom x y → ℝ → ℝ) (b : V → ℝ) :
    MultiblockProblem (NetworkArc N.Hom) V (fun _ ↦ ℝ) (fun _ ↦ ℝ) where
  f a x := cost a.2.2 x
  g a x := VariationalAnalysis.charIndicator (Set.Icc (N.lower a.2.2) (N.upper a.2.2)) x
  S := networkNodeIncidentArcs N.Hom
  card_S_ge_two := hdeg
  A := networkIncidenceMap
  b := b

/-- Linear-cost Section 3.2 specialization (`main.tex` line 1028) of Eq. (7)
with arc cost $\sum_a c_a f_a$, matching `TauCeti.ExcessFlow.IsMinCost`. -/
noncomputable def networkFlowMBP {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (c : N.Assignment ℝ) (b : V → ℝ) :
    MultiblockProblem (NetworkArc N.Hom) V (fun _ ↦ ℝ) (fun _ ↦ ℝ) :=
  networkFlowGeneralMBP N hdeg (fun _ _ e x ↦ c e * x) b

/-- `networkFlowMBP` (`main.tex` Section 3.2, line 1028) is the linear-cost specialization
`cost e x = c e * x` of Example 2's `networkFlowGeneralMBP` (`main.tex` lines 358--373). -/
theorem networkFlowMBP_eq_networkFlowGeneralMBP {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (c : N.Assignment ℝ) (b : V → ℝ) :
    networkFlowMBP N hdeg c b =
      networkFlowGeneralMBP N hdeg (fun _ _ e x ↦ c e * x) b := by
  unfold networkFlowMBP; rfl

private lemma netFlow_sum_coe {α : Type*} (s : Finset α) (φ : α → ℝ) :
    ((∑ a ∈ s, φ a : ℝ) : EReal) = ∑ a ∈ s, (φ a : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma networkFlow_sum_eq_neg_excessAt {V : Type*} [DecidableEq V] [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]
    (f : TauCeti.Assignment Q ℝ) (i : V) :
    ∑ a ∈ networkNodeIncidentArcs Q i, networkIncidenceMap i a (f a.2.2) =
      -TauCeti.excessAt f i := by
  have hpart :
      ∑ a ∈ networkNodeIncidentArcs Q i, networkIncidenceMap i a (f a.2.2) =
        ∑ a : NetworkArc Q, networkIncidenceMap i a (f a.2.2) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    simp only [networkNodeIncidentArcs, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at ha
    simp [networkIncidenceMap, ha.1, ha.2]
  have hout : ∑ w : V, ∑ e : Q i w, f e =
      ∑ a : NetworkArc Q, (if a.1 = i then f a.2.2 else 0) := by
    rw [Fintype.sum_sigma]; symm
    refine (Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp
  have hin : ∑ w : V, ∑ e : Q w i, f e =
      ∑ a : NetworkArc Q, (if a.2.1 = i then f a.2.2 else 0) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Fintype.sum_sigma]; symm
    refine (Finset.sum_eq_single i (fun y _ hy ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
    exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hpart, TauCeti.excessAt_def, hout, hin, neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h1 : a.1 = i <;> by_cases h2 : a.2.1 = i <;> simp [networkIncidenceMap, h1, h2]

/-- Exact feasibility equivalence between `networkFlowGeneralMBP` (Example 2
Eq. (7)) and `TauCeti.ExcessFlow N.lower N.upper (-b)` (since `TauCeti.excessAt`
is incoming minus outgoing whereas Eq. (7) uses outgoing minus incoming
`= b i`). -/
theorem networkFlowGeneralMBP_isFeasible_iff_excessFlow {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (cost : ∀ ⦃x y : V⦄, N.Hom x y → ℝ → ℝ) (b : V → ℝ) (f : N.Assignment ℝ) :
    (networkFlowGeneralMBP N hdeg cost b).IsFeasible (fun a ↦ f a.2.2) ↔
      f ∈ Set.Icc N.lower N.upper ∧ TauCeti.excessAt f = -b := by
  rw [MultiblockProblem.isFeasible_iff, MultiblockProblem.isConstraintFeasible_iff]
  have hcon :
      (∀ k : V, ∑ a ∈ (networkFlowGeneralMBP N hdeg cost b).S k,
          (networkFlowGeneralMBP N hdeg cost b).A k a (f a.2.2) =
            (networkFlowGeneralMBP N hdeg cost b).b k) ↔
        TauCeti.excessAt f = -b := by
    simp_rw [show ∀ k, ∑ a ∈ (networkFlowGeneralMBP N hdeg cost b).S k,
        (networkFlowGeneralMBP N hdeg cost b).A k a (f a.2.2) = -TauCeti.excessAt f k
      from fun k ↦ networkFlow_sum_eq_neg_excessAt N.Hom f k, funext_iff, Pi.neg_apply,
      neg_eq_iff_eq_neg]
    exact Iff.rfl
  have hdom : (∀ a : NetworkArc N.Hom, (networkFlowGeneralMBP N hdeg cost b).g a (f a.2.2) ≠ ⊤) ↔
      f ∈ Set.Icc N.lower N.upper := by
    simp only [networkFlowGeneralMBP, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not,
      Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun {x y} e ↦ (h ⟨x, y, e⟩).1, fun {x y} e ↦ (h ⟨x, y, e⟩).2⟩,
      fun ⟨hlo, hhi⟩ ⟨x, y, e⟩ ↦ ⟨@hlo x y e, @hhi x y e⟩⟩
  rw [hcon, hdom, and_comm]

/-- Exact global optimality equivalence for Example 2 (`main.tex` lines 358--373) between
`networkFlowGeneralMBP` and minimizing general arc transportation cost
$\sum_{(i,j)\in\mathcal{A}} c_{ij}(f_{ij})$ over `TauCeti.ExcessFlow N.lower N.upper (-b)`. -/
theorem networkFlowGeneralMBP_isOptimal_iff {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (cost : ∀ ⦃x y : V⦄, N.Hom x y → ℝ → ℝ) (b : V → ℝ)
    (f : TauCeti.ExcessFlow N.lower N.upper (-b)) :
    (networkFlowGeneralMBP N hdeg cost b).IsOptimal (fun a ↦ f.val a.2.2) ↔
      ∀ g : TauCeti.ExcessFlow N.lower N.upper (-b),
        (∑ x : V, ∑ y : V, ∑ e : N.Hom x y, cost e (f.val e)) ≤
          ∑ x : V, ∑ y : V, ∑ e : N.Hom x y, cost e (g.val e) := by
  classical
  have hobj_eq : ∀ g : N.Assignment ℝ, g ∈ Set.Icc N.lower N.upper →
      (networkFlowGeneralMBP N hdeg cost b).objective (fun a ↦ g a.2.2) =
        ((∑ x : V, ∑ y : V, ∑ e : N.Hom x y, cost e (g e) : ℝ) : EReal) := by
    intro g hg
    rw [MultiblockProblem.objective_def]
    simp_rw [show ∀ a : NetworkArc N.Hom,
        ((networkFlowGeneralMBP N hdeg cost b).f a (g a.2.2) : EReal) +
          (networkFlowGeneralMBP N hdeg cost b).g a (g a.2.2) =
          ((cost a.2.2 (g a.2.2) : ℝ) : EReal) from fun ⟨x, y, e⟩ ↦ by
      have hmem : g e ∈ Set.Icc (N.lower e) (N.upper e) := ⟨hg.1 _ _ e, hg.2 _ _ e⟩
      simp [networkFlowGeneralMBP, VariationalAnalysis.charIndicator_of_mem hmem]]
    rw [← netFlow_sum_coe, EReal.coe_eq_coe_iff, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun x _ ↦ Fintype.sum_sigma _
  rw [MultiblockProblem.isOptimal_iff]
  have hf_con := ((networkFlowGeneralMBP N hdeg cost b).isFeasible_iff _).mp
    ((networkFlowGeneralMBP_isFeasible_iff_excessFlow N hdeg cost b f.val).mpr
      ⟨f.mem_Icc, f.property.2⟩) |>.1
  constructor
  · rintro ⟨_, hmin⟩ g
    have hg_con := ((networkFlowGeneralMBP N hdeg cost b).isFeasible_iff _ |>.mp
      ((networkFlowGeneralMBP_isFeasible_iff_excessFlow N hdeg cost b g.val).mpr
        ⟨g.mem_Icc, g.property.2⟩)).1
    have hle := hmin (fun a ↦ g.val a.2.2) hg_con
    rwa [hobj_eq f.val f.mem_Icc, hobj_eq g.val g.mem_Icc, EReal.coe_le_coe_iff] at hle
  · intro hmin
    refine ⟨hf_con, fun x' hx' ↦ ?_⟩
    by_cases hdom : ∀ a : NetworkArc N.Hom, x' a ∈ Set.Icc (N.lower a.2.2) (N.upper a.2.2)
    · let gVal : N.Assignment ℝ := fun {x y} e ↦ x' ⟨x, y, e⟩
      have hg_mem : gVal ∈ Set.Icc N.lower N.upper :=
        ⟨fun {x y} e ↦ (hdom ⟨x, y, e⟩).1, fun {x y} e ↦ (hdom ⟨x, y, e⟩).2⟩
      have hg_ex : TauCeti.excessAt gVal = -b :=
        ((networkFlowGeneralMBP_isFeasible_iff_excessFlow N hdeg cost b gVal).mp
          (((networkFlowGeneralMBP N hdeg cost b).isFeasible_iff _).mpr ⟨hx', fun ⟨x, y, e⟩ ↦ by
            simpa [networkFlowGeneralMBP, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff]
              using hdom ⟨x, y, e⟩⟩)).2
      have hle := hmin ⟨gVal, hg_mem, hg_ex⟩
      have hx'_eq : (fun a ↦ gVal a.2.2) = x' := by ext a; rfl
      rw [hobj_eq f.val f.mem_Icc, ← hx'_eq, hobj_eq gVal hg_mem, EReal.coe_le_coe_iff]
      exact hle
    · push Not at hdom
      rcases hdom with ⟨a₀, ha₀⟩
      rw [hobj_eq f.val f.mem_Icc, MultiblockProblem.objective_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        show (networkFlowGeneralMBP N hdeg cost b).g a₀ (x' a₀) = ⊤ by
          simp [networkFlowGeneralMBP, VariationalAnalysis.charIndicator_of_notMem ha₀],
        EReal.coe_add_top]
      have hge : ((∑ a ∈ Finset.univ.erase a₀,
          (networkFlowGeneralMBP N hdeg cost b).f a (x' a) : ℝ) : EReal) ≤
          ∑ a ∈ Finset.univ.erase a₀,
            (((networkFlowGeneralMBP N hdeg cost b).f a (x' a) : EReal) +
              (networkFlowGeneralMBP N hdeg cost b).g a (x' a)) := by
        rw [netFlow_sum_coe]
        exact Finset.sum_le_sum fun a _ ↦ le_add_of_nonneg_right
          (by simp [networkFlowGeneralMBP, VariationalAnalysis.charIndicator_nonneg])
      rw [EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge)]
      exact le_top

/-- Exact feasibility equivalence between `networkFlowMBP` (Eq. (7)) and
`TauCeti.ExcessFlow N.lower N.upper (-b)` (since `TauCeti.excessAt f i` is incoming minus
outgoing whereas Eq. (7) uses outgoing minus incoming `= b i`). -/
theorem networkFlowMBP_isFeasible_iff_excessFlow {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (c : N.Assignment ℝ) (b : V → ℝ) (f : N.Assignment ℝ) :
    (networkFlowMBP N hdeg c b).IsFeasible (fun a ↦ f a.2.2) ↔
      f ∈ Set.Icc N.lower N.upper ∧ TauCeti.excessAt f = -b :=
  networkFlowGeneralMBP_isFeasible_iff_excessFlow N hdeg (fun _ _ e x ↦ c e * x) b f

/-- Exact global optimality equivalence between `networkFlowMBP` and
`TauCeti.ExcessFlow.IsMinCost` on `TauCeti.Network` (`main.tex` lines 358--373, 1028). -/
theorem networkFlowMBP_isOptimal_iff_isMinCost {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (c : N.Assignment ℝ) (b : V → ℝ)
    (f : TauCeti.ExcessFlow N.lower N.upper (-b)) :
    (networkFlowMBP N hdeg c b).IsOptimal (fun a ↦ f.val a.2.2) ↔
      TauCeti.ExcessFlow.IsMinCost c f := by
  rw [networkFlowMBP_eq_networkFlowGeneralMBP, networkFlowGeneralMBP_isOptimal_iff,
    TauCeti.ExcessFlow.isMinCost_iff]
  exact forall_congr' fun g ↦ by simp only [TauCeti.assignmentCost_def, smul_eq_mul, mul_comm]

/-- Dual hypergraph of a loopless directed graph (`main.tex` line 372): vertices are arcs
`NetworkArc Q`, and each node `i : V` yields the hyper-edge `{a | a.1 = i} ⊔ {a | a.2.1 = i}`. -/
def networkDualHypergraph {V : Type*} (Q : V → V → Type*) : Hypergraph (NetworkArc Q) where
  vertexSet := Set.univ
  edgeSet := Set.range fun i : V ↦
    { a : NetworkArc Q | a.1 = i } ∪ { a : NetworkArc Q | a.2.1 = i }
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Exact isomorphism between the dual hypergraph `networkDualHypergraph N.Hom` (`main.tex` line
372, with disjoint outgoing/incoming arc sets when `N.Hom` is loopless) and
`(networkFlowGeneralMBP N hdeg cost b).couplingHypergraph`. -/
theorem networkFlowGeneralMBP_dualHypergraph_equiv {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hloopless : ∀ v : V, IsEmpty (N.Hom v v))
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (cost : ∀ ⦃x y : V⦄, N.Hom x y → ℝ → ℝ) (b : V → ℝ) :
    (∀ i : V, Disjoint { a : NetworkArc N.Hom | a.1 = i } { a : NetworkArc N.Hom | a.2.1 = i }) ∧
      (networkDualHypergraph N.Hom).image (Equiv.refl (NetworkArc N.Hom)) =
        (networkFlowGeneralMBP N hdeg cost b).couplingHypergraph := by
  refine ⟨fun i ↦ Set.disjoint_left.mpr fun ⟨x, y, e⟩ hx hy ↦ ?_, ?_⟩
  · change x = i at hx; change y = i at hy; subst hx; rw [hy] at e; exact (hloopless x).false e
  · ext s
    · rw [Hypergraph.image_vertexSet, Equiv.coe_refl, Set.image_id,
        MultiblockProblem.couplingHypergraph_vertexSet]
      rfl
    · simp only [Hypergraph.mem_edgeSet_image, Equiv.coe_refl, networkDualHypergraph,
        MultiblockProblem.mem_couplingHypergraph_edgeSet_iff, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, heq⟩; refine ⟨i, ?_⟩
        rw [← heq]; ext a; change a ∈ networkNodeIncidentArcs N.Hom i ↔ _
        simp [networkNodeIncidentArcs]
      · rintro ⟨i, hi⟩; refine ⟨_, ⟨i, rfl⟩, ?_⟩
        rw [← hi]; ext a; change _ ↔ a ∈ networkNodeIncidentArcs N.Hom i
        simp [networkNodeIncidentArcs]

/-- Exact isomorphism between the dual hypergraph `networkDualHypergraph N.Hom` (`main.tex` line
372, with disjoint outgoing/incoming arc sets when `N.Hom` is loopless) and
`(networkFlowMBP N hdeg c b).couplingHypergraph`. -/
theorem networkFlow_dualHypergraph_equiv {V : Type*} [DecidableEq V] [Fintype V]
    (N : TauCeti.Network ℝ V) [∀ x y, Fintype (N.Hom x y)]
    (hloopless : ∀ v : V, IsEmpty (N.Hom v v))
    (hdeg : ∀ i : V, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
    (c : N.Assignment ℝ) (b : V → ℝ) :
    (∀ i : V, Disjoint { a : NetworkArc N.Hom | a.1 = i } { a : NetworkArc N.Hom | a.2.1 = i }) ∧
      (networkDualHypergraph N.Hom).image (Equiv.refl (NetworkArc N.Hom)) =
        (networkFlowMBP N hdeg c b).couplingHypergraph :=
  networkFlowGeneralMBP_dualHypergraph_equiv N hloopless hdeg (fun _ _ e x ↦ c e * x) b

/-- Equality-LP ADMM reduction to Augmented Lagrangian Method (`main.tex` line 1028): when
`lb = ub` in Eq. (24), the `z`-block is uniquely pinned to `lb` on `Z`, ADMM's `x`-step
reduces to minimizing the ALM objective whose quadratic term is
`(ρ / 2) • ‖A x - lb‖ ^ 2 = (ρ / 2) • ⟪x, (Aᵀ * A) x⟫ + ...` with Hessian `ρ • (Aᵀ * A)`. -/
theorem equalityLp_admm_reduces_to_alm {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (lb : Fin m → ℝ) (l u : Fin n → ℝ)
    (ρ : ℝ) (zPrev : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (zNext_z : EuclideanSpace ℝ (Fin m))
    (lamNext : EuclideanSpace ℝ (Fin m)) :
    (∀ z ∈ (naiveLpTwoBlockProblem c A lb lb l u).Z, z = WithLp.toLp 2 lb) ∧
      ((naiveLpTwoBlockProblem c A lb lb l u).IsADMMStep ρ
          (xNext, zPrev, lam) (xNext, zNext_z, lamNext) →
        zNext_z = WithLp.toLp 2 lb ∧
          lamNext = lam + ρ • (A.toEuclideanLin xNext - WithLp.toLp 2 lb)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ = ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ) := by
  refine ⟨fun z hz ↦ ?_, fun hadmm ↦ ?_, fun x ↦ ?_⟩
  · apply WithLp.ofLp_injective 2; funext i
    exact le_antisymm (hz i).2 (hz i).1
  · rw [TwoBlockProblem.isADMMStep_iff] at hadmm
    have hz_eq : zNext_z = WithLp.toLp 2 lb := by
      apply WithLp.ofLp_injective 2; funext i; exact le_antisymm (hadmm.2.2.1 i).2 (hadmm.2.2.1 i).1
    refine ⟨hz_eq, ?_⟩
    have hlam : lamNext = lam + ρ • ((naiveLpTwoBlockProblem c A lb lb l u).A xNext +
        (naiveLpTwoBlockProblem c A lb lb l u).B zNext_z -
        (naiveLpTwoBlockProblem c A lb lb l u).b) := hadmm.2.2.2.2
    rw [hlam, hz_eq]
    change lam + ρ • (A.toEuclideanLin xNext + (-WithLp.toLp 2 lb) - 0) = _
    simp [sub_eq_add_neg]
  · have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
    have hmul : (Aᵀ * A).toEuclideanLin = Aᵀ.toEuclideanLin.comp A.toEuclideanLin := by
      ext v i; change ((Aᵀ * A) *ᵥ v.ofLp) i = (Aᵀ *ᵥ (A *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]
    rw [hmul, LinearMap.comp_apply, ← hadj, LinearMap.adjoint_inner_right]

/-- Concrete directed 3-node, 3-arc network incidence matrix `A` (`main.tex` line 1028) showing
that $A^\top A$ is non-diagonal (`(Aᵀ * A) 0 1 ≠ 0`). -/
theorem incidence_gram_nondiagonal_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 2 => -1 | 1, 0 => -1 | 1, 1 => 1 | 2, 1 => -1 | 2, 2 => 1 | _, _ => 0
    (Aᵀ * A) 0 1 = -1 ∧ (Aᵀ * A) 0 1 ≠ 0 := by
  intro A
  have hval : (Aᵀ * A) 0 1 = -1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, A, Matrix.of_apply]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Adding extra edges to a spanning cycle `SimpleGraph.cycleGraph` preserves connectedness
(`main.tex` line 1030) and for `m + 3` vertices ensures every node has degree at least 2. -/
theorem cycleUnion_connected_and_degree_ge_two :
    (∀ {m : ℕ} (Eextra : SimpleGraph (Fin (m + 1))),
      (SimpleGraph.cycleGraph (m + 1) ⊔ Eextra).Connected) ∧
    (∀ {m : ℕ} (Eextra : SimpleGraph (Fin (m + 3)))
      [DecidableRel (SimpleGraph.cycleGraph (m + 3) ⊔ Eextra).Adj],
      (SimpleGraph.cycleGraph (m + 3) ⊔ Eextra).Connected ∧
        ∀ v : Fin (m + 3), 2 ≤ (SimpleGraph.cycleGraph (m + 3) ⊔ Eextra).degree v) := by
  refine ⟨fun Eextra ↦ (SimpleGraph.connected_cycleGraph_add_one).mono le_sup_left,
    fun {m} Eextra _ ↦ ?_⟩
  have hle := @le_sup_left _ _ (SimpleGraph.cycleGraph (m + 3)) Eextra
  refine ⟨(SimpleGraph.connected_cycleGraph_add_one (n := m + 2)).mono hle, fun v ↦ ?_⟩
  simpa [SimpleGraph.cycleGraph_degree_three_le] using SimpleGraph.degree_le_of_le (v := v) hle

/-- Concrete 3-node loopless directed-cycle witness for Example 2 & Sec. 3.2: unit circulation
`f ≡ 1` optimizes both nonlinear `cost e x = x ^ 2` (`networkFlowGeneralMBP`) and linear `c ≡ 2`
(`networkFlowMBP` / `TauCeti.ExcessFlow.IsMinCost`), matching `networkDualHypergraph`. -/
theorem networkFlow_concrete_witness :
    let N : TauCeti.Network ℝ (Fin 3) :=
      { Hom := fun x y ↦ { _k : Fin 1 // y = x + 1 }, lower := fun _ _ _ ↦ 1,
        upper := fun _ _ _ ↦ 3, lower_le_upper := fun _ ↦ by norm_num }
    ∃ (hdeg : ∀ i : Fin 3, 2 ≤ (networkNodeIncidentArcs N.Hom i).card)
      (f : TauCeti.ExcessFlow N.lower N.upper (-0)),
      (networkFlowGeneralMBP N hdeg (fun _ _ _ x ↦ x ^ 2) 0).IsOptimal (fun a ↦ f.val a.2.2) ∧
        (networkFlowMBP N hdeg (fun _ _ _ ↦ (2 : ℝ)) 0).IsOptimal (fun a ↦ f.val a.2.2) ∧
        TauCeti.ExcessFlow.IsMinCost (fun _ _ _ ↦ (2 : ℝ)) f ∧
        (networkDualHypergraph N.Hom).image (Equiv.refl (NetworkArc N.Hom)) =
          (networkFlowGeneralMBP N hdeg (fun _ _ _ x ↦ x ^ 2) 0).couplingHypergraph := by
  let N : TauCeti.Network ℝ (Fin 3) :=
    { Hom := fun x y ↦ { _k : Fin 1 // y = x + 1 }, lower := fun _ _ _ ↦ 1,
      upper := fun _ _ _ ↦ 3, lower_le_upper := fun _ ↦ by norm_num }
  have hdeg : ∀ i : Fin 3, 2 ≤ (networkNodeIncidentArcs N.Hom i).card := fun i ↦
    two_le_card_networkNodeIncidentArcs N.Hom
      (a₁ := ⟨i, i + 1, ⟨0, rfl⟩⟩) (a₂ := ⟨i - 1, i, ⟨0, (sub_add_cancel i 1).symm⟩⟩)
      (fun h ↦ absurd (sub_eq_self.mp (congr_arg Sigma.fst h).symm) (by decide))
      (Or.inl rfl) (Or.inr rfl)
  let fVal : N.Assignment ℝ := fun _ _ _ ↦ 1
  have hcard : ∀ x y : Fin 3,
      (∑ _e : N.Hom x y, (1 : ℝ)) = if y = x + 1 then 1 else 0 := fun x y ↦ by
    by_cases h : y = x + 1
    · have : Unique (N.Hom x y) := ⟨⟨⟨0, h⟩⟩, fun ⟨k, _⟩ ↦ Subtype.ext (Fin.eq_zero k)⟩
      simp [h]
    · have : IsEmpty (N.Hom x y) := ⟨fun ⟨_, hy⟩ ↦ h hy⟩; simp [h]
  have hex : TauCeti.excessAt fVal = -0 := by
    funext i; rw [TauCeti.excessAt_def]; simp_rw [fVal, hcard, Fin.sum_univ_three]
    fin_cases i <;> simp
  let f : TauCeti.ExcessFlow N.lower N.upper (-0) :=
    ⟨fVal, ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ by norm_num⟩, hex⟩
  have hnl := (networkFlowGeneralMBP_isOptimal_iff N hdeg (fun _ _ _ x ↦ x ^ 2) 0 f).mpr fun g ↦
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun e _ ↦ by
      have hg : (1 : ℝ) ≤ g.val e := g.mem_Icc.1 _ _ e; nlinarith [sq_nonneg (g.val e - 1)]
  have hmc : TauCeti.ExcessFlow.IsMinCost (fun _ _ _ ↦ (2 : ℝ)) f := by
    rw [TauCeti.ExcessFlow.isMinCost_iff]
    exact fun g ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun e _ ↦ by
        simp only [smul_eq_mul]; linarith [show (1 : ℝ) ≤ g.val e from g.mem_Icc.1 _ _ e]
  have hlin := (networkFlowMBP_isOptimal_iff_isMinCost N hdeg (fun _ _ _ ↦ (2 : ℝ)) 0 f).mpr hmc
  have hloopless : ∀ v : Fin 3, IsEmpty (N.Hom v v) :=
    fun v ↦ ⟨fun ⟨_, hv⟩ ↦ by fin_cases v <;> cases hv⟩
  exact ⟨hdeg, f, hnl, hlin, hmc,
    (networkFlowGeneralMBP_dualHypergraph_equiv N hloopless hdeg _ 0).2⟩

end NetworkFlowSection

end Papers.arxiv_2603_19417
