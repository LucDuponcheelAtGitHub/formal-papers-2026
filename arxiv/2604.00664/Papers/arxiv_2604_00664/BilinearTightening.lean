module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v2), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Optimization.NonlinearProgramming.BilinearTree
public import Papers.arxiv_2604_00664.CycleDecomposition
public import Papers.arxiv_2604_00664.JabrConic
public import Papers.arxiv_2604_00664.JabrExactness

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Section 3.5: Bilinear Interaction Graphs and End-to-End Cycle-Tightened Jabr Hierarchy

Formalization of Section 3.5 (Bilinear convex cut, Proposition 6, and 3- and 4-cycle split
interaction graphs) and the end-to-end ACOPF cycle-tightened Jabr hierarchy synthesis of Gabor
Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on Jabr-Type
Convex Relaxations for AC Optimal Power Flow*, `arXiv:2604.00664v2`, proved under standard Lean
axioms:

1. **Proposition 6 (`prop: binomes convex hull`, Section 3.5)**:
   `tree_bilinearHull_eq_mccormick`, `forest_bilinearHull_eq_mccormick`, and
   `tree_mccormick_iff_hasVertexWeights`.
2. **Bilinear interaction graphs of 3- and 4-cycle split formulations**:
   single-equation acyclic matching graphs (`threeCycleSplitSinGraph`, `threeCycleSplitCosGraph`,
   `fourCycleSplitSinGraph`, `fourCycleSplitCosGraph`) with exact McCormick convex hulls, and joint
   two-equation graphs (`threeCycleJointGraph`, `fourCycleJointGraph`) proving non-connectedness,
   non-acyclicity, non-treehood, and strict relaxation gaps `convexHull ℝ (bilinearMultigraph ...)
   ⊂ mccormickGraphSet ...` on every strict hyperbox (refuting the claim in `main.tex` line 1145
   that the joint 3-cycle graph is a tree).
3. **End-to-end cycle-tightened Jabr ACOPF hierarchy**:
   `walkCycleCosPoly`, `walkCycleDiagProd`, `IsJabrCycleEqFeasible`,
   `IsJabrCycleBasisEqFeasible`, `IsJabrCycleSOCPFeasible`, the walk-angle bridge
   `walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq`, exact feasibility and optimality transfer
   `isJabrCycleBasisEqFeasible_exact` and `isJabrCycleBasisEqFeasible_isMinOn_exact`, and the
   explicit separation witnesses `threeCycleJabrWitness_violates_cyclePoly` and
   `threeCycleSplitMcCormickRelaxation_gap`.

## Main declarations

- **Proposition 6**: `Papers.arxiv_2604_00664.tree_bilinearHull_eq_mccormick`,
  `Papers.arxiv_2604_00664.forest_bilinearHull_eq_mccormick`,
  `Papers.arxiv_2604_00664.tree_mccormick_iff_hasVertexWeights`.
- **Single-equation and joint split interaction graphs**:
  `Papers.arxiv_2604_00664.threeCycleSplitSinGraph`,
  `Papers.arxiv_2604_00664.threeCycleSplitCosGraph`,
  `Papers.arxiv_2604_00664.fourCycleSplitSinGraph`,
  `Papers.arxiv_2604_00664.fourCycleSplitCosGraph`,
  `Papers.arxiv_2604_00664.threeCycleJointGraph`,
  `Papers.arxiv_2604_00664.fourCycleJointGraph`,
  `Papers.arxiv_2604_00664.convexHull_threeCycleJointGraph_ssubset_mccormick`,
  `Papers.arxiv_2604_00664.convexHull_fourCycleJointGraph_ssubset_mccormick`.
- **End-to-end ACOPF cycle-tightened hierarchy**:
  `Papers.arxiv_2604_00664.walkCycleCosPoly`, `Papers.arxiv_2604_00664.walkCycleDiagProd`,
  `Papers.arxiv_2604_00664.IsJabrCycleEqFeasible`,
  `Papers.arxiv_2604_00664.IsJabrCycleBasisEqFeasible`,
  `Papers.arxiv_2604_00664.IsJabrCycleSOCPFeasible`,
  `Papers.arxiv_2604_00664.isJabrCycleEqFeasible_subset_socp`,
  `Papers.arxiv_2604_00664.isJabrCycleSOCPFeasible_subset_socp`,
  `Papers.arxiv_2604_00664.walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq`,
  `Papers.arxiv_2604_00664.isJabrCycleBasisEqFeasible_exact`,
  `Papers.arxiv_2604_00664.isJabrCycleBasisEqFeasible_isMinOn_exact`,
  `Papers.arxiv_2604_00664.threeCycleJabrWitness_violates_cyclePoly`,
  `Papers.arxiv_2604_00664.explicitThreeCycle_walkCycleCosPoly_ne`,
  `Papers.arxiv_2604_00664.threeCycleSplitMcCormickRelaxation_gap`.

## Source correspondence

- Section 3.5, Proposition 6 (`\label{prop: binomes convex hull}`, `main.tex` lines 959–1143):
  `tree_bilinearHull_eq_mccormick`, `forest_bilinearHull_eq_mccormick`,
  `tree_mccormick_iff_hasVertexWeights`.
- 3-cycle and 4-cycle split interaction graphs (`main.tex` line 1145):
  `threeCycleSplitSinGraph`, `threeCycleSplitCosGraph`, `fourCycleSplitSinGraph`,
  `fourCycleSplitCosGraph`, `threeCycleJointGraph`, `fourCycleJointGraph`,
  `convexHull_threeCycleJointGraph_ssubset_mccormick`,
  `convexHull_fourCycleJointGraph_ssubset_mccormick`.
- End-to-end ACOPF cycle-tightened hierarchy (`main.tex` lines 470–545, 956–1145):
  `IsJabrCycleEqFeasible`, `IsJabrCycleBasisEqFeasible`, `IsJabrCycleSOCPFeasible`,
  `isJabrCycleEqFeasible_subset_socp`, `isJabrCycleSOCPFeasible_subset_socp`,
  `walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq`, `isJabrCycleBasisEqFeasible_exact`,
  `isJabrCycleBasisEqFeasible_isMinOn_exact`, `threeCycleJabrWitness_violates_cyclePoly`,
  `explicitThreeCycle_walkCycleCosPoly_ne`, `threeCycleSplitMcCormickRelaxation_gap`.

## Formalization Notes

In `arXiv:2604.00664v2`, Section 3.5 (`main.tex` line 1145) claims that the bilinear interaction
graph associated with the 3-cycle split system `\eqref{eq: 3 cycle constr var}` (`q¹₃` and `q²₃`)
is a tree so that Proposition 6 applies. While each single equation `q¹₃` or `q²₃` individually
induces an acyclic three-edge matching (`threeCycleSplitSinGraph`, `threeCycleSplitCosGraph`), the
joint interaction graph `threeCycleJointGraph` of `q¹₃` and `q²₃` together decomposes into two
disconnected components (a path `P₃` on `{s₁₂, c₁₂, c₃₃}` and a 4-cycle `C₄` on
`{c₂₃, c₃₁, s₂₃, s₃₁}`), so it is neither connected nor acyclic, and exhibits a strict McCormick
relaxation gap on every strict hyperbox (`convexHull_threeCycleJointGraph_ssubset_mccormick`) as
well as on the ACOPF-bounded `q¹₃ = 0 ∧ q²₃ = 0` relaxation
(`threeCycleSplitMcCormickRelaxation_gap`).
-/

public section

namespace Papers.arxiv_2604_00664

open Optimization

/-! ### Section 3.5: Proposition 6 (Tree and Forest Bilinear Convex Hull Exactness) -/

section Proposition6

/-- **Proposition 6 (Tree bilinear convex-hull exactness)**: whenever the bilinear interaction
graph `G` is a finite tree and `∀ i, l i ≤ u i`, the convex hull of
`Optimization.bilinearMultigraph G l u` coincides with the pairwise McCormick relaxation
`Optimization.mccormickGraphSet G l u`. -/
theorem tree_bilinearHull_eq_mccormick {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph G l u) = mccormickGraphSet G l u :=
  hG.convexHull_bilinearMultigraph_eq_mccormickGraphSet hlu

/-- **Forest bilinear convex-hull exactness**: generalization of Proposition 6 to any finite acyclic
simple graph (forest) `G` and nonempty hyperbox `∀ i, l i ≤ u i`. -/
theorem forest_bilinearHull_eq_mccormick {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph G l u) = mccormickGraphSet G l u :=
  hG.convexHull_bilinearMultigraph_eq_mccormickGraphSet hlu

/-- **Dual corner-weight equivalence for Proposition 6**: on any finite tree `G` and nonempty
hyperbox `∀ i, l i ≤ u i`, edgewise McCormick feasibility is equivalent to existence of global
hyperbox corner convex-combination weights `Optimization.HasMultigraphVertexWeights`. -/
theorem tree_mccormick_iff_hasVertexWeights {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) {x : V → ℝ} {y : G.edgeSet → ℝ} :
    (x ∈ Set.Icc l u ∧ ∀ i j (h : G.Adj i j),
        IsMcCormickPair (l i) (u i) (l j) (u j) (x i) (x j)
          (y ⟨s(i, j), G.mem_edgeSet.mpr h⟩)) ↔
      HasMultigraphVertexWeights G l u x y := by
  rw [← mem_mccormickGraphSet_iff_isMcCormickPair hlu,
    ← tree_bilinearHull_eq_mccormick hG hlu,
    mem_convexHull_bilinearMultigraph_iff_hasMultigraphVertexWeights hlu]

end Proposition6

/-! ### Section 3.5: Bilinear Interaction Graphs of 3-Cycle and 4-Cycle Split Formulations -/

section SplitInteractionGraphs

private lemma isAcyclic_of_degree_le_one {V : Type*} {G : SimpleGraph V}
    (hdeg : ∀ x y z, G.Adj x y → G.Adj y z → x = z) : G.IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  rcases c with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, p⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rename_i v w z
    have huw : u = w := hdeg u v w h₁ h₂
    subst huw
    have hnodup := hc.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
    exact hnodup.2.1 (SimpleGraph.Walk.end_mem_support p)

/-- Bilinear interaction graph of the single 3-cycle sine split constraint
`q¹₃ = s₁₂ c₃₃ + c₂₃ s₃₁ + s₂₃ c₃₁ = 0` over `(0:s₁₂, 1:c₃₃, 2:c₂₃, 3:s₃₁, 4:s₂₃, 5:c₃₁)`,
consisting of the three disjoint edges `0–1`, `2–3`, and `4–5`. -/
def threeCycleSplitSinGraph : SimpleGraph (Fin 6) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelThreeCycleSplitSinGraphAdj :
    DecidableRel threeCycleSplitSinGraph.Adj := fun i j ↦
  decidable_of_iff' (s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)) (by rfl)

theorem threeCycleSplitSinGraph_def :
    threeCycleSplitSinGraph =
      { Adj := fun i j ↦ s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem threeCycleSplitSinGraph_adj_iff {i j : Fin 6} :
    threeCycleSplitSinGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) := by
  rfl

/-- Bilinear interaction graph of the single 3-cycle cosine split constraint
`q²₃ = c₁₂ c₃₃ - c₂₃ c₃₁ + s₂₃ s₃₁ = 0` over `(0:c₁₂, 1:c₃₃, 2:c₂₃, 3:c₃₁, 4:s₂₃, 5:s₃₁)`,
consisting of the three disjoint edges `0–1`, `2–3`, and `4–5`. -/
def threeCycleSplitCosGraph : SimpleGraph (Fin 6) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelThreeCycleSplitCosGraphAdj :
    DecidableRel threeCycleSplitCosGraph.Adj := fun i j ↦
  decidable_of_iff' (s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)) (by rfl)

theorem threeCycleSplitCosGraph_def :
    threeCycleSplitCosGraph =
      { Adj := fun i j ↦ s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem threeCycleSplitCosGraph_adj_iff {i j : Fin 6} :
    threeCycleSplitCosGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) := by
  rfl

/-- Bilinear interaction graph of the single 4-cycle sine split constraint
`q⁴₁ = s₁₂ c₃₄ + c₁₂ s₃₄ + s₂₃ c₄₁ + c₂₃ s₄₁ = 0` over
`(0:s₁₂, 1:c₃₄, 2:c₁₂, 3:s₃₄, 4:s₂₃, 5:c₄₁, 6:c₂₃, 7:s₄₁)`, with disjoint edges
`0–1`, `2–3`, `4–5`, and `6–7`. -/
def fourCycleSplitSinGraph : SimpleGraph (Fin 8) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelFourCycleSplitSinGraphAdj :
    DecidableRel fourCycleSplitSinGraph.Adj := fun i j ↦
  decidable_of_iff'
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)) (by rfl)

theorem fourCycleSplitSinGraph_def :
    fourCycleSplitSinGraph =
      { Adj := fun i j ↦
          s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fourCycleSplitSinGraph_adj_iff {i j : Fin 8} :
    fourCycleSplitSinGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7) := by
  rfl

/-- Bilinear interaction graph of the single 4-cycle cosine split constraint
`q⁴₂ = c₁₂ c₃₄ - s₁₂ s₃₄ - c₂₃ c₄₁ + s₂₃ s₄₁ = 0` over
`(0:c₁₂, 1:c₃₄, 2:s₁₂, 3:s₃₄, 4:c₂₃, 5:c₄₁, 6:s₂₃, 7:s₄₁)`, with disjoint edges
`0–1`, `2–3`, `4–5`, and `6–7`. -/
def fourCycleSplitCosGraph : SimpleGraph (Fin 8) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelFourCycleSplitCosGraphAdj :
    DecidableRel fourCycleSplitCosGraph.Adj := fun i j ↦
  decidable_of_iff'
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)) (by rfl)

theorem fourCycleSplitCosGraph_def :
    fourCycleSplitCosGraph =
      { Adj := fun i j ↦
          s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fourCycleSplitCosGraph_adj_iff {i j : Fin 8} :
    fourCycleSplitCosGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(6, 7) := by
  rfl

theorem isAcyclic_threeCycleSplitSinGraph : threeCycleSplitSinGraph.IsAcyclic :=
  isAcyclic_of_degree_le_one fun x y z hxy hyz ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

theorem isAcyclic_threeCycleSplitCosGraph : threeCycleSplitCosGraph.IsAcyclic :=
  isAcyclic_of_degree_le_one fun x y z hxy hyz ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

theorem isAcyclic_fourCycleSplitSinGraph : fourCycleSplitSinGraph.IsAcyclic :=
  isAcyclic_of_degree_le_one fun x y z hxy hyz ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

theorem isAcyclic_fourCycleSplitCosGraph : fourCycleSplitCosGraph.IsAcyclic :=
  isAcyclic_of_degree_le_one fun x y z hxy hyz ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- Exact McCormick convex hull for the single-equation 3-cycle sine split constraint `q¹₃`. -/
theorem convexHull_threeCycleSplitSinGraph_eq_mccormick {l u : Fin 6 → ℝ}
    (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph threeCycleSplitSinGraph l u) =
      mccormickGraphSet threeCycleSplitSinGraph l u :=
  forest_bilinearHull_eq_mccormick isAcyclic_threeCycleSplitSinGraph hlu

/-- Exact McCormick convex hull for the single-equation 3-cycle cosine split constraint `q²₃`. -/
theorem convexHull_threeCycleSplitCosGraph_eq_mccormick {l u : Fin 6 → ℝ}
    (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph threeCycleSplitCosGraph l u) =
      mccormickGraphSet threeCycleSplitCosGraph l u :=
  forest_bilinearHull_eq_mccormick isAcyclic_threeCycleSplitCosGraph hlu

/-- Exact McCormick convex hull for the single-equation 4-cycle sine split constraint `q⁴₁`. -/
theorem convexHull_fourCycleSplitSinGraph_eq_mccormick {l u : Fin 8 → ℝ}
    (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph fourCycleSplitSinGraph l u) =
      mccormickGraphSet fourCycleSplitSinGraph l u :=
  forest_bilinearHull_eq_mccormick isAcyclic_fourCycleSplitSinGraph hlu

/-- Exact McCormick convex hull for the single-equation 4-cycle cosine split constraint `q⁴₂`. -/
theorem convexHull_fourCycleSplitCosGraph_eq_mccormick {l u : Fin 8 → ℝ}
    (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph fourCycleSplitCosGraph l u) =
      mccormickGraphSet fourCycleSplitCosGraph l u :=
  forest_bilinearHull_eq_mccormick isAcyclic_fourCycleSplitCosGraph hlu

/-- Joint bilinear interaction graph of the 3-cycle split system `(q¹₃, q²₃)` in
`\eqref{eq: 3 cycle constr var}` over `(0:s₁₂, 1:c₁₂, 2:c₃₃, 3:c₂₃, 4:c₃₁, 5:s₂₃, 6:s₃₁)`.
It decomposes into two disconnected components: a path `0–2–1` and a 4-cycle `3–4–5–6–3`. -/
def threeCycleJointGraph : SimpleGraph (Fin 7) where
  Adj i j :=
    s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨
      s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelThreeCycleJointGraphAdj :
    DecidableRel threeCycleJointGraph.Adj := fun i j ↦
  decidable_of_iff'
    (s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨
      s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(5, 6)) (by rfl)

theorem threeCycleJointGraph_def :
    threeCycleJointGraph =
      { Adj := fun i j ↦
          s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨
            s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(5, 6)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem threeCycleJointGraph_adj_iff {i j : Fin 7} :
    threeCycleJointGraph.Adj i j ↔
      s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨
        s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(5, 6) := by
  rfl

/-- Joint bilinear interaction graph of the 4-cycle split system `(q⁴₁, q⁴₂)` in
`\eqref{eq: 4 cycle constr var}` over `(0:c₁₂, 1:c₃₄, 2:s₁₂, 3:s₃₄, 4:c₂₃, 5:c₄₁, 6:s₂₃, 7:s₄₁)`.
It consists of two disjoint 4-cycles `0–1–2–3–0` and `4–5–6–7–4`. -/
def fourCycleJointGraph : SimpleGraph (Fin 8) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0) ∨
      s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(6, 7) ∨ s(i, j) = s(7, 4)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelFourCycleJointGraphAdj :
    DecidableRel fourCycleJointGraph.Adj := fun i j ↦
  decidable_of_iff'
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0) ∨
      s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(6, 7) ∨ s(i, j) = s(7, 4)) (by rfl)

theorem fourCycleJointGraph_def :
    fourCycleJointGraph =
      { Adj := fun i j ↦
          s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0) ∨
            s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(6, 7) ∨ s(i, j) = s(7, 4)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fourCycleJointGraph_adj_iff {i j : Fin 8} :
    fourCycleJointGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0) ∨
        s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(6, 7) ∨ s(i, j) = s(7, 4) := by
  rfl

theorem not_connected_threeCycleJointGraph : ¬ threeCycleJointGraph.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 3
  have hcomp : ∀ {u v : Fin 7}, threeCycleJointGraph.Walk u v → (u.1 < 3 ↔ v.1 < 3) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      have hab' : a.1 < 3 ↔ b.1 < 3 := by
        fin_cases a <;> fin_cases b <;> simp_all
      exact hab'.trans ih
  have h03 := hcomp w
  norm_num at h03

theorem not_isAcyclic_threeCycleJointGraph : ¬ threeCycleJointGraph.IsAcyclic := by
  intro hacyc
  have h34 : threeCycleJointGraph.Adj 3 4 := by decide
  have h45 : threeCycleJointGraph.Adj 4 5 := by decide
  have h56 : threeCycleJointGraph.Adj 5 6 := by decide
  have h63 : threeCycleJointGraph.Adj 6 3 := by decide
  let c : threeCycleJointGraph.Walk 3 3 := .cons h34 (.cons h45 (.cons h56 (.cons h63 .nil)))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by simp [c]), by simp [c]⟩
  exact hacyc c hc

theorem not_isTree_threeCycleJointGraph : ¬ threeCycleJointGraph.IsTree :=
  fun h ↦ not_connected_threeCycleJointGraph h.connected

theorem not_connected_fourCycleJointGraph : ¬ fourCycleJointGraph.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 4
  have hcomp : ∀ {u v : Fin 8}, fourCycleJointGraph.Walk u v → (u.1 < 4 ↔ v.1 < 4) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      have hab' : a.1 < 4 ↔ b.1 < 4 := by
        fin_cases a <;> fin_cases b <;> simp_all
      exact hab'.trans ih
  have h04 := hcomp w
  norm_num at h04

theorem not_isAcyclic_fourCycleJointGraph : ¬ fourCycleJointGraph.IsAcyclic := by
  intro hacyc
  have h01 : fourCycleJointGraph.Adj 0 1 := by decide
  have h12 : fourCycleJointGraph.Adj 1 2 := by decide
  have h23 : fourCycleJointGraph.Adj 2 3 := by decide
  have h30 : fourCycleJointGraph.Adj 3 0 := by decide
  let c : fourCycleJointGraph.Walk 0 0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by simp [c]), by simp [c]⟩
  exact hacyc c hc

theorem not_isTree_fourCycleJointGraph : ¬ fourCycleJointGraph.IsTree :=
  fun h ↦ not_connected_fourCycleJointGraph h.connected

private lemma convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_iso
    {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {l₂ u₂ : W → ℝ} (hlu₂ : ∀ j, l₂ j ≤ u₂ j)
    (hne : convexHull ℝ (bilinearMultigraph G₁ (l₂ ∘ e) (u₂ ∘ e)) ≠
      mccormickGraphSet G₁ (l₂ ∘ e) (u₂ ∘ e)) :
    convexHull ℝ (bilinearMultigraph G₂ l₂ u₂) ≠ mccormickGraphSet G₂ l₂ u₂ := by
  intro heq
  apply hne
  let mapEdge : G₁.edgeSet → G₂.edgeSet := fun ed ↦
    ⟨Sym2.map e ed.1, by
      rcases ed with ⟨ed₀, hed₀⟩
      induction ed₀ using Sym2.ind with
      | _ a b => exact G₂.mem_edgeSet.mpr (e.map_rel_iff.mpr (G₁.mem_edgeSet.mp hed₀))⟩
  let invEdge : G₂.edgeSet → G₁.edgeSet := fun ed ↦
    ⟨Sym2.map e.symm ed.1, by
      rcases ed with ⟨ed₀, hed₀⟩
      induction ed₀ using Sym2.ind with
      | _ a b =>
        exact G₁.mem_edgeSet.mpr (e.symm.map_rel_iff.mpr (G₂.mem_edgeSet.mp hed₀))⟩
  have hmap_left : Function.LeftInverse invEdge mapEdge := fun ed ↦ by
    rcases ed with ⟨ed₀, hed₀⟩
    ext
    induction ed₀ using Sym2.ind with
    | _ a b => simp [mapEdge, invEdge]
  have hmap_right : Function.RightInverse invEdge mapEdge := fun ed ↦ by
    rcases ed with ⟨ed₀, hed₀⟩
    ext
    induction ed₀ using Sym2.ind with
    | _ a b => simp [mapEdge, invEdge]
  let edgeEquiv : G₁.edgeSet ≃ G₂.edgeSet := ⟨mapEdge, invEdge, hmap_left, hmap_right⟩
  let T : ((V → ℝ) × (G₁.edgeSet → ℝ)) ≃ₗ[ℝ] ((W → ℝ) × (G₂.edgeSet → ℝ)) :=
    { toFun := fun p ↦ (p.1 ∘ e.symm, p.2 ∘ edgeEquiv.symm)
      invFun := fun q ↦ (q.1 ∘ e, q.2 ∘ edgeEquiv)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ by ext i <;> simp [Function.comp_apply]
      right_inv := fun q ↦ by ext j <;> simp [Function.comp_apply] }
  have hbil :
      (T.toLinearMap '' bilinearMultigraph G₁ (l₂ ∘ e) (u₂ ∘ e)) =
        bilinearMultigraph G₂ l₂ u₂ := by
    ext ⟨x₂, y₂⟩
    simp only [Set.mem_image, LinearEquiv.coe_coe, mem_bilinearMultigraph_iff, Prod.exists]
    constructor
    · rintro ⟨x₁, y₁, ⟨hx₁, hy₁⟩, hxy⟩
      have hx₂ : x₂ = x₁ ∘ e.symm := (congrArg Prod.fst hxy).symm
      have hy₂ : y₂ = y₁ ∘ edgeEquiv.symm := (congrArg Prod.snd hxy).symm
      subst hx₂ hy₂
      refine ⟨⟨fun j ↦ by simpa using hx₁.1 (e.symm j),
        fun j ↦ by simpa using hx₁.2 (e.symm j)⟩, fun ed ↦ ?_⟩
      rcases ed with ⟨ed₀, hed₀⟩
      induction ed₀ using Sym2.ind with
      | _ a b =>
        have h1 := hy₁ (edgeEquiv.symm ⟨s(a, b), hed₀⟩)
        have hed1 : (edgeEquiv.symm ⟨s(a, b), hed₀⟩).1 = s(e.symm a, e.symm b) := rfl
        rw [hed1, edgeBilinearEval_mk] at h1
        rw [edgeBilinearEval_mk]
        exact h1
    · rintro ⟨hx₂, hy₂⟩
      refine ⟨x₂ ∘ e, y₂ ∘ edgeEquiv,
        ⟨⟨fun i ↦ hx₂.1 (e i), fun i ↦ hx₂.2 (e i)⟩, fun ed ↦ ?_⟩, ?_⟩
      · rcases ed with ⟨ed₀, hed₀⟩
        induction ed₀ using Sym2.ind with
        | _ a b =>
          have h2 := hy₂ (edgeEquiv ⟨s(a, b), hed₀⟩)
          have hed2 : (edgeEquiv ⟨s(a, b), hed₀⟩).1 = s(e a, e b) := rfl
          rw [hed2, edgeBilinearEval_mk] at h2
          rw [edgeBilinearEval_mk]
          exact h2
      · ext j <;> simp [T, Function.comp_apply]
  have hmc :
      (T.toLinearMap '' mccormickGraphSet G₁ (l₂ ∘ e) (u₂ ∘ e)) =
        mccormickGraphSet G₂ l₂ u₂ := by
    ext ⟨x₂, y₂⟩
    simp only [Set.mem_image, LinearEquiv.coe_coe, Prod.exists]
    constructor
    · rintro ⟨x₁, y₁, hx₁y₁, hxy⟩
      rw [mem_mccormickGraphSet_iff_isMcCormickPair (l := l₂ ∘ e) (u := u₂ ∘ e)
        (fun i ↦ hlu₂ (e i))] at hx₁y₁
      rcases hx₁y₁ with ⟨hx₁, hy₁⟩
      have hx₂ : x₂ = x₁ ∘ e.symm := (congrArg Prod.fst hxy).symm
      have hy₂ : y₂ = y₁ ∘ edgeEquiv.symm := (congrArg Prod.snd hxy).symm
      subst hx₂ hy₂
      rw [mem_mccormickGraphSet_iff_isMcCormickPair hlu₂]
      refine ⟨⟨fun j ↦ by simpa using hx₁.1 (e.symm j),
        fun j ↦ by simpa using hx₁.2 (e.symm j)⟩, fun a b hab ↦ ?_⟩
      have heab : G₁.Adj (e.symm a) (e.symm b) := e.symm.map_rel_iff.mpr hab
      simpa [edgeEquiv, invEdge] using hy₁ (e.symm a) (e.symm b) heab
    · intro hxy₂
      rw [mem_mccormickGraphSet_iff_isMcCormickPair hlu₂] at hxy₂
      rcases hxy₂ with ⟨hx₂, hy₂⟩
      refine ⟨x₂ ∘ e, y₂ ∘ edgeEquiv, ?_, ?_⟩
      · rw [mem_mccormickGraphSet_iff_isMcCormickPair (l := l₂ ∘ e) (u := u₂ ∘ e)
          (fun i ↦ hlu₂ (e i))]
        refine ⟨⟨fun i ↦ hx₂.1 (e i), fun i ↦ hx₂.2 (e i)⟩, fun a b hab ↦ ?_⟩
        simpa [edgeEquiv, mapEdge] using hy₂ (e a) (e b) (e.map_rel_iff.mpr hab)
      · ext j <;> simp [T, Function.comp_apply]
  have himg := congrArg (fun S ↦ T.symm.toLinearMap '' S) heq
  rw [← hbil, ← hmc, ← T.toLinearMap.image_convexHull] at himg
  simpa [Set.image_image] using himg

private def threeCycleJointSubIso :
    fourCycleGraph ≃g (threeCycleJointGraph.induce {i : Fin 7 | 3 ≤ i.1}) where
  toFun k := ⟨⟨k.1 + 3, by omega⟩, by simp⟩
  invFun a := ⟨a.1.1 - 3, by have := a.2; simp only [Set.mem_ofPred_eq] at this; omega⟩
  left_inv k := by ext; simp
  right_inv a := by
    ext
    have := a.2
    simp only [Set.mem_ofPred_eq] at this
    dsimp
    omega
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

private def fourCycleJointSubIso :
    fourCycleGraph ≃g (fourCycleJointGraph.induce {i : Fin 8 | i.1 < 4}) where
  toFun k := ⟨⟨k.1, by omega⟩, by simp⟩
  invFun a := ⟨a.1.1, a.2⟩
  left_inv k := by ext; simp
  right_inv a := by ext; simp
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- **Strict McCormick relaxation gap for the joint 3-cycle split system**: on every strict
hyperbox `∀ i : Fin 7, l i < u i`, the pairwise McCormick relaxation of `threeCycleJointGraph`
strictly contains the convex hull of its bilinear multigraph (refuting the claim in `main.tex`
line 1145 that the graph is a tree). -/
theorem convexHull_threeCycleJointGraph_ssubset_mccormick {l u : Fin 7 → ℝ}
    (hl : ∀ i, l i < u i) :
    convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u) ⊂
      mccormickGraphSet threeCycleJointGraph l u := by
  refine convexHull_bilinearMultigraph_ssubset_mccormickGraphSet_of_induce
    (S := {i : Fin 7 | 3 ≤ i.1}) (fun i ↦ (hl i).le) ?_
  refine convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_iso threeCycleJointSubIso
    (fun a ↦ (hl a.1).le) ?_
  exact (convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet
    (fun i ↦ hl (threeCycleJointSubIso i))).ne

/-- **Strict McCormick relaxation gap for the joint 4-cycle split system**: on every strict
hyperbox `∀ i : Fin 8, l i < u i`, the pairwise McCormick relaxation of `fourCycleJointGraph`
strictly contains the convex hull of its bilinear multigraph. -/
theorem convexHull_fourCycleJointGraph_ssubset_mccormick {l u : Fin 8 → ℝ}
    (hl : ∀ i, l i < u i) :
    convexHull ℝ (bilinearMultigraph fourCycleJointGraph l u) ⊂
      mccormickGraphSet fourCycleJointGraph l u := by
  refine convexHull_bilinearMultigraph_ssubset_mccormickGraphSet_of_induce
    (S := {i : Fin 8 | i.1 < 4}) (fun i ↦ (hl i).le) ?_
  refine convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_iso fourCycleJointSubIso
    (fun a ↦ (hl a.1).le) ?_
  exact (convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet
    (fun i ↦ hl (fourCycleJointSubIso i))).ne

end SplitInteractionGraphs

/-! ### End-to-End ACOPF Cycle-Tightened Jabr Hierarchy Synthesis -/

section CycleHierarchy

/-- Evaluation of the generalized cycle cosine polynomial `cycleCosPoly` along a closed walk
`c : net.graph.Walk u u` in a Jabr state `j`. -/
noncomputable def walkCycleCosPoly {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G)
    {u : B} (c : net.graph.Walk u u) : ℝ :=
  cycleCosPoly c.length
    (fun i ↦ j.cLine (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length)))
    (fun i ↦ j.sLine (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length)))

theorem walkCycleCosPoly_def {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G)
    {u : B} (c : net.graph.Walk u u) :
    walkCycleCosPoly net j c =
      cycleCosPoly c.length
        (fun i ↦ j.cLine (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length)))
        (fun i ↦ j.sLine (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length))) := by
  rfl

/-- Product of squared bus voltage magnitudes `j.cDiag` along the vertices of a closed walk `c`. -/
def walkCycleDiagProd {B G : Type*} (j : JabrState B G) {H : SimpleGraph B} {u : B}
    (c : H.Walk u u) : ℝ :=
  ∏ i : Fin c.length, j.cDiag (c.getVert i.1)

theorem walkCycleDiagProd_def {B G : Type*} (j : JabrState B G) {H : SimpleGraph B} {u : B}
    (c : H.Walk u u) :
    walkCycleDiagProd j c = ∏ i : Fin c.length, j.cDiag (c.getVert i.1) := by
  rfl

/-- Cycle-tightened Jabr equality feasibility: `IsJabrEqFeasible` together with `walkCycleCosPoly
net j c = walkCycleDiagProd j c` around every cycle of `net.graph`. -/
def IsJabrCycleEqFeasible {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) : Prop :=
  IsJabrEqFeasible net j ∧
    ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
      walkCycleCosPoly net j c = walkCycleDiagProd j c

theorem isJabrCycleEqFeasible_def {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrCycleEqFeasible net j = (IsJabrEqFeasible net j ∧
      ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
        walkCycleCosPoly net j c = walkCycleDiagProd j c) := by
  rfl

@[simp, grind =]
theorem isJabrCycleEqFeasible_iff {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrCycleEqFeasible net j ↔ IsJabrEqFeasible net j ∧
      ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
        walkCycleCosPoly net j c = walkCycleDiagProd j c := by
  rfl

/-- Cycle-basis tightened Jabr equality feasibility relative to a spanning tree `T ≤ net.graph`:
enforces `walkCycleCosPoly net j c = walkCycleDiagProd j c` on one fundamental cycle per co-tree
chord edge. -/
def IsJabrCycleBasisEqFeasible {B G : Type*} (net : ACOPFNetwork B G) {T : SimpleGraph B}
    (hTG : T ≤ net.graph) (hT : T.IsTree) (j : JabrState B G) : Prop :=
  IsJabrEqFeasible net j ∧
    ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
      ∃ hc : (net.graph.coTree T).Adj u v,
        walkCycleCosPoly net j (net.graph.fundamentalCycle hTG hT hc) =
          walkCycleDiagProd j (net.graph.fundamentalCycle hTG hT hc)

theorem isJabrCycleBasisEqFeasible_def {B G : Type*} (net : ACOPFNetwork B G)
    {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree) (j : JabrState B G) :
    IsJabrCycleBasisEqFeasible net hTG hT j = (IsJabrEqFeasible net j ∧
      ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
        ∃ hc : (net.graph.coTree T).Adj u v,
          walkCycleCosPoly net j (net.graph.fundamentalCycle hTG hT hc) =
            walkCycleDiagProd j (net.graph.fundamentalCycle hTG hT hc)) := by
  rfl

@[simp, grind =]
theorem isJabrCycleBasisEqFeasible_iff {B G : Type*} (net : ACOPFNetwork B G)
    {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree) (j : JabrState B G) :
    IsJabrCycleBasisEqFeasible net hTG hT j ↔ IsJabrEqFeasible net j ∧
      ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
        ∃ hc : (net.graph.coTree T).Adj u v,
          walkCycleCosPoly net j (net.graph.fundamentalCycle hTG hT hc) =
            walkCycleDiagProd j (net.graph.fundamentalCycle hTG hT hc) := by
  rfl

/-- Cycle-tightened Jabr–SOCP feasibility: `IsJabrSOCPFeasible` plus `walkCycleCosPoly net j c =
walkCycleDiagProd j c` on every cycle of `net.graph`. -/
def IsJabrCycleSOCPFeasible {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) : Prop :=
  IsJabrSOCPFeasible net j ∧
    ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
      walkCycleCosPoly net j c = walkCycleDiagProd j c

theorem isJabrCycleSOCPFeasible_def {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrCycleSOCPFeasible net j = (IsJabrSOCPFeasible net j ∧
      ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
        walkCycleCosPoly net j c = walkCycleDiagProd j c) := by
  rfl

@[simp, grind =]
theorem isJabrCycleSOCPFeasible_iff {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrCycleSOCPFeasible net j ↔ IsJabrSOCPFeasible net j ∧
      ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
        walkCycleCosPoly net j c = walkCycleDiagProd j c := by
  rfl

private lemma closedWalk_getVert_mod {B : Type*} {H : SimpleGraph B} {u : B}
    (c : H.Walk u u) (i : Fin c.length) :
    c.getVert ((i.1 + 1) % c.length) = c.getVert (i.1 + 1) := by
  by_cases hi : i.1 + 1 = c.length
  · have hmod : (i.1 + 1) % c.length = 0 := by rw [hi, Nat.mod_self]
    rw [hmod, hi, c.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]

private lemma walkAngleSum_eq_sum_fin {B A : Type*} [AddCommGroup A] {H : SimpleGraph B}
    (θ : B → B → A) : ∀ {x y : B} (p : H.Walk x y),
    walkAngleSum θ p = ∑ i : Fin p.length, θ (p.getVert (i.1 + 1)) (p.getVert i.1)
  | _, _, .nil => by
    rw [walkAngleSum_nil, SimpleGraph.Walk.length_nil]
    simp
  | _, _, .cons h q => by
    rw [walkAngleSum_cons, walkAngleSum_eq_sum_fin θ q, SimpleGraph.Walk.length_cons,
      Fin.sum_univ_succ]
    simp

/-- **Walk-angle to cycle-polynomial bridge**: for any Jabr-equality feasible state with strictly
positive bus voltages `0 < j.cDiag k` and any cycle `c`, vanishing of the modulo-`2π` recovered
walk angle sum is equivalent to `walkCycleCosPoly net j c = walkCycleDiagProd j c`. -/
theorem walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) (hpos : ∀ k : B, 0 < j.cDiag k)
    {u : B} {c : net.graph.Walk u u} (hc : c.IsCycle) :
    walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi))) c = 0 ↔
      walkCycleCosPoly net j c = walkCycleDiagProd j c := by
  have : NeZero c.length := ⟨by have := hc.three_le_length; omega⟩
  let v : Fin c.length → ℝ := fun i ↦ Real.sqrt (j.cDiag (c.getVert i.1))
  let θ : Fin c.length → ℝ :=
    fun i ↦ recoveredEdgeAngle j (c.getVert i.1) (c.getVert (cycSucc i).1)
  have hadj : ∀ i : Fin c.length, net.graph.Adj (c.getVert i.1) (c.getVert (cycSucc i).1) :=
    fun i ↦ by rw [val_cycSucc, closedWalk_getVert_mod]; exact c.adj_getVert_succ i.2
  have hc_eq : walkCycleCosPoly net j c =
      cycleCosPoly c.length (fun i ↦ v i * v (cycSucc i) * Real.cos (θ i))
        (fun i ↦ v i * v (cycSucc i) * Real.sin (θ i)) := by
    rw [walkCycleCosPoly_def]
    simp_rw [← val_cycSucc]
    congr 1 <;> funext i
    · exact (hj.sqrt_mul_cos_recoveredEdgeAngle (hadj i)).symm
    · exact (hj.sqrt_mul_sin_recoveredEdgeAngle (hadj i)).symm
  have hd_eq : walkCycleDiagProd j c = ∏ i : Fin c.length, (v i) ^ 2 := by
    rw [walkCycleDiagProd_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Real.sq_sqrt (hpos _).le).symm
  have hv_ne : ∀ i : Fin c.length, v i ≠ 0 :=
    fun i ↦ (Real.sqrt_pos.mpr (hpos _)).ne'
  have hsum_eq :
      walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi))) c =
        ((∑ i : Fin c.length, -θ i : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [walkAngleSum_eq_sum_fin]
    have hcoe : ((∑ i : Fin c.length, -θ i : ℝ) : AddCircle (2 * Real.pi)) =
        ∑ i : Fin c.length, ((-θ i : ℝ) : AddCircle (2 * Real.pi)) := by
      simp
    rw [hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← closedWalk_getVert_mod c i, ← val_cycSucc i, hj.recoveredEdgeAngle_skew (hadj i),
      AddCircle.coe_neg]
  rw [hsum_eq, hc_eq, hd_eq, cycleCosPoly_eq_prod_sq_iff_sum_neg_coe_eq_zero hv_ne θ]

/-- Every `2π`-periodic polar ACOPF feasible state lifts into `IsJabrCycleEqFeasible` when
`0 ≤ η < π / 2` and `[-η, η]` contains `[thetaMin, thetaMax]`. -/
theorem IsPolarACOPFFeasibleModTwoPi.isJabrCycleEqFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasibleModTwoPi net s)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hrelax : ∀ k m : B, net.graph.Adj k m →
      -net.eta k m ≤ net.thetaMin k m ∧ net.thetaMax k m ≤ net.eta k m) :
    IsJabrCycleEqFeasible net s.toJabrState := by
  refine ⟨hs.isJabrEqFeasible heta hrelax, fun u c hc ↦ ?_⟩
  have : NeZero c.length := ⟨by have := hc.three_le_length; omega⟩
  let v : Fin c.length → ℝ := fun i ↦ s.vMag (c.getVert i.1)
  let θ : Fin c.length → ℝ :=
    fun i ↦ s.delta (c.getVert i.1) - s.delta (c.getVert (cycSucc i).1)
  have hc_eq : walkCycleCosPoly net s.toJabrState c =
      cycleCosPoly c.length (fun i ↦ v i * v (cycSucc i) * Real.cos (θ i))
        (fun i ↦ v i * v (cycSucc i) * Real.sin (θ i)) := by
    rw [walkCycleCosPoly_def]
    simp_rw [← val_cycSucc, PolarState.toJabrState_cLine, PolarState.toJabrState_sLine]
    rfl
  have hd_eq : walkCycleDiagProd s.toJabrState c = ∏ i : Fin c.length, (v i) ^ 2 := by
    rw [walkCycleDiagProd_def]
    simp_rw [PolarState.toJabrState_cDiag]
    rfl
  have hsum : ∑ i : Fin c.length, θ i = 0 := by
    dsimp [θ]
    simp_rw [val_cycSucc, closedWalk_getVert_mod]
    have htele : ∀ n : ℕ, ∀ f : ℕ → ℝ, ∑ i : Fin n, (f i.1 - f (i.1 + 1)) = f 0 - f n := by
      intro n f
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
    have h0 : c.getVert 0 = c.getVert c.length := by
      rw [SimpleGraph.Walk.getVert_zero, c.getVert_length]
    rw [htele c.length (fun k ↦ s.delta (c.getVert k)), h0, sub_self]
  rw [hc_eq, hd_eq, cycleCosPoly_eq_prod_sq_mul_cos_sum, hsum, Real.cos_zero, mul_one]

/-- Every polar ACOPF feasible state lifts into `IsJabrCycleEqFeasible` when `0 ≤ η < π / 2` and
`[-η, η]` contains `[thetaMin, thetaMax]`. -/
theorem IsPolarACOPFFeasible.isJabrCycleEqFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasible net s)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hrelax : ∀ k m : B, net.graph.Adj k m →
      -net.eta k m ≤ net.thetaMin k m ∧ net.thetaMax k m ≤ net.eta k m) :
    IsJabrCycleEqFeasible net s.toJabrState :=
  hs.isPolarACOPFFeasibleModTwoPi.isJabrCycleEqFeasible heta hrelax

theorem IsJabrCycleEqFeasible.isJabrCycleBasisEqFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree) {j : JabrState B G}
    (hj : IsJabrCycleEqFeasible net j) : IsJabrCycleBasisEqFeasible net hTG hT j := by
  rw [isJabrCycleEqFeasible_iff] at hj
  rw [isJabrCycleBasisEqFeasible_iff]
  refine ⟨hj.1, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hc : (net.graph.coTree T).Adj u v := (net.graph.coTree T).mem_edgeSet.mp he
    exact ⟨u, v, rfl, hc, hj.2 _ _ (SimpleGraph.fundamentalCycle_isCycle hTG hT hc)⟩

theorem IsJabrCycleEqFeasible.isJabrCycleSOCPFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrCycleEqFeasible net j) :
    IsJabrCycleSOCPFeasible net j := by
  rw [isJabrCycleEqFeasible_iff] at hj
  exact ⟨hj.1.isJabrSOCPFeasible, hj.2⟩

theorem IsJabrCycleSOCPFeasible.isJabrSOCPFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrCycleSOCPFeasible net j) : IsJabrSOCPFeasible net j :=
  hj.1

/-- Every cycle-tightened Jabr-equality feasible state lies in the Jabr–SOCP feasible set. -/
theorem isJabrCycleEqFeasible_subset_socp {B G : Type*} (net : ACOPFNetwork B G) :
    {j | IsJabrCycleEqFeasible net j} ⊆ {j | IsJabrSOCPFeasible net j} :=
  fun _ hj ↦ hj.isJabrCycleSOCPFeasible.isJabrSOCPFeasible

/-- Every cycle-tightened Jabr–SOCP feasible state lies in the Jabr–SOCP feasible set. -/
theorem isJabrCycleSOCPFeasible_subset_socp {B G : Type*} (net : ACOPFNetwork B G) :
    {j | IsJabrCycleSOCPFeasible net j} ⊆ {j | IsJabrSOCPFeasible net j} :=
  fun _ hj ↦ hj.isJabrSOCPFeasible

/-- Equivalence of cycle-basis and all-cycle Jabr equality feasibility for strictly positive bus
voltages `0 < j.cDiag k`. -/
theorem isJabrCycleBasisEqFeasible_iff_isJabrCycleEqFeasible {B G : Type*}
    {net : ACOPFNetwork B G} {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    {j : JabrState B G} (hpos : ∀ k : B, 0 < j.cDiag k) :
    IsJabrCycleBasisEqFeasible net hTG hT j ↔ IsJabrCycleEqFeasible net j := by
  refine ⟨fun hbasis ↦ ?_, fun hcyc ↦ hcyc.isJabrCycleBasisEqFeasible hTG hT⟩
  rw [isJabrCycleBasisEqFeasible_iff] at hbasis
  rw [isJabrCycleEqFeasible_iff]
  refine ⟨hbasis.1, fun u c hc ↦ ?_⟩
  have hskew : ∀ x y : B, net.graph.Adj x y →
      (recoveredEdgeAngle j y x : AddCircle (2 * Real.pi)) =
        -(recoveredEdgeAngle j x y : AddCircle (2 * Real.pi)) :=
    fun _ _ hadj ↦ by rw [hbasis.1.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
  have hfund : ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ x y : B, s(x, y) = e ∧
      ∃ hc' : (net.graph.coTree T).Adj x y,
        walkAngleSum (fun a b ↦ (recoveredEdgeAngle j a b : AddCircle (2 * Real.pi)))
          (net.graph.fundamentalCycle hTG hT hc') = 0 := by
    intro e he
    obtain ⟨x, y, hxy, hc', hpoly⟩ := hbasis.2 e he
    refine ⟨x, y, hxy, hc', (walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq hbasis.1 hpos
      (SimpleGraph.fundamentalCycle_isCycle hTG hT hc')).mpr hpoly⟩
  have hall :=
    (forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle hTG hT hskew).mpr hfund u c hc
  exact (walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq hbasis.1 hpos hc).mp hall

/-- **End-to-end cycle-tightened ACOPF exactness**: relative to any spanning tree `T ≤ net.graph`,
every `IsJabrCycleBasisEqFeasible` state with `0 < j.cDiag k`, `0 ≤ η < π / 2`, and
`[thetaMin, thetaMax] ⊇ [-η, η]` lifts to a `2π`-periodic polar ACOPF feasible state preserving
`projectJabr` and `polarObjective`. -/
theorem isJabrCycleBasisEqFeasible_exact {B G : Type*} {net : ACOPFNetwork B G}
    {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hbasis : IsJabrCycleBasisEqFeasible net hTG hT j)
    (hpos : ∀ k : B, 0 < j.cDiag k) :
    ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j := by
  have hcyc := (isJabrCycleBasisEqFeasible_iff_isJabrCycleEqFeasible hTG hT hpos).mp hbasis
  rw [isJabrCycleEqFeasible_iff] at hcyc
  refine exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero heta hexact hcyc.1
    fun u c hc ↦ ?_
  exact (walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq hcyc.1 hpos hc).mpr (hcyc.2 u c hc)

/-- **End-to-end cycle-tightened global optimality exactness**: any global minimizer of
`jabrObjective` over `IsJabrCycleBasisEqFeasible` with `0 < j.cDiag k`, `0 ≤ η < π / 2`, and
symmetric bounds `thetaMin = -η`, `thetaMax = η` lifts to a global minimizer of `polarObjective`
over `IsPolarACOPFFeasibleModTwoPi`. -/
theorem isJabrCycleBasisEqFeasible_isMinOn_exact {B G : Type*} {net : ACOPFNetwork B G}
    {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hsym : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m = -net.eta k m ∧ net.thetaMax k m = net.eta k m)
    {j : JabrState B G} (hbasis : IsJabrCycleBasisEqFeasible net hTG hT j)
    (hpos : ∀ k : B, 0 < j.cDiag k)
    (hmin : IsMinOn (jabrObjective net) {j' | IsJabrCycleBasisEqFeasible net hTG hT j'} j) :
    ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j ∧
      IsMinOn (polarObjective net) {s' | IsPolarACOPFFeasibleModTwoPi net s'} s := by
  obtain ⟨s, hs, hproj, hobj⟩ := isJabrCycleBasisEqFeasible_exact hTG hT heta
    (fun k m h ↦ ⟨(hsym k m h).1.le, (hsym k m h).2.symm.le⟩) hbasis hpos
  refine ⟨s, hs, hproj, hobj, fun s' hs' ↦ ?_⟩
  change polarObjective net s ≤ polarObjective net s'
  rw [hobj, ← jabrObjective_toJabrState net s']
  exact hmin ((hs'.isJabrCycleEqFeasible heta
    (fun k m h ↦ ⟨(hsym k m h).1.symm.le, (hsym k m h).2.le⟩)).isJabrCycleBasisEqFeasible hTG hT)

private lemma exists_projectJabr_of_isJabrCycleEqFeasible_fin3 {G : Type*}
    {net : ACOPFNetwork (Fin 3) G} {j : JabrState (Fin 3) G}
    (hcyc : IsJabrCycleEqFeasible net j) :
    ∃ s : PolarState (Fin 3) G, net.projectJabr s.toJabrState = net.projectJabr j := by
  rw [isJabrCycleEqFeasible_iff] at hcyc
  obtain ⟨hj_eq, hpoly⟩ := hcyc
  have hj_base := (isJabrEqFeasible_iff net j).mp hj_eq
  have hsq (k : Fin 3) : (Real.sqrt (j.cDiag k)) ^ 2 = j.cDiag k :=
    Real.sq_sqrt (hj_base.1.cDiag_nonneg k)
  by_cases hpos : ∀ k : Fin 3, 0 < j.cDiag k
  · have hskew : ∀ u v : Fin 3, net.graph.Adj u v →
        (recoveredEdgeAngle j v u : AddCircle (2 * Real.pi)) =
          -(recoveredEdgeAngle j u v : AddCircle (2 * Real.pi)) :=
      fun _ _ hadj ↦ by rw [hj_eq.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
    obtain ⟨δmod, hδmod⟩ := (exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero
      hskew).mpr fun u c hc ↦ (walkAngleSum_eq_zero_iff_walkCycleCosPoly_eq hj_eq hpos hc).mpr
        (hpoly u c hc)
    have hrep : ∀ k : Fin 3, ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = δmod k :=
      fun k ↦ Quotient.exists_rep (δmod k)
    choose delta hdelta using hrep
    refine ⟨recoveredPolarState j delta, ?_⟩
    rw [ACOPFNetwork.projectJabr_eq_iff]
    refine ⟨fun k ↦ by simp [hsq k], fun _ ↦ by simp, fun _ ↦ by simp, fun k m hadj ↦ ?_⟩
    have hmod : ((delta k - delta m : ℝ) : AddCircle (2 * Real.pi)) =
        (recoveredEdgeAngle j k m : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_sub, hdelta k, hdelta m, hδmod k m hadj]
    have hcos : Real.cos (delta k - delta m) = Real.cos (recoveredEdgeAngle j k m) := by
      simpa only [Real.cos_periodic.lift_coe] using congrArg Real.cos_periodic.lift hmod
    have hsin : Real.sin (delta k - delta m) = Real.sin (recoveredEdgeAngle j k m) := by
      simpa only [Real.sin_periodic.lift_coe] using congrArg Real.sin_periodic.lift hmod
    simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
      PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow, recoveredPolarState_vMag,
      recoveredPolarState_delta, recoveredPolarState_pFlow, recoveredPolarState_qFlow, hcos, hsin]
    exact ⟨hj_eq.sqrt_mul_cos_recoveredEdgeAngle hadj,
      hj_eq.sqrt_mul_sin_recoveredEdgeAngle hadj, trivial, trivial⟩
  · push Not at hpos
    obtain ⟨k₀, hk₀_le⟩ := hpos
    have hk₀ : j.cDiag k₀ = 0 := le_antisymm hk₀_le (hj_base.1.cDiag_nonneg k₀)
    let H : SimpleGraph {k : Fin 3 // k ≠ k₀} := net.graph.induce {k : Fin 3 | k ≠ k₀}
    have hcard : Fintype.card {k : Fin 3 // k ≠ k₀} ≤ 2 := by
      fin_cases k₀ <;> decide
    have hcard_enat : ENat.card {k : Fin 3 // k ≠ k₀} ≤ 2 := by
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
      exact_mod_cast hcard
    have hacyc : H.IsAcyclic := SimpleGraph.IsAcyclic.of_card_le_two hcard_enat
    have hskew_sub : ∀ a b : {k : Fin 3 // k ≠ k₀}, H.Adj a b →
        recoveredEdgeAngle j b.1 a.1 = -recoveredEdgeAngle j a.1 b.1 :=
      fun _ _ hab ↦ hj_eq.recoveredEdgeAngle_skew hab
    obtain ⟨δsub, hδsub⟩ := exists_nodalPotential_of_isAcyclic hacyc hskew_sub
    let delta : Fin 3 → ℝ := fun k ↦ if hk : k = k₀ then 0 else δsub ⟨k, hk⟩
    refine ⟨recoveredPolarState j delta, ?_⟩
    rw [ACOPFNetwork.projectJabr_eq_iff]
    refine ⟨fun k ↦ by simp [hsq k], fun _ ↦ by simp, fun _ ↦ by simp, fun k m hadj ↦ ?_⟩
    by_cases hkm0 : k = k₀ ∨ m = k₀
    · have hprod0 : j.cDiag k * j.cDiag m = 0 := by
        rcases hkm0 with rfl | rfl <;> simp [hk₀]
      have hquad := hj_base.2 k m hadj
      rw [hprod0] at hquad
      have hc0 : j.cLine k m = 0 := by nlinarith [sq_nonneg (j.sLine k m)]
      have hs0 : j.sLine k m = 0 := by nlinarith [sq_nonneg (j.cLine k m)]
      simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
        PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow, recoveredPolarState_vMag,
        recoveredPolarState_pFlow, recoveredPolarState_qFlow]
      refine ⟨?_, ?_, trivial, trivial⟩
      · rcases hkm0 with rfl | rfl <;> simp [hk₀, hc0]
      · rcases hkm0 with rfl | rfl <;> simp [hk₀, hs0]
    · push Not at hkm0
      have hδ : delta k - delta m = recoveredEdgeAngle j k m := by
        simp only [delta, hkm0.1, hkm0.2, ↓reduceDIte]
        exact hδsub ⟨k, hkm0.1⟩ ⟨m, hkm0.2⟩ hadj
      simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
        PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow, recoveredPolarState_vMag,
        recoveredPolarState_delta, recoveredPolarState_pFlow, recoveredPolarState_qFlow, hδ]
      exact ⟨hj_eq.sqrt_mul_cos_recoveredEdgeAngle hadj,
        hj_eq.sqrt_mul_sin_recoveredEdgeAngle hadj, trivial, trivial⟩

/-- **Concrete separation of cycle-polynomial cuts on `threeBusCycleNet`**: `threeCycleJabrWitness`
is `IsJabrEqFeasible` and `IsJabrSOCPFeasible`, yet admits a cycle in `threeBusCycleNet.graph`
violating `walkCycleCosPoly net j c = walkCycleDiagProd j c`, refuting both
`IsJabrCycleEqFeasible` and `IsJabrCycleSOCPFeasible`. -/
theorem threeCycleJabrWitness_violates_cyclePoly :
    IsJabrEqFeasible threeBusCycleNet threeCycleJabrWitness ∧
      IsJabrSOCPFeasible threeBusCycleNet threeCycleJabrWitness ∧
      ¬ IsJabrCycleEqFeasible threeBusCycleNet threeCycleJabrWitness ∧
      ¬ IsJabrCycleSOCPFeasible threeBusCycleNet threeCycleJabrWitness ∧
      ∃ (u : Fin 3) (c : threeBusCycleNet.graph.Walk u u), c.IsCycle ∧
        walkCycleCosPoly threeBusCycleNet threeCycleJabrWitness c ≠
          walkCycleDiagProd threeCycleJabrWitness c := by
  have hneq_cyc : ¬ IsJabrCycleEqFeasible threeBusCycleNet threeCycleJabrWitness := fun hcyc ↦
    not_exists_polar_for_threeCycleJabrWitness
      (exists_projectJabr_of_isJabrCycleEqFeasible_fin3 hcyc)
  have hneq_socp : ¬ IsJabrCycleSOCPFeasible threeBusCycleNet threeCycleJabrWitness :=
    fun hsocp ↦ hneq_cyc ⟨isJabrEqFeasible_threeCycleJabrWitness, hsocp.2⟩
  have hex : ∃ (u : Fin 3) (c : threeBusCycleNet.graph.Walk u u), c.IsCycle ∧
      walkCycleCosPoly threeBusCycleNet threeCycleJabrWitness c ≠
        walkCycleDiagProd threeCycleJabrWitness c := by
    by_contra hnone
    push Not at hnone
    exact hneq_cyc ⟨isJabrEqFeasible_threeCycleJabrWitness, hnone⟩
  exact ⟨isJabrEqFeasible_threeCycleJabrWitness,
    isJabrEqFeasible_threeCycleJabrWitness.isJabrSOCPFeasible, hneq_cyc, hneq_socp, hex⟩

/-- **Explicit 3-cycle `0 → 1 → 2 → 0` polynomial gap witness** matching the unit-voltage
circulating-flow parameters `(cDiag = 1, cLine = √3/2, sLine = 1/2)`: `walkCycleCosPoly = 0 ≠
1 = walkCycleDiagProd`. -/
theorem explicitThreeCycle_walkCycleCosPoly_ne :
    let G : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)
    let net : ACOPFNetwork (Fin 3) (Fin 3) :=
      { graph := G, genBus := id, gBus := fun _ ↦ 0, bBus := fun _ ↦ 4,
        gLine := fun _ _ ↦ 0, bLine := fun k m ↦ if k = m then 0 else -2,
        pLoad := fun _ ↦ 0, qLoad := fun _ ↦ 0, pMin := fun _ ↦ -10, pMax := fun _ ↦ 10,
        qMin := fun _ ↦ -10, qMax := fun _ ↦ 10, vMin := fun _ ↦ 9 / 10,
        vMax := fun _ ↦ 11 / 10, thetaMin := fun _ _ ↦ -(Real.pi / 4),
        thetaMax := fun _ _ ↦ Real.pi / 4, eta := fun _ _ ↦ Real.pi / 4, uMax := fun _ _ ↦ 20,
        cost := fun _ p ↦ p ^ 2 }
    let j : JabrState (Fin 3) (Fin 3) :=
      { cDiag := fun _ ↦ 1,
        cLine := fun k m ↦ if k = m then 1 else Real.sqrt 3 / 2,
        sLine := fun k m ↦ if k = m then 0 else if m = k + 1 then 1 / 2 else -1 / 2,
        pGen := fun _ ↦ 0, qGen := fun _ ↦ 2 * Real.sqrt 3 - 8,
        pFlow := fun k m ↦ if k = m then 0 else if m = k + 1 then 1 else -1,
        qFlow := fun k m ↦ if k = m then 0 else Real.sqrt 3 - 4 }
    let c : net.graph.Walk 0 0 :=
      .cons (by decide : net.graph.Adj 0 1)
        (.cons (by decide : net.graph.Adj 1 2) (.cons (by decide : net.graph.Adj 2 0) .nil))
    c.IsCycle ∧ walkCycleCosPoly net j c = 0 ∧ walkCycleDiagProd j c = 1 ∧
      ¬ IsJabrCycleEqFeasible net j ∧ ¬ IsJabrCycleSOCPFeasible net j := by
  intro G net j c
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by simp [c]), by simp [c]⟩
  have hcos : walkCycleCosPoly net j c = 0 := by
    rw [walkCycleCosPoly_def]
    change cycleCosPoly 3
      (fun i : Fin 3 ↦ j.cLine (c.getVert i.1) (c.getVert ((i.1 + 1) % 3)))
      (fun i : Fin 3 ↦ j.sLine (c.getVert i.1) (c.getVert ((i.1 + 1) % 3))) = 0
    have hc_vals :
        (fun i : Fin 3 ↦ j.cLine (c.getVert i.1) (c.getVert ((i.1 + 1) % 3))) =
          fun _ ↦ Real.sqrt 3 / 2 := by
      funext i; fin_cases i <;> simp [c, j]
    have hs_vals :
        (fun i : Fin 3 ↦ j.sLine (c.getVert i.1) (c.getVert ((i.1 + 1) % 3))) =
          fun _ ↦ (1 / 2 : ℝ) := by
      funext i; fin_cases i <;> simp [c, j]
    rw [hc_vals, hs_vals, cycleCosPoly_three]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 3 / 8) * hsq3
  have hdiag : walkCycleDiagProd j c = 1 := by
    rw [walkCycleDiagProd_def]; simp [j]
  have hneq : walkCycleCosPoly net j c ≠ walkCycleDiagProd j c := by rw [hcos, hdiag]; norm_num
  exact ⟨hc, hcos, hdiag, fun h ↦ hneq ((isJabrCycleEqFeasible_iff _ _).mp h |>.2 0 c hc),
    fun h ↦ hneq ((isJabrCycleSOCPFeasible_iff _ _).mp h |>.2 0 c hc)⟩

/-- **Strict McCormick relaxation gap under the joint 3-cycle split equations**: on the ACOPF
strict box `s ∈ [-1, 1]`, `c_line ∈ [0, 1]`, `c₃₃ ∈ [1/2, 3/2]` containing `threeCycleJabrWitness`,
there exists a point in `mccormickGraphSet threeCycleJointGraph l u` satisfying both `q¹₃ = 0` and
`q²₃ = 0` that lies outside `convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u)` (and hence
outside the convex hull of the `q¹₃ = 0 ∧ q²₃ = 0` bilinear slice). -/
theorem threeCycleSplitMcCormickRelaxation_gap :
    let l : Fin 7 → ℝ := ![(-1 : ℝ), 0, 1 / 2, 0, 0, -1, -1]
    let u : Fin 7 → ℝ := ![1, 1, 3 / 2, 1, 1, 1, 1]
    let e02 : threeCycleJointGraph.edgeSet :=
      ⟨s(0, 2), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    let e12 : threeCycleJointGraph.edgeSet :=
      ⟨s(1, 2), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    let e34 : threeCycleJointGraph.edgeSet :=
      ⟨s(3, 4), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    let e36 : threeCycleJointGraph.edgeSet :=
      ⟨s(3, 6), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    let e54 : threeCycleJointGraph.edgeSet :=
      ⟨s(5, 4), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    let e56 : threeCycleJointGraph.edgeSet :=
      ⟨s(5, 6), threeCycleJointGraph.mem_edgeSet.mpr (by decide)⟩
    (∀ i, l i < u i) ∧
      (convexHull ℝ {p ∈ bilinearMultigraph threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} ⊂
        {p ∈ mccormickGraphSet threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0}) ∧
      ∃ x₀ y₀,
        (x₀, y₀) ∈ mccormickGraphSet threeCycleJointGraph l u ∧
        y₀ e02 + y₀ e36 + y₀ e54 = 0 ∧
        y₀ e12 - y₀ e34 + y₀ e56 = 0 ∧
        (x₀, y₀) ∉ convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u) := by
  intro l u e02 e12 e34 e36 e54 e56
  have hl : ∀ i, l i < u i := fun i ↦ by fin_cases i <;> norm_num [l, u]
  let x₀ : Fin 7 → ℝ := ![0, 1 / 2, 1, 1 / 2, 1 / 2, 0, 0]
  let y₀ : threeCycleJointGraph.edgeSet → ℝ := fun e ↦
    if e = e12 ∨ e = e34 ∨ e = e54 then 1 / 2 else if e = e36 then -1 / 2 else 0
  have hmc : (x₀, y₀) ∈ mccormickGraphSet threeCycleJointGraph l u := by
    rw [mem_mccormickGraphSet_iff_isMcCormickPair (fun i ↦ (hl i).le)]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [l, x₀],
        fun i ↦ by fin_cases i <;> norm_num [u, x₀]⟩, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [isMcCormickPair_iff, Set.mem_Icc, l, u, x₀, y₀, e12, e34, e54, e36,
          Subtype.ext_iff, Sym2.eq_iff]; norm_num)
  have hq1 : y₀ e02 + y₀ e36 + y₀ e54 = 0 := by
    have h02_12 : e02 ≠ e12 := by decide
    have h02_34 : e02 ≠ e34 := by decide
    have h02_54 : e02 ≠ e54 := by decide
    have h02_36 : e02 ≠ e36 := by decide
    have h36_12 : e36 ≠ e12 := by decide
    have h36_34 : e36 ≠ e34 := by decide
    have h36_54 : e36 ≠ e54 := by decide
    simp [y₀, h02_12, h02_34, h02_54, h02_36, h36_12, h36_34, h36_54]; norm_num
  have hq2 : y₀ e12 - y₀ e34 + y₀ e56 = 0 := by
    have h56_12 : e56 ≠ e12 := by decide
    have h56_34 : e56 ≠ e34 := by decide
    have h56_54 : e56 ≠ e54 := by decide
    have h56_36 : e56 ≠ e36 := by decide
    simp [y₀, h56_12, h56_34, h56_54, h56_36]
  have hnot : (x₀, y₀) ∉ convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u) := by
    intro hmem
    let L : (Fin 7 → ℝ) × (threeCycleJointGraph.edgeSet → ℝ) → ℝ := fun p ↦
      p.2 e34 + (p.2 e54 + p.1 4) / 2 + (p.2 e56 + p.1 5 + p.1 6 + 1) / 4 -
        (p.2 e36 + p.1 3) / 2 - (p.1 4 + (p.1 5 + 1) / 2)
    have hconv : Convex ℝ {p | L p ≤ 0} := by
      intro p hp q hq a b _ _ hab
      rw [Set.mem_ofPred_eq] at hp hq ⊢
      change L (a • p + b • q) ≤ 0
      have haff : L (a • p + b • q) = a * L p + b * L q := by
        dsimp [L]
        have h1 : a * 1 + b * 1 = 1 := by linarith
        linarith
      rw [haff]
      nlinarith
    have hsub : bilinearMultigraph threeCycleJointGraph l u ⊆ {p | L p ≤ 0} := by
      rintro ⟨x, y⟩ hxy
      rw [mem_bilinearMultigraph_iff] at hxy
      rcases hxy with ⟨hx, hy⟩
      rw [Set.mem_ofPred_eq]
      have hy34 : y e34 = x 3 * x 4 := by simpa [e34] using hy e34
      have hy54 : y e54 = x 5 * x 4 := by simpa [e54] using hy e54
      have hy56 : y e56 = x 5 * x 6 := by simpa [e56] using hy e56
      have hy36 : y e36 = x 3 * x 6 := by simpa [e36] using hy e36
      have h3 : 0 ≤ x 3 ∧ x 3 ≤ 1 := ⟨by simpa [l] using hx.1 3, by simpa [u] using hx.2 3⟩
      have h4 : 0 ≤ x 4 ∧ x 4 ≤ 1 := ⟨by simpa [l] using hx.1 4, by simpa [u] using hx.2 4⟩
      have h5 : -1 ≤ x 5 ∧ x 5 ≤ 1 := ⟨by simpa [l] using hx.1 5, by simpa [u] using hx.2 5⟩
      have h6 : -1 ≤ x 6 ∧ x 6 ≤ 1 := ⟨by simpa [l] using hx.1 6, by simpa [u] using hx.2 6⟩
      let t3 := x 3
      let t4 := x 4
      let t5 := (x 5 + 1) / 2
      let t6 := (x 6 + 1) / 2
      have hnn1 : 0 ≤ (1 - t3) * (t4 * (1 - t5) + t5 * (1 - t6)) :=
        mul_nonneg (by dsimp [t3]; linarith)
          (add_nonneg (mul_nonneg h4.1 (by dsimp [t5]; linarith))
            (mul_nonneg (by dsimp [t5]; linarith) (by dsimp [t6]; linarith)))
      have hnn2 : 0 ≤ t3 * (t5 * (1 - t4) + t6 * (1 - t5)) :=
        mul_nonneg h3.1
          (add_nonneg (mul_nonneg (by dsimp [t5]; linarith) (by dsimp [t4]; linarith))
            (mul_nonneg (by dsimp [t6]; linarith) (by dsimp [t5]; linarith)))
      have hpad : t3 * t4 + t4 * t5 + t5 * t6 - t6 * t3 ≤ t4 + t5 := by
        dsimp [t3, t4, t5, t6] at *; linarith
      dsimp [L]
      rw [hy34, hy54, hy56, hy36]
      dsimp [t3, t4, t5, t6] at hpad
      linarith
    have hle : L (x₀, y₀) ≤ 0 := convexHull_min hsub hconv hmem
    have h56_12 : e56 ≠ e12 := by decide
    have h56_34 : e56 ≠ e34 := by decide
    have h56_54 : e56 ≠ e54 := by decide
    have h56_36 : e56 ≠ e36 := by decide
    have h36_12 : e36 ≠ e12 := by decide
    have h36_34 : e36 ≠ e34 := by decide
    have h36_54 : e36 ≠ e54 := by decide
    have hval : L (x₀, y₀) = 1 / 4 := by
      dsimp [L, x₀, y₀]
      simp [h56_12, h56_34, h56_54, h56_36, h36_12, h36_34, h36_54]
      norm_num
    linarith
  have hslice_conv : Convex ℝ {p ∈ mccormickGraphSet threeCycleJointGraph l u |
      p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} := by
    rintro ⟨x₁, y₁⟩ ⟨hmc₁, hq1₁, hq2₁⟩ ⟨x₂, y₂⟩ ⟨hmc₂, hq1₂, hq2₂⟩ a b ha hb hab
    dsimp only at hq1₁ hq2₁ hq1₂ hq2₂
    refine ⟨convex_mccormickGraphSet threeCycleJointGraph l u hmc₁ hmc₂ ha hb hab, ?_, ?_⟩
    · change (a * y₁ e02 + b * y₂ e02) + (a * y₁ e36 + b * y₂ e36) +
          (a * y₁ e54 + b * y₂ e54) = 0
      linear_combination a * hq1₁ + b * hq1₂
    · change (a * y₁ e12 + b * y₂ e12) - (a * y₁ e34 + b * y₂ e34) +
          (a * y₁ e56 + b * y₂ e56) = 0
      linear_combination a * hq2₁ + b * hq2₂
  have hslice_sub :
      convexHull ℝ {p ∈ bilinearMultigraph threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} ⊆
        {p ∈ mccormickGraphSet threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} :=
    convexHull_min (fun _ hp ↦
      ⟨bilinearMultigraph_subset_mccormickGraphSet (fun i ↦ (hl i).le) hp.1, hp.2⟩) hslice_conv
  have hslice :
      convexHull ℝ {p ∈ bilinearMultigraph threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} ⊂
        {p ∈ mccormickGraphSet threeCycleJointGraph l u |
          p.2 e02 + p.2 e36 + p.2 e54 = 0 ∧ p.2 e12 - p.2 e34 + p.2 e56 = 0} :=
    Set.ssubset_iff_subset_ne.mpr ⟨hslice_sub, fun heq ↦
      hnot (convexHull_mono (Set.sep_subset _ _) (by rw [heq]; exact ⟨hmc, hq1, hq2⟩))⟩
  exact ⟨hl, hslice, x₀, y₀, hmc, hq1, hq2, hnot⟩

end CycleHierarchy

end Papers.arxiv_2604_00664
