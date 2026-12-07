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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2603_19417.Defs
public import Papers.arxiv_2603_19417.MilpNormBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# MILP Bipartization Formulation, Optimality, and GNN Edge-Mapping Analysis

This module formalizes the mixed-integer linear programming (MILP) bipartization formulations,
their bijection with vertex assignments, assembled block-diagonal operator-norm optimality,
partition smoothness Lipschitz bounds, and the GNN edge-mapping rule of Kaizhao Sun, Baihao Wu,
Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19417».MilpPoint`, `Papers.«arxiv-2603.19417».MilpVarIndex`,
  `Papers.«arxiv-2603.19417».card_milpVarIndex`: the $2|V| + 3|E|$ binary decision variables of
  the bipartization MILP (with integrality expressed via `Optimization.IsBinary`).
- `Papers.«arxiv-2603.19417».MilpPoint.IsBinaryFeasible`,
  `Papers.«arxiv-2603.19417».MilpPoint.IsBinaryFeasible.isEdgeBipartization`,
  `Papers.«arxiv-2603.19417».MilpPoint.IsBinaryFeasible.isBipartiteWith`,
  `Papers.«arxiv-2603.19417».milpPointOfColor`,
  `Papers.«arxiv-2603.19417».milpBinaryFeasibleEquivColor`,
  `Papers.«arxiv-2603.19417».natCard_milpBinaryFeasible`: soundness, completeness, uniqueness,
  and $2^{|V|}$ cardinality of binary feasible MILP solutions.
- `Papers.«arxiv-2603.19417».assembledLeftOp`, `Papers.«arxiv-2603.19417».assembledRightOp`,
  `Papers.«arxiv-2603.19417».IsMilp1Feasible`, `Papers.«arxiv-2603.19417».IsMilp2Feasible`,
  `Papers.«arxiv-2603.19417».milp2Objective`, `Papers.«arxiv-2603.19417».exists_optimal_milp1`,
  `Papers.«arxiv-2603.19417».exists_optimal_milp2`: exactness and global minimum attainment of
  both MILP formulations together with $|\mathrm{L}|$, $|\mathrm{R}|$, and $|\widehat{V}|$
  node-count identities.
- `Papers.«arxiv-2603.19417».milpLeftSmoothObj`,
  `Papers.«arxiv-2603.19417».lipschitzWith_gradient_milpLeftSmoothObj`: $\max_{i \in V} L_i x_i^L$
  gradient Lipschitz bound on the left partition.
- `Papers.«arxiv-2603.19417».gnnEdgeMapLiteral`, `Papers.«arxiv-2603.19417».gnnEdgeMap`,
  `Papers.«arxiv-2603.19417».not_isBipartiteWith_gnnEdgeMapLiteral_completeGraph_fin3`,
  `Papers.«arxiv-2603.19417».isEdgeBipartization_gnnEdgeMap`,
  `Papers.«arxiv-2603.19417».isBipartiteWith_gnnEdgeMap`: $K_3$ counterexample to the literal
  same-side GNN rule $\sigma(e) = (1, c(i))$ and sharp opposite-side repair $\sigma(e) = (1,
  \neg c(i))$.

## Source correspondence

- `main.tex` Eqs. (13)--(14) (lines 703--738, 816):
  `Optimization.IsBinary`, `MilpPoint`, `MilpVarIndex`, `card_milpVarIndex`,
  `MilpPoint.IsBinaryFeasible`, `MilpPoint.toVertexColor`, `MilpPoint.toEdgeMap`,
  `MilpPoint.IsBinaryFeasible.isEdgeBipartization`, `MilpPoint.IsBinaryFeasible.isBipartiteWith`,
  `milpPointOfColor`, `milpPointOfColor_isBinaryFeasible`, `milpPoint_eq_milpPointOfColor`,
  `milpBinaryFeasibleEquivColor`, `natCard_milpBinaryFeasible`.
- `main.tex` Eqs. (16)--(17) (lines 759--771):
  `assembledLeftOp`, `IsMilp1Feasible`, `assembledLeftOp_opNorm_le_of_isMilp1Feasible`,
  `isMilp1Feasible_assembledLeftOp_opNorm`, `exists_optimal_milp1`.
- `main.tex` Eq. (19) (line 801) and Eq. (22) (lines 897--909):
  `assembledRightOp`, `IsMilp2Feasible`, `milp2Objective`, `leftPart_card_eq_sum`,
  `rightPart_card_eq_sum`, `subdivVertex_card_eq_sum`, `milp2Objective_ge_opNorms_add_card`,
  `isMilp2Feasible_assembledOpNorms`, `exists_optimal_milp2`.
- `main.tex` Remark 2, Objective Components (line 814): `milpLeftSmoothObj`,
  `differentiable_milpLeftSmoothObj`, `lipschitzWith_gradient_milpLeftSmoothObj`,
  `milpLeftLipschitzBound_eq_fold_mul_xL`.
- `main.tex` Section 2.3.3, Learning Objective (lines 875--881): `gnnEdgeMapLiteral`,
  `gnnEdgeMap`, `not_isBipartiteWith_gnnEdgeMapLiteral_completeGraph_fin3`,
  `isEdgeBipartization_gnnEdgeMap`, `isBipartiteWith_gnnEdgeMap`,
  `gnnEdgeMap_eq_toEdgeMap_milpPointOfColor`.

## Formalization Notes

- In `main.tex` Section 2.3.3 (line 880), when an edge $e = (i, j)$ has $c(i) = c(j)$, the prose
  writes $\sigma(e) = (1, c(i))$, assigning the subdivision node to the same side as $i$. On
  $K_3$ (`SimpleGraph.completeGraph (Fin 3)`), every $c : \mathrm{Fin}\,3 \to \mathrm{Bool}$ has
  a monochrome edge, so `gnnEdgeMapLiteral` never yields a bipartition
  (`not_isBipartiteWith_gnnEdgeMapLiteral_completeGraph_fin3`). Assigning $\sigma(e) = (1,
  \neg c(i))$ (`gnnEdgeMap`) restores bipartiteness on all graphs (`isBipartiteWith_gnnEdgeMap`)
  and agrees with `(milpPointOfColor G c).toEdgeMap` (see `README.md#formalization-notes`).
- In `IsMilp1Feasible` / `IsMilp2Feasible` and `exists_optimal_milp1` / `exists_optimal_milp2`,
  the edge-constraint dimension positivity guard `∀ e, 0 < mDim e` prevents degenerate
  0-dimensional subdivision operators from having operator norm `0 < √2`, and `0 ≤ tR` mirrors
  `t^L ≥ 0` (`main.tex` line 768) so `t^R` remains bounded below when `R` is empty.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace Matrix NNReal

private theorem isBipartiteWith_of_isEdgeBipartization {V : Type*} {G : SimpleGraph V}
    {c : V → Bool} {σ : G.edgeSet → Bool × Bool} (h : IsEdgeBipartization G c σ) :
    (bipartiteConstructedGraph G σ).IsBipartiteWith (leftPart c σ) (rightPart c σ) where
  disjoint := disjoint_leftPart_rightPart c σ
  mem_of_adj := by
    intro a b hab
    rcases a with u | ⟨e, he⟩ <;> rcases b with v | ⟨e', he'⟩
    · rw [bipartiteConstructedGraph_adj_inl_inl] at hab
      rcases hab with ⟨hadj, hσf⟩
      have hne : c u ≠ c v :=
        ((isEdgeBipartization_def G c σ ▸ h) ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ u v rfl).1 hσf
      cases hcu : c u <;> cases hcv : c v
      · exact absurd (hcu.trans hcv.symm) hne
      · exact Or.inl ⟨by simp [hcu], by simp [hcv]⟩
      · exact Or.inr ⟨by simp [hcu], by simp [hcv]⟩
      · exact absurd (hcu.trans hcv.symm) hne
    · rw [bipartiteConstructedGraph_adj_inl_inr] at hab
      obtain ⟨v, he_eq⟩ := Sym2.mem_iff_exists.mp hab
      have htrue := ((isEdgeBipartization_def G c σ ▸ h) e' u v he_eq).2 he'
      cases hcu : c u
      · exact Or.inl ⟨by simp [hcu], by simp [htrue.2, hcu]⟩
      · exact Or.inr ⟨by simp [hcu], by simp [htrue.2, hcu]⟩
    · rw [bipartiteConstructedGraph_adj_inr_inl] at hab
      obtain ⟨u, he_eq⟩ := Sym2.mem_iff_exists.mp hab
      have htrue := ((isEdgeBipartization_def G c σ ▸ h) e v u he_eq).2 he
      cases hcv : c v
      · exact Or.inr ⟨by simp [htrue.2, hcv], by simp [hcv]⟩
      · exact Or.inl ⟨by simp [htrue.2, hcv], by simp [hcv]⟩
    · exact absurd hab (bipartiteConstructedGraph_adj_inr_inr G σ ⟨e, he⟩ ⟨e', he'⟩)

/-! ### MILP Variables, Linear Constraints, and Bijection with Vertex Assignments -/

section MilpVariablesAndBijection

/-- Decision-variable vector $(x^{\mathrm{L}}, x^{\mathrm{R}}, z, x_e^{\mathrm{L}},
x_e^{\mathrm{R}})$ of the bipartization MILP on a coupling graph $G$. -/
@[ext]
structure MilpPoint {V : Type*} (G : SimpleGraph V) where
  /-- Left-partition indicator variable $x_i^{\mathrm{L}}$ for original vertex $i \in V$. -/
  xL : V → ℝ
  /-- Right-partition indicator variable $x_i^{\mathrm{R}}$ for original vertex $i \in V$. -/
  xR : V → ℝ
  /-- Edge-subdivision indicator variable $z_e$ for coupling edge $e \in E$. -/
  z : G.edgeSet → ℝ
  /-- Left-partition indicator variable $x_e^{\mathrm{L}}$ for a subdivided edge $e \in E$. -/
  xeL : G.edgeSet → ℝ
  /-- Right-partition indicator variable $x_e^{\mathrm{R}}$ for a subdivided edge $e \in E$. -/
  xeR : G.edgeSet → ℝ

/-- Index type $(V \times \mathrm{Fin}\,2) \oplus (E \times \mathrm{Fin}\,3)$ enumerating the two
nodal variables per vertex and three edge variables per coupling edge in `MilpPoint G`. -/
abbrev MilpVarIndex {V : Type*} (G : SimpleGraph V) : Type _ :=
  (V × Fin 2) ⊕ (G.edgeSet × Fin 3)

/-- Explicit coordinate bijection between `MilpPoint G` and `MilpVarIndex G → ℝ`. -/
def MilpPoint.equivFn {V : Type*} (G : SimpleGraph V) :
    MilpPoint G ≃ (MilpVarIndex G → ℝ) where
  toFun m := Sum.elim
    (fun ⟨i, k⟩ ↦ Fin.cases (m.xL i) (fun _ ↦ m.xR i) k)
    (fun ⟨e, k⟩ ↦ match k with
      | ⟨0, _⟩ => m.z e
      | ⟨1, _⟩ => m.xeL e
      | ⟨2, _⟩ => m.xeR e)
  invFun f :=
    { xL := fun i ↦ f (Sum.inl (i, 0))
      xR := fun i ↦ f (Sum.inl (i, 1))
      z := fun e ↦ f (Sum.inr (e, 0))
      xeL := fun e ↦ f (Sum.inr (e, 1))
      xeR := fun e ↦ f (Sum.inr (e, 2)) }
  left_inv m := by cases m; rfl
  right_inv f := by
    funext idx
    rcases idx with ⟨i, k⟩ | ⟨e, k⟩ <;> fin_cases k <;> rfl

/-- The bipartization MILP has exactly $2|V| + 3|E|$ binary decision variables. -/
theorem card_milpVarIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card (MilpVarIndex G) = 2 * Fintype.card V + 3 * Fintype.card G.edgeSet := by
  simp only [MilpVarIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Binary integrality together with all linear node and edge bipartization constraints on
`m : MilpPoint G`. -/
def MilpPoint.IsBinaryFeasible {V : Type*} {G : SimpleGraph V} (m : MilpPoint G) : Prop :=
  (∀ i, Optimization.IsBinary (m.xL i) ∧ Optimization.IsBinary (m.xR i)) ∧
    (∀ e, Optimization.IsBinary (m.z e) ∧ Optimization.IsBinary (m.xeL e) ∧
      Optimization.IsBinary (m.xeR e)) ∧
    (∀ i, m.xL i + m.xR i = 1) ∧
    (∀ (e : G.edgeSet) (i j : V), (e : Sym2 V) = s(i, j) →
      m.xeL e + m.xeR e = m.z e ∧
        (1 - m.z e ≤ m.xL i + m.xL j ∧ m.xL i + m.xL j ≤ 1 + m.z e) ∧
        (m.z e ≤ m.xL i + m.xeL e ∧ m.xL i + m.xeL e ≤ 2 - m.z e) ∧
        (m.z e ≤ m.xL j + m.xeL e ∧ m.xL j + m.xeL e ≤ 2 - m.z e))

theorem MilpPoint.isBinaryFeasible_iff {V : Type*} {G : SimpleGraph V} (m : MilpPoint G) :
    m.IsBinaryFeasible ↔
      (∀ i, Optimization.IsBinary (m.xL i) ∧ Optimization.IsBinary (m.xR i)) ∧
        (∀ e, Optimization.IsBinary (m.z e) ∧ Optimization.IsBinary (m.xeL e) ∧
          Optimization.IsBinary (m.xeR e)) ∧
        (∀ i, m.xL i + m.xR i = 1) ∧
        (∀ (e : G.edgeSet) (i j : V), (e : Sym2 V) = s(i, j) →
          m.xeL e + m.xeR e = m.z e ∧
            (1 - m.z e ≤ m.xL i + m.xL j ∧ m.xL i + m.xL j ≤ 1 + m.z e) ∧
            (m.z e ≤ m.xL i + m.xeL e ∧ m.xL i + m.xeL e ≤ 2 - m.z e) ∧
            (m.z e ≤ m.xL j + m.xeL e ∧ m.xL j + m.xeL e ≤ 2 - m.z e)) := by rfl

/-- Decoded vertex assignment $c(i) = (x_i^{\mathrm{R}} = 1)$ (`false` for left, `true` for
right). -/
noncomputable def MilpPoint.toVertexColor {V : Type*} {G : SimpleGraph V}
    (m : MilpPoint G) (i : V) : Bool :=
  by classical exact decide (m.xR i = 1)

theorem MilpPoint.toVertexColor_def {V : Type*} {G : SimpleGraph V}
    (m : MilpPoint G) (i : V) :
    m.toVertexColor i = (by classical exact decide (m.xR i = 1)) := by rfl

/-- Decoded edge decision map $\sigma(e) = (z_e = 1,\, x_e^{\mathrm{R}} = 1)$. -/
noncomputable def MilpPoint.toEdgeMap {V : Type*} {G : SimpleGraph V}
    (m : MilpPoint G) (e : G.edgeSet) : Bool × Bool :=
  by classical exact (decide (m.z e = 1), decide (m.xeR e = 1))

theorem MilpPoint.toEdgeMap_def {V : Type*} {G : SimpleGraph V}
    (m : MilpPoint G) (e : G.edgeSet) :
    m.toEdgeMap e = (by classical exact (decide (m.z e = 1), decide (m.xeR e = 1))) := by rfl

theorem MilpPoint.IsBinaryFeasible.xL_eq_ite {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (i : V) :
    m.xL i = if m.toVertexColor i = false then 1 else 0 := by
  classical
  rcases hm with ⟨hnode_bin, _, hnode_sum, _⟩
  rcases hnode_bin i with ⟨hxL | hxL, hxR | hxR⟩ <;>
    have hsum := hnode_sum i <;>
    simp [MilpPoint.toVertexColor_def, hxL, hxR] at hsum ⊢

theorem MilpPoint.IsBinaryFeasible.xR_eq_ite {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (i : V) :
    m.xR i = if m.toVertexColor i = true then 1 else 0 := by
  classical
  rcases (hm.1 i).2 with hxR | hxR <;> simp [MilpPoint.toVertexColor_def, hxR]

theorem MilpPoint.IsBinaryFeasible.xeL_add_xeR {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (e : G.edgeSet) :
    m.xeL e + m.xeR e = m.z e := by
  rcases e with ⟨s, hs⟩
  exact Sym2.ind (fun u v hs' ↦ (hm.2.2.2 ⟨s(u, v), hs'⟩ u v rfl).1) s hs

theorem MilpPoint.IsBinaryFeasible.z_eq_ite {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (e : G.edgeSet) :
    m.z e = if (m.toEdgeMap e).1 = true then 1 else 0 := by
  classical
  rcases (hm.2.1 e).1 with hz | hz <;> simp [MilpPoint.toEdgeMap_def, hz]

theorem MilpPoint.IsBinaryFeasible.xeL_eq_ite {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (e : G.edgeSet) :
    m.xeL e = if m.toEdgeMap e = (true, false) then 1 else 0 := by
  classical
  have hsum := hm.xeL_add_xeR e
  rcases hm.2.1 e with ⟨hz | hz, hxeL | hxeL, hxeR | hxeR⟩ <;>
    simp [MilpPoint.toEdgeMap_def, hz, hxeL, hxeR] at hsum ⊢

theorem MilpPoint.IsBinaryFeasible.xeR_eq_ite {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) (e : G.edgeSet) :
    m.xeR e = if m.toEdgeMap e = (true, true) then 1 else 0 := by
  classical
  have hsum := hm.xeL_add_xeR e
  rcases hm.2.1 e with ⟨hz | hz, hxeL | hxeL, hxeR | hxeR⟩ <;>
    simp [MilpPoint.toEdgeMap_def, hz, hxeL, hxeR] at hsum ⊢

/-- Soundness: every binary feasible MILP point decodes to a valid edge bipartization of $G$. -/
theorem MilpPoint.IsBinaryFeasible.isEdgeBipartization {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    IsEdgeBipartization G m.toVertexColor m.toEdgeMap := by
  classical
  rw [isEdgeBipartization_def]
  intro e u v he
  have hedge := hm.2.2.2 e u v he
  have hxLu := hm.xL_eq_ite u
  have hxLv := hm.xL_eq_ite v
  rcases hm.2.1 e with ⟨hz | hz, hxeL | hxeL, hxeR | hxeR⟩ <;>
    cases hcu : m.toVertexColor u <;> cases hcv : m.toVertexColor v <;>
    simp [MilpPoint.toEdgeMap_def, hz, hxeL, hxeR, hcu, hcv, hxLu, hxLv] at hedge ⊢ <;>
    linarith

/-- Soundness on `bipartiteConstructedGraph`: every binary feasible MILP point makes the
edge-subdivided graph bipartite between `leftPart` and `rightPart`. -/
theorem MilpPoint.IsBinaryFeasible.isBipartiteWith {V : Type*} {G : SimpleGraph V}
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (bipartiteConstructedGraph G m.toEdgeMap).IsBipartiteWith
      (leftPart m.toVertexColor m.toEdgeMap) (rightPart m.toVertexColor m.toEdgeMap) :=
  isBipartiteWith_of_isEdgeBipartization hm.isEdgeBipartization

/-- Canonical binary feasible MILP point induced by a vertex assignment $c : V \to \mathrm{Bool}$,
subdividing monochrome edges with opposite-side auxiliary nodes and keeping bichromatic edges
unsubdivided. -/
def milpPointOfColor {V : Type*} (G : SimpleGraph V) (c : V → Bool) : MilpPoint G where
  xL i := if c i = false then 1 else 0
  xR i := if c i = true then 1 else 0
  z e := Sym2.lift ⟨fun u v ↦ if c u = c v then 1 else 0, fun u v ↦ by
    by_cases h : c u = c v <;> simp [h, eq_comm]⟩ (e : Sym2 V)
  xeL e := Sym2.lift ⟨fun u v ↦ if c u = true ∧ c v = true then 1 else 0, fun u v ↦ by
    simp [and_comm]⟩ (e : Sym2 V)
  xeR e := Sym2.lift ⟨fun u v ↦ if c u = false ∧ c v = false then 1 else 0, fun u v ↦ by
    simp [and_comm]⟩ (e : Sym2 V)

/-- For every vertex assignment $c : V \to \mathrm{Bool}$, `milpPointOfColor G c` satisfies all
binary and linear constraints of the bipartization MILP. -/
theorem milpPointOfColor_isBinaryFeasible {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    (milpPointOfColor G c).IsBinaryFeasible := by
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun i ↦ ?_, fun e u v he ↦ ?_⟩
  · cases hci : c i <;> simp [milpPointOfColor, hci]
  · rcases e with ⟨s, hs⟩
    refine Sym2.ind (fun u v _ ↦ ?_) s hs
    cases hcu : c u <;> cases hcv : c v <;> simp [milpPointOfColor, hcu, hcv]
  · cases hci : c i <;> simp [milpPointOfColor, hci]
  · simp only [milpPointOfColor, he, Sym2.lift_mk]
    cases c u <;> cases c v <;> simp <;> norm_num

@[simp]
theorem milpPointOfColor_toVertexColor {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    (milpPointOfColor G c).toVertexColor = c := by
  classical
  funext i
  cases hci : c i <;> simp [MilpPoint.toVertexColor_def, milpPointOfColor, hci]

private theorem milpPoint_edge_coords_eq {V : Type*} {G : SimpleGraph V} {m : MilpPoint G}
    (hm : m.IsBinaryFeasible) (e : G.edgeSet) :
    m.z e = (milpPointOfColor G m.toVertexColor).z e ∧
      m.xeL e = (milpPointOfColor G m.toVertexColor).xeL e ∧
      m.xeR e = (milpPointOfColor G m.toVertexColor).xeR e := by
  rcases e with ⟨s, hs⟩
  refine Sym2.ind (fun u v hs' ↦ ?_) s hs
  let e' : G.edgeSet := ⟨s(u, v), hs'⟩
  have hedge := hm.2.2.2 e' u v rfl
  have hxLu := hm.xL_eq_ite u
  have hxLv := hm.xL_eq_ite v
  rcases hm.2.1 e' with ⟨hz | hz, hxeL | hxeL, hxeR | hxeR⟩ <;>
    cases hcu : m.toVertexColor u <;> cases hcv : m.toVertexColor v <;>
    simp [e', milpPointOfColor, hz, hxeL, hxeR, hcu, hcv, hxLu, hxLv] at hedge ⊢ <;>
    linarith

/-- Uniqueness: every binary feasible MILP point is uniquely determined by its vertex assignment
`m.toVertexColor`. -/
theorem milpPoint_eq_milpPointOfColor {V : Type*} {G : SimpleGraph V} {m : MilpPoint G}
    (hm : m.IsBinaryFeasible) :
    m = milpPointOfColor G m.toVertexColor := by
  apply MilpPoint.ext
  · funext i; exact hm.xL_eq_ite i
  · funext i; exact hm.xR_eq_ite i
  · funext e; exact (milpPoint_edge_coords_eq hm e).1
  · funext e; exact (milpPoint_edge_coords_eq hm e).2.1
  · funext e; exact (milpPoint_edge_coords_eq hm e).2.2

/-- Canonical bijection between binary feasible points of the bipartization MILP and vertex
assignments $V \to \mathrm{Bool}$. -/
noncomputable def milpBinaryFeasibleEquivColor {V : Type*} (G : SimpleGraph V) :
    { m : MilpPoint G // m.IsBinaryFeasible } ≃ (V → Bool) where
  toFun m := m.1.toVertexColor
  invFun c := ⟨milpPointOfColor G c, milpPointOfColor_isBinaryFeasible G c⟩
  left_inv m := Subtype.ext (milpPoint_eq_milpPointOfColor m.2).symm
  right_inv c := milpPointOfColor_toVertexColor G c

instance instNonemptyMilpBinaryFeasible {V : Type*} (G : SimpleGraph V) :
    Nonempty { m : MilpPoint G // m.IsBinaryFeasible } :=
  ⟨⟨milpPointOfColor G (fun _ ↦ false), milpPointOfColor_isBinaryFeasible G (fun _ ↦ false)⟩⟩

/-- On a finite vertex set $V$, the set of binary feasible MILP solutions has cardinality
$2^{|V|}$. -/
theorem natCard_milpBinaryFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nat.card { m : MilpPoint G // m.IsBinaryFeasible } = 2 ^ Fintype.card V := by
  classical
  rw [Nat.card_congr (milpBinaryFeasibleEquivColor G), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]

end MilpVariablesAndBijection

/-! ### Assembled Block-Diagonal Operators, MILP Exactness, and Partition Smoothness -/

section MilpObjectivesAndOptimality

universe u_1

/-- Local decidable membership in `leftPart c σ`. -/
local instance instDecidableMemLeftPartMilp {V : Type*} {G : SimpleGraph V}
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) :
    DecidablePred (· ∈ leftPart c σ) :=
  fun w ↦ decidable_of_iff (subdivSide c σ w = false) mem_leftPart_iff.symm

/-- Local decidable membership in `rightPart c σ`. -/
local instance instDecidableMemRightPartMilp {V : Type*} {G : SimpleGraph V}
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) :
    DecidablePred (· ∈ rightPart c σ) :=
  fun w ↦ decidable_of_iff (subdivSide c σ w = true) mem_rightPart_iff.symm

private theorem bot_le_fold_max' {ι α : Type*} [LinearOrder α] (b : α) (s : Finset ι)
    (f : ι → α) : b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private theorem le_fold_max_of_mem' {ι α : Type*} [LinearOrder α] (b : α) {s : Finset ι}
    (f : ι → α) {u : ι} (hu : u ∈ s) : f u ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hu (Finset.notMem_empty u)
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hus)

/-- Domain Euclidean space attached to a vertex $w \in \widehat{V}$ of the subdivided graph. -/
abbrev subdivNodeDom {V : Type*} {G : SimpleGraph V} (d : V → ℕ) (mDim : G.edgeSet → ℕ)
    (σ : G.edgeSet → Bool × Bool) : SubdivVertex G σ → Type
  | Sum.inl i => EuclideanSpace ℝ (Fin (d i))
  | Sum.inr e => EuclideanSpace ℝ (Fin (mDim e.1))

/-- Codomain `PiLp 2` space of incident edge constraints attached to $w \in \widehat{V}$. -/
abbrev subdivNodeCod {V : Type u_1} (G : SimpleGraph V)
    (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool) : SubdivVertex G σ → Type u_1
  | Sum.inl i =>
      PiLp 2 (fun e : { e : G.edgeSet // i ∈ (e : Sym2 V) } ↦ EuclideanSpace ℝ (Fin (mDim e.1)))
  | Sum.inr e =>
      PiLp 2 (fun _ : ULift.{u_1} (Fin 2) ↦ EuclideanSpace ℝ (Fin (mDim e.1)))

namespace SubdivNorm

/-- Scoped `NormedAddCommGroup` instance on `subdivNodeDom`. -/
noncomputable scoped instance instNormedAddCommGroupSubdivDom {V : Type*} {G : SimpleGraph V}
    (d : V → ℕ) (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedAddCommGroup (subdivNodeDom d mDim σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Scoped `NormedSpace ℝ` instance on `subdivNodeDom`. -/
noncomputable scoped instance instNormedSpaceSubdivDom {V : Type*} {G : SimpleGraph V}
    (d : V → ℕ) (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedSpace ℝ (subdivNodeDom d mDim σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Scoped `NormedAddCommGroup` instance on `subdivNodeCod`. -/
noncomputable scoped instance instNormedAddCommGroupSubdivCod {V : Type u_1} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (mDim : G.edgeSet → ℕ)
    (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedAddCommGroup (subdivNodeCod G mDim σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Scoped `NormedSpace ℝ` instance on `subdivNodeCod`. -/
noncomputable scoped instance instNormedSpaceSubdivCod {V : Type u_1} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (mDim : G.edgeSet → ℕ)
    (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedSpace ℝ (subdivNodeCod G mDim σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

end SubdivNorm

section SubdivOperators

open scoped SubdivNorm

private noncomputable def subdivNegVerticalOpULift (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      PiLp 2 (fun _ : ULift.{u_1} (Fin 2) ↦ EuclideanSpace ℝ (Fin n)) :=
  let e : Fin 2 ≃ ULift.{u_1} (Fin 2) := Equiv.ulift.symm
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ (EuclideanSpace ℝ (Fin n)) e
  iso.toContinuousLinearEquiv.toContinuousLinearMap.comp (subdivNegVerticalOp n)

private theorem norm_subdivNegVerticalOpULift_eq (n : ℕ) :
    ‖(subdivNegVerticalOpULift.{u_1} n)‖ = ‖subdivNegVerticalOp n‖ := by
  let iso : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : ULift.{u_1} (Fin 2) ↦ EuclideanSpace ℝ (Fin n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ (EuclideanSpace ℝ (Fin n))
      (Equiv.ulift : ULift.{u_1} (Fin 2) ≃ Fin 2).symm
  change ‖iso.toContinuousLinearEquiv.toContinuousLinearMap.comp (subdivNegVerticalOp n)‖ =
    ‖subdivNegVerticalOp n‖
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun w ↦ ?_)
    change ‖iso (subdivNegVerticalOp n w)‖ ≤ ‖subdivNegVerticalOp n‖ * ‖w‖
    rw [iso.norm_map]; exact (subdivNegVerticalOp n).le_opNorm w
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun w ↦ ?_)
    have hw : subdivNegVerticalOp n w =
        iso.symm ((iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (subdivNegVerticalOp n)) w) := by simp
    rw [hw, iso.symm.norm_map]
    exact (iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (subdivNegVerticalOp n)).le_opNorm w

/-- Local vertical block operator attached to $w \in \widehat{V}$: `nodalVerticalOp Q i` on
original vertices and `subdivNegVerticalOp` (up to `ULift` index) on subdivision vertices. -/
noncomputable def subdivNodeBlockOp {V : Type u_1} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (σ : G.edgeSet → Bool × Bool) (w : SubdivVertex G σ) :
    subdivNodeDom d mDim σ w →L[ℝ] subdivNodeCod G mDim σ w :=
  match w with
  | Sum.inl i => nodalVerticalOp Q i
  | Sum.inr e => subdivNegVerticalOpULift.{u_1} (mDim e.1)

end SubdivOperators

section PartitionNodeCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Joint MILP objective $t^{\mathrm{L}} + t^{\mathrm{R}} + (\sum_i x_i^{\mathrm{L}} +
\sum_e x_e^{\mathrm{L}}) + (\sum_i x_i^{\mathrm{R}} + \sum_e x_e^{\mathrm{R}})$. -/
def milp2Objective (m : MilpPoint G) (tL tR : ℝ) : ℝ :=
  tL + tR + (∑ i : V, m.xL i + ∑ e : G.edgeSet, m.xeL e) +
    (∑ i : V, m.xR i + ∑ e : G.edgeSet, m.xeR e)

theorem milp2Objective_def (m : MilpPoint G) (tL tR : ℝ) :
    milp2Objective m tL tR =
      tL + tR + (∑ i : V, m.xL i + ∑ e : G.edgeSet, m.xeL e) +
        (∑ i : V, m.xR i + ∑ e : G.edgeSet, m.xeR e) := by rfl

private theorem part_card_eq_aux (c : V → Bool) (σ : G.edgeSet → Bool × Bool) (b : Bool) :
    Fintype.card { w : SubdivVertex G σ // subdivSide c σ w = b } =
      Fintype.card { i : V // c i = b } +
        Fintype.card { e : G.edgeSet // σ e = (true, b) } := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun w ↦ match w with
        | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, by simpa using hi⟩
        | ⟨Sum.inr ⟨e, he1⟩, he2⟩ => Sum.inr ⟨e, Prod.ext he1 (by simpa using he2)⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, by simpa using hi⟩
        | Sum.inr ⟨e, he⟩ =>
            ⟨Sum.inr ⟨e, congr_arg Prod.fst he⟩, by simpa using congr_arg Prod.snd he⟩
      left_inv := fun w ↦ by rcases w with ⟨i | ⟨e, he1⟩, hw⟩ <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨i, hi⟩ | ⟨e, he⟩ <;> rfl }

/-- For binary feasible `m`, $\sum_{i \in V} x_i^{\mathrm{L}} + \sum_{e \in E} x_e^{\mathrm{L}} =
|\mathrm{L}|$. -/
theorem leftPart_card_eq_sum {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    ∑ i : V, m.xL i + ∑ e : G.edgeSet, m.xeL e =
      (Fintype.card ↑(leftPart m.toVertexColor m.toEdgeMap) : ℝ) := by
  classical
  have hcongr : Fintype.card ↑(leftPart m.toVertexColor m.toEdgeMap) =
      Fintype.card { w : SubdivVertex G m.toEdgeMap //
        subdivSide m.toVertexColor m.toEdgeMap w = false } :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ mem_leftPart_iff))
  rw [hcongr, part_card_eq_aux, Nat.cast_add]
  congr 1
  · simp_rw [hm.xL_eq_ite, Finset.sum_boole, Fintype.card_subtype]
  · simp_rw [hm.xeL_eq_ite, Finset.sum_boole, Fintype.card_subtype]

/-- For binary feasible `m`, $\sum_{i \in V} x_i^{\mathrm{R}} + \sum_{e \in E} x_e^{\mathrm{R}} =
|\mathrm{R}|$. -/
theorem rightPart_card_eq_sum {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    ∑ i : V, m.xR i + ∑ e : G.edgeSet, m.xeR e =
      (Fintype.card ↑(rightPart m.toVertexColor m.toEdgeMap) : ℝ) := by
  classical
  have hcongr : Fintype.card ↑(rightPart m.toVertexColor m.toEdgeMap) =
      Fintype.card { w : SubdivVertex G m.toEdgeMap //
        subdivSide m.toVertexColor m.toEdgeMap w = true } :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ mem_rightPart_iff))
  rw [hcongr, part_card_eq_aux, Nat.cast_add]
  congr 1
  · simp_rw [hm.xR_eq_ite, Finset.sum_boole, Fintype.card_subtype]
  · simp_rw [hm.xeR_eq_ite, Finset.sum_boole, Fintype.card_subtype]

/-- For binary feasible `m`, the total node penalty in `milp2Objective` equals $|\widehat{V}|$. -/
theorem subdivVertex_card_eq_sum {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (∑ i : V, m.xL i + ∑ e : G.edgeSet, m.xeL e) +
        (∑ i : V, m.xR i + ∑ e : G.edgeSet, m.xeR e) =
      (Fintype.card (SubdivVertex G m.toEdgeMap) : ℝ) := by
  classical
  have hrearr :
      (∑ i : V, m.xL i + ∑ e : G.edgeSet, m.xeL e) +
          (∑ i : V, m.xR i + ∑ e : G.edgeSet, m.xeR e) =
        ∑ i : V, (m.xL i + m.xR i) + ∑ e : G.edgeSet, (m.xeL e + m.xeR e) := by
    simp only [Finset.sum_add_distrib]; ring
  rw [hrearr, Fintype.card_sum, Nat.cast_add]
  congr 1
  · simp_rw [hm.2.2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp_rw [hm.xeL_add_xeR, hm.z_eq_ite, Finset.sum_boole, Fintype.card_subtype]

end PartitionNodeCounts

section AssembledOperators

open scoped SubdivNorm

variable {V : Type u_1} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {d : V → ℕ} {mDim : G.edgeSet → ℕ}

/-- Assembled block-diagonal coupling operator $\mathbf{A}$ on the left partition `leftPart`. -/
noncomputable def assembledLeftOp
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (m : MilpPoint G) :
    PiLp 2 (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
        subdivNodeDom d mDim m.toEdgeMap u.1) →L[ℝ]
      PiLp 2 (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
        subdivNodeCod G mDim m.toEdgeMap u.1) :=
  piLpBlockDiagCLM
    (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦ subdivNodeBlockOp Q m.toEdgeMap u.1)

/-- Assembled block-diagonal coupling operator $\mathbf{B}$ on the right partition `rightPart`. -/
noncomputable def assembledRightOp
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ) (m : MilpPoint G) :
    PiLp 2 (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
        subdivNodeDom d mDim m.toEdgeMap u.1) →L[ℝ]
      PiLp 2 (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
        subdivNodeCod G mDim m.toEdgeMap u.1) :=
  piLpBlockDiagCLM
    (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦ subdivNodeBlockOp Q m.toEdgeMap u.1)

/-- Epigraph feasibility predicate for the single-block-norm MILP minimizing $t^{\mathrm{L}}$. -/
def IsMilp1Feasible (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (m : MilpPoint G) (tL : ℝ) : Prop :=
  m.IsBinaryFeasible ∧ 0 ≤ tL ∧
    (∀ i : V, nodalContribution Q i * m.xL i ≤ tL) ∧
    (∀ e : G.edgeSet, Real.sqrt 2 * m.xeL e ≤ tL)

omit [Fintype V] in
theorem IsMilp1Feasible.isBinaryFeasible
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL : ℝ} (h : IsMilp1Feasible Q m tL) :
    m.IsBinaryFeasible :=
  h.1

omit [Fintype V] in
theorem isMilp1Feasible_iff
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    (m : MilpPoint G) (tL : ℝ) :
    IsMilp1Feasible Q m tL ↔
      m.IsBinaryFeasible ∧ 0 ≤ tL ∧
        (∀ i : V, nodalContribution Q i * m.xL i ≤ tL) ∧
        (∀ e : G.edgeSet, Real.sqrt 2 * m.xeL e ≤ tL) := by rfl

/-- Epigraph feasibility predicate for the joint two-side MILP controlling both $\|\mathbf{A}\|$
and $\|\mathbf{B}\|$. -/
def IsMilp2Feasible (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (m : MilpPoint G) (tL tR : ℝ) : Prop :=
  IsMilp1Feasible Q m tL ∧ 0 ≤ tR ∧
    (∀ i : V, nodalContribution Q i * m.xR i ≤ tR) ∧
    (∀ e : G.edgeSet, Real.sqrt 2 * m.xeR e ≤ tR)

omit [Fintype V] in
theorem IsMilp2Feasible.isMilp1Feasible
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL tR : ℝ} (h : IsMilp2Feasible Q m tL tR) :
    IsMilp1Feasible Q m tL :=
  h.1

omit [Fintype V] in
theorem IsMilp2Feasible.isBinaryFeasible
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL tR : ℝ} (h : IsMilp2Feasible Q m tL tR) :
    m.IsBinaryFeasible :=
  h.1.1

omit [Fintype V] in
theorem isMilp2Feasible_iff
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    (m : MilpPoint G) (tL tR : ℝ) :
    IsMilp2Feasible Q m tL tR ↔
      IsMilp1Feasible Q m tL ∧ 0 ≤ tR ∧
        (∀ i : V, nodalContribution Q i * m.xR i ≤ tR) ∧
        (∀ e : G.edgeSet, Real.sqrt 2 * m.xeR e ≤ tR) := by rfl

/-- Every feasible solution `(m, tL)` of the first MILP upper-bounds `‖assembledLeftOp Q m‖`. -/
theorem assembledLeftOp_opNorm_le_of_isMilp1Feasible
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL : ℝ} (h : IsMilp1Feasible Q m tL) :
    ‖assembledLeftOp Q m‖ ≤ tL := by
  rcases h with ⟨hm, htL, hnode, hedge⟩
  rw [assembledLeftOp, opNorm_piLp_blockDiag_eq_fold_max, Finset.fold_max_le]
  refine ⟨htL, fun u _ ↦ ?_⟩
  rcases u with ⟨i | ⟨e, he⟩, hu⟩
  · have hci : m.toVertexColor i = false := by simpa using hu
    have hxL : m.xL i = 1 := by simp [hm.xL_eq_ite i, hci]
    simpa [subdivNodeBlockOp, nodalBlock_opNorm_eq_contribution, hxL] using hnode i
  · have he2 : (m.toEdgeMap e).2 = false := by simpa using hu
    have hpair : m.toEdgeMap e = (true, false) := Prod.ext he he2
    have hxeL : m.xeL e = 1 := by simp [hm.xeL_eq_ite e, hpair]
    simpa [subdivNodeBlockOp, norm_subdivNegVerticalOpULift_eq] using
      (subdivNegBlock_opNorm_le_sqrt_two (mDim e)).trans (by simpa [hxeL] using hedge e)

/-- Every feasible `(m, tL, tR)` of the second MILP upper-bounds `‖assembledRightOp Q m‖` by
`tR`. -/
theorem assembledRightOp_opNorm_le_of_isMilp2Feasible
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL tR : ℝ} (h : IsMilp2Feasible Q m tL tR) :
    ‖assembledRightOp Q m‖ ≤ tR := by
  rcases h with ⟨⟨hm, _, _, _⟩, htR, hnodeR, hedgeR⟩
  rw [assembledRightOp, opNorm_piLp_blockDiag_eq_fold_max, Finset.fold_max_le]
  refine ⟨htR, fun u _ ↦ ?_⟩
  rcases u with ⟨i | ⟨e, he⟩, hu⟩
  · have hci : m.toVertexColor i = true := by simpa using hu
    have hxR : m.xR i = 1 := by simp [hm.xR_eq_ite i, hci]
    simpa [subdivNodeBlockOp, nodalBlock_opNorm_eq_contribution, hxR] using hnodeR i
  · have he2 : (m.toEdgeMap e).2 = true := by simpa using hu
    have hpair : m.toEdgeMap e = (true, true) := Prod.ext he he2
    have hxeR : m.xeR e = 1 := by simp [hm.xeR_eq_ite e, hpair]
    simpa [subdivNodeBlockOp, norm_subdivNegVerticalOpULift_eq] using
      (subdivNegBlock_opNorm_le_sqrt_two (mDim e)).trans (by simpa [hxeR] using hedgeR e)

/-- When all edge constraint dimensions are positive (`∀ e, 0 < mDim e`), setting
`tL := ‖assembledLeftOp Q m‖` is feasible for every binary feasible `m`. -/
theorem isMilp1Feasible_assembledLeftOp_opNorm
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    (hmDim : ∀ e, 0 < mDim e) {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    IsMilp1Feasible Q m ‖assembledLeftOp Q m‖ := by
  refine ⟨hm, norm_nonneg _, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [hm.xL_eq_ite i]
    by_cases hci : m.toVertexColor i = false
    · simp only [hci, ↓reduceIte, mul_one, assembledLeftOp, opNorm_piLp_blockDiag_eq_fold_max]
      let u : ↑(leftPart m.toVertexColor m.toEdgeMap) := ⟨Sum.inl i, by simpa using hci⟩
      simpa [u, subdivNodeBlockOp, nodalBlock_opNorm_eq_contribution] using
        le_fold_max_of_mem' 0 (fun w : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
          ‖subdivNodeBlockOp Q m.toEdgeMap w.1‖) (Finset.mem_univ u)
    · simp [hci]
  · rw [hm.xeL_eq_ite e]
    by_cases hpair : m.toEdgeMap e = (true, false)
    · simp only [hpair, ↓reduceIte, mul_one, assembledLeftOp, opNorm_piLp_blockDiag_eq_fold_max]
      let u : ↑(leftPart m.toVertexColor m.toEdgeMap) :=
        ⟨Sum.inr ⟨e, congr_arg Prod.fst hpair⟩, by simpa using congr_arg Prod.snd hpair⟩
      simpa [u, subdivNodeBlockOp, norm_subdivNegVerticalOpULift_eq,
        subdivNegBlock_opNorm_eq_sqrt_two (hmDim e)] using
        le_fold_max_of_mem' 0 (fun w : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
          ‖subdivNodeBlockOp Q m.toEdgeMap w.1‖) (Finset.mem_univ u)
    · simp [hpair]

/-- Global minimum attainment of the first MILP: when `∀ e, 0 < mDim e`, there exists a binary
feasible `m` achieving the minimum of `tL` over all feasible `(m', tL')`, equal to
`‖assembledLeftOp Q m‖`. -/
theorem exists_optimal_milp1
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (hmDim : ∀ e, 0 < mDim e) :
    ∃ m : MilpPoint G, IsMilp1Feasible Q m ‖assembledLeftOp Q m‖ ∧
      ∀ (m' : MilpPoint G) (tL' : ℝ), IsMilp1Feasible Q m' tL' →
        ‖assembledLeftOp Q m‖ ≤ tL' := by
  classical
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ
    (fun c' : V → Bool ↦ ‖assembledLeftOp Q (milpPointOfColor G c')‖) hne
  refine ⟨milpPointOfColor G c,
    isMilp1Feasible_assembledLeftOp_opNorm hmDim (milpPointOfColor_isBinaryFeasible G c), ?_⟩
  intro m' tL' hfeas
  have hm'_eq := milpPoint_eq_milpPointOfColor hfeas.1
  calc
    ‖assembledLeftOp Q (milpPointOfColor G c)‖
      ≤ ‖assembledLeftOp Q (milpPointOfColor G m'.toVertexColor)‖ :=
        hc_min m'.toVertexColor (Finset.mem_univ _)
    _ = ‖assembledLeftOp Q m'‖ := by rw [← hm'_eq]
    _ ≤ tL' := assembledLeftOp_opNorm_le_of_isMilp1Feasible hfeas

/-- Every feasible point of the joint MILP satisfies $\|\mathbf{A}\| + \|\mathbf{B}\| +
|\widehat{V}| \le \mathrm{milp2Objective}(m, t^{\mathrm{L}}, t^{\mathrm{R}})$. -/
theorem milp2Objective_ge_opNorms_add_card
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL tR : ℝ} (h : IsMilp2Feasible Q m tL tR) :
    ‖assembledLeftOp Q m‖ + ‖assembledRightOp Q m‖ +
        (Fintype.card (SubdivVertex G m.toEdgeMap) : ℝ) ≤
      milp2Objective m tL tR := by
  have hL := assembledLeftOp_opNorm_le_of_isMilp1Feasible h.1
  have hR := assembledRightOp_opNorm_le_of_isMilp2Feasible h
  have hV := subdivVertex_card_eq_sum h.1.1
  unfold milp2Objective; linarith

/-- When `∀ e, 0 < mDim e`, setting `(tL, tR) := (‖assembledLeftOp Q m‖, ‖assembledRightOp Q m‖)`
is feasible for the joint MILP for every binary feasible `m`. -/
theorem isMilp2Feasible_assembledOpNorms
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    (hmDim : ∀ e, 0 < mDim e) {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    IsMilp2Feasible Q m ‖assembledLeftOp Q m‖ ‖assembledRightOp Q m‖ := by
  refine ⟨isMilp1Feasible_assembledLeftOp_opNorm hmDim hm, norm_nonneg _, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [hm.xR_eq_ite i]
    by_cases hci : m.toVertexColor i = true
    · simp only [hci, ↓reduceIte, mul_one, assembledRightOp, opNorm_piLp_blockDiag_eq_fold_max]
      let u : ↑(rightPart m.toVertexColor m.toEdgeMap) := ⟨Sum.inl i, by simpa using hci⟩
      simpa [u, subdivNodeBlockOp, nodalBlock_opNorm_eq_contribution] using
        le_fold_max_of_mem' 0 (fun w : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
          ‖subdivNodeBlockOp Q m.toEdgeMap w.1‖) (Finset.mem_univ u)
    · simp [hci]
  · rw [hm.xeR_eq_ite e]
    by_cases hpair : m.toEdgeMap e = (true, true)
    · simp only [hpair, ↓reduceIte, mul_one, assembledRightOp, opNorm_piLp_blockDiag_eq_fold_max]
      let u : ↑(rightPart m.toVertexColor m.toEdgeMap) :=
        ⟨Sum.inr ⟨e, congr_arg Prod.fst hpair⟩, by simpa using congr_arg Prod.snd hpair⟩
      simpa [u, subdivNodeBlockOp, norm_subdivNegVerticalOpULift_eq,
        subdivNegBlock_opNorm_eq_sqrt_two (hmDim e)] using
        le_fold_max_of_mem' 0 (fun w : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
          ‖subdivNodeBlockOp Q m.toEdgeMap w.1‖) (Finset.mem_univ u)
    · simp [hpair]

/-- Global minimum attainment of the joint MILP over all feasible `(m', tL', tR')`. -/
theorem exists_optimal_milp2
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (hmDim : ∀ e, 0 < mDim e) :
    ∃ m : MilpPoint G,
      IsMilp2Feasible Q m ‖assembledLeftOp Q m‖ ‖assembledRightOp Q m‖ ∧
      ∀ (m' : MilpPoint G) (tL' tR' : ℝ), IsMilp2Feasible Q m' tL' tR' →
        milp2Objective m ‖assembledLeftOp Q m‖ ‖assembledRightOp Q m‖ ≤
          milp2Objective m' tL' tR' := by
  classical
  let val (c : V → Bool) : ℝ :=
    let m := milpPointOfColor G c
    milp2Objective m ‖assembledLeftOp Q m‖ ‖assembledRightOp Q m‖
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ val hne
  let m := milpPointOfColor G c
  refine ⟨m, isMilp2Feasible_assembledOpNorms hmDim (milpPointOfColor_isBinaryFeasible G c), ?_⟩
  intro m' tL' tR' hfeas
  have hm'_eq := milpPoint_eq_milpPointOfColor hfeas.1.1
  have h1 : val c ≤ val m'.toVertexColor := hc_min m'.toVertexColor (Finset.mem_univ _)
  have h2 : val m'.toVertexColor =
      milp2Objective m' ‖assembledLeftOp Q m'‖ ‖assembledRightOp Q m'‖ := by
    dsimp [val]; rw [← hm'_eq]
  have h3 : milp2Objective m' ‖assembledLeftOp Q m'‖ ‖assembledRightOp Q m'‖ ≤
      milp2Objective m' tL' tR' := by
    have hL := assembledLeftOp_opNorm_le_of_isMilp1Feasible hfeas.1
    have hR := assembledRightOp_opNorm_le_of_isMilp2Feasible hfeas
    unfold milp2Objective; linarith
  exact h1.trans (h2.le.trans h3)

end AssembledOperators

/-! ### Partition Smoothness Gradient Lipschitz Bound -/

section PartitionSmoothness

universe u

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- For binary feasible `m`, the left-partition Lipschitz constant coerced to `ℝ` equals
$\max_{i \in V} L_i x_i^{\mathrm{L}}$. -/
theorem milpLeftLipschitzBound_eq_fold_mul_xL (L : V → ℝ≥0) {m : MilpPoint G}
    (hm : m.IsBinaryFeasible) :
    ((Finset.univ.fold max 0
        (fun i : V ↦ if m.toVertexColor i = false then L i else 0) : ℝ≥0) : ℝ) =
      Finset.univ.fold max 0 (fun i : V ↦ (L i : ℝ) * m.xL i) := by
  have hterm : ∀ i : V,
      ((if m.toVertexColor i = false then L i else 0 : ℝ≥0) : ℝ) = (L i : ℝ) * m.xL i := by
    intro i; rw [hm.xL_eq_ite i]; by_cases hci : m.toVertexColor i = false <;> simp [hci]
  apply le_antisymm
  · have hnn : 0 ≤ Finset.univ.fold max 0 (fun i : V ↦ (L i : ℝ) * m.xL i) :=
      bot_le_fold_max' 0 _ _
    set M : ℝ≥0 := ⟨Finset.univ.fold max 0 (fun i : V ↦ (L i : ℝ) * m.xL i), hnn⟩
    change ((Finset.univ.fold max 0
      (fun i : V ↦ if m.toVertexColor i = false then L i else 0) : ℝ≥0) : ℝ) ≤ (M : ℝ)
    rw [NNReal.coe_le_coe, Finset.fold_max_le]
    refine ⟨bot_le, fun i _ ↦ ?_⟩
    rw [← NNReal.coe_le_coe, hterm i]
    exact le_fold_max_of_mem' 0 (fun j : V ↦ (L j : ℝ) * m.xL j) (Finset.mem_univ i)
  · rw [Finset.fold_max_le]
    refine ⟨NNReal.coe_nonneg _, fun i _ ↦ ?_⟩
    rw [← hterm i, NNReal.coe_le_coe]
    exact le_fold_max_of_mem' 0 (fun j : V ↦ if m.toVertexColor j = false then L j else 0)
      (Finset.mem_univ i)

section SubdivHilbert

variable [Fintype G.edgeSet] {H : V → Type u} {H_edge : G.edgeSet → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ e, NormedAddCommGroup (H_edge e)] [∀ e, InnerProductSpace ℝ (H_edge e)]

/-- Hilbert variable space attached to $w \in \widehat{V}$ ($H_i$ on original vertices and
$H_{\mathrm{edge}}(e)$ on subdivision vertices). -/
abbrev subdivHilbertSpace (H : V → Type u) (H_edge : G.edgeSet → Type u)
    (σ : G.edgeSet → Bool × Bool) : SubdivVertex G σ → Type u
  | Sum.inl i => H i
  | Sum.inr e => H_edge e.1

/-- Local `NormedAddCommGroup` instance on `subdivHilbertSpace`. -/
local instance instNormedAddCommGroupSubdivHilbert (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedAddCommGroup (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Local `InnerProductSpace ℝ` instance on `subdivHilbertSpace`. -/
local instance instInnerProductSpaceSubdivHilbert (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, InnerProductSpace ℝ (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Local `CompleteSpace` instance on `subdivHilbertSpace`. -/
local instance instCompleteSpaceSubdivHilbert
    [∀ i, CompleteSpace (H i)] [∀ e, CompleteSpace (H_edge e)]
    (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, CompleteSpace (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Smooth objective component on $w \in \widehat{V}$, equal to $f_i$ on original nodes and $0$
on auxiliary subdivision nodes. -/
def subdivSmoothTerm (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (σ : G.edgeSet → Bool × Bool) : ∀ w : SubdivVertex G σ, subdivHilbertSpace H H_edge σ w → ℝ
  | Sum.inl i => f i
  | Sum.inr _ => fun _ ↦ 0

/-- Smooth objective $\sum_{w \in \mathrm{L}} f_w(x_w)$ on the left partition `PiLp 2` space. -/
noncomputable def milpLeftSmoothObj (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (m : MilpPoint G) :
    PiLp 2 (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
      subdivHilbertSpace H H_edge m.toEdgeMap u.1) → ℝ :=
  piLpSeparableSum (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
    subdivSmoothTerm H_edge f m.toEdgeMap u.1)

omit [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] in
@[simp]
theorem milpLeftSmoothObj_apply (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (m : MilpPoint G)
    (x : PiLp 2 (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
      subdivHilbertSpace H H_edge m.toEdgeMap u.1)) :
    milpLeftSmoothObj H_edge f m x =
      ∑ u : ↑(leftPart m.toVertexColor m.toEdgeMap),
        subdivSmoothTerm H_edge f m.toEdgeMap u.1 (x.ofLp u) := by
  change piLpSeparableSum (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
      subdivSmoothTerm H_edge f m.toEdgeMap u.1) x = _
  rw [piLpSeparableSum_apply]

/-- `milpLeftSmoothObj` is differentiable whenever each $f_i$ is differentiable. -/
theorem differentiable_milpLeftSmoothObj {f : ∀ i : V, H i → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (m : MilpPoint G) :
    Differentiable ℝ (milpLeftSmoothObj H_edge f m) :=
  differentiable_piLpSeparableSum (fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦ by
    rcases u with ⟨i | e, _⟩
    · exact hf i
    · exact differentiable_const 0)

/-- If each $f_i$ is differentiable with $L_i$-Lipschitz gradient, then the gradient of
`milpLeftSmoothObj` is Lipschitz with constant $\max_{i \in V : c(i) = \mathrm{false}} L_i$. -/
theorem lipschitzWith_gradient_milpLeftSmoothObj
    [∀ i, CompleteSpace (H i)] [∀ e, CompleteSpace (H_edge e)] {f : ∀ i : V, H i → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) {L : V → ℝ≥0}
    (hL : ∀ i, LipschitzWith (L i) (gradient (f i))) (m : MilpPoint G) :
    LipschitzWith
      (Finset.univ.fold max 0 (fun i : V ↦ if m.toVertexColor i = false then L i else 0))
      (gradient (milpLeftSmoothObj H_edge f m)) := by
  let Lsub : ↑(leftPart m.toVertexColor m.toEdgeMap) → ℝ≥0
    | ⟨Sum.inl i, _⟩ => L i
    | ⟨Sum.inr _, _⟩ => 0
  have hLipSub := lipschitzWith_gradient_piLpSeparableSum
    (g := fun u : ↑(leftPart m.toVertexColor m.toEdgeMap) ↦
      subdivSmoothTerm H_edge f m.toEdgeMap u.1)
    (fun u ↦ by
      rcases u with ⟨i | e, _⟩
      · exact hf i
      · exact differentiable_const 0)
    (L := Lsub)
    (fun u ↦ by
      rcases u with ⟨i | e, _⟩
      · exact hL i
      · change LipschitzWith 0 (gradient (fun _ : H_edge e.1 ↦ (0 : ℝ)))
        rw [gradient_fun_const']; exact LipschitzWith.const 0)
  have hfold_eq : Finset.univ.fold max 0 Lsub =
      Finset.univ.fold max 0 (fun i : V ↦ if m.toVertexColor i = false then L i else 0) := by
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨bot_le_fold_max' 0 _ _, fun u _ ↦ ?_⟩
      rcases u with ⟨i | e, hu⟩
      · have hci : m.toVertexColor i = false := by simpa using hu
        simpa [Lsub, hci] using le_fold_max_of_mem' 0
          (fun j : V ↦ if m.toVertexColor j = false then L j else 0) (Finset.mem_univ i)
      · exact bot_le_fold_max' 0 _ _
    · rw [Finset.fold_max_le]
      refine ⟨bot_le_fold_max' 0 _ _, fun i _ ↦ ?_⟩
      by_cases hci : m.toVertexColor i = false
      · simp only [hci, ↓reduceIte]
        let u : ↑(leftPart m.toVertexColor m.toEdgeMap) := ⟨Sum.inl i, by simpa using hci⟩
        simpa [Lsub, u] using le_fold_max_of_mem' 0 Lsub (Finset.mem_univ u)
      · simp [hci]
  rwa [← hfold_eq]

end SubdivHilbert

end PartitionSmoothness

end MilpObjectivesAndOptimality

/-! ### GNN Edge-Mapping Rule, $K_3$ Counterexample, and Opposite-Side Repair -/

section GnnEdgeMapping

/-- Literal edge-decision rule $\sigma_{\mathrm{lit}}(e) = (1, c(i))$ when $c(i) = c(j)$ and
$(0, 0)$ otherwise, placing the subdivision node on the same side as its monochrome endpoints. -/
def gnnEdgeMapLiteral {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (e : G.edgeSet) : Bool × Bool :=
  Sym2.lift ⟨fun i j ↦ if c i = c j then (true, c i) else (false, false), fun i j ↦ by
    by_cases h : c i = c j
    · simp [h]
    · have h' : c j ≠ c i := Ne.symm h
      simp [h, h']⟩ (e : Sym2 V)

/-- Repaired edge-decision rule $\sigma(e) = (1, \neg c(i))$ when $c(i) = c(j)$ and $(0, 0)$
otherwise, placing the subdivision node on the side opposite to its monochrome endpoints. -/
def gnnEdgeMap {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (e : G.edgeSet) : Bool × Bool :=
  Sym2.lift ⟨fun i j ↦ if c i = c j then (true, !c i) else (false, false), fun i j ↦ by
    by_cases h : c i = c j
    · simp [h]
    · have h' : c j ≠ c i := Ne.symm h
      simp [h, h']⟩ (e : Sym2 V)

theorem gnnEdgeMapLiteral_of_eq {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (e : G.edgeSet) {i j : V} (hij : (e : Sym2 V) = s(i, j)) :
    gnnEdgeMapLiteral c e = if c i = c j then (true, c i) else (false, false) := by
  simp [gnnEdgeMapLiteral, hij]

theorem gnnEdgeMap_of_eq {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (e : G.edgeSet) {i j : V} (hij : (e : Sym2 V) = s(i, j)) :
    gnnEdgeMap c e = if c i = c j then (true, !c i) else (false, false) := by
  simp [gnnEdgeMap, hij]

/-- Whenever $G$ has an edge joining two vertices of the same color $c(u) = c(v)$, the literal
same-side rule `gnnEdgeMapLiteral c` fails to make `bipartiteConstructedGraph` bipartite between
`leftPart` and `rightPart`. -/
theorem not_isBipartiteWith_gnnEdgeMapLiteral_of_adj_eq {V : Type*} {G : SimpleGraph V}
    {c : V → Bool} {u v : V} (hadj : G.Adj u v) (hc : c u = c v) :
    ¬ (bipartiteConstructedGraph G (gnnEdgeMapLiteral c)).IsBipartiteWith
        (leftPart c (gnnEdgeMapLiteral c)) (rightPart c (gnnEdgeMapLiteral c)) := by
  intro hBip
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
  have hval : gnnEdgeMapLiteral c e = (true, c u) := by
    rw [gnnEdgeMapLiteral_of_eq c e rfl]; simp [hc]
  have he1 : (gnnEdgeMapLiteral c e).1 = true := congr_arg Prod.fst hval
  have he2 : (gnnEdgeMapLiteral c e).2 = c u := congr_arg Prod.snd hval
  have hadj_sub :
      (bipartiteConstructedGraph G (gnnEdgeMapLiteral c)).Adj (Sum.inl u) (Sum.inr ⟨e, he1⟩) := by
    rw [bipartiteConstructedGraph_adj_inl_inr]; exact Sym2.mem_iff.mpr (Or.inl rfl)
  rcases hBip.mem_of_adj hadj_sub with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · rw [mem_leftPart_iff, subdivSide_inl] at hL
    rw [mem_rightPart_iff, subdivSide_inr, he2, hL] at hR
    exact Bool.false_ne_true hR
  · rw [mem_rightPart_iff, subdivSide_inl] at hR
    rw [mem_leftPart_iff, subdivSide_inr, he2, hR] at hL
    exact Bool.false_ne_true hL.symm

/-- Counterexample on $K_3$ (`SimpleGraph.completeGraph (Fin 3)`): for every vertex assignment
$c : \mathrm{Fin}\,3 \to \mathrm{Bool}$, `gnnEdgeMapLiteral c` fails to produce a bipartition
$(\mathrm{L}, \mathrm{R})$ of `bipartiteConstructedGraph`. -/
theorem not_isBipartiteWith_gnnEdgeMapLiteral_completeGraph_fin3 (c : Fin 3 → Bool) :
    ¬ (bipartiteConstructedGraph (SimpleGraph.completeGraph (Fin 3))
        (gnnEdgeMapLiteral c)).IsBipartiteWith
          (leftPart c (gnnEdgeMapLiteral c)) (rightPart c (gnnEdgeMapLiteral c)) := by
  have hmono : ∃ u v : Fin 3, u ≠ v ∧ c u = c v := by
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  rcases hmono with ⟨u, v, hne, hceq⟩
  exact not_isBipartiteWith_gnnEdgeMapLiteral_of_adj_eq hne hceq

/-- Sharp repair: for every graph $G$ and vertex assignment $c : V \to \mathrm{Bool}$, the
opposite-side rule `gnnEdgeMap c` satisfies `IsEdgeBipartization G c (gnnEdgeMap c)`. -/
theorem isEdgeBipartization_gnnEdgeMap {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    IsEdgeBipartization G c (gnnEdgeMap c) := by
  rw [isEdgeBipartization_def]
  intro e u v he
  rw [gnnEdgeMap_of_eq c e he]
  by_cases hc : c u = c v <;> simp [hc]

/-- For every graph $G$ and vertex assignment $c : V \to \mathrm{Bool}$, `gnnEdgeMap c` makes
`bipartiteConstructedGraph G (gnnEdgeMap c)` bipartite between `leftPart` and `rightPart`. -/
theorem isBipartiteWith_gnnEdgeMap {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    (bipartiteConstructedGraph G (gnnEdgeMap c)).IsBipartiteWith
      (leftPart c (gnnEdgeMap c)) (rightPart c (gnnEdgeMap c)) :=
  isBipartiteWith_of_isEdgeBipartization (isEdgeBipartization_gnnEdgeMap G c)

/-- The repaired GNN edge-mapping rule `gnnEdgeMap c` coincides with the MILP edge decoding
`(milpPointOfColor G c).toEdgeMap`. -/
theorem gnnEdgeMap_eq_toEdgeMap_milpPointOfColor {V : Type*} (G : SimpleGraph V)
    (c : V → Bool) :
    gnnEdgeMap c = (milpPointOfColor G c).toEdgeMap := by
  classical
  funext ⟨s, hs⟩
  refine Sym2.ind (fun u v _ ↦ ?_) s hs
  cases hcu : c u <;> cases hcv : c v <;>
    simp [gnnEdgeMap, MilpPoint.toEdgeMap_def, milpPointOfColor, hcu, hcv]

end GnnEdgeMapping

end Papers.arxiv_2603_19417
