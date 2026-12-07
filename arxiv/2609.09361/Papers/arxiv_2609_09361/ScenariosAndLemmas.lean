module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2609_09361.KKTAndSaddle

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.Matrix.TridiagonalPosDef
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Differentiability

/-!
# Convergence Scenarios, Forward-Pass Optimality, and Appendix Analytical Lemmas

Formalizes full-column-rank matrix coercivity, Scenarios 1–3 (Section 4 `\ref{scn:convex_rank}`,
`\ref{scn:str_convex}` and Section 4.2 `\ref{ass:Lipschitz}`), node-to-level sufficiency criteria,
existence and uniqueness of solutions under Scenario 2, forward-pass generalized first-order
conditions (`\eqref{thm:prf_KKTyk1}`–`\eqref{thm:prf_KKTyk3}`), and Appendix Lemmas
`\ref{lem:convex}`, `\ref{lem:strong_convexity}`, and `\ref{lem:convex_lip}` from
`arXiv:2609.09361v2`.

## Main declarations

- **Full-column-rank coercivity**:
  `HierOptProblem.hasFullRowRank_transpose_iff_toEuclideanLin_injective`,
  `HierOptProblem.exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose`.
- **Scenarios 1–3 & uniqueness/existence**: `HierOptProblem.IsScenario1`,
  `HierOptProblem.IsScenario2`, `HierOptProblem.IsScenario3`,
  `HierOptProblem.hasGradientAt_levelCost`, `HierOptProblem.isScenario2_of_node`,
  `HierOptProblem.isScenario3_of_node`, `HierOptProblem.unique_optimal_of_isScenario2`,
  `HierOptProblem.primal_eq_of_isKKTPoint_of_isScenario2`,
  `HierOptProblem.exists_isOptimal_and_isKKTPoint_of_isScenario2`.
- **Forward-step optimality & Appendix lemmas**: `HierOptProblem.forwardDelta`,
  `HierOptProblem.forwardDeltaAdjointTerm`, `HierOptProblem.forwardStep_subdifferential`,
  `HierOptProblem.forwardStep_subdifferential_explicit`,
  `HierOptProblem.forwardStep_gradient_of_isScenario2`,
  `HierOptProblem.isKKTPoint_gradient_of_isScenario2`, `HierOptProblem.lemma_convex`,
  `HierOptProblem.two_mul_norm_sq_le_inner_grad_sub`, `HierOptProblem.lemma_strong_convexity`,
  `HierOptProblem.lemma_convex_lip`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2609.09361v2`):
- Section `\ref{sec:convergence}` (`\ref{scn:convex_rank}`, `\ref{scn:str_convex}`) and Section 4.2
  (`main.tex:719-729`, `\ref{ass:Lipschitz}`): `IsScenario1`, `IsScenario2`, `IsScenario3`.
- Appendix `\ref{apdx:thm1_prf}` (`\ref{lem:convex}`,
  `\eqref{thm:prf_KKTyk1}`–`\eqref{thm:prf_KKTyk3}`):
  `lemma_convex`, `forwardDelta`, `forwardStep_subdifferential`,
  `forwardStep_subdifferential_explicit`.
- Appendix `\ref{apdx:thm2_prf}` (uniqueness & existence): `unique_optimal_of_isScenario2`,
  `exists_isOptimal_and_isKKTPoint_of_isScenario2`.
- Appendix `\ref{apdx:thm3_prf}` (`\ref{lem:strong_convexity}`, `\ref{lem:convex_lip}`):
  `lemma_strong_convexity`, `lemma_convex_lip`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

/-! ### 1. Full-Column-Rank Helpers and Scenarios 1–3 (Section 4) -/

section Scenarios

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root)

/-- Full column rank (`Mᵀ.HasFullRowRank`) is equivalent to injectivity of `M.toEuclideanLin`. -/
theorem hasFullRowRank_transpose_iff_toEuclideanLin_injective {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    Mᵀ.HasFullRowRank ↔ Function.Injective M.toEuclideanLin := by
  classical
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Matrix.transpose_transpose]
  constructor
  · intro hinj x₁ x₂ h
    ext i
    have hmul : M *ᵥ x₁.ofLp = M *ᵥ x₂.ofLp := by
      ext j; exact congrFun (congrArg WithLp.ofLp h) j
    exact congrFun (hinj hmul) i
  · intro hinj x₁ x₂ h
    have heq := hinj (show M.toEuclideanLin (WithLp.toLp 2 x₁) =
        M.toEuclideanLin (WithLp.toLp 2 x₂) from by ext j; exact congrFun h j)
    ext i; exact congrFun (congrArg WithLp.ofLp heq) i

/-- Quantitative coercivity bound for any full-column-rank matrix `M` (`Mᵀ.HasFullRowRank`):
there exists `c > 0` such that `c * ‖x‖ ≤ ‖M.toEuclideanLin x‖` for all `x`. -/
theorem exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hM : Mᵀ.HasFullRowRank) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := by
  classical
  by_cases hne : Nonempty n
  · have hpos : (Mᵀ * M).PosDef := by
      simpa only [Matrix.transpose_transpose] using hM.posDef_mul_transpose
    have hsem : (Mᵀ * M).PosSemidef := hpos.posSemidef
    let idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hlam : 0 < hsem.isHermitian.eigenvalues₀ idx :=
      Matrix.eigenvalues₀_pos_of_posDef hpos idx
    refine ⟨Real.sqrt (hsem.isHermitian.eigenvalues₀ idx), Real.sqrt_pos.mpr hlam, fun x ↦ ?_⟩
    exact Matrix.sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin hsem x
  · rw [not_nonempty_iff] at hne
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]

/-- **Scenario 1 (`\ref{scn:convex_rank}`, `main.tex:649-652`)**: `A_1` and `B_1, ..., B_{D-1}` all
have full column rank (`totalObj` and each `levelCost d` are already finite-valued convex). -/
def IsScenario1 [DecidableEq V] [Nontrivial V] (P : HierOptProblem V G hG root) : Prop :=
  (P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.HasFullRowRank ∧
    ∀ k : Fin (treeDepth G root - 1), (P.levelMatrixB k)ᵀ.HasFullRowRank

/-- Definitional unfolding of `IsScenario1`. -/
theorem isScenario1_def [DecidableEq V] [Nontrivial V] (P : HierOptProblem V G hG root) :
    P.IsScenario1 ↔
      (P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.HasFullRowRank ∧
        ∀ k : Fin (treeDepth G root - 1), (P.levelMatrixB k)ᵀ.HasFullRowRank := by
  unfold IsScenario1; rfl

/-- **Scenario 2 (`\ref{scn:str_convex}`, `main.tex:654-660`)**: each `f_d` is differentiable and
strongly convex with modulus `α d > 0` in the paper's convention
`f_d(z) - f_d(z') ≥ ⟪∇f_d(z'), z - z'⟫ + α d ‖z - z'‖^2` (`StrongConvexOn Set.univ (2 * α d)`). -/
def IsScenario2 (P : HierOptProblem V G hG root) (α : Fin (treeDepth G root) → ℝ) : Prop :=
  ∀ d : Fin (treeDepth G root),
    0 < α d ∧ Differentiable ℝ (P.levelCost d) ∧ StrongConvexOn Set.univ (2 * α d) (P.levelCost d)

/-- Definitional unfolding of `IsScenario2`. -/
theorem isScenario2_def (P : HierOptProblem V G hG root) (α : Fin (treeDepth G root) → ℝ) :
    P.IsScenario2 α ↔
      ∀ d : Fin (treeDepth G root),
        0 < α d ∧ Differentiable ℝ (P.levelCost d) ∧
          StrongConvexOn Set.univ (2 * α d) (P.levelCost d) := by
  unfold IsScenario2; rfl

/-- **Scenario 3 (`\ref{ass:Lipschitz}`, `main.tex:724-729`)**: `‖B_d‖_2 ≠ 0` for all `d`,
Scenario 2 holds, and `∇f_2, ..., ∇f_D` are Lipschitz continuous with constants `l_d > 0`. -/
def IsScenario3 [DecidableEq V] (P : HierOptProblem V G hG root)
    (α l : Fin (treeDepth G root) → ℝ) : Prop :=
  P.IsScenario2 α ∧
    (∀ k : Fin (treeDepth G root - 1),
      ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ≠ 0) ∧
    ∀ d : Fin (treeDepth G root), 0 < d.1 →
      0 < l d ∧
        ∀ u v : LevelSpace P.nodeDim G root d,
          ‖gradient (P.levelCost d) u - gradient (P.levelCost d) v‖ ≤ l d * ‖u - v‖

/-- Definitional unfolding of `IsScenario3`. -/
theorem isScenario3_def [DecidableEq V] (P : HierOptProblem V G hG root)
    (α l : Fin (treeDepth G root) → ℝ) :
    P.IsScenario3 α l ↔
      P.IsScenario2 α ∧
        (∀ k : Fin (treeDepth G root - 1),
          ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ≠ 0) ∧
        ∀ d : Fin (treeDepth G root), 0 < d.1 →
          0 < l d ∧
            ∀ u v : LevelSpace P.nodeDim G root d,
              ‖gradient (P.levelCost d) u - gradient (P.levelCost d) v‖ ≤ l d * ‖u - v‖ := by
  unfold IsScenario3; rfl

private lemma inner_nodeInj_left {d : Fin (treeDepth G root)} (v : LevelVertex G root d)
    (g : EuclideanSpace ℝ (Fin (P.nodeDim v.1))) (h : LevelSpace P.nodeDim G root d) :
    ⟪nodeInj P.nodeDim G root v g, h⟫_ℝ = ⟪g, nodeProj P.nodeDim G root v h⟫_ℝ := by
  classical
  rw [inner_levelSpace_eq_sum]
  rw [Finset.sum_eq_single v]
  · rw [nodeProj_nodeInj_self]
  · intro v' _ hv'; rw [nodeProj_nodeInj_of_ne P.nodeDim G root hv' g, inner_zero_left]
  · intro hv; exact absurd (Finset.mem_univ v) hv

private lemma norm_sq_sum_nodeInj (d : Fin (treeDepth G root))
    (g : ∀ v : LevelVertex G root d, EuclideanSpace ℝ (Fin (P.nodeDim v.1))) :
    ‖∑ v : LevelVertex G root d, nodeInj P.nodeDim G root v (g v)‖ ^ 2 =
      ∑ v : LevelVertex G root d, ‖g v‖ ^ 2 := by
  classical
  rw [norm_sq_levelSpace_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single v]
  · rw [nodeProj_nodeInj_self]
  · intro v' _ hv'; exact nodeProj_nodeInj_of_ne P.nodeDim G root hv'.symm (g v')
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Exact Fréchet derivative and gradient decomposition of `P.levelCost d` from node-level
differentiability. -/
theorem hasGradientAt_levelCost (d : Fin (treeDepth G root))
    (hdiff : ∀ v : LevelVertex G root d, Differentiable ℝ (P.cost v.1))
    (x : LevelSpace P.nodeDim G root d) :
    HasGradientAt (P.levelCost d)
      (∑ v : LevelVertex G root d,
        nodeInj P.nodeDim G root v (gradient (P.cost v.1) (nodeProj P.nodeDim G root v x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (P.levelCost d)
      (∑ v : LevelVertex G root d,
        (innerSL ℝ (gradient (P.cost v.1) (nodeProj P.nodeDim G root v x))).comp
          (nodeProj P.nodeDim G root v)) x := by
    have hp : P.levelCost d =
        ∑ v : LevelVertex G root d,
          (fun z : LevelSpace P.nodeDim G root d ↦
            P.cost v.1 (nodeProj P.nodeDim G root v z)) :=
      funext fun z ↦ (P.levelCost_def d z).trans
        (Finset.sum_apply z Finset.univ
          (fun v : LevelVertex G root d ↦
            fun z : LevelSpace P.nodeDim G root d ↦
              P.cost v.1 (nodeProj P.nodeDim G root v z))).symm
    rw [hp]
    refine HasFDerivAt.sum fun v _ ↦ ?_
    have hgv := (hdiff v (nodeProj P.nodeDim G root v x)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgv
    exact hgv.comp x (nodeProj P.nodeDim G root v).hasFDerivAt
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  change (∑ v : LevelVertex G root d,
      ⟪gradient (P.cost v.1) (nodeProj P.nodeDim G root v x),
        nodeProj P.nodeDim G root v h⟫_ℝ) =
    ⟪∑ v : LevelVertex G root d,
        nodeInj P.nodeDim G root v
          (gradient (P.cost v.1) (nodeProj P.nodeDim G root v x)), h⟫_ℝ
  rw [sum_inner]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact (inner_nodeInj_left P v _ h).symm

/-- Node-to-level sufficiency for Scenario 2 (`\ref{scn:str_convex}`). -/
theorem isScenario2_of_node (αNode : V → ℝ) (α : Fin (treeDepth G root) → ℝ)
    (hα_pos : ∀ d : Fin (treeDepth G root), 0 < α d)
    (hα_le : ∀ (d : Fin (treeDepth G root)) (v : LevelVertex G root d), α d ≤ αNode v.1)
    (hdiff : ∀ v : V, Differentiable ℝ (P.cost v))
    (hstr : ∀ v : V, StrongConvexOn Set.univ (2 * αNode v) (P.cost v)) :
    P.IsScenario2 α := by
  intro d
  refine ⟨hα_pos d, ?_, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · exact fun x ↦ (P.hasGradientAt_levelCost d (fun v ↦ hdiff v.1) x).differentiableAt
  · simp only [P.levelCost_def, smul_eq_mul, Finset.mul_sum]
    have hsum_norm : a * b * (2 * α d / 2 * ‖x - y‖ ^ 2) =
        ∑ v : LevelVertex G root d,
          a * b * (2 * α d / 2 * ‖nodeProj P.nodeDim G root v x -
            nodeProj P.nodeDim G root v y‖ ^ 2) := by
      have hn : ‖x - y‖ ^ 2 = ∑ v : LevelVertex G root d,
          ‖nodeProj P.nodeDim G root v x - nodeProj P.nodeDim G root v y‖ ^ 2 := by
        simpa only [map_sub] using norm_sq_levelSpace_eq_sum P.nodeDim G root d (x - y)
      rw [hn, Finset.mul_sum, Finset.mul_sum]
    change ∑ v : LevelVertex G root d, P.cost v.1 (nodeProj P.nodeDim G root v (a • x + b • y)) ≤
      (∑ v : LevelVertex G root d, a * P.cost v.1 (nodeProj P.nodeDim G root v x)) +
      (∑ v : LevelVertex G root d, b * P.cost v.1 (nodeProj P.nodeDim G root v y)) -
      a * b * (2 * α d / 2 * ‖x - y‖ ^ 2)
    rw [hsum_norm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hv := (hstr v.1).2 (Set.mem_univ (nodeProj P.nodeDim G root v x))
      (Set.mem_univ (nodeProj P.nodeDim G root v y)) ha hb hab
    change P.cost v.1 (a • nodeProj P.nodeDim G root v x + b • nodeProj P.nodeDim G root v y) ≤
      a * P.cost v.1 (nodeProj P.nodeDim G root v x) +
      b * P.cost v.1 (nodeProj P.nodeDim G root v y) -
      a * b * (2 * αNode v.1 / 2 * ‖nodeProj P.nodeDim G root v x -
        nodeProj P.nodeDim G root v y‖ ^ 2) at hv
    simp only [map_add, map_smul]
    have hcoeff : 0 ≤ (αNode v.1 - α d) * a * b *
        ‖nodeProj P.nodeDim G root v x - nodeProj P.nodeDim G root v y‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα_le d v)) ha) hb) (sq_nonneg _)
    linarith

/-- Node-to-level sufficiency for Scenario 3 (`\ref{ass:Lipschitz}`). -/
theorem isScenario3_of_node [DecidableEq V] (αNode lNode : V → ℝ)
    (α l : Fin (treeDepth G root) → ℝ)
    (hα_pos : ∀ d : Fin (treeDepth G root), 0 < α d)
    (hα_le : ∀ (d : Fin (treeDepth G root)) (v : LevelVertex G root d), α d ≤ αNode v.1)
    (hl_pos : ∀ d : Fin (treeDepth G root), 0 < d.1 → 0 < l d)
    (hl_le : ∀ (d : Fin (treeDepth G root)) (v : LevelVertex G root d), 0 < d.1 → lNode v.1 ≤ l d)
    (hdiff : ∀ v : V, Differentiable ℝ (P.cost v))
    (hstr : ∀ v : V, StrongConvexOn Set.univ (2 * αNode v) (P.cost v))
    (hlip : ∀ (d : Fin (treeDepth G root)) (v : LevelVertex G root d), 0 < d.1 →
      ∀ u w : EuclideanSpace ℝ (Fin (P.nodeDim v.1)),
        ‖gradient (P.cost v.1) u - gradient (P.cost v.1) w‖ ≤ lNode v.1 * ‖u - w‖)
    (hBnz : ∀ k : Fin (treeDepth G root - 1),
      ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ≠ 0) :
    P.IsScenario3 α l := by
  refine ⟨P.isScenario2_of_node αNode α hα_pos hα_le hdiff hstr, hBnz, fun d hd ↦ ?_⟩
  refine ⟨hl_pos d hd, fun u v ↦ ?_⟩
  have hgu := (P.hasGradientAt_levelCost d (fun w ↦ hdiff w.1) u).gradient
  have hgv := (P.hasGradientAt_levelCost d (fun w ↦ hdiff w.1) v).gradient
  rw [hgu, hgv, ← Finset.sum_sub_distrib]
  have hsub : (∑ w : LevelVertex G root d,
        (nodeInj P.nodeDim G root w (gradient (P.cost w.1) (nodeProj P.nodeDim G root w u)) -
          nodeInj P.nodeDim G root w (gradient (P.cost w.1) (nodeProj P.nodeDim G root w v)))) =
      ∑ w : LevelVertex G root d, nodeInj P.nodeDim G root w
        (gradient (P.cost w.1) (nodeProj P.nodeDim G root w u) -
          gradient (P.cost w.1) (nodeProj P.nodeDim G root w v)) := by
    refine Finset.sum_congr rfl fun w _ ↦ (map_sub _ _ _).symm
  rw [hsub]
  have hsq : ‖∑ w : LevelVertex G root d, nodeInj P.nodeDim G root w
        (gradient (P.cost w.1) (nodeProj P.nodeDim G root w u) -
          gradient (P.cost w.1) (nodeProj P.nodeDim G root w v))‖ ^ 2 ≤
      (l d * ‖u - v‖) ^ 2 := by
    rw [norm_sq_sum_nodeInj P, mul_pow, norm_sq_levelSpace_eq_sum P.nodeDim G root d (u - v),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hw := (hlip d w hd (nodeProj P.nodeDim G root w u) (nodeProj P.nodeDim G root w v)).trans
      (mul_le_mul_of_nonneg_right (hl_le d w hd) (norm_nonneg _))
    rw [← map_sub] at hw
    have hnn : 0 ≤ l d * ‖nodeProj P.nodeDim G root w (u - v)‖ :=
      mul_nonneg (hl_pos d hd).le (norm_nonneg _)
    nlinarith [norm_nonneg (gradient (P.cost w.1) (nodeProj P.nodeDim G root w u) -
      gradient (P.cost w.1) (nodeProj P.nodeDim G root w v))]
  have hnn : 0 ≤ l d * ‖u - v‖ := mul_nonneg (hl_pos d hd).le (norm_nonneg _)
  exact le_of_sq_le_sq hsq hnn

section UniqueAndExists

variable [DecidableEq V]

/-- Uniqueness of optimal primal solutions under Scenario 2 (`\ref{scn:str_convex}`). -/
theorem unique_optimal_of_isScenario2 {α : Fin (treeDepth G root) → ℝ} (hS2 : P.IsScenario2 α)
    {x₁ x₂ : P.PrimalVec} (h₁ : P.IsOptimal x₁) (h₂ : P.IsOptimal x₂) :
    x₁ = x₂ := by
  obtain ⟨hfeas₁, hmin₁⟩ := (P.isOptimal_def x₁).mp h₁
  obtain ⟨hfeas₂, hmin₂⟩ := (P.isOptimal_def x₂).mp h₂
  by_contra hne
  have hne_d : ∃ d : Fin (treeDepth G root), x₁ d ≠ x₂ d := by
    by_contra all_eq
    exact hne (funext fun d ↦ Decidable.byContradiction fun hd ↦ all_eq ⟨d, hd⟩)
  obtain ⟨d₀, hd₀⟩ := hne_d
  let xmid : P.PrimalVec := fun d ↦ (1 / 2 : ℝ) • x₁ d + (1 / 2 : ℝ) • x₂ d
  have hfeas_mid : P.IsLevelFeasible xmid :=
    P.convex_isLevelFeasible hfeas₁ hfeas₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hstrict : P.totalObj xmid < (1 / 2 : ℝ) * P.totalObj x₁ + (1 / 2 : ℝ) * P.totalObj x₂ := by
    simp only [P.totalObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun d _ ↦ ?_) ⟨d₀, Finset.mem_univ d₀, ?_⟩
    · have hc := (hS2 d).2.2.2 (Set.mem_univ (x₁ d)) (Set.mem_univ (x₂ d))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change P.levelCost d (xmid d) ≤ (1 / 2 : ℝ) * P.levelCost d (x₁ d) +
        (1 / 2 : ℝ) * P.levelCost d (x₂ d) -
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * α d / 2 * ‖x₁ d - x₂ d‖ ^ 2) at hc
      have hsub : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * α d / 2 * ‖x₁ d - x₂ d‖ ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (hS2 d).1.le)
          zero_le_two) (sq_nonneg _))
      linarith
    · have hc := (hS2 d₀).2.2.2 (Set.mem_univ (x₁ d₀)) (Set.mem_univ (x₂ d₀))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change P.levelCost d₀ (xmid d₀) ≤ (1 / 2 : ℝ) * P.levelCost d₀ (x₁ d₀) +
        (1 / 2 : ℝ) * P.levelCost d₀ (x₂ d₀) -
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * α d₀ / 2 * ‖x₁ d₀ - x₂ d₀‖ ^ 2) at hc
      have hpos : 0 < (1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * α d₀ / 2 * ‖x₁ d₀ - x₂ d₀‖ ^ 2) :=
        mul_pos (by norm_num) (mul_pos (div_pos (mul_pos two_pos (hS2 d₀).1) two_pos)
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd₀))))
      linarith
  have hle1 : P.totalObj x₁ ≤ P.totalObj xmid := hmin₁ xmid hfeas_mid
  have hle2 : P.totalObj x₂ ≤ P.totalObj xmid := hmin₂ xmid hfeas_mid
  linarith

/-- Any two KKT points under Scenario 2 share the same primal component `xStar`. -/
theorem primal_eq_of_isKKTPoint_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {x₁ x₂ : P.PrimalVec} {y₁ y₂ : P.DualVec}
    (h₁ : P.IsKKTPoint x₁ y₁) (h₂ : P.IsKKTPoint x₂ y₂) :
    x₁ = x₂ :=
  P.unique_optimal_of_isScenario2 hS2 (P.isOptimal_of_isKKTPoint h₁) (P.isOptimal_of_isKKTPoint h₂)

/-- Existence and uniqueness of optimal primal solutions and existence of KKT multipliers under
Scenario 2 plus feasibility (`appendix.tex:434-437`). -/
theorem exists_isOptimal_and_isKKTPoint_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) (hfeas : ∃ x₀ : P.PrimalVec, P.IsLevelFeasible x₀) :
    ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧
      (∀ x' : P.PrimalVec, P.IsOptimal x' → x' = xStar) ∧
      ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have : Nonempty (Fin (treeDepth G root)) := ⟨⟨0, one_le_treeDepth G root⟩⟩
  let αmin : ℝ := (Finset.univ : Finset (Fin (treeDepth G root))).inf' Finset.univ_nonempty α
  have hαmin_pos : 0 < αmin := by
    rw [Finset.lt_inf'_iff]; exact fun d _ ↦ (hS2 d).1
  have hαmin_le : ∀ d : Fin (treeDepth G root), αmin ≤ α d := fun d ↦
    Finset.inf'_le α (Finset.mem_univ d)
  have hstr_tot : StrongConvexOn Set.univ (2 * αmin)
      (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [P.totalObj_def, smul_eq_mul, Finset.mul_sum]
    have hn : ‖x - y‖ ^ 2 = ∑ d : Fin (treeDepth G root), ‖x d - y d‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, PiLp.sub_apply]
    have hnorm_sum : a * b * (2 * αmin / 2 * ‖x - y‖ ^ 2) =
        ∑ d : Fin (treeDepth G root), a * b * (2 * αmin / 2 * ‖x d - y d‖ ^ 2) := by
      rw [hn, Finset.mul_sum, Finset.mul_sum]
    change ∑ d : Fin (treeDepth G root), P.levelCost d ((a • x + b • y).ofLp d) ≤
      (∑ d : Fin (treeDepth G root), a * P.levelCost d (x d)) +
      (∑ d : Fin (treeDepth G root), b * P.levelCost d (y d)) -
      a * b * (2 * αmin / 2 * ‖x - y‖ ^ 2)
    rw [hnorm_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hd := (hS2 d).2.2.2 (Set.mem_univ (x d)) (Set.mem_univ (y d)) ha hb hab
    change P.levelCost d (a • x d + b • y d) ≤
      a * P.levelCost d (x d) + b * P.levelCost d (y d) -
      a * b * (2 * α d / 2 * ‖x d - y d‖ ^ 2) at hd
    have hrem : 0 ≤ (α d - αmin) * a * b * ‖x d - y d‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hαmin_le d)) ha) hb) (sq_nonneg _)
    change P.levelCost d (a • x d + b • y d) ≤ _
    linarith
  have hdiff_tot : Differentiable ℝ (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) := by
    intro z
    have hsum : HasFDerivAt (fun w : P.StackedPrimalVec ↦ P.totalObj w.ofLp)
        (∑ d : Fin (treeDepth G root),
          (fderiv ℝ (P.levelCost d) (z d)).comp (PiLp.proj 2
            (fun d' : Fin (treeDepth G root) ↦ LevelSpace P.nodeDim G root d') d)) z := by
      have hp : (fun w : P.StackedPrimalVec ↦ P.totalObj w.ofLp) =
          ∑ d : Fin (treeDepth G root),
            (fun w : P.StackedPrimalVec ↦ P.levelCost d (w.ofLp d)) :=
        funext fun w ↦ (P.totalObj_def w.ofLp).trans
          (Finset.sum_apply w Finset.univ
            (fun d : Fin (treeDepth G root) ↦
              fun w : P.StackedPrimalVec ↦ P.levelCost d (w.ofLp d))).symm
      rw [hp]
      refine HasFDerivAt.sum fun d _ ↦ ?_
      have hd := ((hS2 d).2.1 (z d)).hasFDerivAt
      exact hd.comp z (PiLp.proj 2
        (fun d' : Fin (treeDepth G root) ↦ LevelSpace P.nodeDim G root d') d).hasFDerivAt
    exact hsum.differentiableAt
  let z₀ : P.StackedPrimalVec := P.toStackedPrimal x₀
  let g₀ : P.StackedPrimalVec := gradient (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) z₀
  have hg₀ : HasFDerivAt (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) (innerSL ℝ g₀) z₀ :=
    hasGradientAt_iff_hasFDerivAt.mp (hdiff_tot z₀).hasGradientAt
  let R : ℝ := ‖g₀‖ / αmin + 1
  have hR_pos : 0 < R := by positivity
  let S : Set P.StackedPrimalVec := {z | P.IsLevelFeasible z.ofLp}
  let K : Set P.StackedPrimalVec := S ∩ Metric.closedBall z₀ R
  have hS_closed : IsClosed S := by
    have hpre : S = P.stackedConstraintLin ⁻¹' {P.toStackedDual P.levelVectorC} := by
      ext z; exact P.isLevelFeasible_iff_stackedConstraintLin
    rw [hpre]
    exact isClosed_singleton.preimage
      (P.stackedConstraintLin.toContinuousLinearMap.continuous)
  have hK_compact : IsCompact K := (isCompact_closedBall z₀ R).inter_left hS_closed
  have hK_ne : K.Nonempty := ⟨z₀, hx₀, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨zStar, hzK, hzMin⟩ :=
    hK_compact.exists_isMinOn hK_ne P.continuous_totalObj_stacked.continuousOn
  have hopt : P.IsOptimal zStar.ofLp := by
    rw [P.isOptimal_def]
    refine ⟨hzK.1, fun x hx ↦ ?_⟩
    let z : P.StackedPrimalVec := P.toStackedPrimal x
    by_cases hball : z ∈ Metric.closedBall z₀ R
    · exact hzMin ⟨hx, hball⟩
    · have hnorm_gt : R < ‖z - z₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hball; exact hball
      have hlower := hstr_tot.add_inner_add_half_le_of_hasFDerivAt hg₀ z
      have hcs : -‖g₀‖ * ‖z - z₀‖ ≤ ⟪g₀, z - z₀⟫_ℝ := by
        linarith [abs_le.mp (abs_real_inner_le_norm g₀ (z - z₀))]
      have halg : ‖z - z₀‖ * (αmin * ‖z - z₀‖ - ‖g₀‖) > 0 := by
        have hpos1 : 0 < ‖z - z₀‖ := hR_pos.trans hnorm_gt
        have hpos2 : 0 < αmin * ‖z - z₀‖ - ‖g₀‖ := by
          have : ‖g₀‖ / αmin < ‖z - z₀‖ := by linarith
          have := (div_lt_iff₀ hαmin_pos).mp this
          linarith
        exact mul_pos hpos1 hpos2
      have hle_z₀ : P.totalObj z₀.ofLp ≤ P.totalObj z.ofLp := by
        nlinarith [show (2 * αmin) / 2 = αmin by ring]
      exact (hzMin ⟨hx₀, Metric.mem_closedBall_self hR_pos.le⟩).trans hle_z₀
  obtain ⟨yStar, hyStar⟩ := P.exists_dual_isKKTPoint_of_isOptimal hopt
  exact ⟨zStar.ofLp, hopt, fun x' hx' ↦ P.unique_optimal_of_isScenario2 hS2 hx' hopt,
    ⟨yStar, hyStar⟩⟩

end UniqueAndExists

end Scenarios

/-! ### 2. Forward-Step Optimality and Appendix Lemmas -/

section FirstOrderAndLemmas

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root) [DecidableEq V]

/-- Primal difference vector `\delta_d^{k+1} = ρ B_d (x_{d+1}^{k+1} - x_{d+1}^k)`
(`\eqref{eq:conv-proof:res}`, `appendix.tex:159`). -/
noncomputable def forwardDelta (ρ : ℝ) (x xNext : P.PrimalVec)
    (k : Fin (treeDepth G root - 1)) : LayerDualSpace root P.edgeDim k :=
  ρ • (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)

@[simp]
theorem forwardDelta_def (ρ : ℝ) (x xNext : P.PrimalVec) (k : Fin (treeDepth G root - 1)) :
    P.forwardDelta ρ x xNext k =
      ρ • (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ) := by
  unfold forwardDelta; rfl

/-- Adjoint contribution `A_dᵀ δ_d^{k+1}` at level `d` (`0` at deepest level `D - 1`). -/
noncomputable def forwardDeltaAdjointTerm (ρ : ℝ) (x xNext : P.PrimalVec)
    (d : Fin (treeDepth G root)) : LevelSpace P.nodeDim G root d :=
  if h₁ : d.1 + 1 < treeDepth G root then
    let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    P.castLevelVec (castSucc_eq_of_lt h₁)
      ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁))
  else 0

/-- At deepest level `D - 1`, `forwardDeltaAdjointTerm` vanishes. -/
theorem forwardDeltaAdjointTerm_last (ρ : ℝ) (x xNext : P.PrimalVec) :
    P.forwardDeltaAdjointTerm ρ x xNext
        ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ = 0 := by
  have h1 := one_le_treeDepth G root
  have hnot : ¬ ((treeDepth G root - 1) + 1 < treeDepth G root) := by omega
  unfold forwardDeltaAdjointTerm
  simp only [hnot, ↓reduceDIte]

/-- At any level `d` with `d.1 + 1 < treeDepth G root`, `forwardDeltaAdjointTerm` equals
`A_dᵀ δ_d^{k+1}`. -/
theorem forwardDeltaAdjointTerm_of_lt (ρ : ℝ) (x xNext : P.PrimalVec)
    {d : Fin (treeDepth G root)} (h₁ : d.1 + 1 < treeDepth G root) :
    P.forwardDeltaAdjointTerm ρ x xNext d =
      P.castLevelVec (castSucc_eq_of_lt h₁)
        ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
          (P.forwardDelta ρ x xNext ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) := by
  unfold forwardDeltaAdjointTerm
  simp only [h₁, ↓reduceDIte]

/-- **Forward-step generalized first-order optimality**
(`\eqref{thm:prf_KKTyk1}`–`\eqref{thm:prf_KKTyk3}`, `appendix.tex:174-205`): after the forward pass
`\eqref{eq:forward}` and backward dual update `\eqref{eq:backward}`, at every level `d`:
`-(dualAdjointTerm yNext d - forwardDeltaAdjointTerm ρ x xNext d) ∈ ∂f_d(xNext d)`. -/
theorem forwardStep_subdifferential {ρ : ℝ} {x xNext : P.PrimalVec} {y : P.DualVec}
    (hf : P.IsForwardStep ρ x xNext y) (d : Fin (treeDepth G root)) :
    -(P.dualAdjointTerm (P.backwardDualUpdate ρ xNext y) d -
        P.forwardDeltaAdjointTerm ρ x xNext d) ∈
      TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
        (fun z ↦ (P.levelCost d z : EReal)) (xNext d) := by
  let yNext := P.backwardDualUpdate ρ xNext y
  let pref := P.forwardPrefix x xNext d
  let φ : LevelSpace P.nodeDim G root d → ℝ := fun z ↦
    ∑ k : Fin (treeDepth G root - 1),
      (⟪y k, P.layerResidual k (Function.update pref d z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update pref d z)‖ ^ 2)
  have hmin_d : ∀ z : LevelSpace P.nodeDim G root d,
      P.levelCost d (xNext d) + φ (xNext d) ≤ P.levelCost d z + φ z := by
    intro z
    have hstep := (P.isForwardStep_def ρ x xNext y).mp hf d z
    rw [P.augLagrangian_def, P.augLagrangian_def] at hstep
    have hobj_sub : P.totalObj (Function.update pref d z) -
        P.totalObj (Function.update pref d (xNext d)) =
        P.levelCost d z - P.levelCost d (xNext d) := by
      rw [P.totalObj_def, P.totalObj_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single d]
      · simp
      · intro d' _ hd'; rw [Function.update_of_ne hd', Function.update_of_ne hd', sub_self]
      · intro h; exact absurd (Finset.mem_univ d) h
    dsimp only [φ]; linarith
  have hφ0 := P.hasFDerivAt_lagrangian_update ρ pref y d (xNext d)
  let yEff : P.DualVec := fun k ↦ y k + ρ • P.layerResidual k (Function.update pref d (xNext d))
  have hdual_eq : P.dualAdjointTerm yEff d =
      P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d := by
    have hk₁ : ∀ (h₁ : d.1 + 1 < treeDepth G root),
        yEff ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩ =
          yNext ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩ -
            P.forwardDelta ρ x xNext ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩ := by
      intro h₁
      let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      have hcast : k₁.castSucc = d := castSucc_eq_of_lt h₁
      have hne : k₁.succ ≠ d := fun heq ↦ by have := congrArg Fin.val heq; simp [k₁] at this
      have hs_ge : d.1 ≤ k₁.succ.1 := by simp [k₁]
      have hup1 : Function.update pref d (xNext d) k₁.castSucc = xNext k₁.castSucc := by
        have hself : Function.update pref d (xNext d) d = xNext d :=
          Function.update_self d (xNext d) pref
        exact hcast.symm ▸ hself
      have hup2 : Function.update pref d (xNext d) k₁.succ = x k₁.succ :=
        (Function.update_of_ne hne (xNext d) pref).trans
          (P.forwardPrefix_ge x xNext d k₁.succ hs_ge)
      have hres_diff : P.layerResidual k₁ (Function.update pref d (xNext d)) =
          P.layerResidual k₁ xNext -
            (P.levelMatrixB k₁).toEuclideanLin (xNext k₁.succ - x k₁.succ) := by
        rw [P.layerResidual_def, P.layerResidual_def, hup1, hup2, map_sub]; abel
      dsimp only [yEff, yNext]
      rw [hres_diff, smul_sub, P.backwardDualUpdate_def, P.forwardDelta_def]
      abel
    have hk₀ : ∀ (h₀ : 0 < d.1),
        yEff ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩ =
          yNext ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩ := by
      intro h₀
      let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      have hsucc : k₀.succ = d := succ_eq_of_pos h₀
      have hne : k₀.castSucc ≠ d := fun heq ↦ by
        have := congrArg Fin.val heq; simp [k₀] at this; omega
      have hlt : k₀.castSucc.1 < d.1 := by simp [k₀]; omega
      have hup1 : Function.update pref d (xNext d) k₀.castSucc = xNext k₀.castSucc :=
        (Function.update_of_ne hne (xNext d) pref).trans
          (P.forwardPrefix_lt x xNext d k₀.castSucc hlt)
      have hup2 : Function.update pref d (xNext d) k₀.succ = xNext k₀.succ := by
        have hself : Function.update pref d (xNext d) d = xNext d :=
          Function.update_self d (xNext d) pref
        exact hsucc.symm ▸ hself
      have hres_eq : P.layerResidual k₀ (Function.update pref d (xNext d)) =
          P.layerResidual k₀ xNext := by
        rw [P.layerResidual_def, P.layerResidual_def, hup1, hup2]
      dsimp only [yEff, yNext]
      rw [hres_eq, P.backwardDualUpdate_def]
    rw [P.dualAdjointTerm_def yEff d, P.dualAdjointTerm_def yNext d]
    unfold forwardDeltaAdjointTerm
    have hA_part :
        (if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          P.castLevelVec (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (yEff k₁))
        else 0) =
        (if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          P.castLevelVec (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (yNext k₁))
        else 0) -
        (if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          P.castLevelVec (castSucc_eq_of_lt h₁)
            ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁))
        else 0) := by
      split_ifs with h₁
      · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
        have hlin : (P.levelMatrixA k₁)ᵀ.toEuclideanLin (yEff k₁) =
            (P.levelMatrixA k₁)ᵀ.toEuclideanLin (yNext k₁) -
              (P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁) := by
          rw [hk₁ h₁, map_sub]
        exact (congrArg (P.castLevelVec (castSucc_eq_of_lt h₁)) hlin).trans
          (P.castLevelVec_sub (castSucc_eq_of_lt h₁) _ _)
      · simp
    have hB_part :
        (if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          P.castLevelVec (succ_eq_of_pos h₀) ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (yEff k₀))
        else 0) =
        (if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          P.castLevelVec (succ_eq_of_pos h₀) ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (yNext k₀))
        else 0) := by
      split_ifs with h₀
      · exact congrArg (P.castLevelVec (succ_eq_of_pos h₀))
          (congrArg (P.levelMatrixB _)ᵀ.toEuclideanLin (hk₀ h₀))
      · rfl
    rw [hA_part, hB_part]
    abel
  rw [hdual_eq] at hφ0
  exact subdifferential_of_isMin_add_hasFDerivAt (P.convexOn_levelCost d) hφ0 hmin_d

/-- Explicit 3-case forward-step first-order conditions matching
`\eqref{thm:prf_KKTyk1}`–`\eqref{thm:prf_KKTyk3}` (`appendix.tex:197-204`). -/
theorem forwardStep_subdifferential_explicit [Nontrivial V] {ρ : ℝ}
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    (∃ g₁ ∈ TauCeti.subdifferential
        (innerₗ (LevelSpace P.nodeDim G root ⟨0, one_le_treeDepth G root⟩))
        (fun z ↦ (P.levelCost ⟨0, one_le_treeDepth G root⟩ z : EReal))
        (xNext ⟨0, one_le_treeDepth G root⟩),
      g₁ + P.castLevelVec (castSucc_eq_of_lt (d := ⟨0, one_le_treeDepth G root⟩)
            (two_le_treeDepth hG root))
          ((P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.toEuclideanLin
            (yNext ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)) -
        P.castLevelVec (castSucc_eq_of_lt (d := ⟨0, one_le_treeDepth G root⟩)
            (two_le_treeDepth hG root))
          ((P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.toEuclideanLin
            (P.forwardDelta ρ x xNext
              ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)) = 0) ∧
    (∃ gD ∈ TauCeti.subdifferential
        (innerₗ (LevelSpace P.nodeDim G root
          ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩))
        (fun z ↦ (P.levelCost ⟨treeDepth G root - 1,
          Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ z : EReal))
        (xNext ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩),
      gD + P.castLevelVec (succ_eq_of_pos (Nat.sub_pos_of_lt (two_le_treeDepth hG root)))
        ((P.levelMatrixB ⟨treeDepth G root - 2, by
          have := two_le_treeDepth hG root; omega⟩)ᵀ.toEuclideanLin
          (yNext ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩)) = 0) ∧
    (∀ (d : Fin (treeDepth G root)) (h₀ : 0 < d.1) (h₁ : d.1 + 1 < treeDepth G root),
      ∃ gd ∈ TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
        (fun z ↦ (P.levelCost d z : EReal)) (xNext d),
        gd + P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
            (yNext ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) -
          P.castLevelVec (castSucc_eq_of_lt h₁)
            ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
              (P.forwardDelta ρ x xNext ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) +
          P.castLevelVec (succ_eq_of_pos h₀)
            ((P.levelMatrixB ⟨d.1 - 1,
              Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
              (yNext ⟨d.1 - 1,
                Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)) = 0) := by
  intro yNext
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-(P.dualAdjointTerm yNext ⟨0, one_le_treeDepth G root⟩ -
        P.forwardDeltaAdjointTerm ρ x xNext ⟨0, one_le_treeDepth G root⟩),
      P.forwardStep_subdifferential hf ⟨0, one_le_treeDepth G root⟩, ?_⟩
    rw [P.dualAdjointTerm_zero,
      P.forwardDeltaAdjointTerm_of_lt ρ x xNext (d := ⟨0, one_le_treeDepth G root⟩)
        (two_le_treeDepth hG root)]
    abel
  · refine ⟨-(P.dualAdjointTerm yNext _ - P.forwardDeltaAdjointTerm ρ x xNext _),
      P.forwardStep_subdifferential hf
        ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩, ?_⟩
    rw [P.dualAdjointTerm_last, P.forwardDeltaAdjointTerm_last]
    abel
  · intro d h₀ h₁
    refine ⟨-(P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d),
      P.forwardStep_subdifferential hf d, ?_⟩
    rw [P.dualAdjointTerm_interior yNext h₀ h₁, P.forwardDeltaAdjointTerm_of_lt ρ x xNext h₁]
    abel

/-- Gradient identity after a forward-backward step under Scenario 2
(`\eqref{eq:prf_rate2-1}`–`\eqref{eq:prf_rate4}` before subtracting KKT). -/
theorem forwardStep_gradient_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} {x xNext : P.PrimalVec} {y : P.DualVec}
    (hf : P.IsForwardStep ρ x xNext y) (d : Fin (treeDepth G root)) :
    gradient (P.levelCost d) (xNext d) =
      -(P.dualAdjointTerm (P.backwardDualUpdate ρ xNext y) d -
        P.forwardDeltaAdjointTerm ρ x xNext d) := by
  have hsub := P.forwardStep_subdifferential hf d
  have hdiff : DifferentiableAt ℝ (fun z ↦ ((P.levelCost d z : EReal)).toReal) (xNext d) :=
    (hS2 d).2.1 (xNext d)
  have hdom : ∀ᶠ z in 𝓝 (xNext d), (P.levelCost d z : EReal) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
  exact TauCeti.gradient_toReal_eq_of_mem_subdifferential hsub hdom hdiff

/-- Gradient identity at a KKT point under Scenario 2 (`\eqref{eq:prf-KKTs}`). -/
theorem isKKTPoint_gradient_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {xStar : P.PrimalVec} {yStar : P.DualVec}
    (hkkt : P.IsKKTPoint xStar yStar) (d : Fin (treeDepth G root)) :
    gradient (P.levelCost d) (xStar d) = -(P.dualAdjointTerm yStar d) := by
  have hsub := ((P.isKKTPoint_def xStar yStar).mp hkkt).1 d
  have hdiff : DifferentiableAt ℝ (fun z ↦ ((P.levelCost d z : EReal)).toReal) (xStar d) :=
    (hS2 d).2.1 (xStar d)
  have hdom : ∀ᶠ z in 𝓝 (xStar d), (P.levelCost d z : EReal) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
  exact TauCeti.gradient_toReal_eq_of_mem_subdifferential hsub hdom hdiff

/-- **Appendix Lemma 1 (`\ref{lem:convex}`, `appendix.tex:143-148`)**: monotonicity of the
subdifferential of any finite-valued convex function. -/
theorem lemma_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {z₁ z₂ g₁ g₂ : E}
    (h₁ : g₁ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) z₁)
    (h₂ : g₂ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) z₂) :
    0 ≤ ⟪g₁ - g₂, z₁ - z₂⟫_ℝ := by
  have hi1 := (TauCeti.mem_subdifferential_coe_iff (B := innerₗ E) f).mp h₁ z₂
  have hi2 := (TauCeti.mem_subdifferential_coe_iff (B := innerₗ E) f).mp h₂ z₁
  simp only [innerₗ_apply_apply] at hi1 hi2
  have hc1 : ⟪z₂ - z₁, g₁⟫_ℝ = -⟪g₁, z₁ - z₂⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hc2 : ⟪z₁ - z₂, g₂⟫_ℝ = ⟪g₂, z₁ - z₂⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left]
  linarith

/-- Strong gradient monotonicity with exact factor `2 * α` for `StrongConvexOn (2 * α)`
(`main.tex:658`). -/
theorem two_mul_norm_sq_le_inner_grad_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} {f : E → ℝ}
    (hdiff : Differentiable ℝ f) (hstr : StrongConvexOn Set.univ (2 * α) f) (z z' : E) :
    2 * α * ‖z - z'‖ ^ 2 ≤ ⟪gradient f z - gradient f z', z - z'⟫_ℝ := by
  have hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradient f u)) u := fun u ↦
    hasGradientAt_iff_hasFDerivAt.mp (hdiff u).hasGradientAt
  exact TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hstr hd z z'

/-- **Appendix Lemma 2 (`\ref{lem:strong_convexity}`, `appendix.tex:487-492`)**:
for any strongly convex differentiable function with paper modulus `α > 0`,
`α * ‖z - z'‖^2 ≤ ⟪∇f(z) - ∇f(z'), z - z'⟫_ℝ`. -/
theorem lemma_strong_convexity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 ≤ α) {f : E → ℝ}
    (hdiff : Differentiable ℝ f) (hstr : StrongConvexOn Set.univ (2 * α) f) (z z' : E) :
    α * ‖z - z'‖ ^ 2 ≤ ⟪gradient f z - gradient f z', z - z'⟫_ℝ := by
  have h2 := two_mul_norm_sq_le_inner_grad_sub hdiff hstr z z'
  have hle : α * ‖z - z'‖ ^ 2 ≤ 2 * α * ‖z - z'‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z - z'‖]
  exact hle.trans h2

/-- **Appendix Lemma 3 (`\ref{lem:convex_lip}`, `appendix.tex:493-496`)**: Baillon–Haddad
cocoercivity for convex differentiable functions with `L`-Lipschitz gradient (`0 ≤ L`):
`‖∇f(z) - ∇f(z')‖^2 ≤ L * ⟪z - z', ∇f(z) - ∇f(z')⟫_ℝ`. -/
theorem lemma_convex_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (z z' : E) :
    ‖gradient f z - gradient f z'‖ ^ 2 ≤ L * ⟪z - z', gradient f z - gradient f z'⟫_ℝ := by
  rcases hL.eq_or_lt with rfl | hLpos
  · have h0 := hlip z z'
    rw [zero_mul, norm_le_zero_iff] at h0
    simp [h0]
  · have hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradient f u)) u := fun u ↦
      hasGradientAt_iff_hasFDerivAt.mp (hdiff u).hasGradientAt
    have hsm : TauCeti.HasLipschitzGrad L f (gradient f) := ⟨hL, hd, hlip⟩
    have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hconv hd
      hsm.apply_le_add_inner_add_div_norm_sq z z'
    rwa [real_inner_comm] at hbh

end FirstOrderAndLemmas

end HierOptProblem

end Papers.arxiv_2609_09361
