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

public import Papers.arxiv_2609_09361.ScenariosAndLemmas

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Global Convergence of hADMM under Convexity and Strong Convexity (Theorems 1 and 2)

Formalizes the complete convergence proofs in Section 4.1, Appendix B,
and Appendix C of `arXiv:2609.09361v2`:

- **Theorem 1 (`\ref{thm:converge}`)**: Under Scenario 1 (`\ref{scn:convex_rank}`), every hADMM
  trajectory has bounded primal and dual sequences, vanishing primal residuals `r_d^k → 0` and
  child increments `x_{d+1}^{k+1} - x_{d+1}^k → 0`, every cluster point belongs to
  `\mathcal{O}^\star`, and if `\mathcal{O}^\star` is a singleton `{pStar}`, the entire primal–dual
  sequence converges to `pStar`.
- **Theorem 2 (`\ref{thm:convergence_strcon}`)**: Under Scenario 2 (`\ref{scn:str_convex}`),
  the primal sequence `xSeq k` of any hADMM trajectory converges to the unique minimizer `xStar`.

## Main declarations

- **Lyapunov quantities & key identities**: `HierOptProblem.tildeY`, `HierOptProblem.tildeX`,
  `HierOptProblem.lyapunovLayerV`, `HierOptProblem.lyapunovV`, `HierOptProblem.lyapunovLayer_expr`,
  `HierOptProblem.lyapunov_step_decrease`, `HierOptProblem.lyapunov_step_separate_last`.
- **Recursive residual & increment convergence**:
  `HierOptProblem.tendsto_residual_sub_step_zero`,
  `HierOptProblem.tendsto_layerResidual_and_succ_sub_zero`.
- **Theorem 1**: `HierOptProblem.bounded_primal_dual_of_isScenario1`,
  `HierOptProblem.clusterPt_mem_OStar`, `HierOptProblem.theorem_converge`,
  `HierOptProblem.theorem_converge_singleton`.
- **Theorem 2**: `HierOptProblem.lyapunov_step_strong_decrease`,
  `HierOptProblem.theorem_convergence_strcon`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2609.09361v2`):
- Section `\ref{sec:convergence_hADMM}` (`\ref{thm:converge}`, `\ref{thm:convergence_strcon}`):
  `theorem_converge`, `theorem_converge_singleton`, `theorem_convergence_strcon`.
- Appendix `\ref{apdx:thm1_prf}`
  (`\eqref{eq:conv-proof:res}`–`\eqref{eq:conv-proof:residual-increment-limits}`):
  `tildeY`, `tildeX`, `lyapunovLayerV`, `lyapunovV`, `lyapunovLayer_expr`,
  `lyapunov_step_decrease`, `lyapunov_step_separate_last`,
  `tendsto_layerResidual_and_succ_sub_zero`, `bounded_primal_dual_of_isScenario1`,
  `clusterPt_mem_OStar`.
- Appendix `\ref{apdx:thm2_prf}` (`\eqref{eq:prf_strform}`–`\eqref{eq:prf_Vk1-Vk}`):
  `lyapunov_step_strong_decrease`, `theorem_convergence_strcon`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root) [DecidableEq V]

/-! ### 1. Error Vectors, Lyapunov Function, and Core Step Identities (Appendix B) -/

section LyapunovIdentities

/-- Dual error `\tilde y_d^k = y_d^k - y_d^\star` (`appendix.tex:157`). -/
noncomputable def tildeY (y yStar : P.DualVec) (k : Fin (treeDepth G root - 1)) :
    LayerDualSpace root P.edgeDim k :=
  y k - yStar k

omit [DecidableEq V] in
/-- Definitional unfolding of `tildeY`. -/
theorem tildeY_def (y yStar : P.DualVec) (k : Fin (treeDepth G root - 1)) :
    P.tildeY y yStar k = y k - yStar k := by
  unfold tildeY; rfl

/-- Mapped child primal error `\tilde x_{d+1}^k = B_d (x_{d+1}^k - x_{d+1}^\star)`
(`appendix.tex:157`). -/
noncomputable def tildeX (x xStar : P.PrimalVec) (k : Fin (treeDepth G root - 1)) :
    LayerDualSpace root P.edgeDim k :=
  (P.levelMatrixB k).toEuclideanLin (x k.succ - xStar k.succ)

/-- Definitional unfolding of `tildeX`. -/
theorem tildeX_def (x xStar : P.PrimalVec) (k : Fin (treeDepth G root - 1)) :
    P.tildeX x xStar k = (P.levelMatrixB k).toEuclideanLin (x k.succ - xStar k.succ) := by
  unfold tildeX; rfl

/-- Layer-`k` Lyapunov term `V_d^k = ρ⁻¹ ‖\tilde y_d^k‖^2 + ρ ‖\tilde x_{d+1}^k‖^2`
(`\eqref{eq:conv-proof:Vk}`). -/
noncomputable def lyapunovLayerV (ρ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec)
    (k : Fin (treeDepth G root - 1)) : ℝ :=
  (1 / ρ) * ‖P.tildeY y yStar k‖ ^ 2 + ρ * ‖P.tildeX x xStar k‖ ^ 2

/-- Definitional unfolding of `lyapunovLayerV`. -/
theorem lyapunovLayerV_def (ρ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    P.lyapunovLayerV ρ x xStar y yStar k =
      (1 / ρ) * ‖P.tildeY y yStar k‖ ^ 2 + ρ * ‖P.tildeX x xStar k‖ ^ 2 := by
  unfold lyapunovLayerV; rfl

/-- Total Lyapunov function `V^k = ∑_{d=1}^{D-1} V_d^k` (`\eqref{eq:conv-proof:Vk}`). -/
noncomputable def lyapunovV (ρ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) : ℝ :=
  ∑ k : Fin (treeDepth G root - 1), P.lyapunovLayerV ρ x xStar y yStar k

/-- Definitional unfolding of `lyapunovV`. -/
theorem lyapunovV_def (ρ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    P.lyapunovV ρ x xStar y yStar =
      ∑ k : Fin (treeDepth G root - 1), P.lyapunovLayerV ρ x xStar y yStar k := by
  unfold lyapunovV; rfl

/-- For `ρ > 0`, every `lyapunovLayerV` is nonnegative. -/
theorem lyapunovLayerV_nonneg {ρ : ℝ} (hρ : 0 < ρ) (x xStar : P.PrimalVec) (y yStar : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    0 ≤ P.lyapunovLayerV ρ x xStar y yStar k := by
  unfold lyapunovLayerV
  positivity

/-- For `ρ > 0`, `lyapunovV` is nonnegative. -/
theorem lyapunovV_nonneg {ρ : ℝ} (hρ : 0 < ρ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    0 ≤ P.lyapunovV ρ x xStar y yStar :=
  Finset.sum_nonneg fun k _ ↦ P.lyapunovLayerV_nonneg hρ x xStar y yStar k

/-- Residual-error decomposition `\eqref{eq:conv-proof:res-alt}` (`appendix.tex:238`):
for any feasible `xStar`, `A_d(xNext_d - xStar_d) + \tilde x_{d+1}^{k+1} = r_d(xNext)`. -/
theorem layerResidual_eq_add_tildeX {xStar : P.PrimalVec} (hfeas : P.IsLevelFeasible xStar)
    (xNext : P.PrimalVec) (k : Fin (treeDepth G root - 1)) :
    (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc) +
        P.tildeX xNext xStar k = P.layerResidual k xNext := by
  have h0 := (P.isLevelFeasible_iff_layerResidual_eq_zero xStar).mp hfeas k
  calc (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc) +
        P.tildeX xNext xStar k
      = P.layerResidual k xNext - P.layerResidual k xStar := by
          unfold tildeX
          rw [P.layerResidual_def, P.layerResidual_def, map_sub, map_sub]
          abel
    _ = P.layerResidual k xNext := by rw [h0, sub_zero]

/-- Difference identity `\delta_d^{k+1} = ρ (\tilde x_{d+1}^{k+1} - \tilde x_{d+1}^k)`. -/
theorem forwardDelta_eq_smul_tildeX_sub (ρ : ℝ) (x xNext xStar : P.PrimalVec)
    (k : Fin (treeDepth G root - 1)) :
    P.forwardDelta ρ x xNext k = ρ • (P.tildeX xNext xStar k - P.tildeX x xStar k) := by
  unfold tildeX
  rw [P.forwardDelta_def, ← map_sub]
  congr 2
  abel

/-- **Exact layerwise Lyapunov identity `\eqref{eq:conv-proof:prf_expr}`** (`appendix.tex:294-298`):
for any primal-feasible `xStar`, `yNext = backwardDualUpdate ρ xNext y`, and `ρ ≠ 0`:
`2 ⟪δ_k, A_k(xNext_k - xStar_k)⟫ - 2 ⟪\tilde y_k^{k+1}, r_k^{k+1}⟫ =`
`V_k^k - V_k^{k+1} - ρ⁻¹ ‖ρ r_k^{k+1} - δ_k^{k+1}‖^2`. -/
theorem lyapunovLayer_expr {ρ : ℝ} (hρ : ρ ≠ 0) {xStar : P.PrimalVec}
    (hfeas : P.IsLevelFeasible xStar) (x xNext : P.PrimalVec) (y yStar : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    let yNext := P.backwardDualUpdate ρ xNext y
    let δ := P.forwardDelta ρ x xNext k
    let r := P.layerResidual k xNext
    2 * ⟪δ, (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ -
        2 * ⟪P.tildeY yNext yStar k, r⟫_ℝ =
      P.lyapunovLayerV ρ x xStar y yStar k -
        P.lyapunovLayerV ρ xNext xStar yNext yStar k -
        (1 / ρ) * ‖ρ • r - δ‖ ^ 2 := by
  intro yNext δ r
  have hA : (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc) =
      r - P.tildeX xNext xStar k := by
    have h := P.layerResidual_eq_add_tildeX hfeas xNext k
    exact eq_sub_of_add_eq h
  have hδ : δ = ρ • (P.tildeX xNext xStar k - P.tildeX x xStar k) :=
    P.forwardDelta_eq_smul_tildeX_sub ρ x xNext xStar k
  have hy : P.tildeY yNext yStar k = P.tildeY y yStar k + ρ • r := by
    unfold tildeY
    rw [show yNext k = y k + ρ • r from P.backwardDualUpdate_def ρ xNext y k]
    abel
  have hterm1 : 2 * ⟪δ, r - P.tildeX xNext xStar k⟫_ℝ =
      2 * ⟪δ, r⟫_ℝ - (1 / ρ) * ‖δ‖ ^ 2 +
        ρ * ‖P.tildeX x xStar k‖ ^ 2 - ρ * ‖P.tildeX xNext xStar k‖ ^ 2 := by
    rw [inner_sub_right]
    have hx_sub : P.tildeX x xStar k = P.tildeX xNext xStar k - ρ⁻¹ • δ := by
      rw [hδ, inv_smul_smul₀ hρ]
      abel
    have hx_norm : ‖P.tildeX x xStar k‖ ^ 2 =
        ‖P.tildeX xNext xStar k‖ ^ 2 - 2 * ρ⁻¹ * ⟪P.tildeX xNext xStar k, δ⟫_ℝ +
          (ρ⁻¹) ^ 2 * ‖δ‖ ^ 2 := by
      rw [hx_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hcomm : ⟪P.tildeX xNext xStar k, δ⟫_ℝ = ⟪δ, P.tildeX xNext xStar k⟫_ℝ :=
      real_inner_comm _ _
    rw [hx_norm, hcomm]
    field_simp [hρ]
    ring
  have hterm2 : 2 * ⟪P.tildeY yNext yStar k, r⟫_ℝ =
      (1 / ρ) * ‖P.tildeY yNext yStar k‖ ^ 2 - (1 / ρ) * ‖P.tildeY y yStar k‖ ^ 2 +
        ρ * ‖r‖ ^ 2 := by
    have hy_norm : ‖P.tildeY yNext yStar k‖ ^ 2 =
        ‖P.tildeY y yStar k‖ ^ 2 + 2 * ρ * ⟪P.tildeY y yStar k, r⟫_ℝ + ρ ^ 2 * ‖r‖ ^ 2 := by
      rw [hy, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hy_in : ⟪P.tildeY yNext yStar k, r⟫_ℝ =
        ⟪P.tildeY y yStar k, r⟫_ℝ + ρ * ‖r‖ ^ 2 := by
      rw [hy, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hy_norm, hy_in]
    field_simp [hρ]
    ring
  have hcomb : ‖ρ • r - δ‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 - 2 * ρ * ⟪δ, r⟫_ℝ + ‖δ‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm r δ]
    ring
  rw [hA, hterm1, hterm2]
  unfold lyapunovLayerV
  rw [hcomb]
  field_simp [hρ]
  ring

/-- Helper summing `⟪x d - x' d, forwardDeltaAdjointTerm ρ x xNext d⟫` across levels. -/
theorem sum_inner_forwardDeltaAdjointTerm (ρ : ℝ) (u x xNext : P.PrimalVec) :
    (∑ d : Fin (treeDepth G root), ⟪u d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) =
      ∑ k : Fin (treeDepth G root - 1),
        ⟪P.forwardDelta ρ x xNext k, (P.levelMatrixA k).toEuclideanLin (u k.castSucc)⟫_ℝ := by
  let F : Fin (treeDepth G root) → ℝ := fun d ↦ ⟪u d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ
  change ∑ d : Fin (treeDepth G root), F d = _
  have htd : treeDepth G root = (treeDepth G root - 1) + 1 := by
    have := one_le_treeDepth G root; omega
  have hcast := Fin.sum_univ_castSucc (n := treeDepth G root - 1)
    (fun d ↦ F (Fin.cast htd.symm d))
  have hlast : F (Fin.cast htd.symm (Fin.last (treeDepth G root - 1))) = 0 := by
    dsimp only [F]
    have hlast_eq : Fin.cast htd.symm (Fin.last (treeDepth G root - 1)) =
        ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := Fin.ext rfl
    rw [hlast_eq, P.forwardDeltaAdjointTerm_last, inner_zero_right]
  have hsum_eq : (∑ d : Fin (treeDepth G root), F d) =
      ∑ d : Fin ((treeDepth G root - 1) + 1), F (Fin.cast htd.symm d) :=
    Fintype.sum_equiv (Fin.castOrderIso htd).toEquiv _ _ fun _ ↦ rfl
  rw [hsum_eq, hcast, hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [F]
  have hk : (Fin.cast htd.symm k.castSucc).1 + 1 < treeDepth G root := by
    simp; have := k.isLt; omega
  have hdeq : Fin.cast htd.symm k.castSucc = k.castSucc := Fin.ext rfl
  have hfda := P.forwardDeltaAdjointTerm_of_lt ρ x xNext (d := Fin.cast htd.symm k.castSucc) hk
  have hkeq : (⟨(Fin.cast htd.symm k.castSucc).1, Nat.lt_pred_iff.mpr hk⟩ :
      Fin (treeDepth G root - 1)) = k := Fin.ext rfl
  have hcast_eq : castSucc_eq_of_lt hk =
      (congrArg Fin.castSucc hkeq).trans hdeq.symm := Subsingleton.elim _ _
  have h1 : ⟪u (Fin.cast htd.symm k.castSucc),
        P.forwardDeltaAdjointTerm ρ x xNext (Fin.cast htd.symm k.castSucc)⟫_ℝ =
      ⟪u (Fin.cast htd.symm k.castSucc),
        P.castLevelVec (castSucc_eq_of_lt hk)
          ((P.levelMatrixA ⟨(Fin.cast htd.symm k.castSucc).1,
              Nat.lt_pred_iff.mpr hk⟩)ᵀ.toEuclideanLin
            (P.forwardDelta ρ x xNext
              ⟨(Fin.cast htd.symm k.castSucc).1, Nat.lt_pred_iff.mpr hk⟩))⟫_ℝ :=
    congrArg (inner ℝ (u (Fin.cast htd.symm k.castSucc))) hfda
  rw [h1]
  have h2 : ∀ (d : Fin (treeDepth G root)) (h : k.castSucc = d)
      (v : LevelSpace P.nodeDim G root k.castSucc),
      ⟪u d, P.castLevelVec h v⟫_ℝ = ⟪u k.castSucc, v⟫_ℝ := by
    intro d h v; cases h; rfl
  have h3 : ∀ (k' : Fin (treeDepth G root - 1)) (hk' : k' = k)
      (hcast : k'.castSucc = Fin.cast htd.symm k.castSucc),
      ⟪u (Fin.cast htd.symm k.castSucc),
        P.castLevelVec hcast
          ((P.levelMatrixA k')ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k'))⟫_ℝ =
      ⟪u k.castSucc, (P.levelMatrixA k)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k)⟫_ℝ := by
    intro k' hk' hcast
    cases hk'
    exact h2 _ hcast _
  rw [h3 _ hkeq (castSucc_eq_of_lt hk), ← inner_matrix_toEuclideanLin, real_inner_comm]

/-- Algebraic identity for `g^{k+1}` (`\eqref{eq:conv-proof:g-final}`, `appendix.tex:244`) and its
connection `\eqref{eq:prf_gsum}` (`appendix.tex:381`) to `lyapunovV`:
`∑ d, ⟪xStar d - xNext d, dualAdjointTerm yNext d - forwardDeltaAdjointTerm ρ x xNext d⟫`
`+ ∑ k, ⟪yStar k, layerResidual k xNext⟫`
`= (1 / 2) * (V^k - V^{k+1}) - (1 / (2 * ρ)) * ∑ k, ‖ρ • r_k - δ_k‖^2`. -/
theorem g_plus_dual_residual_eq_half_lyapunov_diff {ρ : ℝ} (hρ : ρ ≠ 0)
    {xStar : P.PrimalVec} (hfeas : P.IsLevelFeasible xStar)
    (x xNext : P.PrimalVec) (y yStar : P.DualVec) :
    let yNext := P.backwardDualUpdate ρ xNext y
    (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) =
      (1 / 2 : ℝ) * (P.lyapunovV ρ x xStar y yStar - P.lyapunovV ρ xNext xStar yNext yStar) -
        (1 / (2 * ρ)) * ∑ k : Fin (treeDepth G root - 1),
          ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 := by
  intro yNext
  have hsplit : (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) =
      (∑ d : Fin (treeDepth G root), ⟪xStar d - xNext d, P.dualAdjointTerm yNext d⟫_ℝ) -
        (∑ d : Fin (treeDepth G root),
          ⟪xStar d - xNext d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  have h1 : (∑ d : Fin (treeDepth G root), ⟪xStar d - xNext d, P.dualAdjointTerm yNext d⟫_ℝ) =
      - ∑ k : Fin (treeDepth G root - 1), ⟪yNext k, P.layerResidual k xNext⟫_ℝ := by
    rw [P.sum_inner_sub_dualAdjointTerm xStar xNext yNext]
    have h0 := (P.isLevelFeasible_iff_layerResidual_eq_zero xStar).mp hfeas
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h0 k, zero_sub, inner_neg_left, real_inner_comm]
  have h2 : - (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) =
      ∑ k : Fin (treeDepth G root - 1),
        ⟪P.forwardDelta ρ x xNext k,
          (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ := by
    have hneg : (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) =
        - ∑ d : Fin (treeDepth G root),
          ⟪xNext d - xStar d, P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← inner_neg_left, neg_sub]
    rw [hneg, neg_neg]
    exact P.sum_inner_forwardDeltaAdjointTerm ρ (fun d ↦ xNext d - xStar d) x xNext
  have hsum_lhs : (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) =
      (1 / 2 : ℝ) * ∑ k : Fin (treeDepth G root - 1),
        (2 * ⟪P.forwardDelta ρ x xNext k,
            (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ -
          2 * ⟪P.tildeY yNext yStar k, P.layerResidual k xNext⟫_ℝ) := by
    rw [hsplit, sub_eq_add_neg, h1, h2]
    let A : Fin (treeDepth G root - 1) → ℝ := fun k ↦
      ⟪P.forwardDelta ρ x xNext k,
        (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ
    let B : Fin (treeDepth G root - 1) → ℝ := fun k ↦ ⟪yNext k, P.layerResidual k xNext⟫_ℝ
    let C : Fin (treeDepth G root - 1) → ℝ := fun k ↦ ⟪yStar k, P.layerResidual k xNext⟫_ℝ
    have hD : ∀ k : Fin (treeDepth G root - 1),
        ⟪P.tildeY yNext yStar k, P.layerResidual k xNext⟫_ℝ = B k - C k := fun k ↦ by
      unfold tildeY; exact inner_sub_left _ _ _
    change (- ∑ k, B k + ∑ k, A k) + ∑ k, C k = (1 / 2 : ℝ) * ∑ k, (2 * A k - 2 * _)
    simp_rw [hD, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_lhs]
  have hexpr : (∑ k : Fin (treeDepth G root - 1),
        (2 * ⟪P.forwardDelta ρ x xNext k,
            (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ -
          2 * ⟪P.tildeY yNext yStar k, P.layerResidual k xNext⟫_ℝ)) =
      (P.lyapunovV ρ x xStar y yStar - P.lyapunovV ρ xNext xStar yNext yStar) -
        (1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
          ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 := by
    have hcongr : (∑ k : Fin (treeDepth G root - 1),
          (2 * ⟪P.forwardDelta ρ x xNext k,
              (P.levelMatrixA k).toEuclideanLin (xNext k.castSucc - xStar k.castSucc)⟫_ℝ -
            2 * ⟪P.tildeY yNext yStar k, P.layerResidual k xNext⟫_ℝ)) =
        ∑ k : Fin (treeDepth G root - 1),
          (P.lyapunovLayerV ρ x xStar y yStar k -
            P.lyapunovLayerV ρ xNext xStar yNext yStar k -
            (1 / ρ) * ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ P.lyapunovLayer_expr hρ hfeas x xNext y yStar k
    rw [hcongr]
    unfold lyapunovV
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexpr]
  field_simp [hρ]

/-- Objective upper bound `\eqref{eq:upper}` (`appendix.tex:225`):
`J(xNext) ≤ J(xStar) + g^{k+1}`. -/
theorem totalObj_le_totalObj_add_g {ρ : ℝ} {x xNext : P.PrimalVec} {y : P.DualVec}
    (hf : P.IsForwardStep ρ x xNext y) (xStar : P.PrimalVec) :
    let yNext := P.backwardDualUpdate ρ xNext y
    P.totalObj xNext ≤ P.totalObj xStar +
      ∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ := by
  intro yNext
  have hsub : ∀ d : Fin (treeDepth G root),
      P.levelCost d (xNext d) +
        ⟪xStar d - xNext d,
          -(P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d)⟫_ℝ ≤
        P.levelCost d (xStar d) := fun d ↦
    (TauCeti.mem_subdifferential_coe_iff (B := innerₗ _) (P.levelCost d)).mp
      (P.forwardStep_subdifferential hf d) (xStar d)
  have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hsub d
  simp_rw [inner_neg_right, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← P.totalObj_def] at hsum
  linarith

/-- **One-step Lyapunov decrease `\eqref{eq:conv-proof:prf_increment}`** (`appendix.tex:172`):
for any KKT point `(xStar, yStar)` and `ρ > 0`,
`V^{k+1} + ρ ∑_d ‖r_d^{k+1} - B_d(x_{d+1}^{k+1} - x_{d+1}^k)‖^2 ≤ V^k`. -/
theorem lyapunov_step_decrease {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    P.lyapunovV ρ xNext xStar yNext yStar +
      ρ * ∑ k : Fin (treeDepth G root - 1),
        ‖P.layerResidual k xNext -
          (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)‖ ^ 2 ≤
      P.lyapunovV ρ x xStar y yStar := by
  intro yNext
  have hupper := P.totalObj_le_totalObj_add_g hf xStar
  have hlower := P.totalObj_le_totalObj_add_sum_dual_layerResidual hkkt xNext
  have hpos : 0 ≤ (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) := by
    linarith
  rw [P.g_plus_dual_residual_eq_half_lyapunov_diff hρ.ne'
    ((P.isKKTPoint_def xStar yStar).mp hkkt).2 x xNext y yStar] at hpos
  have hnorm_eq : ∀ k : Fin (treeDepth G root - 1),
      (1 / ρ) * ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 =
        ρ * ‖P.layerResidual k xNext -
          (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)‖ ^ 2 := by
    intro k
    rw [P.forwardDelta_def, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    field_simp [hρ.ne']
  have hsum_norm : (1 / (2 * ρ)) * (∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) =
      (1 / 2 : ℝ) * (ρ * ∑ k : Fin (treeDepth G root - 1),
        ‖P.layerResidual k xNext -
          (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)‖ ^ 2) := by
    calc (1 / (2 * ρ)) * (∑ k : Fin (treeDepth G root - 1),
            ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2)
        = (1 / 2 : ℝ) * ((1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
            ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ∑ k : Fin (treeDepth G root - 1),
            (1 / ρ) * ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ k : Fin (treeDepth G root - 1),
            ρ * ‖P.layerResidual k xNext -
              (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)‖ ^ 2 :=
          congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ hnorm_eq k)
      _ = (1 / 2 : ℝ) * (ρ * ∑ k : Fin (treeDepth G root - 1),
            ‖P.layerResidual k xNext -
              (P.levelMatrixB k).toEuclideanLin (xNext k.succ - x k.succ)‖ ^ 2) := by
          rw [← Finset.mul_sum]
  rw [hsum_norm] at hpos
  linarith

end LyapunovIdentities

/-! ### 2. Recursive Residual & Increment Convergence (Appendix B) -/

section RecursiveConvergence

private lemma tendsto_zero_of_summable_bound {u v : ℕ → ℝ}
    (hv_nonneg : ∀ k, 0 ≤ v k) (hu_nonneg : ∀ k, 0 ≤ u k)
    (hstep : ∀ k, v (k + 1) + u k ≤ v k) :
    Tendsto u atTop (𝓝 0) := by
  have hanti : Antitone v := antitone_nat_of_succ_le fun k ↦ by linarith [hu_nonneg k, hstep k]
  have hbdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hv_nonneg k⟩
  have hv_lim : Tendsto v atTop (𝓝 (⨅ k, v k)) := tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun k ↦ v k - v (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hv_lim.sub (hv_lim.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero hu_nonneg (fun k ↦ by linarith [hstep k]) hdiff

/-- From `\eqref{eq:conv-proof:prf_increment}`, for every layer `k`,
`r_k^{n+1} - B_k(x_{k+1}^{n+1} - x_{k+1}^n) → 0` as `n → ∞`. -/
theorem tendsto_residual_sub_step_zero {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) (k : Fin (treeDepth G root - 1)) :
    Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 1)) -
      (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)) atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n ↦ P.lyapunovV ρ (xSeq n) xStar (ySeq n) yStar
  let u : ℕ → ℝ := fun n ↦
    ρ * ‖P.layerResidual k (xSeq (n + 1)) -
      (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖ ^ 2
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ P.lyapunovV_nonneg hρ (xSeq n) xStar (ySeq n) yStar
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg hρ.le (sq_nonneg _)
  have hstep : ∀ n, v (n + 1) + u n ≤ v n := by
    intro n
    obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
    have hdec := P.lyapunov_step_decrease hρ hkkt hf
    dsimp only at hdec
    rw [← hy] at hdec
    have hsingle : ‖P.layerResidual k (xSeq (n + 1)) -
        (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖ ^ 2 ≤
      ∑ k' : Fin (treeDepth G root - 1),
        ‖P.layerResidual k' (xSeq (n + 1)) -
          (P.levelMatrixB k').toEuclideanLin (xSeq (n + 1) k'.succ - xSeq n k'.succ)‖ ^ 2 :=
      Finset.single_le_sum (f := fun k' : Fin (treeDepth G root - 1) ↦
        ‖P.layerResidual k' (xSeq (n + 1)) -
          (P.levelMatrixB k').toEuclideanLin (xSeq (n + 1) k'.succ - xSeq n k'.succ)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hmul := mul_le_mul_of_nonneg_left hsingle hρ.le
    dsimp only [v, u]; linarith
  have hu_zero := tendsto_zero_of_summable_bound hv_nn hu_nn hstep
  have hsq_zero : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 1)) -
      (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖ ^ 2)
      atTop (𝓝 0) := by
    have := hu_zero.const_mul ρ⁻¹
    simpa [u, inv_mul_cancel_left₀ hρ.ne'] using this
  have hnorm_zero : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 1)) -
      (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖)
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖P.layerResidual k (xSeq (n + 1)) -
        (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- Explicit last-layer separated Lyapunov inequality `\eqref{eq:conv-proof:V-increment-separate}`
(`appendix.tex:319-321`). -/
theorem lyapunov_step_separate_last [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) (n : ℕ) :
    let kLast : Fin (treeDepth G root - 1) :=
      ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
    P.lyapunovV ρ (xSeq (n + 2)) xStar (ySeq (n + 2)) yStar +
      ρ * ‖P.layerResidual kLast (xSeq (n + 2))‖ ^ 2 +
      (1 / ρ) * ‖P.forwardDelta ρ (xSeq (n + 1)) (xSeq (n + 2)) kLast‖ ^ 2 ≤
      P.lyapunovV ρ (xSeq (n + 1)) xStar (ySeq (n + 1)) yStar := by
  intro kLast
  let dLast : Fin (treeDepth G root) :=
    ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩
  obtain ⟨hf0, hy0⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
  obtain ⟨hf1, hy1⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj (n + 1)
  have hsub0 := P.forwardStep_subdifferential hf0 dLast
  have hsub1 := P.forwardStep_subdifferential hf1 dLast
  rw [← hy0, P.forwardDeltaAdjointTerm_last, sub_zero] at hsub0
  rw [← hy1, P.forwardDeltaAdjointTerm_last, sub_zero] at hsub1
  have hmono := lemma_convex hsub1 hsub0
  have hd1 : P.dualAdjointTerm (ySeq (n + 1)) dLast =
      P.castLevelVec (succ_eq_of_pos (Nat.sub_pos_of_lt (two_le_treeDepth hG root)))
        ((P.levelMatrixB kLast)ᵀ.toEuclideanLin (ySeq (n + 1) kLast)) :=
    P.dualAdjointTerm_last (ySeq (n + 1))
  have hd2 : P.dualAdjointTerm (ySeq (n + 2)) dLast =
      P.castLevelVec (succ_eq_of_pos (Nat.sub_pos_of_lt (two_le_treeDepth hG root)))
        ((P.levelMatrixB kLast)ᵀ.toEuclideanLin (ySeq (n + 2) kLast)) :=
    P.dualAdjointTerm_last (ySeq (n + 2))
  have hcast_eq : kLast.succ = dLast := by
    ext; simp [kLast, dLast]; have := two_le_treeDepth hG root; omega
  have hinner_cast : ∀ (d : Fin (treeDepth G root)) (h : kLast.succ = d)
      (v₁ v₂ : LevelSpace P.nodeDim G root kLast.succ),
      ⟪-(P.castLevelVec h v₂) - -(P.castLevelVec h v₁),
        xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ =
      -⟪v₂ - v₁, xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ⟫_ℝ := by
    intro d h v₁ v₂; cases h
    change ⟪-v₂ - -v₁, _⟫_ℝ = _
    rw [show -v₂ - -v₁ = -(v₂ - v₁) by abel, inner_neg_left]
  have hin : ⟪-(P.dualAdjointTerm (ySeq (n + 2)) dLast) -
        -(P.dualAdjointTerm (ySeq (n + 1)) dLast),
        xSeq (n + 2) dLast - xSeq (n + 1) dLast⟫_ℝ =
      - (ρ * ⟪P.layerResidual kLast (xSeq (n + 2)),
        (P.levelMatrixB kLast).toEuclideanLin
          (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)⟫_ℝ) := by
    rw [hd1, hd2, hinner_cast dLast _ _ _]
    have hdy : ySeq (n + 2) kLast - ySeq (n + 1) kLast =
        ρ • P.layerResidual kLast (xSeq (n + 2)) := by
      rw [hy1, P.backwardDualUpdate_def]; abel
    rw [← map_sub, hdy, map_smul, real_inner_smul_left, real_inner_comm,
      ← inner_matrix_toEuclideanLin, real_inner_comm]
  rw [hin] at hmono
  have hneg_in : ⟪P.layerResidual kLast (xSeq (n + 2)),
      (P.levelMatrixB kLast).toEuclideanLin
        (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)⟫_ℝ ≤ 0 := by
    nlinarith
  have hpyth : ‖P.layerResidual kLast (xSeq (n + 2))‖ ^ 2 +
      ‖(P.levelMatrixB kLast).toEuclideanLin
        (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)‖ ^ 2 ≤
      ‖P.layerResidual kLast (xSeq (n + 2)) -
        (P.levelMatrixB kLast).toEuclideanLin
          (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith
  have hdec := P.lyapunov_step_decrease hρ hkkt hf1
  dsimp only at hdec
  rw [← hy1] at hdec
  have hsingle : ‖P.layerResidual kLast (xSeq (n + 2)) -
      (P.levelMatrixB kLast).toEuclideanLin
        (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)‖ ^ 2 ≤
    ∑ k' : Fin (treeDepth G root - 1),
      ‖P.layerResidual k' (xSeq (n + 2)) -
        (P.levelMatrixB k').toEuclideanLin
          (xSeq (n + 2) k'.succ - xSeq (n + 1) k'.succ)‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' : Fin (treeDepth G root - 1) ↦
      ‖P.layerResidual k' (xSeq (n + 2)) -
        (P.levelMatrixB k').toEuclideanLin
          (xSeq (n + 2) k'.succ - xSeq (n + 1) k'.succ)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ kLast)
  have hδ_norm : (1 / ρ) * ‖P.forwardDelta ρ (xSeq (n + 1)) (xSeq (n + 2)) kLast‖ ^ 2 =
      ρ * ‖(P.levelMatrixB kLast).toEuclideanLin
        (xSeq (n + 2) kLast.succ - xSeq (n + 1) kLast.succ)‖ ^ 2 := by
    rw [P.forwardDelta_def, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    field_simp [hρ.ne']
  rw [hδ_norm]
  nlinarith [mul_le_mul_of_nonneg_left (hpyth.trans hsingle) hρ.le]

/-- **Recursive monotonicity convergence `\eqref{eq:conv-proof:residual-increment-limits}`**
(`appendix.tex:328-332`): when `B_1, ..., B_{D-1}` have full column rank and `\mathcal{O}^\star`
is nonempty, `r_k(xSeq (n + 1)) → 0` and `xSeq (n + 1) k.succ - xSeq n k.succ → 0` for all layers
`k : Fin (treeDepth G root - 1)`. -/
theorem tendsto_layerResidual_and_succ_sub_zero {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ∀ k : Fin (treeDepth G root - 1), (P.levelMatrixB k)ᵀ.HasFullRowRank)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    ∀ k : Fin (treeDepth G root - 1),
      Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 1))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ xSeq (n + 1) k.succ - xSeq n k.succ) atTop (𝓝 0) := by
  suffices hrec : ∀ (m : ℕ) (k : Fin (treeDepth G root - 1)),
      treeDepth G root - 2 - k.1 = m →
      Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 1))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ xSeq (n + 1) k.succ - xSeq n k.succ) atTop (𝓝 0) by
    exact fun k ↦ hrec (treeDepth G root - 2 - k.1) k rfl
  intro m
  induction m with
  | zero =>
    intro k hk_m
    have hk_last : k.1 + 1 = treeDepth G root - 1 := by
      have := k.isLt; omega
    let d : Fin (treeDepth G root) := k.succ
    have hd_eq_last : d = ⟨treeDepth G root - 1,
        Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := Fin.ext hk_last
    have hcomb := P.tendsto_residual_sub_step_zero hρ hkkt htraj k
    have hshift : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 2)) -
        (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ))
        atTop (𝓝 0) :=
      hcomb.comp (tendsto_add_atTop_nat 1)
    have hinner_nonpos : ∀ n : ℕ,
        ⟪P.layerResidual k (xSeq (n + 2)),
          (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ ≤ 0 := by
      intro n
      obtain ⟨hf0, hy0⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
      obtain ⟨hf1, hy1⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj (n + 1)
      have hsub0 := P.forwardStep_subdifferential hf0 d
      have hsub1 := P.forwardStep_subdifferential hf1 d
      have hfda0 : P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d = 0 := by
        rw [hd_eq_last]; exact P.forwardDeltaAdjointTerm_last ρ _ _
      have hfda1 : P.forwardDeltaAdjointTerm ρ (xSeq (n + 1)) (xSeq (n + 2)) d = 0 := by
        rw [hd_eq_last]; exact P.forwardDeltaAdjointTerm_last ρ _ _
      rw [← hy0, hfda0, sub_zero] at hsub0
      rw [← hy1, hfda1, sub_zero] at hsub1
      have hmono := lemma_convex hsub1 hsub0
      have hdual_d : ∀ y : P.DualVec,
          P.dualAdjointTerm y d = (P.levelMatrixB k)ᵀ.toEuclideanLin (y k) := by
        intro y
        rw [P.dualAdjointTerm_def]
        have h1not : ¬ (d.1 + 1 < treeDepth G root) := by
          change ¬ (k.1 + 1 + 1 < treeDepth G root); omega
        have h0pos : 0 < d.1 := by change 0 < k.1 + 1; omega
        simp only [h1not, ↓reduceDIte, h0pos, zero_add]
        have hkeq : (⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h0pos) d.isLt⟩ :
            Fin (treeDepth G root - 1)) = k := by ext; change k.1 + 1 - 1 = k.1; omega
        have haux : ∀ (k' : Fin (treeDepth G root - 1)) (hk' : k' = k) (hcast : k'.succ = d),
            P.castLevelVec hcast ((P.levelMatrixB k')ᵀ.toEuclideanLin (y k')) =
              (P.levelMatrixB k)ᵀ.toEuclideanLin (y k) := by
          intro k' hk' hcast; cases hk'; rfl
        exact haux _ hkeq _
      rw [hdual_d (ySeq (n + 1)), hdual_d (ySeq (n + 2))] at hmono
      have hdual_sub : -((P.levelMatrixB k)ᵀ.toEuclideanLin (ySeq (n + 2) k)) -
          -((P.levelMatrixB k)ᵀ.toEuclideanLin (ySeq (n + 1) k)) =
          - (P.levelMatrixB k)ᵀ.toEuclideanLin (ySeq (n + 2) k - ySeq (n + 1) k) := by
        rw [map_sub]; abel
      rw [hdual_sub, inner_neg_left, real_inner_comm, ← inner_matrix_toEuclideanLin] at hmono
      have hdy : ySeq (n + 2) k - ySeq (n + 1) k = ρ • P.layerResidual k (xSeq (n + 2)) := by
        rw [hy1, P.backwardDualUpdate_def]; abel
      rw [hdy, real_inner_smul_right, real_inner_comm] at hmono
      nlinarith
    have hr_sq : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2))‖ ^ 2) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2)) -
          (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ ^ 2)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2)) -
            (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖)
            atTop (𝓝 0) :=
          (norm_zero (E := LayerDualSpace root P.edgeDim k)) ▸ hshift.norm
        simpa using h1.pow 2
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsq_lim
      have hin := hinner_nonpos n
      rw [norm_sub_sq_real]
      nlinarith [sq_nonneg ‖(P.levelMatrixB k).toEuclideanLin
        (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖]
    have hr_shift : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 2))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖P.layerResidual k (xSeq (n + 2))‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hr_sq
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hr_all : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 1))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hr_shift
    have hBx : Tendsto (fun n ↦ (P.levelMatrixB k).toEuclideanLin
        (xSeq (n + 1) k.succ - xSeq n k.succ)) atTop (𝓝 0) := by
      have := hr_all.sub hcomb
      simpa [sub_sub_cancel] using this
    obtain ⟨c, hc_pos, hc_le⟩ :=
      exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose (hB k)
    have hx_norm : Tendsto (fun n ↦ ‖xSeq (n + 1) k.succ - xSeq n k.succ‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ ‖(P.levelMatrixB k).toEuclideanLin
          (xSeq (n + 1) k.succ - xSeq n k.succ)‖ / c) atTop (𝓝 0) := by
        have hbn : Tendsto (fun n ↦ ‖(P.levelMatrixB k).toEuclideanLin
            (xSeq (n + 1) k.succ - xSeq n k.succ)‖) atTop (𝓝 0) :=
          (norm_zero (E := LayerDualSpace root P.edgeDim k)) ▸ hBx.norm
        simpa [zero_div] using hbn.div_const c
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hc_le _)) hdiv
    exact ⟨hr_all, tendsto_zero_iff_norm_tendsto_zero.mpr hx_norm⟩
  | succ m ih =>
    intro k hk_m
    let d : Fin (treeDepth G root) := k.succ
    have hd_lt : d.1 + 1 < treeDepth G root := by
      change k.1 + 1 + 1 < treeDepth G root
      have := k.isLt; omega
    let kNext : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr hd_lt⟩
    have hkNext_m : treeDepth G root - 2 - kNext.1 = m := by
      change treeDepth G root - 2 - (k.1 + 1) = m; omega
    obtain ⟨hr_next, hx_next⟩ := ih kNext hkNext_m
    have hcomb := P.tendsto_residual_sub_step_zero hρ hkkt htraj k
    have hshift : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 2)) -
        (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ))
        atTop (𝓝 0) :=
      hcomb.comp (tendsto_add_atTop_nat 1)
    let err : ℕ → LevelSpace P.nodeDim G root d := fun n ↦
      P.castLevelCLM (castSucc_eq_of_lt hd_lt)
        ((P.levelMatrixA kNext)ᵀ.toEuclideanLin
          (ρ • P.layerResidual kNext (xSeq (n + 2)) -
            (P.forwardDelta ρ (xSeq (n + 1)) (xSeq (n + 2)) kNext -
              P.forwardDelta ρ (xSeq n) (xSeq (n + 1)) kNext)))
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      have hδ0 : Tendsto (fun n ↦ P.forwardDelta ρ (xSeq n) (xSeq (n + 1)) kNext)
          atTop (𝓝 0) := by
        have hlinB : Continuous (fun z : LevelSpace P.nodeDim G root kNext.succ ↦
            (P.levelMatrixB kNext).toEuclideanLin z) :=
          (P.levelMatrixB kNext).toEuclideanLin.toContinuousLinearMap.continuous
        have h0 : Tendsto (fun n ↦ ρ • (P.levelMatrixB kNext).toEuclideanLin
            (xSeq (n + 1) kNext.succ - xSeq n kNext.succ)) atTop (𝓝 0) := by
          have hB0 : Tendsto (fun n ↦ (P.levelMatrixB kNext).toEuclideanLin
              (xSeq (n + 1) kNext.succ - xSeq n kNext.succ)) atTop (𝓝 0) := by
            have hc := (hlinB.tendsto 0).comp hx_next
            rw [map_zero] at hc
            exact hc
          simpa [smul_zero] using hB0.const_smul ρ
        exact h0.congr fun n ↦ (P.forwardDelta_def ρ (xSeq n) (xSeq (n + 1)) kNext).symm
      have hδ1 : Tendsto (fun n ↦ P.forwardDelta ρ (xSeq (n + 1)) (xSeq (n + 2)) kNext)
          atTop (𝓝 0) := hδ0.comp (tendsto_add_atTop_nat 1)
      have harg : Tendsto (fun n ↦ ρ • P.layerResidual kNext (xSeq (n + 2)) -
          (P.forwardDelta ρ (xSeq (n + 1)) (xSeq (n + 2)) kNext -
            P.forwardDelta ρ (xSeq n) (xSeq (n + 1)) kNext)) atTop (𝓝 0) := by
        simpa using ((hr_next.comp (tendsto_add_atTop_nat 1)).const_smul ρ).sub (hδ1.sub hδ0)
      have hmap : Continuous (fun w : LayerDualSpace root P.edgeDim kNext ↦
          P.castLevelCLM (castSucc_eq_of_lt hd_lt)
            ((P.levelMatrixA kNext)ᵀ.toEuclideanLin w)) :=
        (P.castLevelCLM (castSucc_eq_of_lt hd_lt)).continuous.comp
          (P.levelMatrixA kNext)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous
      have hcomp := (hmap.tendsto 0).comp harg
      have h0 : P.castLevelCLM (castSucc_eq_of_lt hd_lt)
          ((P.levelMatrixA kNext)ᵀ.toEuclideanLin 0) = 0 := by
        rw [map_zero, map_zero]
      rw [h0] at hcomp
      exact hcomp
    have hdx_bdd_or_inner : ∀ n : ℕ,
        ρ * ⟪P.layerResidual k (xSeq (n + 2)),
          (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ ≤
        - ⟪err n, xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ := by
      intro n
      obtain ⟨hf0, hy0⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
      obtain ⟨hf1, hy1⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj (n + 1)
      have hsub0 := P.forwardStep_subdifferential hf0 d
      have hsub1 := P.forwardStep_subdifferential hf1 d
      rw [← hy0] at hsub0
      rw [← hy1] at hsub1
      have hmono := lemma_convex hsub1 hsub0
      have hd_pos : 0 < d.1 := by simp [d]
      have hdual_d : ∀ y : P.DualVec,
          P.dualAdjointTerm y d =
            P.castLevelCLM (castSucc_eq_of_lt hd_lt)
              ((P.levelMatrixA kNext)ᵀ.toEuclideanLin (y kNext)) +
              (P.levelMatrixB k)ᵀ.toEuclideanLin (y k) := by
        intro y
        rw [P.dualAdjointTerm_def]
        simp only [hd_lt, hd_pos, ↓reduceDIte]
        congr 1
        exact (P.castLevelCLM_apply (castSucc_eq_of_lt hd_lt) _).symm
      have hfda_d : ∀ x₁ x₂ : P.PrimalVec,
          P.forwardDeltaAdjointTerm ρ x₁ x₂ d =
            P.castLevelCLM (castSucc_eq_of_lt hd_lt)
              ((P.levelMatrixA kNext)ᵀ.toEuclideanLin (P.forwardDelta ρ x₁ x₂ kNext)) := by
        intro x₁ x₂
        rw [P.forwardDeltaAdjointTerm_of_lt ρ x₁ x₂ hd_lt]
        exact (P.castLevelCLM_apply (castSucc_eq_of_lt hd_lt) _).symm
      have hdy_next : ySeq (n + 2) kNext - ySeq (n + 1) kNext =
          ρ • P.layerResidual kNext (xSeq (n + 2)) := by
        rw [hy1, P.backwardDualUpdate_def]; abel
      have hvec_eq : (-(P.dualAdjointTerm (ySeq (n + 2)) d -
            P.forwardDeltaAdjointTerm ρ (xSeq (n + 1)) (xSeq (n + 2)) d) -
          -(P.dualAdjointTerm (ySeq (n + 1)) d -
            P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d)) =
          - err n - (P.levelMatrixB k)ᵀ.toEuclideanLin (ySeq (n + 2) k - ySeq (n + 1) k) := by
        rw [hdual_d (ySeq (n + 2)), hdual_d (ySeq (n + 1)),
          hfda_d (xSeq (n + 1)) (xSeq (n + 2)), hfda_d (xSeq n) (xSeq (n + 1))]
        dsimp only [err]
        rw [← hdy_next]
        simp only [map_sub]
        abel
      rw [hvec_eq, inner_sub_left, inner_neg_left] at hmono
      have hinB : ⟪(P.levelMatrixB k)ᵀ.toEuclideanLin (ySeq (n + 2) k - ySeq (n + 1) k),
          xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ =
          ρ * ⟪P.layerResidual k (xSeq (n + 2)),
            (P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ := by
        have hdy : ySeq (n + 2) k - ySeq (n + 1) k = ρ • P.layerResidual k (xSeq (n + 2)) := by
          rw [hy1, P.backwardDualUpdate_def]; abel
        rw [hdy, map_smul, real_inner_smul_left, real_inner_comm,
          ← inner_matrix_toEuclideanLin, real_inner_comm]
      rw [hinB] at hmono
      linarith
    obtain ⟨c, hc_pos, hc_le⟩ :=
      exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose (hB k)
    have hstep_sq : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2))‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(P.levelMatrixB k).toEuclideanLin
          (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ ^ 2) atTop (𝓝 0) := by
      have hlim_rhs : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2)) -
            (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ ^ 2 +
          (2 / (ρ ^ 2 * c ^ 2)) * ‖err n‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2)) -
            (P.levelMatrixB k).toEuclideanLin (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖)
            atTop (𝓝 0) :=
          (norm_zero (E := LayerDualSpace root P.edgeDim k)) ▸ hshift.norm
        have h2 : Tendsto (fun n ↦ ‖err n‖) atTop (𝓝 0) :=
          (norm_zero (E := LevelSpace P.nodeDim G root d)) ▸ herr_zero.norm
        simpa using (h1.pow 2).add ((h2.pow 2).const_mul (2 / (ρ ^ 2 * c ^ 2)))
      refine squeeze_zero
        (fun n ↦ add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
        (fun n ↦ ?_) hlim_rhs
      have hin := hdx_bdd_or_inner n
      have hcs : - ⟪err n, xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ ≤
          ‖err n‖ * ‖xSeq (n + 2) k.succ - xSeq (n + 1) k.succ‖ := by
        have h1 : -⟪err n, xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ ≤
            |⟪err n, xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ| := neg_le_abs _
        have h2 : |⟪err n, xSeq (n + 2) d - xSeq (n + 1) d⟫_ℝ| ≤
            ‖err n‖ * ‖xSeq (n + 2) d - xSeq (n + 1) d‖ :=
          abs_real_inner_le_norm (err n) (xSeq (n + 2) d - xSeq (n + 1) d)
        exact h1.trans h2
      have hB_lb : ‖xSeq (n + 2) k.succ - xSeq (n + 1) k.succ‖ ≤
          (1 / c) * ‖(P.levelMatrixB k).toEuclideanLin
            (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact hc_le _
      have hin_ub : 2 * ⟪P.layerResidual k (xSeq (n + 2)),
          (P.levelMatrixB k).toEuclideanLin
            (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ ≤
          (2 / (ρ * c)) * ‖err n‖ *
            ‖(P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ := by
        have h1 : ρ * ⟪P.layerResidual k (xSeq (n + 2)),
            (P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ ≤
            ‖err n‖ * ((1 / c) * ‖(P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖) :=
          hin.trans (hcs.trans (mul_le_mul_of_nonneg_left hB_lb (norm_nonneg _)))
        have h2 : ⟪P.layerResidual k (xSeq (n + 2)),
            (P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)⟫_ℝ ≤
            (‖err n‖ * ((1 / c) * ‖(P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖)) / ρ :=
          (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact h1)
        have halg : (‖err n‖ * (1 / c * ‖(P.levelMatrixB k).toEuclideanLin
            (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖)) / ρ =
            (1 / (ρ * c)) * ‖err n‖ *
              ‖(P.levelMatrixB k).toEuclideanLin
                (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ := by
          field_simp [hρ.ne', hc_pos.ne']
        have hmul2 : 2 * ((1 / (ρ * c)) * ‖err n‖ *
            ‖(P.levelMatrixB k).toEuclideanLin
              (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖) =
            (2 / (ρ * c)) * ‖err n‖ *
              ‖(P.levelMatrixB k).toEuclideanLin
                (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖ := by ring
        linarith
      set nr := ‖P.layerResidual k (xSeq (n + 2))‖
      set nb := ‖(P.levelMatrixB k).toEuclideanLin
        (xSeq (n + 2) k.succ - xSeq (n + 1) k.succ)‖
      have hyoung : (2 / (ρ * c)) * ‖err n‖ * nb ≤
          (2 / (ρ ^ 2 * c ^ 2)) * ‖err n‖ ^ 2 + (1 / 2 : ℝ) * nb ^ 2 := by
        have hsq_nn : 0 ≤ ((2 / (ρ * c)) * ‖err n‖ - nb) ^ 2 := sq_nonneg _
        have hexp : ((2 / (ρ * c)) * ‖err n‖ - nb) ^ 2 =
            2 * ((2 / (ρ ^ 2 * c ^ 2)) * ‖err n‖ ^ 2 + (1 / 2 : ℝ) * nb ^ 2 -
              (2 / (ρ * c)) * ‖err n‖ * nb) := by
          field_simp [hρ.ne', hc_pos.ne']; ring
        linarith
      rw [norm_sub_sq_real]
      linarith
    have hr_sq : Tendsto (fun n ↦ ‖P.layerResidual k (xSeq (n + 2))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun n ↦ le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))) hstep_sq
    have hr_shift : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 2))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖P.layerResidual k (xSeq (n + 2))‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hr_sq
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hr_all : Tendsto (fun n ↦ P.layerResidual k (xSeq (n + 1))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hr_shift
    have hBx : Tendsto (fun n ↦ (P.levelMatrixB k).toEuclideanLin
        (xSeq (n + 1) k.succ - xSeq n k.succ)) atTop (𝓝 0) := by
      have := hr_all.sub hcomb
      simpa [sub_sub_cancel] using this
    have hx_norm : Tendsto (fun n ↦ ‖xSeq (n + 1) k.succ - xSeq n k.succ‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ ‖(P.levelMatrixB k).toEuclideanLin
          (xSeq (n + 1) k.succ - xSeq n k.succ)‖ / c) atTop (𝓝 0) := by
        have hbn : Tendsto (fun n ↦ ‖(P.levelMatrixB k).toEuclideanLin
            (xSeq (n + 1) k.succ - xSeq n k.succ)‖) atTop (𝓝 0) :=
          (norm_zero (E := LayerDualSpace root P.edgeDim k)) ▸ hBx.norm
        simpa [zero_div] using hbn.div_const c
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hc_le _)) hdiv
    exact ⟨hr_all, tendsto_zero_iff_norm_tendsto_zero.mpr hx_norm⟩

end RecursiveConvergence

/-! ### 3. Boundedness, Cluster Points, and Theorem 1 (Section 4.1 & Appendix B) -/

section Theorem1

/-- Monotonicity `V^n ≤ V^0` along any hADMM trajectory (`appendix.tex:323`). -/
theorem lyapunovV_le_init {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) (n : ℕ) :
    P.lyapunovV ρ (xSeq n) xStar (ySeq n) yStar ≤
      P.lyapunovV ρ (xSeq 0) xStar (ySeq 0) yStar := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
    have hdec := P.lyapunov_step_decrease hρ hkkt hf
    dsimp only at hdec
    rw [← hy] at hdec
    have hnn : 0 ≤ ρ * ∑ k : Fin (treeDepth G root - 1),
        ‖P.layerResidual k (xSeq (n + 1)) -
          (P.levelMatrixB k).toEuclideanLin (xSeq (n + 1) k.succ - xSeq n k.succ)‖ ^ 2 :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- **Boundedness of primal and dual sequences under Scenario 1** (`appendix.tex:336-342`). -/
theorem bounded_primal_dual_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    Bornology.IsBounded (Set.range fun n ↦ (xSeq n, ySeq n)) := by
  obtain ⟨hA0, hBall⟩ := P.isScenario1_def.mp hS1
  rw [Metric.isBounded_range_iff]
  let V0 := P.lyapunovV ρ (xSeq 0) xStar (ySeq 0) yStar
  have hV0_nn : 0 ≤ V0 := P.lyapunovV_nonneg hρ (xSeq 0) xStar (ySeq 0) yStar
  -- Bound ySeq n k for every k and n:
  have hy_bdd : ∀ k : Fin (treeDepth G root - 1), ∃ Cy : ℝ, ∀ n : ℕ, ‖ySeq n k‖ ≤ Cy := by
    intro k
    refine ⟨Real.sqrt (ρ * V0) + ‖yStar k‖, fun n ↦ ?_⟩
    have hle := P.lyapunovV_le_init hρ hkkt htraj n
    have hk_le : P.lyapunovLayerV ρ (xSeq n) xStar (ySeq n) yStar k ≤ V0 :=
      (Finset.single_le_sum (fun k' _ ↦ P.lyapunovLayerV_nonneg hρ _ _ _ _ k')
        (Finset.mem_univ k)).trans hle
    have hsq : ‖P.tildeY (ySeq n) yStar k‖ ^ 2 ≤ ρ * V0 := by
      unfold lyapunovLayerV at hk_le
      have h1 : (1 / ρ) * ‖P.tildeY (ySeq n) yStar k‖ ^ 2 ≤ V0 := by
        linarith [mul_nonneg hρ.le (sq_nonneg ‖P.tildeX (xSeq n) xStar k‖)]
      have hmul := mul_le_mul_of_nonneg_left h1 hρ.le
      rwa [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at hmul
    have hnorm : ‖ySeq n k - yStar k‖ ≤ Real.sqrt (ρ * V0) :=
      Real.le_sqrt_of_sq_le hsq
    calc ‖ySeq n k‖ = ‖(ySeq n k - yStar k) + yStar k‖ := by abel_nf
      _ ≤ ‖ySeq n k - yStar k‖ + ‖yStar k‖ := norm_add_le _ _
      _ ≤ Real.sqrt (ρ * V0) + ‖yStar k‖ := by linarith
  -- Bound xSeq n k.succ for all k and n:
  have hx_succ_bdd : ∀ k : Fin (treeDepth G root - 1),
      ∃ Cx : ℝ, ∀ n : ℕ, ‖xSeq n k.succ‖ ≤ Cx := by
    intro k
    obtain ⟨c, hc_pos, hc_le⟩ :=
      exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose (hBall k)
    refine ⟨Real.sqrt (V0 / ρ) / c + ‖xStar k.succ‖, fun n ↦ ?_⟩
    have hle := P.lyapunovV_le_init hρ hkkt htraj n
    have hk_le : P.lyapunovLayerV ρ (xSeq n) xStar (ySeq n) yStar k ≤ V0 :=
      (Finset.single_le_sum (fun k' _ ↦ P.lyapunovLayerV_nonneg hρ _ _ _ _ k')
        (Finset.mem_univ k)).trans hle
    have hsq : ‖P.tildeX (xSeq n) xStar k‖ ^ 2 ≤ V0 / ρ := by
      unfold lyapunovLayerV at hk_le
      have h1 : ρ * ‖P.tildeX (xSeq n) xStar k‖ ^ 2 ≤ V0 := by
        linarith [mul_nonneg (one_div_nonneg.mpr hρ.le) (sq_nonneg ‖P.tildeY (ySeq n) yStar k‖)]
      exact (le_div_iff₀ hρ).mpr (by linarith)
    have htx : ‖P.tildeX (xSeq n) xStar k‖ ≤ Real.sqrt (V0 / ρ) :=
      Real.le_sqrt_of_sq_le hsq
    have hdx : ‖xSeq n k.succ - xStar k.succ‖ ≤ Real.sqrt (V0 / ρ) / c := by
      rw [le_div_iff₀ hc_pos, mul_comm]
      exact (hc_le _).trans htx
    calc ‖xSeq n k.succ‖ = ‖(xSeq n k.succ - xStar k.succ) + xStar k.succ‖ := by abel_nf
      _ ≤ ‖xSeq n k.succ - xStar k.succ‖ + ‖xStar k.succ‖ := norm_add_le _ _
      _ ≤ Real.sqrt (V0 / ρ) / c + ‖xStar k.succ‖ := by linarith
  -- Bound xSeq n 0 using r_0(xSeq n) -> 0, xSeq n 1 bounded, and A_0 full column rank:
  let k₀ : Fin (treeDepth G root - 1) := ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩
  let d₀ : Fin (treeDepth G root) := k₀.castSucc
  have hr₀_lim := (P.tendsto_layerResidual_and_succ_sub_zero hρ hBall hkkt htraj k₀).1
  have hr₀_bdd : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ n : ℕ, ‖P.layerResidual k₀ (xSeq n)‖ ≤ Cr := by
    have hnorm_lim : Tendsto (fun n ↦ ‖P.layerResidual k₀ (xSeq (n + 1))‖) atTop (𝓝 0) :=
      (norm_zero (E := LayerDualSpace root P.edgeDim k₀)) ▸ hr₀_lim.norm
    rw [Metric.tendsto_atTop] at hnorm_lim
    obtain ⟨N, hN⟩ := hnorm_lim 1 zero_lt_one
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let Cfin : ℝ := (Finset.range (N + 1)).sup' hne
      (fun n ↦ ‖P.layerResidual k₀ (xSeq n)‖)
    refine ⟨max Cfin 1, le_max_of_le_right zero_le_one, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact le_max_of_le_left
        (Finset.le_sup' (fun m ↦ ‖P.layerResidual k₀ (xSeq m)‖) (Finset.mem_range.mpr (by omega)))
    · have hge : N ≤ n - 1 := by omega
      have hdist := hN (n - 1) hge
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      exact le_max_of_le_right hdist.le
  obtain ⟨Cr, hCr_nn, hCr⟩ := hr₀_bdd
  obtain ⟨Cx1, hCx1⟩ := hx_succ_bdd k₀
  obtain ⟨cA, hcA_pos, hcA_le⟩ :=
    exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose hA0
  have hx0_bdd : ∃ C0 : ℝ, ∀ n : ℕ, ‖xSeq n d₀‖ ≤ C0 := by
    let Bnorm := ‖(P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap‖
    refine ⟨(Cr + Bnorm * |Cx1| + ‖P.levelVectorC k₀‖) / cA, fun n ↦ ?_⟩
    have hr_n : ‖P.layerResidual k₀ (xSeq n)‖ ≤ Cr := hCr n
    have hAx_eq : (P.levelMatrixA k₀).toEuclideanLin (xSeq n d₀) =
        P.layerResidual k₀ (xSeq n) -
          (P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ) + P.levelVectorC k₀ := by
      dsimp only [d₀]
      rw [P.layerResidual_def]
      abel
    have hAx_norm : ‖(P.levelMatrixA k₀).toEuclideanLin (xSeq n d₀)‖ ≤
        Cr + Bnorm * |Cx1| + ‖P.levelVectorC k₀‖ := by
      rw [hAx_eq]
      have hB_app : ‖(P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ)‖ ≤ Bnorm * |Cx1| := by
        calc ‖(P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ)‖
            ≤ Bnorm * ‖xSeq n k₀.succ‖ :=
              (P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap.le_opNorm _
          _ ≤ Bnorm * |Cx1| :=
              mul_le_mul_of_nonneg_left ((hCx1 n).trans (le_abs_self Cx1)) (norm_nonneg _)
      calc ‖P.layerResidual k₀ (xSeq n) -
              (P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ) + P.levelVectorC k₀‖
          ≤ ‖P.layerResidual k₀ (xSeq n) -
              (P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ)‖ + ‖P.levelVectorC k₀‖ :=
            norm_add_le _ _
        _ ≤ ‖P.layerResidual k₀ (xSeq n)‖ +
              ‖(P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ)‖ + ‖P.levelVectorC k₀‖ := by
            linarith [norm_sub_le (P.layerResidual k₀ (xSeq n))
              ((P.levelMatrixB k₀).toEuclideanLin (xSeq n k₀.succ))]
        _ ≤ Cr + Bnorm * |Cx1| + ‖P.levelVectorC k₀‖ := by linarith
    rw [le_div_iff₀ hcA_pos, mul_comm]
    exact (hcA_le _).trans hAx_norm
  -- Combine levelwise bounds into a uniform sup-norm bound on PrimalVec × DualVec:
  have hx_all : ∀ d : Fin (treeDepth G root), ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ n : ℕ, ‖xSeq n d‖ ≤ Cd := by
    intro d
    by_cases hd : d.1 = 0
    · obtain ⟨C0, hC0⟩ := hx0_bdd
      have hdeq : d = d₀ := Fin.ext hd
      subst hdeq
      exact ⟨|C0|, abs_nonneg _, fun n ↦ (hC0 n).trans (le_abs_self _)⟩
    · have hpos : 0 < d.1 := Nat.pos_of_ne_zero hd
      let k : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) d.isLt⟩
      obtain ⟨Cx, hCx⟩ := hx_succ_bdd k
      have hk_eq : k.succ = d := succ_eq_of_pos hpos
      rw [hk_eq] at hCx
      exact ⟨|Cx|, abs_nonneg _, fun n ↦ (hCx n).trans (le_abs_self _)⟩
  choose Cx_fn hCx_nn hCx_bd using hx_all
  choose Cy_fn hCy_bd using hy_bdd
  let M_x : ℝ := ∑ d : Fin (treeDepth G root), Cx_fn d
  let M_y : ℝ := ∑ k : Fin (treeDepth G root - 1), |Cy_fn k|
  refine ⟨2 * (M_x + M_y), fun n m ↦ ?_⟩
  have hnx : ∀ q : ℕ, ‖xSeq q‖ ≤ M_x := fun q ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun d _ ↦ hCx_nn d)).mpr fun d ↦
      (hCx_bd d q).trans (Finset.single_le_sum (fun d' _ ↦ hCx_nn d') (Finset.mem_univ d))
  have hny : ∀ q : ℕ, ‖ySeq q‖ ≤ M_y := fun q ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)).mpr fun k ↦
      ((hCy_bd k q).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun k' _ ↦ abs_nonneg (Cy_fn k')) (Finset.mem_univ k))
  have hM_x : 0 ≤ M_x := Finset.sum_nonneg fun d _ ↦ hCx_nn d
  have hM_y : 0 ≤ M_y := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hdist0 : ∀ q : ℕ, dist (xSeq q, ySeq q) (0, 0) ≤ M_x + M_y := fun q ↦ by
    have hpair : dist (xSeq q, ySeq q) (0, 0) = max (dist (xSeq q) 0) (dist (ySeq q) 0) :=
      Prod.dist_eq
    rw [hpair, dist_zero_right, dist_zero_right]
    exact max_le (by linarith [hnx q, hM_y]) (by linarith [hny q, hM_x])
  calc dist (xSeq n, ySeq n) (xSeq m, ySeq m)
      ≤ dist (xSeq n, ySeq n) (0, 0) + dist (0, 0) (xSeq m, ySeq m) := dist_triangle _ _ _
    _ = dist (xSeq n, ySeq n) (0, 0) + dist (xSeq m, ySeq m) (0, 0) := by rw [dist_comm (0, 0)]
    _ ≤ (M_x + M_y) + (M_x + M_y) := add_le_add (hdist0 n) (hdist0 m)
    _ = 2 * (M_x + M_y) := by ring

omit [DecidableEq V] in
/-- Closedness of the subdifferential graph for `P.levelCost d` on `LevelSpace`
(`appendix.tex:348`, Rockafellar Theorem 24.4 via `TauCeti.isClosed_setOf_mem_subdifferential`). -/
theorem isClosed_subdifferential_levelCost (d : Fin (treeDepth G root)) :
    IsClosed {p : LevelSpace P.nodeDim G root d × LevelSpace P.nodeDim G root d |
      p.2 ∈ TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
        (fun z ↦ (P.levelCost d z : EReal)) p.1} := by
  have hconv : ConvexOn ℝ Set.univ (P.levelCost d) := P.convexOn_levelCost d
  have hcont : ContinuousOn (fun z : LevelSpace P.nodeDim G root d ↦
      ((P.levelCost d z : EReal)).toReal) Set.univ := by
    simpa only [EReal.toReal_coe] using ConvexOn.continuousOn isOpen_univ hconv
  have hcl := TauCeti.isClosed_setOf_mem_subdifferential
    (f := fun z : LevelSpace P.nodeDim G root d ↦ (P.levelCost d z : EReal))
    (fun _ ↦ EReal.coe_ne_bot _) isClosed_univ
    (fun _ _ ↦ EReal.coe_ne_top _) hcont
  simpa only [Set.mem_univ, true_and] using hcl

private lemma eq_of_mapClusterPt_of_tendsto {ι X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X} {l : Filter ι} {u : ι → X} (hc : MapClusterPt a l u) (ht : Tendsto u l (𝓝 b)) :
    a = b := by
  rw [mapClusterPt_iff_ultrafilter] at hc
  obtain ⟨U, hU, hUt⟩ := hc
  exact tendsto_nhds_unique hUt (ht.mono_left hU)

private lemma continuous_dualAdjointTerm (d : Fin (treeDepth G root)) :
    Continuous (fun y : P.DualVec ↦ P.dualAdjointTerm y d) := by
  have hfn : (fun y : P.DualVec ↦ P.dualAdjointTerm y d) =
      (fun y : P.DualVec ↦
        (if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          P.castLevelCLM (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (y k₁))
        else 0) +
        (if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          P.castLevelCLM (succ_eq_of_pos h₀) ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (y k₀))
        else 0)) := by
    funext y
    rw [P.dualAdjointTerm_def]
    congr 1
    · split_ifs with h₁
      · exact (P.castLevelCLM_apply (castSucc_eq_of_lt h₁) _).symm
      · rfl
    · split_ifs with h₀
      · exact (P.castLevelCLM_apply (succ_eq_of_pos h₀) _).symm
      · rfl
  rw [hfn]
  refine Continuous.add ?_ ?_
  · split_ifs with h₁
    · exact (P.castLevelCLM _).continuous.comp
        (((P.levelMatrixA _ )ᵀ.toEuclideanLin.toContinuousLinearMap.continuous).comp
          (continuous_apply _))
    · exact continuous_const
  · split_ifs with h₀
    · exact (P.castLevelCLM _).continuous.comp
        (((P.levelMatrixB _ )ᵀ.toEuclideanLin.toContinuousLinearMap.continuous).comp
          (continuous_apply _))
    · exact continuous_const

/-- **Cluster-point KKT membership** (`appendix.tex:344-350`): every cluster point `(xBar, yBar)`
of `(xSeq n, ySeq n)` belongs to `\mathcal{O}^\star`. -/
theorem clusterPt_mem_OStar {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ∀ k : Fin (treeDepth G root - 1), (P.levelMatrixB k)ᵀ.HasFullRowRank)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq)
    {xBar : P.PrimalVec} {yBar : P.DualVec}
    (hclus : MapClusterPt (xBar, yBar) atTop (fun n ↦ (xSeq n, ySeq n))) :
    (xBar, yBar) ∈ P.OStar := by
  have hshift_clus : MapClusterPt (xBar, yBar) atTop (fun n ↦ (xSeq (n + 1), ySeq (n + 1))) := by
    rw [mapClusterPt_iff_frequently] at hclus ⊢
    intro s hs
    have hfreq := hclus s hs
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    obtain ⟨m, hm, hms⟩ := hfreq (N + 1)
    exact ⟨m - 1, by omega, by simpa [show m - 1 + 1 = m by omega] using hms⟩
  have hres_lim := fun k ↦ (P.tendsto_layerResidual_and_succ_sub_zero hρ hB hkkt htraj k).1
  have hdx_lim := fun k ↦ (P.tendsto_layerResidual_and_succ_sub_zero hρ hB hkkt htraj k).2
  have hfeas_bar : P.IsLevelFeasible xBar := by
    rw [P.isLevelFeasible_iff_layerResidual_eq_zero]
    intro k
    have hcont_res : Continuous (fun p : P.PrimalVec × P.DualVec ↦ P.layerResidual k p.1) := by
      have hfn : (fun p : P.PrimalVec × P.DualVec ↦ P.layerResidual k p.1) = fun p ↦
          (P.levelMatrixA k).toEuclideanLin (p.1 k.castSucc) +
            (P.levelMatrixB k).toEuclideanLin (p.1 k.succ) - P.levelVectorC k :=
        funext fun p ↦ P.layerResidual_def k p.1
      rw [hfn]
      have hcA : Continuous (fun p : P.PrimalVec × P.DualVec ↦
          (P.levelMatrixA k).toEuclideanLin (p.1 k.castSucc)) :=
        (P.levelMatrixA k).toEuclideanLin.toContinuousLinearMap.continuous.comp
          ((continuous_apply k.castSucc).comp continuous_fst)
      have hcB : Continuous (fun p : P.PrimalVec × P.DualVec ↦
          (P.levelMatrixB k).toEuclideanLin (p.1 k.succ)) :=
        (P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap.continuous.comp
          ((continuous_apply k.succ).comp continuous_fst)
      exact (hcA.add hcB).sub continuous_const
    have hclus_res : MapClusterPt (P.layerResidual k xBar) atTop
        (fun n ↦ P.layerResidual k (xSeq (n + 1))) :=
      hcont_res.continuousAt.mapClusterPt hshift_clus
    exact eq_of_mapClusterPt_of_tendsto hclus_res (hres_lim k)
  rw [P.mem_OStar_iff, P.isKKTPoint_def]
  refine ⟨fun d ↦ ?_, hfeas_bar⟩
  have hfda_lim : Tendsto (fun n ↦ P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d)
      atTop (𝓝 0) := by
    by_cases h₁ : d.1 + 1 < treeDepth G root
    · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      have hlinB : Continuous (fun w : LevelSpace P.nodeDim G root k₁.succ ↦
          (P.levelMatrixB k₁).toEuclideanLin w) :=
        (P.levelMatrixB k₁).toEuclideanLin.toContinuousLinearMap.continuous
      have hB0 : Tendsto (fun n ↦ (P.levelMatrixB k₁).toEuclideanLin
          (xSeq (n + 1) k₁.succ - xSeq n k₁.succ)) atTop (𝓝 0) := by
        have hc := (hlinB.tendsto 0).comp (hdx_lim k₁)
        rw [map_zero] at hc
        exact hc
      have hδ0 : Tendsto (fun n ↦ P.forwardDelta ρ (xSeq n) (xSeq (n + 1)) k₁) atTop (𝓝 0) := by
        have hsmul : Tendsto (fun n ↦ ρ • (P.levelMatrixB k₁).toEuclideanLin
            (xSeq (n + 1) k₁.succ - xSeq n k₁.succ)) atTop (𝓝 0) := by
          simpa [smul_zero] using hB0.const_smul ρ
        exact hsmul.congr fun n ↦ (P.forwardDelta_def ρ (xSeq n) (xSeq (n + 1)) k₁).symm
      have hmap : Continuous (fun w : LayerDualSpace root P.edgeDim k₁ ↦
          P.castLevelCLM (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin w)) :=
        (P.castLevelCLM (castSucc_eq_of_lt h₁)).continuous.comp
          (P.levelMatrixA k₁)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous
      have hcomp := (hmap.tendsto 0).comp hδ0
      have h0 : P.castLevelCLM (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin 0) = 0 := by
        rw [map_zero, map_zero]
      rw [h0] at hcomp
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      exact (P.castLevelCLM_apply (castSucc_eq_of_lt h₁) _).trans
        (P.forwardDeltaAdjointTerm_of_lt ρ (xSeq n) (xSeq (n + 1)) h₁).symm
    · have hfn : (fun n ↦ P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d) = fun _ ↦ 0 := by
        have hdlast : d = ⟨treeDepth G root - 1,
            Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := by
          ext; simp; have := d.isLt; omega
        subst hdlast
        exact funext fun n ↦ P.forwardDeltaAdjointTerm_last ρ (xSeq n) (xSeq (n + 1))
      rw [hfn]; exact tendsto_const_nhds
  rw [mapClusterPt_iff_ultrafilter] at hshift_clus
  obtain ⟨U, hU, hUt⟩ := hshift_clus
  have hx_U : Tendsto (fun n ↦ xSeq (n + 1) d) U (𝓝 (xBar d)) :=
    ((continuous_apply d).comp continuous_fst).continuousAt.tendsto.comp hUt
  have hdual_U : Tendsto (fun n ↦ P.dualAdjointTerm (ySeq (n + 1)) d) U
      (𝓝 (P.dualAdjointTerm yBar d)) :=
    ((P.continuous_dualAdjointTerm d).comp continuous_snd).continuousAt.tendsto.comp hUt
  have hfda_U : Tendsto (fun n ↦ P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d) U (𝓝 0) :=
    hfda_lim.mono_left hU
  have hg_U : Tendsto (fun n ↦ -(P.dualAdjointTerm (ySeq (n + 1)) d -
      P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d)) U
      (𝓝 (-(P.dualAdjointTerm yBar d))) := by
    simpa [sub_zero] using (hdual_U.sub hfda_U).neg
  have hpair_U : Tendsto (fun n ↦ (xSeq (n + 1) d,
      -(P.dualAdjointTerm (ySeq (n + 1)) d -
        P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d))) U
      (𝓝 (xBar d, -(P.dualAdjointTerm yBar d))) :=
    hx_U.prodMk_nhds hg_U
  have hmem_all : ∀ n : ℕ, (xSeq (n + 1) d,
      -(P.dualAdjointTerm (ySeq (n + 1)) d -
        P.forwardDeltaAdjointTerm ρ (xSeq n) (xSeq (n + 1)) d)) ∈
      {p : LevelSpace P.nodeDim G root d × LevelSpace P.nodeDim G root d |
        p.2 ∈ TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
          (fun z ↦ (P.levelCost d z : EReal)) p.1} := by
    intro n
    obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
    have hsub := P.forwardStep_subdifferential hf d
    rwa [← hy] at hsub
  exact (P.isClosed_subdifferential_levelCost d).mem_of_tendsto hpair_U
    (Eventually.of_forall hmem_all)

/-- **Theorem 1 (`\ref{thm:converge}`, part 1, `main.tex:692-695`)**:
Under Scenario 1 (`\ref{scn:convex_rank}`), if `\mathcal{O}^\star` is nonempty, then along any
hADMM trajectory (`Algorithm \ref{alg:hier}`):
1. `{(xSeq n, ySeq n)}` is bounded;
2. `layerResidual k (xSeq n) → 0` as `n → ∞` for every layer `k`;
3. every cluster point of `(xSeq n, ySeq n)` belongs to `\mathcal{O}^\star` (and at least one
   cluster point exists). -/
theorem theorem_converge [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (hOStar : P.OStar.Nonempty)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    Bornology.IsBounded (Set.range fun n ↦ (xSeq n, ySeq n)) ∧
      (∀ k : Fin (treeDepth G root - 1),
        Tendsto (fun n ↦ P.layerResidual k (xSeq n)) atTop (𝓝 0)) ∧
      (∃ pBar ∈ P.OStar, MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n))) ∧
      (∀ pBar : P.PrimalVec × P.DualVec,
        MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n)) → pBar ∈ P.OStar) := by
  obtain ⟨_, hBall⟩ := P.isScenario1_def.mp hS1
  obtain ⟨⟨xStar, yStar⟩, hkkt⟩ := hOStar
  rw [P.mem_OStar_iff] at hkkt
  have hbdd := P.bounded_primal_dual_of_isScenario1 hρ hS1 hkkt htraj
  have hres : ∀ k : Fin (treeDepth G root - 1),
      Tendsto (fun n ↦ P.layerResidual k (xSeq n)) atTop (𝓝 0) := fun k ↦ by
    have h1 := (P.tendsto_layerResidual_and_succ_sub_zero hρ hBall hkkt htraj k).1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  have hclus_mem : ∀ pBar : P.PrimalVec × P.DualVec,
      MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n)) → pBar ∈ P.OStar := fun ⟨xB, yB⟩ hc ↦
    P.clusterPt_mem_OStar hρ hBall hkkt htraj hc
  have hex_clus : ∃ pBar ∈ P.OStar, MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n)) := by
    have hcl_bdd : Bornology.IsBounded (closure (Set.range fun n ↦ (xSeq n, ySeq n))) :=
      hbdd.closure
    have hcomp : IsCompact (closure (Set.range fun n ↦ (xSeq n, ySeq n))) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hcl_bdd
    have hmap_le : Filter.map (fun n ↦ (xSeq n, ySeq n)) atTop ≤
        𝓟 (closure (Set.range fun n ↦ (xSeq n, ySeq n))) := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun n ↦ subset_closure ⟨n, rfl⟩
    obtain ⟨pBar, _, hp_clus⟩ := hcomp.exists_mapClusterPt hmap_le
    exact ⟨pBar, hclus_mem pBar hp_clus, hp_clus⟩
  exact ⟨hbdd, hres, hex_clus, hclus_mem⟩

/-- **Theorem 1 (`\ref{thm:converge}`, singleton case, `main.tex:694-695`)**:
Under Scenario 1, if `\mathcal{O}^\star = {pStar}` is a singleton, the entire sequence
`(xSeq n, ySeq n)` converges to `pStar`. -/
theorem theorem_converge_singleton [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) {pStar : P.PrimalVec × P.DualVec}
    (hSing : P.OStar = {pStar})
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    Tendsto (fun n ↦ (xSeq n, ySeq n)) atTop (𝓝 pStar) := by
  have hne : P.OStar.Nonempty := by rw [hSing]; exact Set.singleton_nonempty pStar
  obtain ⟨hbdd, _, _, hclus_mem⟩ := P.theorem_converge hρ hS1 hne htraj
  have hcomp : IsCompact (closure (Set.range fun n ↦ (xSeq n, ySeq n))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩) fun p _ hp ↦ ?_
  have hp_mem := hclus_mem p hp
  rwa [hSing, Set.mem_singleton_iff] at hp_mem

end Theorem1

/-! ### 4. Strong-Convexity Convergence: Theorem 2 (Section 4.1 & Appendix C) -/

section Theorem2

/-- **Strong one-step Lyapunov decrease `\eqref{eq:prf_strform}`** (`appendix.tex:362-366`):
under Scenario 2 (`\ref{scn:str_convex}`), for any KKT point `(xStar, yStar)` and `ρ > 0`:
`V^{k+1} + ρ⁻¹ ∑_k ‖ρ • r_k^{k+1} - δ_k^{k+1}‖^2 + 2 ∑_d α_d ‖x_d^{k+1} - x_d^\star‖^2 ≤ V^k`. -/
theorem lyapunov_step_strong_decrease {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    P.lyapunovV ρ xNext xStar yNext yStar +
      (1 / ρ) * (∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) +
      2 * (∑ d : Fin (treeDepth G root), α d * ‖xNext d - xStar d‖ ^ 2) ≤
      P.lyapunovV ρ x xStar y yStar := by
  intro yNext
  have hS2' := (P.isScenario2_def α).mp hS2
  -- Strong convexity lower bound \eqref{eq:prf_convex}:
  have hstr_d : ∀ d : Fin (treeDepth G root),
      P.levelCost d (xStar d) + ⟪-(P.dualAdjointTerm yStar d), xNext d - xStar d⟫_ℝ +
        α d * ‖xNext d - xStar d‖ ^ 2 ≤ P.levelCost d (xNext d) := by
    intro d
    have hg_eq := P.isKKTPoint_gradient_of_isScenario2 hS2 hkkt d
    have hfderiv : HasFDerivAt (P.levelCost d)
        (innerSL ℝ (gradient (P.levelCost d) (xStar d))) (xStar d) :=
      hasGradientAt_iff_hasFDerivAt.mp ((hS2' d).2.1 (xStar d)).hasGradientAt
    have hsc := (hS2' d).2.2.add_inner_add_half_le_of_hasFDerivAt hfderiv (xNext d)
    have htwo : (2 * α d) / 2 = α d := by ring
    rw [hg_eq, htwo] at hsc
    exact hsc
  have hsum_str := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hstr_d d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← P.totalObj_def, ← P.totalObj_def] at hsum_str
  -- First two terms cancel via KKT feasibility (appendix.tex:406-431):
  have hcancel : (∑ d : Fin (treeDepth G root),
        ⟪-(P.dualAdjointTerm yStar d), xNext d - xStar d⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) = 0 := by
    have h1 : (∑ d : Fin (treeDepth G root),
          ⟪-(P.dualAdjointTerm yStar d), xNext d - xStar d⟫_ℝ) =
        - ∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ := by
      have hcomm : (∑ d : Fin (treeDepth G root),
            ⟪-(P.dualAdjointTerm yStar d), xNext d - xStar d⟫_ℝ) =
          - ∑ d : Fin (treeDepth G root), ⟪xNext d - xStar d, P.dualAdjointTerm yStar d⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [inner_neg_left, real_inner_comm]
      rw [hcomm, P.sum_inner_sub_dualAdjointTerm xNext xStar yStar]
      have hfeas := (P.isLevelFeasible_iff_layerResidual_eq_zero xStar).mp
        ((P.isKKTPoint_def xStar yStar).mp hkkt).2
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hfeas k, sub_zero, real_inner_comm]
    linarith
  have hupper := P.totalObj_le_totalObj_add_g hf xStar
  have hineq : ∑ d : Fin (treeDepth G root), α d * ‖xNext d - xStar d‖ ^ 2 ≤
      (∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) := by
    linarith
  rw [P.g_plus_dual_residual_eq_half_lyapunov_diff hρ.ne'
    ((P.isKKTPoint_def xStar yStar).mp hkkt).2 x xNext y yStar] at hineq
  have hhalf : (1 / (2 * ρ)) * (∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) =
      (1 / 2 : ℝ) * ((1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2) := by ring
  rw [hhalf] at hineq
  linarith

/-- **Theorem 2 (`\ref{thm:convergence_strcon}`, `main.tex:705-708`)**:
Under Scenario 2 (`\ref{scn:str_convex}`) and feasibility (`∃ x₀, P.IsLevelFeasible x₀`),
`\eqref{prob:chain_mul_block_opt}` admits a unique minimizer `xStar`, and for every hADMM
trajectory (`Algorithm \ref{alg:hier}`) with `ρ > 0`, the primal sequence `xSeq n` converges to
`xStar` (`xSeq n d → xStar d` for all `d`, i.e., `Tendsto xSeq atTop (𝓝 xStar)`). -/
theorem theorem_convergence_strcon {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) (hfeas : ∃ x₀ : P.PrimalVec, P.IsLevelFeasible x₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧
      (∀ x' : P.PrimalVec, P.IsOptimal x' → x' = xStar) ∧
      Tendsto xSeq atTop (𝓝 xStar) := by
  have hS2' := (P.isScenario2_def α).mp hS2
  obtain ⟨xStar, hopt, huniq, yStar, hkkt⟩ :=
    P.exists_isOptimal_and_isKKTPoint_of_isScenario2 hS2 hfeas
  refine ⟨xStar, hopt, huniq, tendsto_pi_nhds.mpr fun d ↦ ?_⟩
  let v : ℕ → ℝ := fun n ↦ P.lyapunovV ρ (xSeq n) xStar (ySeq n) yStar
  let u : ℕ → ℝ := fun n ↦ 2 * (α d * ‖xSeq (n + 1) d - xStar d‖ ^ 2)
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ P.lyapunovV_nonneg hρ (xSeq n) xStar (ySeq n) yStar
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦
    mul_nonneg zero_le_two (mul_nonneg (hS2' d).1.le (sq_nonneg _))
  have hstep : ∀ n, v (n + 1) + u n ≤ v n := by
    intro n
    obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj n
    have hdec := P.lyapunov_step_strong_decrease hS2 hρ hkkt hf
    dsimp only at hdec
    rw [← hy] at hdec
    have hsingle : α d * ‖xSeq (n + 1) d - xStar d‖ ^ 2 ≤
        ∑ d' : Fin (treeDepth G root), α d' * ‖xSeq (n + 1) d' - xStar d'‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun d' : Fin (treeDepth G root) ↦ α d' * ‖xSeq (n + 1) d' - xStar d'‖ ^ 2)
        (fun d' _ ↦ mul_nonneg (hS2' d').1.le (sq_nonneg _))
        (Finset.mem_univ d)
    have hr_nn : 0 ≤ (1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k (xSeq (n + 1)) -
          P.forwardDelta ρ (xSeq n) (xSeq (n + 1)) k‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr hρ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [v, u]
    linarith
  have hu_zero := tendsto_zero_of_summable_bound hv_nn hu_nn hstep
  have hsq_zero : Tendsto (fun n ↦ ‖xSeq (n + 1) d - xStar d‖ ^ 2) atTop (𝓝 0) := by
    have hpos : 0 < 2 * α d := mul_pos two_pos (hS2' d).1
    have hmul : Tendsto (fun n ↦ (2 * α d)⁻¹ * u n) atTop (𝓝 0) := by
      simpa [mul_zero] using hu_zero.const_mul (2 * α d)⁻¹
    refine hmul.congr fun n ↦ ?_
    dsimp only [u]
    have hα : α d ≠ 0 := (hS2' d).1.ne'
    field_simp [hα]
  have hnorm_succ : Tendsto (fun n ↦ ‖xSeq (n + 1) d - xStar d‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖xSeq (n + 1) d - xStar d‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hsub_succ : Tendsto (fun n ↦ xSeq (n + 1) d - xStar d) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_succ
  have hx_succ : Tendsto (fun n ↦ xSeq (n + 1) d) atTop (𝓝 (xStar d)) := by
    simpa using hsub_succ.add (tendsto_const_nhds (x := xStar d))
  exact (tendsto_add_atTop_iff_nat 1).mp hx_succ

end Theorem2

end HierOptProblem

end Papers.arxiv_2609_09361
