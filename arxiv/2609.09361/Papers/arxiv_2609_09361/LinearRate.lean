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

public import Papers.arxiv_2609_09361.LinearRateMatrices
public import Papers.arxiv_2609_09361.TrajectoryExistence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt

/-!
# Linear Convergence Rate of hADMM (Theorem 3 and SDP Attainment)

Formalizes Section 4.2 (`\ref{thm:convergence_rate}`, `\eqref{thm:sdp}`, `\eqref{eq:lya_ctrc}`,
`\eqref{eq:lin-con}`) and Appendix D of `arXiv:2609.09361v2`:

- **Stepwise descent (`\eqref{eq:prf_rate12}`)**: `HierOptProblem.lyapunovVHat_step_decrease`,
  `\hat V^k - \hat V^{k+1} ≥ (\bm\eta^{k+1})ᵀ Ξ \bm\eta^{k+1}`.
- **Lyapunov contraction (`\eqref{eq:lya_ctrc}`)**: `HierOptProblem.lyapunovVHat_contraction_step`,
  `HierOptProblem.lyapunovVHat_contraction_iter`.
- **Primal error bounds (`\eqref{thm:x1_rate}`–`\eqref{eq:primal-rate-squared}`)**:
  `HierOptProblem.primalRateBeta`, `HierOptProblem.primalRateBetaMax`,
  `HierOptProblem.linearRateConst`, `HierOptProblem.sum_norm_sq_primal_error_le`.
- **Theorem 3 (`\ref{thm:convergence_rate}`)**: `HierOptProblem.theorem_convergence_rate`.
- **SDP optimal value (`\eqref{thm:sdp}`)**: `HierOptProblem.gammaStar`,
  `HierOptProblem.gammaStar_feasible`.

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

private lemma norm_toEuclideanLin_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ‖Aᵀ.toEuclideanLin y‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ := by
  have hadj : Aᵀ.toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.adjoint A.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪w, Aᵀ.toEuclideanLin z⟫_ℝ = ⟪A.toEuclideanLin w, z⟫_ℝ
    exact (inner_matrix_toEuclideanLin A w z).symm
  have hle := ContinuousLinearMap.le_opNorm Aᵀ.toEuclideanLin.toContinuousLinearMap y
  change ‖Aᵀ.toEuclideanLin y‖ ≤ ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ at hle
  rw [hadj, ContinuousLinearMap.adjoint.norm_map] at hle
  exact hle

private lemma dualAdjointTerm_sub_eq_tildeY (y₁ y₂ : P.DualVec) (d : Fin (treeDepth G root)) :
    P.dualAdjointTerm y₁ d - P.dualAdjointTerm y₂ d =
      P.dualAdjointTerm (fun k ↦ P.tildeY y₁ y₂ k) d := by
  have hcast_sub : ∀ {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
      (u v : LevelSpace P.nodeDim G root d₁),
      P.castLevelVec h u - P.castLevelVec h v = P.castLevelVec h (u - v) := by
    intro d₁ d₂ h u v; cases h; rfl
  rw [P.dualAdjointTerm_def, P.dualAdjointTerm_def, P.dualAdjointTerm_def]
  split_ifs with h₁ h₀
  · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    let k₀ : Fin (treeDepth G root - 1) :=
      ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
    have hA : P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (y₁ k₁)) -
        P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (y₂ k₁)) =
        P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY y₁ y₂ k₁)) := by
      rw [hcast_sub (castSucc_eq_of_lt h₁), ← map_sub, ← P.tildeY_def]
    have hB : P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (y₁ k₀)) -
        P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (y₂ k₀)) =
        P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (P.tildeY y₁ y₂ k₀)) := by
      rw [hcast_sub (succ_eq_of_pos h₀), ← map_sub, ← P.tildeY_def]
    change (P.castLevelVec (castSucc_eq_of_lt h₁) _ + P.castLevelVec (succ_eq_of_pos h₀) _) -
        (P.castLevelVec (castSucc_eq_of_lt h₁) _ + P.castLevelVec (succ_eq_of_pos h₀) _) =
        P.castLevelVec (castSucc_eq_of_lt h₁) _ + P.castLevelVec (succ_eq_of_pos h₀) _
    rw [← hA, ← hB]; abel
  · simp only [add_zero, P.tildeY_def, map_sub]
    exact hcast_sub _ _ _
  · simp only [zero_add, P.tildeY_def, map_sub]
    exact hcast_sub _ _ _
  · simp

/-- **Descent inequality `\eqref{eq:prf_rate12}`** (`appendix.tex:524-634`):
under Scenario 3 and admissible `(t, σ)`, a single forward–backward hADMM step satisfies
`\hat V^k - \hat V^{k+1} ≥ (\bm\eta^{k+1})ᵀ Ξ \bm\eta^{k+1}`. -/
theorem lyapunovVHat_step_decrease [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ t σ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    let η := P.etaVec ρ x xNext xStar yNext yStar
    P.lyapunovVHat ρ σ x xStar y yStar - P.lyapunovVHat ρ σ xNext xStar yNext yStar ≥
      η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) := by
  intro yNext η
  obtain ⟨hS2, hBnz, hLip⟩ := (P.isScenario3_def α l).mp hS3
  obtain ⟨ht0, ht1, hσ0, _⟩ := (P.validRateParams_def α t σ).mp hP
  have hfeas : P.IsLevelFeasible xStar := ((P.isKKTPoint_def xStar yStar).mp hkkt).2
  have hS2' := (P.isScenario2_def α).mp hS2
  have hgrad_diff : ∀ d : Fin (treeDepth G root),
      gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d) =
        -(P.dualAdjointTerm (fun k ↦ P.tildeY yNext yStar k) d -
          P.forwardDeltaAdjointTerm ρ x xNext d) := by
    intro d
    rw [P.forwardStep_gradient_of_isScenario2 hS2 hf d,
      P.isKKTPoint_gradient_of_isScenario2 hS2 hkkt d,
      ← P.dualAdjointTerm_sub_eq_tildeY yNext yStar d]
    abel
  have hLip_ineq : ∀ d : Fin (treeDepth G root), 0 < d.1 →
      ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤
        l d * ⟪xNext d - xStar d,
          gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := fun d hd ↦
    lemma_convex_lip (hLip d hd).1.le (P.convexOn_levelCost d) (hS2' d).2.1
      (hLip d hd).2 (xNext d) (xStar d)
  have hStr_ineq : ∀ d : Fin (treeDepth G root),
      α d * ‖xNext d - xStar d‖ ^ 2 ≤
        ⟪gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d),
          xNext d - xStar d⟫_ℝ := fun d ↦
    lemma_strong_convexity (hS2' d).1.le (hS2' d).2.1 (hS2' d).2.2 (xNext d) (xStar d)
  have hB_bound : ∀ k : Fin (treeDepth G root - 1),
      (α k.succ / ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
          ‖P.tildeX xNext xStar k‖ ^ 2 ≤
        α k.succ * ‖xNext k.succ - xStar k.succ‖ ^ 2 := by
    intro k
    have hBn_pos : 0 < ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hBnz k))
    have hnorm : ‖P.tildeX xNext xStar k‖ ≤
        ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ *
          ‖xNext k.succ - xStar k.succ‖ := by
      rw [P.tildeX_def]
      exact ContinuousLinearMap.le_opNorm (P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap _
    have hsq : ‖P.tildeX xNext xStar k‖ ^ 2 ≤
        ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖xNext k.succ - xStar k.succ‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) hnorm
      linarith [sq ‖P.tildeX xNext xStar k‖,
        sq ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖,
        sq ‖xNext k.succ - xStar k.succ‖]
    have hdiv : ‖P.tildeX xNext xStar k‖ ^ 2 /
          ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        ‖xNext k.succ - xStar k.succ‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hBn_pos)]; linarith
    calc (α k.succ / ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
            ‖P.tildeX xNext xStar k‖ ^ 2
        = α k.succ * (‖P.tildeX xNext xStar k‖ ^ 2 /
            ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by ring
      _ ≤ α k.succ * ‖xNext k.succ - xStar k.succ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv (hS2' k.succ).1.le
  have hsum_inner_grad :
      2 * (∑ d : Fin (treeDepth G root),
        ⟪xNext d - xStar d,
          gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ) =
      P.lyapunovV ρ x xStar y yStar - P.lyapunovV ρ xNext xStar yNext yStar -
        (1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
          ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 := by
    have hterm : ∀ d : Fin (treeDepth G root),
        ⟪xNext d - xStar d,
          gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ =
        ⟪xStar d - xNext d,
          P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ -
        ⟪xStar d - xNext d, P.dualAdjointTerm yStar d⟫_ℝ := by
      intro d
      rw [hgrad_diff d, ← P.dualAdjointTerm_sub_eq_tildeY yNext yStar d]
      have hneg : xNext d - xStar d = -(xStar d - xNext d) := (neg_sub _ _).symm
      rw [hneg, inner_neg_left, inner_neg_right, neg_neg,
        show P.dualAdjointTerm yNext d - P.dualAdjointTerm yStar d -
            P.forwardDeltaAdjointTerm ρ x xNext d =
          (P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d) -
            P.dualAdjointTerm yStar d by abel,
        inner_sub_right]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdualStar : ∑ d : Fin (treeDepth G root),
        ⟪xStar d - xNext d, P.dualAdjointTerm yStar d⟫_ℝ =
        -(∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) := by
      rw [← P.sum_inner_linear_constraint_eq (fun d ↦ xStar d - xNext d) yStar,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, ← inner_neg_right]
      congr 1
      have hres := P.layerResidual_eq_add_tildeX hfeas xNext k
      rw [P.tildeX_def] at hres
      rw [← hres]
      have hneg1 : xStar k.castSucc - xNext k.castSucc = -(xNext k.castSucc - xStar k.castSucc) :=
        (neg_sub _ _).symm
      have hneg2 : xStar k.succ - xNext k.succ = -(xNext k.succ - xStar k.succ) :=
        (neg_sub _ _).symm
      rw [hneg1, hneg2, map_neg, map_neg]
      abel
    rw [hdualStar, sub_neg_eq_add]
    have hg := P.g_plus_dual_residual_eq_half_lyapunov_diff hρ.ne' hfeas x xNext y yStar
    change (∑ d : Fin (treeDepth G root),
          ⟪xStar d - xNext d,
            P.dualAdjointTerm yNext d - P.forwardDeltaAdjointTerm ρ x xNext d⟫_ℝ) +
        (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k xNext⟫_ℝ) =
      (1 / 2) * (P.lyapunovV ρ x xStar y yStar - P.lyapunovV ρ xNext xStar yNext yStar) -
        (1 / (2 * ρ)) * ∑ k : Fin (treeDepth G root - 1),
          ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 at hg
    rw [hg]
    ring
  have hlower_d : ∀ d : Fin (treeDepth G root),
      (if hd : 0 < d.1 then
        rateCoeffW (G := G) (root := root) l t d *
          ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ ^ 2 +
        P.rateCoeffA α t ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hd) d.isLt⟩ *
          ‖P.tildeX xNext xStar
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hd) d.isLt⟩‖ ^ 2
      else 0) ≤
      2 * ⟪xNext d - xStar d,
        gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := by
    intro d
    split_ifs with hd
    · let k : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hd) d.isLt⟩
      have hkd : k.succ = d := Fin.ext (by change d.1 - 1 + 1 = d.1; omega)
      have h1 : rateCoeffW (G := G) (root := root) l t d *
            ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤
          2 * (1 - t) * ⟪xNext d - xStar d,
            gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := by
        rw [rateCoeffW_def]
        have hdiv : ‖gradient (P.levelCost d) (xNext d) -
              gradient (P.levelCost d) (xStar d)‖ ^ 2 / l d ≤
            ⟪xNext d - xStar d,
              gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := by
          rw [div_le_iff₀ (hLip d hd).1]; linarith [hLip_ineq d hd]
        calc 2 * (1 - t) / l d *
              ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ ^ 2
            = (2 * (1 - t)) * (‖gradient (P.levelCost d) (xNext d) -
                gradient (P.levelCost d) (xStar d)‖ ^ 2 / l d) := by ring
          _ ≤ 2 * (1 - t) * ⟪xNext d - xStar d,
                gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ :=
              mul_le_mul_of_nonneg_left hdiv (by linarith)
      have h2 : P.rateCoeffA α t k * ‖P.tildeX xNext xStar k‖ ^ 2 ≤
          2 * t * ⟪xNext d - xStar d,
            gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := by
        rw [P.rateCoeffA_def]
        let F_in : Fin (treeDepth G root) → ℝ := fun d' ↦
          ⟪xNext d' - xStar d',
            gradient (P.levelCost d') (xNext d') - gradient (P.levelCost d') (xStar d')⟫_ℝ
        have hstr : α k.succ * ‖xNext k.succ - xStar k.succ‖ ^ 2 ≤ F_in k.succ := by
          have := hStr_ineq k.succ
          rw [real_inner_comm] at this
          exact this
        have hcomb : (α k.succ / ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
              ‖P.tildeX xNext xStar k‖ ^ 2 ≤ F_in d := by
          have htrans := (hB_bound k).trans hstr
          have heq : F_in k.succ = F_in d := congrArg F_in hkd
          linarith
        calc 2 * t * α k.succ /
              ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
              ‖P.tildeX xNext xStar k‖ ^ 2
            = (2 * t) * ((α k.succ /
                ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
                ‖P.tildeX xNext xStar k‖ ^ 2) := by ring
          _ ≤ 2 * t * F_in d := mul_le_mul_of_nonneg_left hcomb (by linarith)
      linarith
    · have hstr := hStr_ineq d
      rw [real_inner_comm] at hstr
      have hnn : 0 ≤ α d * ‖xNext d - xStar d‖ ^ 2 := mul_nonneg (hS2' d).1.le (sq_nonneg _)
      linarith
  have hsum_lower : (∑ k : Fin (treeDepth G root - 1),
        (rateCoeffW (G := G) (root := root) l t k.succ *
          ‖gradient (P.levelCost k.succ) (xNext k.succ) -
            gradient (P.levelCost k.succ) (xStar k.succ)‖ ^ 2 +
        P.rateCoeffA α t k * ‖P.tildeX xNext xStar k‖ ^ 2)) ≤
      2 * ∑ d : Fin (treeDepth G root),
        ⟪xNext d - xStar d,
          gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ := by
    rw [Finset.mul_sum]
    let f : Fin (treeDepth G root) → ℝ := fun d ↦
      2 * ⟪xNext d - xStar d,
        gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)⟫_ℝ
    have hsplit : ∑ d : Fin (treeDepth G root), f d =
        f ⟨0, one_le_treeDepth G root⟩ + ∑ k : Fin (treeDepth G root - 1), f k.succ := by
      have htd : treeDepth G root = treeDepth G root - 1 + 1 := by
        have := one_le_treeDepth G root; omega
      have h1 : ∑ d : Fin (treeDepth G root), f d =
          ∑ d : Fin (treeDepth G root - 1 + 1), f (Fin.cast htd.symm d) :=
        (Equiv.sum_comp (finCongr htd.symm) f).symm
      rw [h1, Fin.sum_univ_succ]
      have h0eq : Fin.cast htd.symm 0 = ⟨0, one_le_treeDepth G root⟩ := Fin.ext rfl
      have hfeq0 : f (Fin.cast htd.symm 0) = f ⟨0, one_le_treeDepth G root⟩ := congrArg f h0eq
      have hsum_eq : (∑ k : Fin (treeDepth G root - 1), f (Fin.cast htd.symm k.succ)) =
          ∑ k : Fin (treeDepth G root - 1), f k.succ :=
        Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext rfl)
      rw [hfeq0, hsum_eq]
    change _ ≤ ∑ d, f d
    rw [hsplit]
    have h0 : 0 ≤ f ⟨0, one_le_treeDepth G root⟩ := by
      have := hlower_d ⟨0, one_le_treeDepth G root⟩
      simpa only [lt_self_iff_false, ↓reduceDIte] using this
    have hsucc : ∑ k : Fin (treeDepth G root - 1),
          (rateCoeffW (G := G) (root := root) l t k.succ *
            ‖gradient (P.levelCost k.succ) (xNext k.succ) -
              gradient (P.levelCost k.succ) (xStar k.succ)‖ ^ 2 +
          P.rateCoeffA α t k * ‖P.tildeX xNext xStar k‖ ^ 2) ≤
        ∑ k : Fin (treeDepth G root - 1), f k.succ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hd := hlower_d k.succ
      have hpos : 0 < k.succ.1 := Nat.succ_pos k.1
      simp only [hpos, ↓reduceDIte] at hd
      have hkeq : (⟨k.succ.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) k.succ.isLt⟩ :
          Fin (treeDepth G root - 1)) = k := Fin.ext (by simp)
      rwa [hkeq] at hd
    linarith
  let kLast : Fin (treeDepth G root - 1) :=
    ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
  have hgrad_norm_eq : ∀ k : Fin (treeDepth G root - 1),
      ‖gradient (P.levelCost k.succ) (xNext k.succ) -
          gradient (P.levelCost k.succ) (xStar k.succ)‖ ^ 2 =
        if hkNext : k.1 + 1 < treeDepth G root - 1 then
          let kCurr : Fin (treeDepth G root - 1) := ⟨k.1 + 1, hkNext⟩
          let hcast : kCurr.castSucc = k.succ := Fin.ext rfl
          ‖P.castLevelVec hcast
              ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
                (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
            (P.levelMatrixB k)ᵀ.toEuclideanLin (P.etaSlice η 0 k)‖ ^ 2
        else
          ‖(P.levelMatrixB k)ᵀ.toEuclideanLin (P.etaSlice η 0 k)‖ ^ 2 := by
    intro k
    set d : Fin (treeDepth G root) := k.succ with hd_def
    have hpos : 0 < d.1 := Nat.succ_pos k.1
    have hkeq : (⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) d.isLt⟩ :
        Fin (treeDepth G root - 1)) = k := Fin.ext (by change k.1 + 1 - 1 = k.1; omega)
    rw [hgrad_diff d, norm_neg]
    have hslice := P.etaSlice_etaVec ρ x xNext xStar yNext yStar
    split_ifs with hkNext
    · let kCurr : Fin (treeDepth G root - 1) := ⟨k.1 + 1, hkNext⟩
      have hlt : d.1 + 1 < treeDepth G root := by
        change k.1 + 1 + 1 < treeDepth G root; omega
      have hkCurr_eq : (⟨d.1, Nat.lt_pred_iff.mpr hlt⟩ : Fin (treeDepth G root - 1)) = kCurr :=
        Fin.ext rfl
      rw [P.dualAdjointTerm_interior _ hpos hlt,
        P.forwardDeltaAdjointTerm_of_lt ρ x xNext hlt]
      have hvec_eq :
          (P.castLevelVec (castSucc_eq_of_lt hlt)
              ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr hlt⟩)ᵀ.toEuclideanLin
                (P.tildeY yNext yStar ⟨d.1, Nat.lt_pred_iff.mpr hlt⟩)) +
            P.castLevelVec (succ_eq_of_pos hpos)
              ((P.levelMatrixB ⟨d.1 - 1,
                  Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) d.isLt⟩)ᵀ.toEuclideanLin
                (P.tildeY yNext yStar
                  ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) d.isLt⟩))) -
            P.castLevelVec (castSucc_eq_of_lt hlt)
              ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr hlt⟩)ᵀ.toEuclideanLin
                (P.forwardDelta ρ x xNext ⟨d.1, Nat.lt_pred_iff.mpr hlt⟩)) =
          P.castLevelVec (Fin.ext rfl : kCurr.castSucc = d)
              ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
                (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
            (P.levelMatrixB k)ᵀ.toEuclideanLin (P.etaSlice η 0 k) := by
        have hA_term : ∀ (k' : Fin (treeDepth G root - 1)) (hk' : kCurr = k')
            (hc₁ : k'.castSucc = d) (hc₂ : kCurr.castSucc = d),
            P.castLevelVec hc₁ ((P.levelMatrixA k')ᵀ.toEuclideanLin (P.tildeY yNext yStar k')) -
              P.castLevelVec hc₁
                ((P.levelMatrixA k')ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k')) =
            P.castLevelVec hc₂ ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
              (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) := by
          intro k' hk' hc₁ hc₂
          cases hk'
          have hhc : hc₂ = hc₁ := Subsingleton.elim _ _
          cases hhc
          have hsub := (P.castLevelVec_sub hc₂
            ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (P.tildeY yNext yStar kCurr))
            ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext kCurr))).symm
          refine hsub.trans (congrArg (P.castLevelVec hc₂) ?_)
          rw [← map_sub]
          congr 1
          have hs := hslice kCurr
          exact (congrArg (· - P.forwardDelta ρ x xNext kCurr) hs.1.symm).trans
            (congrArg (P.etaSlice η 0 kCurr - ·) hs.2.2.2.symm)
        have hB_term : ∀ (k' : Fin (treeDepth G root - 1)) (hk' : k = k')
            (hc : k'.succ = d),
            P.castLevelVec hc ((P.levelMatrixB k')ᵀ.toEuclideanLin (P.tildeY yNext yStar k')) =
              (P.levelMatrixB k)ᵀ.toEuclideanLin (P.etaSlice η 0 k) := by
          intro k' hk' hc
          cases hk'
          have hhc : (rfl : d = d) = hc := Subsingleton.elim _ _
          cases hhc
          have hrfl : P.castLevelVec (rfl : d = d)
              ((P.levelMatrixB k)ᵀ.toEuclideanLin (P.tildeY yNext yStar k)) =
              (P.levelMatrixB k)ᵀ.toEuclideanLin (P.tildeY yNext yStar k) := rfl
          exact hrfl.trans (congrArg (P.levelMatrixB k)ᵀ.toEuclideanLin (hslice k).1.symm)
        have h1 := hA_term _ hkCurr_eq.symm (castSucc_eq_of_lt hlt) (Fin.ext rfl)
        have h2 := hB_term _ hkeq.symm (succ_eq_of_pos hpos)
        rw [← h1, ← h2]
        abel
      rw [hvec_eq]
    · have hlt_not : ¬ (d.1 + 1 < treeDepth G root) := by
        change ¬ (k.1 + 1 + 1 < treeDepth G root)
        have := k.isLt; omega
      have hd_last : d = ⟨treeDepth G root - 1,
          Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := by
        ext; change k.1 + 1 = treeDepth G root - 1; have := k.isLt; omega
      rw [P.dualAdjointTerm_def]
      simp only [hlt_not, ↓reduceDIte, hpos, zero_add]
      have hfda0 : P.forwardDeltaAdjointTerm ρ x xNext d = 0 := by
        rw [hd_last]; exact P.forwardDeltaAdjointTerm_last ρ x xNext
      rw [hfda0, sub_zero]
      have hB_term : ∀ (k' : Fin (treeDepth G root - 1)) (hk' : k = k')
          (hc : k'.succ = d),
          P.castLevelVec hc ((P.levelMatrixB k')ᵀ.toEuclideanLin (P.tildeY yNext yStar k')) =
            (P.levelMatrixB k)ᵀ.toEuclideanLin (P.etaSlice η 0 k) := by
        intro k' hk' hc
        cases hk'
        have hhc : (rfl : d = d) = hc := Subsingleton.elim _ _
        cases hhc
        have hrfl : P.castLevelVec (rfl : d = d)
            ((P.levelMatrixB k)ᵀ.toEuclideanLin (P.tildeY yNext yStar k)) =
            (P.levelMatrixB k)ᵀ.toEuclideanLin (P.tildeY yNext yStar k) := rfl
        exact hrfl.trans (congrArg (P.levelMatrixB k)ᵀ.toEuclideanLin (hslice k).1.symm)
      rw [hB_term _ hkeq.symm (succ_eq_of_pos hpos)]
  have hr_rewrite : (1 / ρ) * ∑ k : Fin (treeDepth G root - 1),
        ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 =
      ∑ k : Fin (treeDepth G root - 1),
        ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨_, _, h2, h3⟩ := P.etaSlice_etaVec ρ x xNext xStar yNext yStar k
    change (1 / ρ) * ‖ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k‖ ^ 2 =
      ρ * ‖P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 2 k -
        ρ⁻¹ • P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 3 k‖ ^ 2
    rw [h2, h3]
    have hsmul : ρ • P.layerResidual k xNext - P.forwardDelta ρ x xNext k =
        ρ • (P.layerResidual k xNext - ρ⁻¹ • P.forwardDelta ρ x xNext k) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [hsmul, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    field_simp [hρ.ne']
  have hσ_diff : σ * (∑ k : Fin (treeDepth G root - 1), ‖P.tildeX x xStar k‖ ^ 2) -
        σ * (∑ k : Fin (treeDepth G root - 1), ‖P.tildeX xNext xStar k‖ ^ 2) =
      ∑ k : Fin (treeDepth G root - 1),
        (σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 -
          σ * ‖P.etaSlice η 1 k‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨_, h1, _, h3⟩ := P.etaSlice_etaVec ρ x xNext xStar yNext yStar k
    change σ * ‖P.tildeX x xStar k‖ ^ 2 - σ * ‖P.tildeX xNext xStar k‖ ^ 2 =
      σ * ‖P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 1 k -
        ρ⁻¹ • P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 3 k‖ ^ 2 -
        σ * ‖P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 1 k‖ ^ 2
    rw [h1, h3]
    have hx_eq : P.tildeX x xStar k =
        P.tildeX xNext xStar k - ρ⁻¹ • P.forwardDelta ρ x xNext k := by
      rw [P.forwardDelta_eq_smul_tildeX_sub ρ x xNext xStar k, smul_smul,
        inv_mul_cancel₀ hρ.ne', one_smul]
      abel
    rw [hx_eq]
  have hgrad_split : (∑ k : Fin (treeDepth G root - 1),
        rateCoeffW (G := G) (root := root) l t k.succ *
          ‖gradient (P.levelCost k.succ) (xNext k.succ) -
            gradient (P.levelCost k.succ) (xStar k.succ)‖ ^ 2) =
      rateCoeffW (G := G) (root := root) l t kLast.succ *
          ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 +
      ∑ kPrev : Fin (treeDepth G root - 1),
        if hkNext : kPrev.1 + 1 < treeDepth G root - 1 then
          let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
          let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
          rateCoeffW (G := G) (root := root) l t kPrev.succ *
            ‖P.castLevelVec hcast
                ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
                  (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
              (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)‖ ^ 2
        else 0 := by
    simp_rw [hgrad_norm_eq]
    have hsplit_sum : ∀ f : Fin (treeDepth G root - 1) → ℝ,
        ∑ k : Fin (treeDepth G root - 1), f k =
          f kLast + ∑ k : Fin (treeDepth G root - 1),
            if k.1 + 1 < treeDepth G root - 1 then f k else 0 := by
      intro f
      have h2 : ∑ k : Fin (treeDepth G root - 1),
            (if k.1 + 1 < treeDepth G root - 1 then f k else 0) +
          ∑ k : Fin (treeDepth G root - 1),
            (if k.1 + 1 < treeDepth G root - 1 then 0 else f k) =
          ∑ k : Fin (treeDepth G root - 1), f k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      have h3 : ∑ k : Fin (treeDepth G root - 1),
            (if k.1 + 1 < treeDepth G root - 1 then 0 else f k) = f kLast := by
        rw [Finset.sum_eq_single kLast]
        · have hnot : ¬ (kLast.1 + 1 < treeDepth G root - 1) := by
            change ¬ (treeDepth G root - 2 + 1 < treeDepth G root - 1)
            have := two_le_treeDepth hG root; omega
          simp [hnot]
        · intro k _ hk
          have hlt : k.1 + 1 < treeDepth G root - 1 := by
            have := k.isLt; have := two_le_treeDepth hG root
            have hne : k.1 ≠ treeDepth G root - 2 := fun h ↦ hk (Fin.ext h)
            omega
          simp [hlt]
        · intro h; exact absurd (Finset.mem_univ kLast) h
      linarith
    rw [hsplit_sum]
    congr 1
    · have hnot : ¬ (kLast.1 + 1 < treeDepth G root - 1) := by
        change ¬ (treeDepth G root - 2 + 1 < treeDepth G root - 1)
        have := two_le_treeDepth hG root; omega
      simp [hnot]
    · refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
  have ha_eq : (∑ k : Fin (treeDepth G root - 1),
        P.rateCoeffA α t k * ‖P.tildeX xNext xStar k‖ ^ 2) =
      ∑ k : Fin (treeDepth G root - 1), P.rateCoeffA α t k * ‖P.etaSlice η 1 k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨_, h1, _, _⟩ := P.etaSlice_etaVec ρ x xNext xStar yNext yStar k
    change _ = P.rateCoeffA α t k *
      ‖P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 1 k‖ ^ 2
    rw [h1]
  have hxi := P.dotProduct_mulVec_xiMatrix α l hρ.ne' t σ η
  dsimp only at hxi
  rw [hxi,
    P.lyapunovVHat_eq_lyapunovV_add ρ σ x xStar y yStar,
    P.lyapunovVHat_eq_lyapunovV_add ρ σ xNext xStar yNext yStar]
  rw [Finset.sum_add_distrib, hgrad_split, ha_eq] at hsum_lower
  have hcombine : (∑ k : Fin (treeDepth G root - 1), P.rateCoeffA α t k * ‖P.etaSlice η 1 k‖ ^ 2) +
      (∑ k : Fin (treeDepth G root - 1), ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2) +
      (∑ k : Fin (treeDepth G root - 1),
        (σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 - σ * ‖P.etaSlice η 1 k‖ ^ 2)) =
      ∑ k : Fin (treeDepth G root - 1),
        ((P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 +
          σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 +
          ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- **Lyapunov contraction `\eqref{eq:lya_ctrc}`** (`main.tex:750-753`):
for any feasible `γ > 0` with `(Ξ - γ Θ).PosSemidef`,
`(1 + γ) * \hat V^{k+1} ≤ \hat V^k`. -/
theorem lyapunovVHat_contraction_step [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ t σ γ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ)
    (hsdp : (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    (1 + γ) * P.lyapunovVHat ρ σ xNext xStar yNext yStar ≤
      P.lyapunovVHat ρ σ x xStar y yStar := by
  intro yNext
  let η := P.etaVec ρ x xNext xStar yNext yStar
  have hdec := P.lyapunovVHat_step_decrease hS3 hρ hP hkkt hf
  change P.lyapunovVHat ρ σ x xStar y yStar - P.lyapunovVHat ρ σ xNext xStar yNext yStar ≥
    η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) at hdec
  have hpsd := hsdp.dotProduct_mulVec_nonneg η
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpsd
  have htheta := P.dotProduct_mulVec_thetaMatrix_etaVec ρ σ x xNext xStar yNext yStar
  change η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) = P.lyapunovVHat ρ σ xNext xStar yNext yStar at htheta
  rw [htheta] at hpsd
  linarith

/-- Iterated Lyapunov contraction: `\hat V^k ≤ (1 / (1 + γ))^k * \hat V^0`. -/
theorem lyapunovVHat_contraction_iter [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ t σ γ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ)
    (hγ : 0 < γ) (hsdp : (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) (k : ℕ) :
    P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar ≤
      (1 / (1 + γ)) ^ k * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj k
    have hstep := P.lyapunovVHat_contraction_step hS3 hρ hP hsdp hkkt hf
    dsimp only at hstep
    rw [← hy] at hstep
    have h1γ : 0 < 1 + γ := by linarith
    have hdiv : P.lyapunovVHat ρ σ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar ≤
        (1 / (1 + γ)) * P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1γ, mul_comm]
      exact hstep
    calc P.lyapunovVHat ρ σ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar
        ≤ (1 / (1 + γ)) * P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar := hdiv
      _ ≤ (1 / (1 + γ)) *
            ((1 / (1 + γ)) ^ k * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar) :=
          mul_le_mul_of_nonneg_left ih (one_div_nonneg.mpr h1γ.le)
      _ = (1 / (1 + γ)) ^ (k + 1) * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar := by
          rw [pow_succ']; ring

/-- Primal-error constant `\beta_d` from `appendix.tex:667-669`. -/
noncomputable def primalRateBeta (α : Fin (treeDepth G root) → ℝ) (ρ : ℝ)
    (d : Fin (treeDepth G root)) : ℝ :=
  if h₁ : d.1 + 1 < treeDepth G root then
    let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    let nA := ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2
    if h₀ : 0 < d.1 then
      let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      let nB := ‖(P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap‖ ^ 2
      (3 / (α d) ^ 2) * max nA (max nB (2 * ρ ^ 2 * nA))
    else
      (2 * nA / (α d) ^ 2) * max 1 (2 * ρ ^ 2)
  else
    1 / (2 * α d)

/-- Maximum primal-error constant `\beta = \max_d \beta_d` (`appendix.tex:670`). -/
noncomputable def primalRateBetaMax (α : Fin (treeDepth G root) → ℝ) (ρ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, one_le_treeDepth G root⟩, Finset.mem_univ _⟩ (P.primalRateBeta α ρ)

/-- Primal-rate constant `C = \sqrt{3 D \beta \max(\rho, \rho⁻¹) \hat V^0}`
(`appendix.tex:683`). -/
noncomputable def linearRateConst (α : Fin (treeDepth G root) → ℝ) (ρ σ : ℝ)
    (x0 xStar : P.PrimalVec) (y0 yStar : P.DualVec) : ℝ :=
  Real.sqrt (3 * (treeDepth G root : ℝ) * P.primalRateBetaMax α ρ *
    max ρ ρ⁻¹ * P.lyapunovVHat ρ σ x0 xStar y0 yStar)

private lemma primalRateBeta_nonneg {α : Fin (treeDepth G root) → ℝ}
    (hα : ∀ d, 0 < α d) (ρ : ℝ) (d : Fin (treeDepth G root)) :
    0 ≤ P.primalRateBeta α ρ d := by
  unfold primalRateBeta
  by_cases h₁ : d.1 + 1 < treeDepth G root
  · simp only [h₁, ↓reduceDIte]
    let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    by_cases h₀ : 0 < d.1
    · simp only [h₀, ↓reduceDIte]
      exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg (α d)))
        (le_trans (sq_nonneg ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖)
          (le_max_left _ _))
    · simp only [h₀, ↓reduceDIte]
      exact mul_nonneg
        (div_nonneg
          (mul_nonneg zero_le_two
            (sq_nonneg ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖))
          (sq_nonneg (α d)))
        (le_trans zero_le_one (le_max_left _ _))
  · simp only [h₁, ↓reduceDIte]
    exact div_nonneg zero_le_one (mul_nonneg zero_le_two (hα d).le)

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq := mul_self_le_mul_self (norm_nonneg _) (norm_add_le u v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two u (-v)

private lemma norm_add3_sq_le_three {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    have h1 := norm_add_le (u + v) w
    have h2 := norm_add_le u v
    linarith
  have hsq := mul_self_le_mul_self (norm_nonneg _) htri
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

private lemma norm_sq_transpose_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ‖Aᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := mul_self_le_mul_self (norm_nonneg _) (norm_toEuclideanLin_transpose_le A y)
  nlinarith [sq ‖Aᵀ.toEuclideanLin y‖, sq ‖A.toEuclideanLin.toContinuousLinearMap‖, sq ‖y‖]

omit [DecidableEq V] in
private lemma norm_castLevelVec_eq {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (v : LevelSpace P.nodeDim G root d₁) : ‖P.castLevelVec h v‖ = ‖v‖ := by
  cases h; rfl

/-- Helper bound for a single level `d` (`\eqref{thm:x1_rate}`–`\eqref{thm:xd_rate}`,
`appendix.tex:646-666`). -/
private lemma primal_error_sq_level_le [Nontrivial V] {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y)
    (d : Fin (treeDepth G root)) :
    let yNext := P.backwardDualUpdate ρ xNext y
    ‖xNext d - xStar d‖ ^ 2 ≤
      P.primalRateBeta α ρ d *
        ((if h₁ : d.1 + 1 < treeDepth G root then
            let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
            ‖P.tildeY yNext yStar k₁‖ ^ 2 +
              ‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2
          else 0) +
         (if h₀ : 0 < d.1 then
            let k₀ : Fin (treeDepth G root - 1) :=
              ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
            ‖P.tildeY yNext yStar k₀‖ ^ 2 +
              if d.1 + 1 < treeDepth G root then 0 else ‖P.tildeX xNext xStar k₀‖ ^ 2
          else 0)) := by
  intro yNext
  have hS2' := (P.isScenario2_def α).mp hS2
  have hStr : α d * ‖xNext d - xStar d‖ ^ 2 ≤
      ⟪gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d),
        xNext d - xStar d⟫_ℝ :=
    lemma_strong_convexity (hS2' d).1.le (hS2' d).2.1 (hS2' d).2.2 (xNext d) (xStar d)
  have hgrad : gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d) =
      -(P.dualAdjointTerm (fun k ↦ P.tildeY yNext yStar k) d -
        P.forwardDeltaAdjointTerm ρ x xNext d) := by
    rw [P.forwardStep_gradient_of_isScenario2 hS2 hf d,
      P.isKKTPoint_gradient_of_isScenario2 hS2 hkkt d,
      ← P.dualAdjointTerm_sub_eq_tildeY yNext yStar d]
    abel
  have hcs_sq : ‖xNext d - xStar d‖ ^ 2 * (α d) ^ 2 ≤
      ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ ^ 2 := by
    have hα := (hS2' d).1
    have h1 := hStr.trans (real_inner_le_norm _ _)
    have hle : α d * ‖xNext d - xStar d‖ ≤
        ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖ := by
      by_cases hx0 : ‖xNext d - xStar d‖ = 0
      · rw [hx0, mul_zero]; exact norm_nonneg _
      · have hxpos : 0 < ‖xNext d - xStar d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        nlinarith [sq ‖xNext d - xStar d‖]
    have hsq := mul_self_le_mul_self (mul_nonneg hα.le (norm_nonneg _)) hle
    nlinarith [sq (α d), sq ‖xNext d - xStar d‖,
      sq ‖gradient (P.levelCost d) (xNext d) - gradient (P.levelCost d) (xStar d)‖]
  have hδ_sq : ∀ k : Fin (treeDepth G root - 1),
      ‖P.forwardDelta ρ x xNext k‖ ^ 2 ≤
        2 * ρ ^ 2 * (‖P.tildeX xNext xStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2) := by
    intro k
    rw [P.forwardDelta_eq_smul_tildeX_sub ρ x xNext xStar k, norm_smul,
      Real.norm_of_nonneg hρ.le, mul_pow]
    nlinarith [norm_sub_sq_le_two (P.tildeX xNext xStar k) (P.tildeX x xStar k), sq_nonneg ρ]
  by_cases h₁ : d.1 + 1 < treeDepth G root
  · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    by_cases h₀ : 0 < d.1
    · -- Interior level `0 < d < D - 1` (`\eqref{thm:xd_rate}`)
      let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      simp only [h₁, h₀, ↓reduceDIte, ↓reduceIte, add_zero]
      rw [P.dualAdjointTerm_interior _ h₀ h₁, P.forwardDeltaAdjointTerm_of_lt ρ x xNext h₁]
        at hgrad
      have hgn : ‖gradient (P.levelCost d) (xNext d) -
            gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤
          3 * (‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁)‖ ^ 2 +
            ‖(P.levelMatrixB k₀)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₀)‖ ^ 2 +
            ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁)‖ ^ 2) := by
        rw [hgrad, norm_neg]
        set u₁ := P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁))
        set u₂ := P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₀))
        set u₃ := P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁))
        have hu₁ : ‖u₁‖ = ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁)‖ :=
          P.norm_castLevelVec_eq (castSucc_eq_of_lt h₁) _
        have hu₂ : ‖u₂‖ = ‖(P.levelMatrixB k₀)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₀)‖ :=
          P.norm_castLevelVec_eq (succ_eq_of_pos h₀) _
        have hu₃ : ‖u₃‖ = ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁)‖ :=
          P.norm_castLevelVec_eq (castSucc_eq_of_lt h₁) _
        change ‖(u₁ + u₂) - u₃‖ ^ 2 ≤ _
        rw [show (u₁ + u₂) - u₃ = u₁ + u₂ + (-u₃) by abel]
        refine (norm_add3_sq_le_three u₁ u₂ (-u₃)).trans ?_
        rw [norm_neg, hu₁, hu₂, hu₃]
      have hA1 := norm_sq_transpose_toEuclideanLin_le (P.levelMatrixA k₁) (P.tildeY yNext yStar k₁)
      have hB0 := norm_sq_transpose_toEuclideanLin_le (P.levelMatrixB k₀) (P.tildeY yNext yStar k₀)
      have hAδ := (norm_sq_transpose_toEuclideanLin_le (P.levelMatrixA k₁)
        (P.forwardDelta ρ x xNext k₁)).trans
        (mul_le_mul_of_nonneg_left (hδ_sq k₁) (sq_nonneg _))
      have hβd : P.primalRateBeta α ρ d =
          (3 / (α d) ^ 2) *
            max (‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
              (max (‖(P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
                (2 * ρ ^ 2 * ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2)) := by
        unfold primalRateBeta; simp [h₁, h₀, k₁, k₀]
      rw [hβd]
      set M := max (‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
          (max (‖(P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
            (2 * ρ ^ 2 * ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2))
      have hM1 : ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ M :=
        le_max_left _ _
      have hM2 : ‖(P.levelMatrixB k₀).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ M :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hM3 : 2 * ρ ^ 2 * ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ M :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hαsq : 0 < (α d) ^ 2 := sq_pos_of_pos (hS2' d).1
      set S := ‖P.tildeY yNext yStar k₁‖ ^ 2 + ‖P.tildeX xNext xStar k₁‖ ^ 2 +
        ‖P.tildeX x xStar k₁‖ ^ 2 + ‖P.tildeY yNext yStar k₀‖ ^ 2
      have hcomb : ‖gradient (P.levelCost d) (xNext d) -
            gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤ 3 * (M * S) := by
        have hm1 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg ‖P.tildeY yNext yStar k₁‖)
        have hm2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg ‖P.tildeY yNext yStar k₀‖)
        have hm3 := mul_le_mul_of_nonneg_right hM3
          (add_nonneg (sq_nonneg ‖P.tildeX xNext xStar k₁‖) (sq_nonneg ‖P.tildeX x xStar k₁‖))
        linarith
      have hdiv : ‖xNext d - xStar d‖ ^ 2 ≤ (3 * (M * S)) / (α d) ^ 2 := by
        rw [le_div_iff₀ hαsq]; linarith
      have heq : (3 * (M * S)) / (α d) ^ 2 = (3 / (α d) ^ 2) * M * S := by ring
      linarith
    · -- Root level `d = 0` (`\eqref{thm:x1_rate}`)
      simp only [h₁, h₀, ↓reduceDIte, add_zero]
      rw [P.dualAdjointTerm_def, P.forwardDeltaAdjointTerm_of_lt ρ x xNext h₁] at hgrad
      simp only [h₁, h₀, ↓reduceDIte, add_zero] at hgrad
      have hgn : ‖gradient (P.levelCost d) (xNext d) -
            gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤
          2 * ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁)‖ ^ 2 +
          2 * ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁)‖ ^ 2 := by
        rw [hgrad, norm_neg]
        set u₁ := P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁))
        set u₃ := P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁))
        have hu₁ : ‖u₁‖ = ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₁)‖ :=
          P.norm_castLevelVec_eq (castSucc_eq_of_lt h₁) _
        have hu₃ : ‖u₃‖ = ‖(P.levelMatrixA k₁)ᵀ.toEuclideanLin (P.forwardDelta ρ x xNext k₁)‖ :=
          P.norm_castLevelVec_eq (castSucc_eq_of_lt h₁) _
        change ‖u₁ - u₃‖ ^ 2 ≤ _
        refine (norm_sub_sq_le_two u₁ u₃).trans ?_
        rw [hu₁, hu₃]
      have hA1 := norm_sq_transpose_toEuclideanLin_le (P.levelMatrixA k₁) (P.tildeY yNext yStar k₁)
      have hAδ := (norm_sq_transpose_toEuclideanLin_le (P.levelMatrixA k₁)
        (P.forwardDelta ρ x xNext k₁)).trans
        (mul_le_mul_of_nonneg_left (hδ_sq k₁) (sq_nonneg _))
      have hβd : P.primalRateBeta α ρ d =
          (2 * ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2 / (α d) ^ 2) *
            max 1 (2 * ρ ^ 2) := by
        unfold primalRateBeta; simp [h₁, h₀, k₁]
      rw [hβd]
      set nA := ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖ ^ 2
      set M := max 1 (2 * ρ ^ 2)
      set S := ‖P.tildeY yNext yStar k₁‖ ^ 2 + ‖P.tildeX xNext xStar k₁‖ ^ 2 +
        ‖P.tildeX x xStar k₁‖ ^ 2
      have hαsq : 0 < (α d) ^ 2 := sq_pos_of_pos (hS2' d).1
      have hcomb : ‖gradient (P.levelCost d) (xNext d) -
            gradient (P.levelCost d) (xStar d)‖ ^ 2 ≤ 2 * nA * (M * S) := by
        have hm1 := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (2 * ρ ^ 2))
          (sq_nonneg ‖P.tildeY yNext yStar k₁‖)
        have hm2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * ρ ^ 2))
          (add_nonneg (sq_nonneg ‖P.tildeX xNext xStar k₁‖) (sq_nonneg ‖P.tildeX x xStar k₁‖))
        have hnA_nn : 0 ≤ 2 * nA :=
          mul_nonneg zero_le_two
            (sq_nonneg ‖(P.levelMatrixA k₁).toEuclideanLin.toContinuousLinearMap‖)
        have hmul := mul_le_mul_of_nonneg_left (show ‖P.tildeY yNext yStar k₁‖ ^ 2 +
            2 * ρ ^ 2 * (‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2) ≤ M * S by
          linarith) hnA_nn
        linarith
      have hdiv : ‖xNext d - xStar d‖ ^ 2 ≤ (2 * nA * (M * S)) / (α d) ^ 2 := by
        rw [le_div_iff₀ hαsq]; linarith
      have heq : (2 * nA * (M * S)) / (α d) ^ 2 = (2 * nA / (α d) ^ 2 * M) * S := by ring
      linarith
  · -- Deepest level `d = D - 1` (`\eqref{thm:xD_rate}`)
    have h₀ : 0 < d.1 := by have := two_le_treeDepth hG root; omega
    let k₀ : Fin (treeDepth G root - 1) :=
      ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
    simp only [h₁, h₀, ↓reduceDIte, ↓reduceIte, zero_add]
    have hd_last : d = ⟨treeDepth G root - 1,
        Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := by
      ext; change d.1 = treeDepth G root - 1; have := d.isLt; omega
    rw [P.dualAdjointTerm_def] at hgrad
    simp only [h₁, h₀, ↓reduceDIte, zero_add] at hgrad
    have hfda0 : P.forwardDeltaAdjointTerm ρ x xNext d = 0 := by
      rw [hd_last]; exact P.forwardDeltaAdjointTerm_last ρ x xNext
    rw [hfda0, sub_zero] at hgrad
    rw [hgrad, inner_neg_left] at hStr
    have hcast_inner :
        ⟪P.castLevelVec (succ_eq_of_pos h₀)
            ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (P.tildeY yNext yStar k₀)),
          xNext d - xStar d⟫_ℝ =
        ⟪P.tildeY yNext yStar k₀, P.tildeX xNext xStar k₀⟫_ℝ := by
      have haux : ∀ (d' : Fin (treeDepth G root)) (hc : k₀.succ = d') (v),
          ⟪P.castLevelVec hc v, xNext d' - xStar d'⟫_ℝ = ⟪v, xNext k₀.succ - xStar k₀.succ⟫_ℝ := by
        intro d' hc v; cases hc; rfl
      rw [haux d (succ_eq_of_pos h₀), P.tildeX_def, real_inner_comm]
      exact (inner_matrix_toEuclideanLin (P.levelMatrixB k₀)
        (xNext k₀.succ - xStar k₀.succ) (P.tildeY yNext yStar k₀)).symm.trans (real_inner_comm _ _)
    rw [hcast_inner] at hStr
    have hamgm : -⟪P.tildeY yNext yStar k₀, P.tildeX xNext xStar k₀⟫_ℝ ≤
        (1 / 2) * (‖P.tildeY yNext yStar k₀‖ ^ 2 + ‖P.tildeX xNext xStar k₀‖ ^ 2) := by
      have hneg : -⟪P.tildeY yNext yStar k₀, P.tildeX xNext xStar k₀⟫_ℝ ≤
          ‖P.tildeY yNext yStar k₀‖ * ‖P.tildeX xNext xStar k₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      nlinarith [sq_nonneg (‖P.tildeY yNext yStar k₀‖ - ‖P.tildeX xNext xStar k₀‖)]
    have hβd : P.primalRateBeta α ρ d = 1 / (2 * α d) := by
      unfold primalRateBeta; simp [h₁]
    rw [hβd]
    have hαpos : 0 < α d := (hS2' d).1
    have h1 : α d * ‖xNext d - xStar d‖ ^ 2 ≤
        (1 / 2) * (‖P.tildeY yNext yStar k₀‖ ^ 2 + ‖P.tildeX xNext xStar k₀‖ ^ 2) :=
      hStr.trans hamgm
    rw [show 1 / (2 * α d) * (‖P.tildeY yNext yStar k₀‖ ^ 2 + ‖P.tildeX xNext xStar k₀‖ ^ 2) =
      ((1 / 2) * (‖P.tildeY yNext yStar k₀‖ ^ 2 + ‖P.tildeX xNext xStar k₀‖ ^ 2)) / α d by
        field_simp [hαpos.ne']]
    rw [le_div_iff₀ hαpos, mul_comm]
    exact h1

/-- **Summed primal error bound `\eqref{eq:primal-rate-squared}`** (`appendix.tex:673-678`):
`∑ d, ‖xNext d - xStar d‖^2 ≤ β * max(ρ, ρ⁻¹) * (2 * V^{k+1} + V^k)`. -/
theorem sum_norm_sq_primal_error_le [Nontrivial V] {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : P.PrimalVec} {yStar : P.DualVec} (hkkt : P.IsKKTPoint xStar yStar)
    {x xNext : P.PrimalVec} {y : P.DualVec} (hf : P.IsForwardStep ρ x xNext y) :
    let yNext := P.backwardDualUpdate ρ xNext y
    ∑ d : Fin (treeDepth G root), ‖xNext d - xStar d‖ ^ 2 ≤
      P.primalRateBetaMax α ρ * max ρ ρ⁻¹ *
        (2 * P.lyapunovV ρ xNext xStar yNext yStar + P.lyapunovV ρ x xStar y yStar) := by
  intro yNext
  have hS2' := (P.isScenario2_def α).mp hS2
  have hβ_le : ∀ d : Fin (treeDepth G root),
      P.primalRateBeta α ρ d ≤ P.primalRateBetaMax α ρ := fun d ↦
    Finset.le_sup' (P.primalRateBeta α ρ) (Finset.mem_univ d)
  have hβ_nn : 0 ≤ P.primalRateBetaMax α ρ :=
    (P.primalRateBeta_nonneg (fun d ↦ (hS2' d).1) ρ ⟨0, one_le_treeDepth G root⟩).trans
      (hβ_le ⟨0, one_le_treeDepth G root⟩)
  let β := P.primalRateBetaMax α ρ
  have hbound_d : ∀ d : Fin (treeDepth G root),
      ‖xNext d - xStar d‖ ^ 2 ≤
        β * ((if h₁ : d.1 + 1 < treeDepth G root then
                let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
                ‖P.tildeY yNext yStar k₁‖ ^ 2 +
                  ‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2
              else 0) +
             (if h₀ : 0 < d.1 then
                let k₀ : Fin (treeDepth G root - 1) :=
                  ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
                ‖P.tildeY yNext yStar k₀‖ ^ 2 +
                  if d.1 + 1 < treeDepth G root then 0 else ‖P.tildeX xNext xStar k₀‖ ^ 2
              else 0)) := by
    intro d
    refine (P.primal_error_sq_level_le hS2 hρ hkkt hf d).trans ?_
    refine mul_le_mul_of_nonneg_right (hβ_le d) ?_
    refine add_nonneg ?_ ?_
    · split_ifs <;> positivity
    · split_ifs <;> positivity
  have hsum_d := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hbound_d d
  rw [← Finset.mul_sum] at hsum_d
  have hsum_layers :
      (∑ d : Fin (treeDepth G root),
        ((if h₁ : d.1 + 1 < treeDepth G root then
            let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
            ‖P.tildeY yNext yStar k₁‖ ^ 2 +
              ‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2
          else 0) +
         (if h₀ : 0 < d.1 then
            let k₀ : Fin (treeDepth G root - 1) :=
              ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
            ‖P.tildeY yNext yStar k₀‖ ^ 2 +
              if d.1 + 1 < treeDepth G root then 0 else ‖P.tildeX xNext xStar k₀‖ ^ 2
          else 0))) ≤
      ∑ k : Fin (treeDepth G root - 1),
        (2 * (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2) +
          (‖P.tildeY y yStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2)) := by
    rw [Finset.sum_add_distrib]
    have htd : treeDepth G root = treeDepth G root - 1 + 1 := by
      have := one_le_treeDepth G root; omega
    have hpart1 : (∑ d : Fin (treeDepth G root),
        if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          ‖P.tildeY yNext yStar k₁‖ ^ 2 +
            ‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2
        else 0) =
        ∑ k : Fin (treeDepth G root - 1),
          (‖P.tildeY yNext yStar k‖ ^ 2 +
            ‖P.tildeX xNext xStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2) := by
      let F : Fin (treeDepth G root) → ℝ := fun d ↦
        if h₁ : d.1 + 1 < treeDepth G root then
          let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
          ‖P.tildeY yNext yStar k₁‖ ^ 2 +
            ‖P.tildeX xNext xStar k₁‖ ^ 2 + ‖P.tildeX x xStar k₁‖ ^ 2
        else 0
      change ∑ d : Fin (treeDepth G root), F d = _
      have h1 : ∑ d : Fin (treeDepth G root), F d =
          ∑ d : Fin (treeDepth G root - 1 + 1), F (Fin.cast htd.symm d) :=
        (Equiv.sum_comp (finCongr htd.symm) F).symm
      rw [h1, Fin.sum_univ_castSucc]
      have hlast : F (Fin.cast htd.symm (Fin.last (treeDepth G root - 1))) = 0 := by
        dsimp only [F]
        split_ifs with hlt
        · exfalso; simp at hlt; omega
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [F]
      have hk : (Fin.cast htd.symm k.castSucc).1 + 1 < treeDepth G root := by
        simp; have := k.isLt; omega
      simp only [hk, ↓reduceDIte]
      have hkeq : (⟨(Fin.cast htd.symm k.castSucc).1, Nat.lt_pred_iff.mpr hk⟩ :
          Fin (treeDepth G root - 1)) = k := Fin.ext rfl
      rw [hkeq]
    have hpart2 : (∑ d : Fin (treeDepth G root),
        if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          ‖P.tildeY yNext yStar k₀‖ ^ 2 +
            if d.1 + 1 < treeDepth G root then 0 else ‖P.tildeX xNext xStar k₀‖ ^ 2
        else 0) ≤
        ∑ k : Fin (treeDepth G root - 1),
          (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2) := by
      let F : Fin (treeDepth G root) → ℝ := fun d ↦
        if h₀ : 0 < d.1 then
          let k₀ : Fin (treeDepth G root - 1) :=
            ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
          ‖P.tildeY yNext yStar k₀‖ ^ 2 +
            if d.1 + 1 < treeDepth G root then 0 else ‖P.tildeX xNext xStar k₀‖ ^ 2
        else 0
      change ∑ d : Fin (treeDepth G root), F d ≤ _
      have h1 : ∑ d : Fin (treeDepth G root), F d =
          ∑ d : Fin (treeDepth G root - 1 + 1), F (Fin.cast htd.symm d) :=
        (Equiv.sum_comp (finCongr htd.symm) F).symm
      rw [h1, Fin.sum_univ_succ]
      have hzero : F (Fin.cast htd.symm 0) = 0 := by
        dsimp only [F]; simp
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [F]
      have hpos : 0 < (Fin.cast htd.symm k.succ).1 := by simp
      simp only [hpos, ↓reduceDIte]
      have hkeq : (⟨(Fin.cast htd.symm k.succ).1 - 1,
          Nat.sub_lt_sub_right (Nat.succ_le_of_lt hpos) (Fin.cast htd.symm k.succ).isLt⟩ :
          Fin (treeDepth G root - 1)) = k := Fin.ext (by simp)
      rw [hkeq]
      split_ifs
      · linarith [sq_nonneg ‖P.tildeX xNext xStar k‖]
      · exact le_rfl
    have hsum12 : (∑ k : Fin (treeDepth G root - 1),
          (‖P.tildeY yNext yStar k‖ ^ 2 +
            ‖P.tildeX xNext xStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2)) +
        (∑ k : Fin (treeDepth G root - 1),
          (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2)) ≤
        ∑ k : Fin (treeDepth G root - 1),
          (2 * (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2) +
            (‖P.tildeY y yStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ by linarith [sq_nonneg ‖P.tildeY y yStar k‖]
    linarith
  have hcρ : ∀ (x' : P.PrimalVec) (y' : P.DualVec),
      ∑ k : Fin (treeDepth G root - 1),
        (‖P.tildeY y' yStar k‖ ^ 2 + ‖P.tildeX x' xStar k‖ ^ 2) ≤
      max ρ ρ⁻¹ * P.lyapunovV ρ x' xStar y' yStar := by
    intro x' y'
    rw [P.lyapunovV_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [P.lyapunovLayerV_def]
    have h1 : 1 ≤ max ρ ρ⁻¹ * (1 / ρ) := by
      rw [one_div, ← div_eq_mul_inv, one_le_div hρ]
      exact le_max_left _ _
    have h2 : 1 ≤ max ρ ρ⁻¹ * ρ := by
      have : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ.ne'
      have := mul_le_mul_of_nonneg_right (le_max_right ρ ρ⁻¹) hρ.le
      linarith
    have hy_le : ‖P.tildeY y' yStar k‖ ^ 2 ≤
        max ρ ρ⁻¹ * ((1 / ρ) * ‖P.tildeY y' yStar k‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖P.tildeY y' yStar k‖)
      linarith
    have hx_le : ‖P.tildeX x' xStar k‖ ^ 2 ≤ max ρ ρ⁻¹ * (ρ * ‖P.tildeX x' xStar k‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖P.tildeX x' xStar k‖)
      linarith
    linarith
  have hRHS : (∑ k : Fin (treeDepth G root - 1),
        (2 * (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2) +
          (‖P.tildeY y yStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2))) ≤
      max ρ ρ⁻¹ * (2 * P.lyapunovV ρ xNext xStar yNext yStar + P.lyapunovV ρ x xStar y yStar) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hcρ xNext yNext
    have h2 := hcρ x y
    linarith
  calc ∑ d : Fin (treeDepth G root), ‖xNext d - xStar d‖ ^ 2
      ≤ β * _ := hsum_d
    _ ≤ β * (∑ k : Fin (treeDepth G root - 1),
          (2 * (‖P.tildeY yNext yStar k‖ ^ 2 + ‖P.tildeX xNext xStar k‖ ^ 2) +
            (‖P.tildeY y yStar k‖ ^ 2 + ‖P.tildeX x xStar k‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_layers hβ_nn
    _ ≤ β * (max ρ ρ⁻¹ *
          (2 * P.lyapunovV ρ xNext xStar yNext yStar + P.lyapunovV ρ x xStar y yStar)) :=
        mul_le_mul_of_nonneg_left hRHS hβ_nn
    _ = β * max ρ ρ⁻¹ *
          (2 * P.lyapunovV ρ xNext xStar yNext yStar + P.lyapunovV ρ x xStar y yStar) := by ring

/-- **Theorem 3 (`\ref{thm:convergence_rate}`, `main.tex:734-759`, Appendix D)**:
Under Scenario 3 (`\ref{ass:Lipschitz}`) and parameter choices `t ∈ (0, 1)`,
`0 < σ < \min_k (2 t α_{k+1} / ‖B_k‖_2^2)`, for every feasible SDP value `γ > 0` with
`(Ξ - γ Θ).PosSemidef`, the unique optimal primal solution `xStar` and any KKT dual `yStar`
satisfy:
1. Lyapunov contraction `(1 + γ) * \hat V^{k+1} ≤ \hat V^k` (`\eqref{eq:lya_ctrc}`) for all `k`.
2. R-linear primal convergence (`\eqref{eq:lin-con}`):
   `∑ d, ‖xSeq (k + 1) d - xStar d‖ ≤ C * (1 / √(1 + γ)) ^ k` for all `k`, with
   `C = √(3 D β max(ρ, ρ⁻¹) \hat V^0)`. -/
theorem theorem_convergence_rate [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) (hfeas : ∃ x₀ : P.PrimalVec, P.IsLevelFeasible x₀)
    {ρ t σ γ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ) (hγ : 0 < γ)
    (hsdp : (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef)
    {xSeq : ℕ → P.PrimalVec} {ySeq : ℕ → P.DualVec}
    (htraj : P.IsHADMMTrajectory ρ xSeq ySeq) :
    ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧ (∀ x', P.IsOptimal x' → x' = xStar) ∧
      ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar ∧
        (∀ k : ℕ, (1 + γ) * P.lyapunovVHat ρ σ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar ≤
          P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar) ∧
        ∀ k : ℕ, ∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖ ≤
          P.linearRateConst α ρ σ (xSeq 0) xStar (ySeq 0) yStar *
            (1 / Real.sqrt (1 + γ)) ^ k := by
  have hS2 : P.IsScenario2 α := ((P.isScenario3_def α l).mp hS3).1
  have hS2' := (P.isScenario2_def α).mp hS2
  obtain ⟨xStar, hopt, huniq, yStar, hkkt⟩ :=
    P.exists_isOptimal_and_isKKTPoint_of_isScenario2 hS2 hfeas
  obtain ⟨_, _, hσ0, _⟩ := (P.validRateParams_def α t σ).mp hP
  refine ⟨xStar, hopt, huniq, yStar, hkkt, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj k
    have hstep := P.lyapunovVHat_contraction_step hS3 hρ hP hsdp hkkt hf
    dsimp only at hstep
    rwa [← hy] at hstep
  · obtain ⟨hf, hy⟩ := (P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj k
    have hsum_sq := P.sum_norm_sq_primal_error_le hS2 hρ hkkt hf
    dsimp only at hsum_sq
    rw [← hy] at hsum_sq
    have hV_le_k1 := P.lyapunovV_le_lyapunovVHat ρ hσ0.le (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar
    have hV_le_k := P.lyapunovV_le_lyapunovVHat ρ hσ0.le (xSeq k) xStar (ySeq k) yStar
    have hstep := P.lyapunovVHat_contraction_step hS3 hρ hP hsdp hkkt hf
    dsimp only at hstep
    rw [← hy] at hstep
    have hVk1_le_Vk : P.lyapunovVHat ρ σ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar ≤
        P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar := by
      have hnn := P.lyapunovVHat_nonneg hρ hσ0.le (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar
      nlinarith
    have hiter := P.lyapunovVHat_contraction_iter hS3 hρ hP hγ hsdp hkkt htraj k
    have hβ_nn : 0 ≤ P.primalRateBetaMax α ρ :=
      (P.primalRateBeta_nonneg (fun d ↦ (hS2' d).1) ρ ⟨0, one_le_treeDepth G root⟩).trans
        (Finset.le_sup' (P.primalRateBeta α ρ) (Finset.mem_univ ⟨0, one_le_treeDepth G root⟩))
    have hcρ_nn : 0 ≤ max ρ ρ⁻¹ := le_trans hρ.le (le_max_left _ _)
    have hsq_bound : ∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖ ^ 2 ≤
        3 * P.primalRateBetaMax α ρ * max ρ ρ⁻¹ *
          ((1 / (1 + γ)) ^ k * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar) := by
      have h3 : 2 * P.lyapunovV ρ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar +
          P.lyapunovV ρ (xSeq k) xStar (ySeq k) yStar ≤
          3 * ((1 / (1 + γ)) ^ k * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg hβ_nn hcρ_nn)
      linarith
    have hcs_fin : (∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖) ^ 2 ≤
        (treeDepth G root : ℝ) *
          ∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (treeDepth G root))))
        (f := fun d ↦ ‖xSeq (k + 1) d - xStar d‖)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hD_nn : (0 : ℝ) ≤ (treeDepth G root : ℝ) := Nat.cast_nonneg _
    have hsq_total : (∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖) ^ 2 ≤
        (P.linearRateConst α ρ σ (xSeq 0) xStar (ySeq 0) yStar *
          (1 / Real.sqrt (1 + γ)) ^ k) ^ 2 := by
      have h1γ : 0 < 1 + γ := by linarith
      have hV0_nn : 0 ≤ P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar :=
        P.lyapunovVHat_nonneg hρ hσ0.le (xSeq 0) xStar (ySeq 0) yStar
      have hrad_nn : 0 ≤ 3 * (treeDepth G root : ℝ) * P.primalRateBetaMax α ρ *
          max ρ ρ⁻¹ * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar := by positivity
      rw [mul_pow]
      unfold linearRateConst
      rw [Real.sq_sqrt hrad_nn, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
        Real.sq_sqrt h1γ.le]
      have hmul := mul_le_mul_of_nonneg_left hsq_bound hD_nn
      calc (∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖) ^ 2
          ≤ (treeDepth G root : ℝ) *
              ∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖ ^ 2 := hcs_fin
        _ ≤ (treeDepth G root : ℝ) *
              (3 * P.primalRateBetaMax α ρ * max ρ ρ⁻¹ *
                ((1 / (1 + γ)) ^ k * P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar)) := hmul
        _ = 3 * (treeDepth G root : ℝ) * P.primalRateBetaMax α ρ * max ρ ρ⁻¹ *
              P.lyapunovVHat ρ σ (xSeq 0) xStar (ySeq 0) yStar * (1 / (1 + γ)) ^ k := by ring
    have hRHS_nn : 0 ≤ P.linearRateConst α ρ σ (xSeq 0) xStar (ySeq 0) yStar *
        (1 / Real.sqrt (1 + γ)) ^ k := by
      unfold linearRateConst
      exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) k)
    exact le_of_sq_le_sq hsq_total hRHS_nn

/-- **Theorem 3 (`\ref{thm:convergence_rate}`, constructive trajectory form,
`main.tex:734-759`, Appendix D)**:
Under Scenario 3 (`\ref{ass:Lipschitz}`), feasibility, `ρ > 0`, valid rate parameters `(t, σ)`,
and feasible SDP value `γ > 0` with `(Ξ - γ Θ).PosSemidef`, for every initial iterate `(x₀, y₀)`
there exists a unique hADMM trajectory `(xSeq, ySeq)` starting at `(x₀, y₀)` satisfying both the
Lyapunov contraction `(1 + γ) \hat V^{k+1} ≤ \hat V^k` and R-linear primal convergence at rate
`(1 / √(1 + γ))^k`. -/
theorem theorem_convergence_rate_from_init [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) (hfeas : ∃ x_feas : P.PrimalVec, P.IsLevelFeasible x_feas)
    {ρ t σ γ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ) (hγ : 0 < γ)
    (hsdp : (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧ (∀ x', P.IsOptimal x' → x' = xStar) ∧
      ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar ∧
        ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
          xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq ∧
          (∀ k : ℕ, (1 + γ) * P.lyapunovVHat ρ σ (xSeq (k + 1)) xStar (ySeq (k + 1)) yStar ≤
            P.lyapunovVHat ρ σ (xSeq k) xStar (ySeq k) yStar) ∧
          ∀ k : ℕ, ∑ d : Fin (treeDepth G root), ‖xSeq (k + 1) d - xStar d‖ ≤
            P.linearRateConst α ρ σ x₀ xStar y₀ yStar *
              (1 / Real.sqrt (1 + γ)) ^ k := by
  obtain ⟨xSeq, ySeq, hx0, hy0, htraj⟩ := P.exists_isHADMMTrajectory_of_isScenario3 hS3 hρ x₀ y₀
  obtain ⟨xStar, hopt, huniq, yStar, hkkt, hlya, hrate⟩ :=
    P.theorem_convergence_rate hS3 hfeas hρ hP hγ hsdp htraj
  rw [hx0, hy0] at hrate
  exact ⟨xStar, hopt, huniq, yStar, hkkt, xSeq, ySeq, hx0, hy0, htraj, hlya, hrate⟩

/-- Optimal SDP value `\gamma^\star = \sup \{ \gamma > 0 \mid \Xi - \gamma \Theta \succeq 0 \}`
from `\eqref{thm:sdp}` (`main.tex:737-743`). -/
noncomputable def gammaStar [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef}

/-- **Attainment of the SDP maximum `\eqref{thm:sdp}`**: whenever the SDP is feasible and
`TotalEdgeIdx` is nonempty (total edge dimension `s > 0`), the supremum `γStar` is strictly
positive and itself satisfies `(Ξ - γStar • Θ).PosSemidef`. -/
theorem gammaStar_feasible [Nontrivial V] [Nonempty P.TotalEdgeIdx]
    {α l : Fin (treeDepth G root) → ℝ} {ρ t σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hfeas : ∃ γ : ℝ, 0 < γ ∧ (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef) :
    0 < P.gammaStar α l ρ t σ ∧
      (P.xiMatrix α l ρ t σ - P.gammaStar α l ρ t σ • P.thetaMatrix ρ σ).PosSemidef := by
  let S : Set ℝ := {γ : ℝ | 0 < γ ∧ (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef}
  obtain ⟨γ₀, hγ₀_pos, hγ₀_psd⟩ := hfeas
  have hSne : S.Nonempty := ⟨γ₀, hγ₀_pos, hγ₀_psd⟩
  obtain ⟨⟨k_e, idx_e⟩⟩ := ‹Nonempty P.TotalEdgeIdx›
  let v₀ : Fin 4 × P.TotalEdgeIdx → ℝ := fun x ↦ if x = (0, ⟨k_e, idx_e⟩) then 1 else 0
  have hv₀_theta : v₀ ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ v₀) = 1 / ρ := by
    rw [P.dotProduct_mulVec_thetaMatrix]
    have h1_zero : ∀ k : Fin (treeDepth G root - 1), ‖P.etaSlice v₀ 1 k‖ ^ 2 = 0 := by
      intro k
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [P.etaSlice_apply]
      dsimp only [v₀]
      simp
    simp_rw [h1_zero, mul_zero, add_zero]
    rw [Finset.sum_eq_single k_e]
    · have h0_ke : ‖P.etaSlice v₀ 0 k_e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idx_e]
        · rw [P.etaSlice_apply]
          dsimp only [v₀]; simp
        · intro e _ he
          rw [P.etaSlice_apply]
          dsimp only [v₀]
          have hne : ((0 : Fin 4), (⟨k_e, e⟩ : P.TotalEdgeIdx)) ≠ (0, ⟨k_e, idx_e⟩) := by
            simp [he]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ idx_e) h
      rw [h0_ke, mul_one]
    · intro k _ hk
      have h0_k : ‖P.etaSlice v₀ 0 k‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [P.etaSlice_apply]
        dsimp only [v₀]
        have hne : ((0 : Fin 4), (⟨k, e⟩ : P.TotalEdgeIdx)) ≠ (0, ⟨k_e, idx_e⟩) := by
          intro h; apply hk; exact congrArg (·.2.1) h
        simp [hne]
      rw [h0_k, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k_e) h
  have hSbdd : BddAbove S := by
    refine ⟨ρ * (v₀ ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ v₀)), fun γ hγ ↦ ?_⟩
    have hpsd := hγ.2.dotProduct_mulVec_nonneg v₀
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv₀_theta] at hpsd
    have h1 : γ * (1 / ρ) ≤ v₀ ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ v₀) := by linarith
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hρ] at h1
    linarith
  have hγStar_pos : 0 < P.gammaStar α l ρ t σ :=
    lt_of_lt_of_le hγ₀_pos (le_csSup hSbdd ⟨hγ₀_pos, hγ₀_psd⟩)
  refine ⟨hγStar_pos, ?_⟩
  have hHerm : (P.xiMatrix α l ρ t σ - P.gammaStar α l ρ t σ • P.thetaMatrix ρ σ).IsHermitian :=
    (P.isHermitian_xiMatrix α l ρ t σ).sub
      ((P.isHermitian_thetaMatrix ρ σ).smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun η ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have hθ_nn : 0 ≤ η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) := by
    have := (P.thetaMatrix_posSemidef hρ hσ).dotProduct_mulVec_nonneg η
    simpa only [star_trivial] using this
  by_cases hθ0 : η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) = 0
  · rw [hθ0, mul_zero, sub_zero]
    have h0 := hγ₀_psd.dotProduct_mulVec_nonneg η
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hθ0, mul_zero, sub_zero] at h0
    exact h0
  · have hθ_pos : 0 < η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) := lt_of_le_of_ne hθ_nn (Ne.symm hθ0)
    have hbound : P.gammaStar α l ρ t σ ≤
        (η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η)) / (η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η)) := by
      refine csSup_le hSne fun γ hγ ↦ ?_
      have hpsd := hγ.2.dotProduct_mulVec_nonneg η
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hpsd
      rw [le_div_iff₀ hθ_pos]
      linarith
    rw [le_div_iff₀ hθ_pos] at hbound
    linarith

/-! ### Explicit Quadratic Form for `Ξ^{(1,1)}` (`appendix.tex:462-465`) -/

/-- Quadratic-form characterization of the tridiagonal top-left block `Ξ^{(1,1)}`
(`appendix.tex:462-465`): for any `y` supported on the `0`-th `s`-block (`stackEta y 0 0 0`),
`(stackEta y 0 0 0)ᵀ Ξ (stackEta y 0 0 0) = yᵀ Ξ^{(1,1)} y` equals
`w_D ‖B_{D-1}ᵀ y_{D-1}‖² + ∑_{d=2}^{D-1} w_d ‖A_dᵀ y_d + B_{d-1}ᵀ y_{d-1}‖²`. -/
theorem xiMatrix_block11_quad [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (t σ : ℝ)
    (y : ∀ k : Fin (treeDepth G root - 1), LayerDualSpace root P.edgeDim k) :
    let η := P.stackEta y 0 0 0
    let kLast : Fin (treeDepth G root - 1) :=
      ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
    η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) =
      rateCoeffW (G := G) (root := root) l t kLast.succ *
        ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (y kLast)‖ ^ 2 +
      ∑ kPrev : Fin (treeDepth G root - 1),
        if hkNext : kPrev.1 + 1 < treeDepth G root - 1 then
          let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
          let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
          rateCoeffW (G := G) (root := root) l t kPrev.succ *
            ‖P.castLevelVec hcast ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (y kCurr)) +
              (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (y kPrev)‖ ^ 2
        else 0 := by
  intro η kLast
  have hxi := P.dotProduct_mulVec_xiMatrix α l hρ t σ η
  dsimp only at hxi
  rw [hxi]
  have hs : ∀ k, P.etaSlice η 0 k = y k ∧ P.etaSlice η 1 k = 0 ∧
      P.etaSlice η 2 k = 0 ∧ P.etaSlice η 3 k = 0 := fun k ↦ P.etaSlice_stackEta y 0 0 0 k
  have htail : (∑ k : Fin (treeDepth G root - 1),
      ((P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 +
        σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 +
        ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨_, h1, h2, h3⟩ := hs k
    simp [h1, h2, h3]
  rw [htail, add_zero, (hs kLast).1]
  congr 1
  refine Finset.sum_congr rfl fun kPrev _ ↦ ?_
  split_ifs with hkNext
  · let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
    rw [(hs kCurr).1, (hs kCurr).2.2.2, (hs kPrev).1, sub_zero]
  · rfl

end HierOptProblem

end Papers.arxiv_2609_09361
