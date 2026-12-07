module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debojjal Bagchi, Stephen D. Boyles,
   "Spectral analysis of the logit mapping and implications for stochastic user equilibrium
   algorithms", arXiv:2605.21843 (v2), https://arxiv.org/abs/2605.21843v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21843.NewtonMethod

/-!
# Matrix-Free GMRES Inexact Newton and Globalized BB-Newton for Logit SUE

Formalizes Section 6.3 and Section 7.2 of Bagchi and Boyles (`arXiv:2605.21843v2`): the
matrix-free product factorization of `I - K(h)`, demand conservation of zero-initialized `GMRES`
on `(I - K(h)) δ = F(h)`, local Q-quadratic and Q-superlinear
convergence under the adaptive forcing schedule `η_k = min η_tol (ν₂ * ‖F(h_k)‖)`, the trial
Newton procedure,
Barzilai–Borwein step sizes (`BB1`, `BB2`, `BB1-ACS`), and the hybrid `BB-Newton` algorithm
under standard Lean axioms.

## Main declarations

- **Matrix-free GMRES & adaptive tolerance**:
  `one_sub_reducedJac_mulVec_eq`, `gmresReducedNewtonStep`,
  `gmresReducedNewtonStep_tolStep_le_card`, `gmresReducedNewtonStep_mem_demandZeroSubspace`,
  `gmresReducedNewtonStep_mem_activeDemandZeroSubspace`, `gmresReducedNewtonStep_residual_le`,
  `gmresReducedNewtonStep_residual_div_le`, `adaptiveGmresTol`, `gmresAdaptiveIter`,
  `gmres_adaptive_quadratic_convergence`, `gmres_adaptive_armijo_and_quadratic_convergence`.
- **Trial Newton step & hybrid BB-Newton**:
  `newtonStepAttempt`, `newtonStepAttempt_eq_some_iff`, `newtonStepAttempt_eq_none_iff`,
  `isFeasible_of_newtonStepAttempt`, `exists_closedBall_newtonStepAttempt_eq_some`,
  `bb1StepSize`, `bb2StepSize`, `bb1StepSize_pos_and_le_bb2StepSize`,
  `bb1ClippedFallbackStep`, `bbNewtonStep`, `bbNewtonTrace`, `bbNewtonIter`, `bbNewtonMode`,
  `bbNewtonThresholdIdx`, `isFeasible_bbNewtonIter`, `bbNewtonIter_quadratic_tail`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{subsec:4_computation}`, `\eqref{eq:4_matvec}`, `\eqref{eq:forcing}`:
    `one_sub_reducedJac_mulVec_eq`, `gmresReducedNewtonStep`,
    `gmresReducedNewtonStep_residual_le`, `gmresReducedNewtonStep_residual_div_le`.
  - `\label{lem:feasibility}`: `gmresReducedNewtonStep_mem_demandZeroSubspace`,
    `gmresReducedNewtonStep_mem_activeDemandZeroSubspace`.
  - `\label{lem:adaptive_tolerance}`, `\eqref{eq:adaptive_tol}`: `adaptiveGmresTol`,
    `gmresAdaptiveIter`, `gmres_adaptive_quadratic_convergence`,
    `gmres_adaptive_armijo_and_quadratic_convergence`.
  - `\label{alg:newton_step}`: `newtonStepAttempt`, `newtonStepAttempt_eq_some_iff`,
    `newtonStepAttempt_eq_none_iff`, `exists_closedBall_newtonStepAttempt_eq_some`.
  - `\label{subsec:res_newton}`, `\label{alg:bb_newton}`: `bb1StepSize`, `bb2StepSize`,
    `bb1ClippedFallbackStep`, `bbNewtonStep`, `bbNewtonIter`, `isFeasible_bbNewtonIter`,
    `bbNewtonIter_quadratic_tail`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set NumericalAnalysis.NonlinearEquations
open scoped InnerProductSpace Matrix NNReal Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### 1. Matrix-Free GMRES Inexact Newton and Adaptive Forcing -/

/-- Matrix-free factorization `(I - K(h)) v = v + S(h) (Dᵀ (T'(D h) (D v)))` avoiding explicit
assembly of `K(h)`. -/
theorem one_sub_reducedJac_mulVec_eq (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    (v : P → ℝ) :
    (1 - N.reducedJac h) *ᵥ v =
      v + N.probCovarianceMatrix h *ᵥ
        (N.incidenceMatrixᵀ *ᵥ (N.linkCostJac h *ᵥ (N.incidenceMatrix *ᵥ v))) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, N.reducedJac_eq_neg_mul h, Matrix.neg_mulVec,
    sub_neg_eq_add, ← Matrix.mulVec_mulVec, pathCostJac_def, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Inexact reduced Newton step computed by zero-initialized GMRES on `(I - K(h)) δ = F(h)`
terminated at relative residual tolerance `η`. -/
noncomputable def gmresReducedNewtonStep (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    (η : ℝ) : EuclideanSpace ℝ P :=
  gmresTolIterate (1 - N.reducedJac h) (N.residualMap h) η

lemma gmresReducedNewtonStep_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (η : ℝ) :
    N.gmresReducedNewtonStep h η =
      gmresTolIterate (1 - N.reducedJac h) (N.residualMap h) η := rfl

/-- At any feasible path flow `h ∈ N.feasibleSet` and tolerance `0 ≤ η`, GMRES reaches relative
tolerance `η` in at most `|P|` Krylov steps. -/
theorem gmresReducedNewtonStep_tolStep_le_card (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {η : ℝ} (hη : 0 ≤ η) :
    gmresTolStep (1 - N.reducedJac h) (N.residualMap h) η ≤ Fintype.card P :=
  gmresTolStep_le_card (N.isUnit_one_sub_reducedJac hh) (N.residualMap h) hη

/-- Active demand-zero conservation of the GMRES reduced Newton step: for any `h ∈ N.feasibleSet`
and `η`, `N.gmresReducedNewtonStep h η` preserves all OD demands and vanishes on zero-demand OD
pairs. -/
theorem gmresReducedNewtonStep_mem_activeDemandZeroSubspace (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) (η : ℝ) :
    N.gmresReducedNewtonStep h η ∈ N.activeDemandZeroSubspace :=
  gmresTolIterate_mem_submodule (1 - N.reducedJac h) N.activeDemandZeroSubspace
    (N.residualMap h) η (N.residualMap_mem_activeDemandZeroSubspace hh)
    (N.activeDemandZeroSubspace_invariant_one_sub_reducedJac fun r hr ↦ by rw [hh.2 r, hr])

/-- Demand conservation of the GMRES reduced Newton step: for any
`h ∈ N.feasibleSet` and `η`, `N.gmresReducedNewtonStep h η ∈ N.demandZeroSubspace`. -/
theorem gmresReducedNewtonStep_mem_demandZeroSubspace (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) (η : ℝ) :
    N.gmresReducedNewtonStep h η ∈ N.demandZeroSubspace :=
  (N.gmresReducedNewtonStep_mem_activeDemandZeroSubspace hh η).1

/-- Relative forcing bound `‖(I - K(h)) δ - F(h)‖ ≤ η * ‖F(h)‖` satisfied by the GMRES reduced
Newton step for feasible `h ∈ N.feasibleSet` and `0 ≤ η`. -/
theorem gmresReducedNewtonStep_residual_le (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {η : ℝ} (hη : 0 ≤ η) :
    ‖(1 - N.reducedJac h).toEuclideanLin (N.gmresReducedNewtonStep h η) - N.residualMap h‖ ≤
      η * ‖N.residualMap h‖ :=
  gmresTolIterate_residual_le (N.isUnit_one_sub_reducedJac hh) (N.residualMap h) hη

/-- Guarded quotient form `‖(I - K(h)) δ - F(h)‖ / ‖F(h)‖ ≤ η` whenever `N.residualMap h ≠ 0`. -/
theorem gmresReducedNewtonStep_residual_div_le (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {η : ℝ} (hη : 0 ≤ η)
    (hF : N.residualMap h ≠ 0) :
    ‖(1 - N.reducedJac h).toEuclideanLin (N.gmresReducedNewtonStep h η) - N.residualMap h‖ /
        ‖N.residualMap h‖ ≤ η :=
  (div_le_iff₀ (norm_pos_iff.mpr hF)).mpr (N.gmresReducedNewtonStep_residual_le hh hη)

/-- Adaptive GMRES relative tolerance `η(h) = min η_tol (ν₂ * ‖F(h)‖)`. -/
noncomputable def adaptiveGmresTol (N : LogitNetwork L OD P) (η_tol ν₂ : ℝ)
    (h : EuclideanSpace ℝ P) : ℝ :=
  min η_tol (ν₂ * ‖N.residualMap h‖)

lemma adaptiveGmresTol_def (N : LogitNetwork L OD P) (η_tol ν₂ : ℝ) (h : EuclideanSpace ℝ P) :
    N.adaptiveGmresTol η_tol ν₂ h = min η_tol (ν₂ * ‖N.residualMap h‖) := rfl

private lemma gmresAdaptive_forcing_le (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {η_tol ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₂ : 0 ≤ ν₂) :
    N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h) ∈ N.activeDemandZeroSubspace ∧
      ‖(1 - N.reducedJac h).toEuclideanLin
          (N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h)) - N.residualMap h‖ ≤
        min η_tol (ν₂ * ‖N.residualMap h‖) * ‖N.residualMap h‖ := by
  rw [adaptiveGmresTol_def]
  exact ⟨N.gmresReducedNewtonStep_mem_activeDemandZeroSubspace hh _,
    N.gmresReducedNewtonStep_residual_le hh (le_min hη (mul_nonneg hν₂ (norm_nonneg _)))⟩

/-- Adaptive-tolerance GMRES inexact Newton iterate sequence starting at `h₀`. -/
noncomputable def gmresAdaptiveIter (N : LogitNetwork L OD P) (η_tol ν₂ : ℝ)
    (h₀ : EuclideanSpace ℝ P) : ℕ → EuclideanSpace ℝ P
  | 0 => h₀
  | k + 1 =>
      let hk := N.gmresAdaptiveIter η_tol ν₂ h₀ k
      hk + N.gmresReducedNewtonStep hk (N.adaptiveGmresTol η_tol ν₂ hk)

@[simp, grind =]
lemma gmresAdaptiveIter_zero (N : LogitNetwork L OD P) (η_tol ν₂ : ℝ)
    (h₀ : EuclideanSpace ℝ P) :
    N.gmresAdaptiveIter η_tol ν₂ h₀ 0 = h₀ := rfl

@[simp, grind =]
lemma gmresAdaptiveIter_succ (N : LogitNetwork L OD P) (η_tol ν₂ : ℝ)
    (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.gmresAdaptiveIter η_tol ν₂ h₀ (k + 1) =
      N.gmresAdaptiveIter η_tol ν₂ h₀ k +
        N.gmresReducedNewtonStep (N.gmresAdaptiveIter η_tol ν₂ h₀ k)
          (N.adaptiveGmresTol η_tol ν₂ (N.gmresAdaptiveIter η_tol ν₂ h₀ k)) := rfl

/-- Local feasibility, Q-quadratic error bound, topological convergence, and Q-superlinear
convergence of GMRES inexact Newton under `η_k = min η_tol (ν₂ * ‖F(h_k)‖)`. -/
theorem gmres_adaptive_quadratic_convergence (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ h₀ ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
        let h := N.gmresAdaptiveIter η_tol ν₂ h₀
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  obtain ⟨δ, hδ, C_quad, hC, htraj⟩ :=
    N.adaptiveInexactNewton_local_quadratic_convergence hhHat hη hν₂
  refine ⟨δ, hδ, C_quad, hC, fun h₀ hh₀ ↦
    htraj (N.gmresAdaptiveIter η_tol ν₂ h₀) hh₀ fun k hk ↦ ?_⟩
  rw [gmresAdaptiveIter_succ, add_sub_cancel_left]
  exact gmresAdaptive_forcing_le N hk hη hν₂.le

/-- Combined Armijo residual decrease and Q-quadratic convergence of `N.gmresAdaptiveIter` for any
`ν₁ < 1`. -/
theorem gmres_adaptive_armijo_and_quadratic_convergence (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₁ ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ h₀ ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
        let h := N.gmresAdaptiveIter η_tol ν₂ h₀
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          (∀ k : ℕ, ‖N.residualMap (h (k + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h k)‖) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  obtain ⟨δ, hδ, C_quad, hC, -, htraj⟩ := N.adaptiveInexactNewton_basin_core hhHat hη hν₁ hν₂
  refine ⟨δ, hδ, C_quad, hC, fun h₀ hh₀ ↦
    htraj (N.gmresAdaptiveIter η_tol ν₂ h₀) hh₀ fun k hk ↦ ?_⟩
  rw [gmresAdaptiveIter_succ, add_sub_cancel_left]
  exact gmresAdaptive_forcing_le N hk hη hν₂.le

/-! ### 2. Trial Newton Step (`Newton`) and Globalized `BB-Newton` Iteration -/

/-- Trial Newton step procedure (`Newton`): computes the GMRES step at
adaptive tolerance `η = min η_tol (ν₂ * ‖F(h)‖)`, returning `some h_trial` if feasible and
Armijo-decreasing. -/
noncomputable def newtonStepAttempt (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (h : EuclideanSpace ℝ P) : Option (EuclideanSpace ℝ P) :=
  let hTrial := h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h)
  by classical exact
    if N.IsFeasible hTrial ∧ ‖N.residualMap hTrial‖ ≤ (1 - ν₁) * ‖N.residualMap h‖
      then some hTrial else none

lemma newtonStepAttempt_def (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (h : EuclideanSpace ℝ P) :
    N.newtonStepAttempt η_tol ν₁ ν₂ h =
      let hTrial := h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h)
      by classical exact
        if N.IsFeasible hTrial ∧ ‖N.residualMap hTrial‖ ≤ (1 - ν₁) * ‖N.residualMap h‖
          then some hTrial else none := rfl

/-- Characterization of an accepted `newtonStepAttempt`. -/
theorem newtonStepAttempt_eq_some_iff (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (h h' : EuclideanSpace ℝ P) :
    N.newtonStepAttempt η_tol ν₁ ν₂ h = some h' ↔
      h' = h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h) ∧
        N.IsFeasible h' ∧ ‖N.residualMap h'‖ ≤ (1 - ν₁) * ‖N.residualMap h‖ := by
  classical
  dsimp only [newtonStepAttempt_def]; split_ifs with hcond
  · simp only [Option.some.injEq]
    exact ⟨fun heq ↦ ⟨heq.symm, heq ▸ hcond.1, heq ▸ hcond.2⟩, fun ⟨heq, _, _⟩ ↦ heq.symm⟩
  · exact ⟨fun hnone ↦ (by cases hnone), fun ⟨heq, hf, hr⟩ ↦ absurd ⟨heq ▸ hf, heq ▸ hr⟩ hcond⟩

/-- Characterization of a rejected `newtonStepAttempt`: rejection occurs iff `h_trial` is
infeasible or `‖F(h_trial)‖ > (1 - ν₁) * ‖F(h)‖`. -/
theorem newtonStepAttempt_eq_none_iff (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (h : EuclideanSpace ℝ P) :
    N.newtonStepAttempt η_tol ν₁ ν₂ h = none ↔
      ¬ N.IsFeasible (h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h)) ∨
        (1 - ν₁) * ‖N.residualMap h‖ <
          ‖N.residualMap (h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h))‖ := by
  classical
  dsimp only [newtonStepAttempt_def]; split_ifs with hcond
  · refine ⟨fun hsome ↦ (by cases hsome), fun hor ↦ ?_⟩
    rcases hor with hnf | hgt
    · exact hnf hcond.1
    · linarith [hcond.2]
  · simp only [true_iff]; rw [not_and_or, not_le] at hcond; exact hcond

/-- Every accepted `newtonStepAttempt` produces a feasible Armijo-decreasing next iterate. -/
theorem isFeasible_of_newtonStepAttempt (N : LogitNetwork L OD P) {η_tol ν₁ ν₂ : ℝ}
    {h h' : EuclideanSpace ℝ P} (hacc : N.newtonStepAttempt η_tol ν₁ ν₂ h = some h') :
    h' ∈ N.feasibleSet ∧ ‖N.residualMap h'‖ ≤ (1 - ν₁) * ‖N.residualMap h‖ := by
  rcases (N.newtonStepAttempt_eq_some_iff η_tol ν₁ ν₂ h h').mp hacc with ⟨_, hf, hr⟩
  exact ⟨hf, hr⟩

/-- Near a logit SUE `hHat`, `newtonStepAttempt` always succeeds and keeps the next iterate inside
the same closed-ball convergence basin. -/
theorem exists_closedBall_newtonStepAttempt_eq_some (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₁ ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∀ h ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
      N.newtonStepAttempt η_tol ν₁ ν₂ h =
        some (h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h)) ∧
      h + N.gmresReducedNewtonStep h (N.adaptiveGmresTol η_tol ν₂ h) ∈
        N.feasibleSet ∩ Metric.closedBall hHat δ := by
  obtain ⟨δ, hδ, _, _, hsingle, -⟩ := N.adaptiveInexactNewton_basin_core hhHat hη hν₁ hν₂
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hfg := gmresAdaptive_forcing_le N hh.1 hη hν₂.le
  have hstep := hsingle h hh _ hfg.1 hfg.2
  exact ⟨(N.newtonStepAttempt_eq_some_iff η_tol ν₁ ν₂ h _).mpr
    ⟨rfl, hstep.1, hstep.2.2.2⟩, ⟨hstep.1, hstep.2.1⟩⟩

/-- Barzilai–Borwein type-1 step size
`s_k^{BB1} = ⟪Δh, Δh - ΔL⟫ / ‖Δh - ΔL‖²` for consecutive path flow iterates `(hPrev, h)`. -/
noncomputable def bb1StepSize (N : LogitNetwork L OD P) (hPrev h : EuclideanSpace ℝ P) : ℝ :=
  ⟪h - hPrev, (h - hPrev) - (N.logitMap h - N.logitMap hPrev)⟫_ℝ /
    ‖(h - hPrev) - (N.logitMap h - N.logitMap hPrev)‖ ^ 2

lemma bb1StepSize_def (N : LogitNetwork L OD P) (hPrev h : EuclideanSpace ℝ P) :
    N.bb1StepSize hPrev h =
      ⟪h - hPrev, (h - hPrev) - (N.logitMap h - N.logitMap hPrev)⟫_ℝ /
        ‖(h - hPrev) - (N.logitMap h - N.logitMap hPrev)‖ ^ 2 := rfl

/-- Barzilai–Borwein type-2 step size
`s_k^{BB2} = ‖Δh‖² / ⟪Δh, Δh - ΔL⟫` for consecutive path flow iterates `(hPrev, h)`. -/
noncomputable def bb2StepSize (N : LogitNetwork L OD P) (hPrev h : EuclideanSpace ℝ P) : ℝ :=
  ‖h - hPrev‖ ^ 2 / ⟪h - hPrev, (h - hPrev) - (N.logitMap h - N.logitMap hPrev)⟫_ℝ

lemma bb2StepSize_def (N : LogitNetwork L OD P) (hPrev h : EuclideanSpace ℝ P) :
    N.bb2StepSize hPrev h =
      ‖h - hPrev‖ ^ 2 / ⟪h - hPrev, (h - hPrev) - (N.logitMap h - N.logitMap hPrev)⟫_ℝ := rfl

/-- Whenever `0 < ⟪h - hPrev, (h - hPrev) - (L(h) - L(hPrev))⟫_ℝ`, both `BB1` and `BB2` have
nonzero denominators and `0 < s_k^{BB1} ≤ s_k^{BB2}`. -/
theorem bb1StepSize_pos_and_le_bb2StepSize (N : LogitNetwork L OD P)
    (hPrev h : EuclideanSpace ℝ P)
    (hpos : 0 < ⟪h - hPrev, (h - hPrev) - (N.logitMap h - N.logitMap hPrev)⟫_ℝ) :
    (h - hPrev) - (N.logitMap h - N.logitMap hPrev) ≠ 0 ∧
      0 < N.bb1StepSize hPrev h ∧
      N.bb1StepSize hPrev h ≤ N.bb2StepSize hPrev h := by
  set Δh := h - hPrev
  set Δy := (h - hPrev) - (N.logitMap h - N.logitMap hPrev)
  have hΔy_ne : Δy ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, inner_zero_right] at hpos)
  have hΔy_sq_pos : 0 < ‖Δy‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔy_ne)
  have hcs : ⟪Δh, Δy⟫_ℝ ≤ ‖Δh‖ * ‖Δy‖ := real_inner_le_norm Δh Δy
  have hcs_sq : ⟪Δh, Δy⟫_ℝ ^ 2 ≤ ‖Δh‖ ^ 2 * ‖Δy‖ ^ 2 := by
    have hmul := mul_le_mul hcs hcs hpos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith [show (‖Δh‖ * ‖Δy‖) * (‖Δh‖ * ‖Δy‖) = ‖Δh‖ ^ 2 * ‖Δy‖ ^ 2 by ring,
      show ⟪Δh, Δy⟫_ℝ * ⟪Δh, Δy⟫_ℝ = ⟪Δh, Δy⟫_ℝ ^ 2 by ring]
  refine ⟨hΔy_ne, div_pos hpos hΔy_sq_pos, ?_⟩
  rw [bb1StepSize_def, bb2StepSize_def, div_le_div_iff₀ hΔy_sq_pos hpos]; linarith

/-- Clipped `BB1-ACS` step-size rule: uses `bb1StepSize` clipped to `[0, 1]` whenever
`(h - hPrev) - (L(h) - L(hPrev)) ≠ 0`, and reverts to `sFallback` (`ACS`) otherwise. -/
noncomputable def bb1ClippedFallbackStep (N : LogitNetwork L OD P)
    (hPrev h : EuclideanSpace ℝ P) (sFallback : ℝ) : ℝ := by
  classical
  exact if (h - hPrev) - (N.logitMap h - N.logitMap hPrev) = 0 then sFallback
    else min 1 (max 0 (N.bb1StepSize hPrev h))

lemma bb1ClippedFallbackStep_def (N : LogitNetwork L OD P) (hPrev h : EuclideanSpace ℝ P)
    (sFallback : ℝ) :
    N.bb1ClippedFallbackStep hPrev h sFallback = by
      classical
      exact if (h - hPrev) - (N.logitMap h - N.logitMap hPrev) = 0 then sFallback
        else min 1 (max 0 (N.bb1StepSize hPrev h)) := rfl

/-- Whenever `sFallback ∈ [0, 1]`, `bb1ClippedFallbackStep` lies in `[0, 1]`. -/
theorem bb1ClippedFallbackStep_mem_Icc (N : LogitNetwork L OD P)
    (hPrev h : EuclideanSpace ℝ P) {sFallback : ℝ} (hs : sFallback ∈ Set.Icc (0 : ℝ) 1) :
    N.bb1ClippedFallbackStep hPrev h sFallback ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [bb1ClippedFallbackStep_def]; split_ifs
  · exact hs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Equivalence `N.msaStep s h = h + s • (L(h) - h)` between residual updates and MSA. -/
theorem msaStep_eq_add_smul_residualMap (N : LogitNetwork L OD P) (s : ℝ)
    (h : EuclideanSpace ℝ P) :
    N.msaStep s h = h + s • N.residualMap h := by
  rw [msaStep_def, residualMap_def]; module

/-- Single step of `BB-Newton`: attempts `newtonStepAttempt` when
`newtonMode` is active or `tryNewton = true`; accepts upon success, and otherwise falls back to
`BB1-ACS` MSA update. -/
noncomputable def bbNewtonStep (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (tryNewton : Bool) (sFallback : ℝ) (hPrev h : EuclideanSpace ℝ P) (newtonMode : Bool) :
    EuclideanSpace ℝ P × Bool :=
  if newtonMode || tryNewton then
    match N.newtonStepAttempt η_tol ν₁ ν₂ h with
    | some hNext => (hNext, true)
    | none => (N.msaStep (N.bb1ClippedFallbackStep hPrev h sFallback) h, false)
  else (N.msaStep (N.bb1ClippedFallbackStep hPrev h sFallback) h, false)

lemma bbNewtonStep_def (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ) (tryNewton : Bool)
    (sFallback : ℝ) (hPrev h : EuclideanSpace ℝ P) (newtonMode : Bool) :
    N.bbNewtonStep η_tol ν₁ ν₂ tryNewton sFallback hPrev h newtonMode =
      if newtonMode || tryNewton then
        match N.newtonStepAttempt η_tol ν₁ ν₂ h with
        | some hNext => (hNext, true)
        | none => (N.msaStep (N.bb1ClippedFallbackStep hPrev h sFallback) h, false)
      else (N.msaStep (N.bb1ClippedFallbackStep hPrev h sFallback) h, false) := rfl

/-- Full iterate trace `(h_k, h_{k-1}, newtonMode_k, j_k)` of `BB-Newton` starting at
`(h₀, h₀, false, 0)`. -/
noncomputable def bbNewtonTrace (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) :
    ℕ → EuclideanSpace ℝ P × EuclideanSpace ℝ P × Bool × ℕ
  | 0 => (h₀, h₀, false, 0)
  | k + 1 => by
      classical
      let st := N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k
      let crossed := decide (gap st.1 ≤ τ st.2.2.2)
      let res := N.bbNewtonStep η_tol ν₁ ν₂ crossed (sFallback k) st.2.1 st.1 st.2.2.1
      exact (res.1, st.1, res.2, if crossed then st.2.2.2 + 1 else st.2.2.2)

/-- Path flow iterate sequence generated by the hybrid `BB-Newton` solver initialized at `h₀`. -/
noncomputable def bbNewtonIter (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    EuclideanSpace ℝ P :=
  (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k).1

/-- Boolean `newtonMode` indicator along the `BB-Newton` iteration. -/
noncomputable def bbNewtonMode (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    Bool :=
  (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k).2.2.1

/-- Threshold-crossing counter along the `BB-Newton` iteration. -/
noncomputable def bbNewtonThresholdIdx (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    ℕ :=
  (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k).2.2.2

@[simp, grind =]
lemma bbNewtonIter_zero (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ 0 = h₀ := rfl

@[simp, grind =]
lemma bbNewtonMode_zero (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ 0 = false := rfl

lemma bbNewtonIter_succ (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ (k + 1) = by
      classical
      exact (N.bbNewtonStep η_tol ν₁ ν₂
        (decide (gap (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k) ≤
          τ (N.bbNewtonThresholdIdx η_tol ν₁ ν₂ gap τ sFallback h₀ k)))
        (sFallback k) (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k).2.1
        (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k)
        (N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ k)).1 := rfl

lemma bbNewtonMode_succ (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ sFallback : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k + 1) = by
      classical
      exact (N.bbNewtonStep η_tol ν₁ ν₂
        (decide (gap (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k) ≤
          τ (N.bbNewtonThresholdIdx η_tol ν₁ ν₂ gap τ sFallback h₀ k)))
        (sFallback k) (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ k).2.1
        (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k)
        (N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ k)).2 := rfl

/-- `bbNewtonStep` preserves feasibility whenever `h ∈ N.feasibleSet` and `sFallback ∈ [0, 1]`. -/
theorem isFeasible_bbNewtonStep (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (tryNewton : Bool) {sFallback : ℝ} (hs : sFallback ∈ Set.Icc (0 : ℝ) 1)
    (hPrev : EuclideanSpace ℝ P) {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet)
    (newtonMode : Bool) :
    (N.bbNewtonStep η_tol ν₁ ν₂ tryNewton sFallback hPrev h newtonMode).1 ∈ N.feasibleSet := by
  rw [bbNewtonStep_def]; split_ifs
  · cases hacc : N.newtonStepAttempt η_tol ν₁ ν₂ h with
    | some hNext => exact (N.isFeasible_of_newtonStepAttempt hacc).1
    | none => exact N.isFeasible_msaStep hh (N.bb1ClippedFallbackStep_mem_Icc hPrev h hs)
  · exact N.isFeasible_msaStep hh (N.bb1ClippedFallbackStep_mem_Icc hPrev h hs)

/-- Every iterate of `bbNewtonIter` remains feasible when initialized at `h₀ ∈ N.feasibleSet` with
fallback step sizes `sFallback k ∈ [0, 1]`. -/
theorem isFeasible_bbNewtonIter (N : LogitNetwork L OD P) (η_tol ν₁ ν₂ : ℝ)
    (gap : EuclideanSpace ℝ P → ℝ) (τ : ℕ → ℝ) {sFallback : ℕ → ℝ} {h₀ : EuclideanSpace ℝ P}
    (hh₀ : h₀ ∈ N.feasibleSet) (hs : ∀ k : ℕ, sFallback k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k ∈ N.feasibleSet := by
  induction k with
  | zero => exact hh₀
  | succ k ih =>
    rw [bbNewtonIter_succ]; exact N.isFeasible_bbNewtonStep η_tol ν₁ ν₂ _ (hs k) _ ih _

/-- Asymptotic pure-Newton capture and local Q-quadratic / Q-superlinear convergence of
`bbNewtonIter` once an iterate `k₀` enters `Metric.closedBall hHat δ` and triggers a Newton check.
-/
theorem bbNewtonIter_quadratic_tail (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₁ ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂)
    (gap : EuclideanSpace ℝ P → ℝ) (τ : ℕ → ℝ) {sFallback : ℕ → ℝ} {h₀ : EuclideanSpace ℝ P}
    (hh₀ : h₀ ∈ N.feasibleSet) (hs : ∀ k : ℕ, sFallback k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ k₀ : ℕ,
        N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k₀ ∈ Metric.closedBall hHat δ →
        (N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ k₀ = true ∨
          gap (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k₀) ≤
            τ (N.bbNewtonThresholdIdx η_tol ν₁ ν₂ gap τ sFallback h₀ k₀)) →
        let h := N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀
        (∀ m : ℕ, N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m + 1) = true) ∧
          (∀ m : ℕ, h (k₀ + m) = N.gmresAdaptiveIter η_tol ν₂ (h k₀) m) ∧
          (∀ m : ℕ, ‖h (k₀ + m + 1) - hHat‖ ≤ C_quad * ‖h (k₀ + m) - hHat‖ ^ 2) ∧
          (∀ m : ℕ, ‖N.residualMap (h (k₀ + m + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h (k₀ + m))‖) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  classical
  obtain ⟨δ, hδ, C_quad, hC, hsingle, htraj⟩ :=
    N.adaptiveInexactNewton_basin_core hhHat hη hν₁ hν₂
  refine ⟨δ, hδ, C_quad, hC, fun k₀ hk₀_ball hk₀_trig ↦ ?_⟩
  have hk₀_feas : N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k₀ ∈ N.feasibleSet :=
    N.isFeasible_bbNewtonIter η_tol ν₁ ν₂ gap τ hh₀ hs k₀
  have hind : ∀ m : ℕ,
      N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m) =
        N.gmresAdaptiveIter η_tol ν₂ (N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ k₀) m ∧
      N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m) ∈
        N.feasibleSet ∩ Metric.closedBall hHat δ ∧
      (m = 0 ∨ N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m) = true) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, ⟨hk₀_feas, hk₀_ball⟩, Or.inl rfl⟩
    | succ m ih =>
      rcases ih with ⟨heq_m, hmem_m, hmode_m⟩
      set xm := N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m)
      set mdm := N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m)
      set jm := N.bbNewtonThresholdIdx η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m)
      have htry : (mdm || decide (gap xm ≤ τ jm)) = true := by
        rcases hmode_m with rfl | hm_true
        · rcases hk₀_trig with hm0 | hgap0
          · have h0 : mdm = true := by simpa [mdm] using hm0
            simp [h0]
          · have h1 : decide (gap xm ≤ τ jm) = true :=
              decide_eq_true (by simpa [xm, jm] using hgap0)
            simp [h1]
        · simp [mdm, hm_true]
      have hfg := gmresAdaptive_forcing_le N hmem_m.1 hη hν₂.le
      have hst := hsingle xm hmem_m _ hfg.1 hfg.2
      have hacc_m := (N.newtonStepAttempt_eq_some_iff η_tol ν₁ ν₂ xm _).mpr
        ⟨rfl, hst.1, hst.2.2.2⟩
      have hstep_eq : N.bbNewtonStep η_tol ν₁ ν₂ (decide (gap xm ≤ τ jm)) (sFallback (k₀ + m))
          (N.bbNewtonTrace η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m)).2.1 xm mdm =
          (xm + N.gmresReducedNewtonStep xm (N.adaptiveGmresTol η_tol ν₂ xm), true) := by
        rw [bbNewtonStep_def, htry]; simp only [↓reduceIte, hacc_m]
      have hh_succ : N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + (m + 1)) =
          xm + N.gmresReducedNewtonStep xm (N.adaptiveGmresTol η_tol ν₂ xm) := by
        rw [← Nat.add_assoc, bbNewtonIter_succ]; exact congrArg Prod.fst hstep_eq
      have hmode_succ : N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + (m + 1)) = true := by
        rw [← Nat.add_assoc, bbNewtonMode_succ]; exact congrArg Prod.snd hstep_eq
      exact ⟨by rw [hh_succ, gmresAdaptiveIter_succ, ← heq_m],
        by rw [hh_succ]; exact ⟨hst.1, hst.2.1⟩, Or.inr hmode_succ⟩
  let h := N.bbNewtonIter η_tol ν₁ ν₂ gap τ sFallback h₀
  have hmode_all : ∀ m : ℕ,
      N.bbNewtonMode η_tol ν₁ ν₂ gap τ sFallback h₀ (k₀ + m + 1) = true := fun m ↦ by
    rcases (hind (m + 1)).2.2 with hcontra | hm
    · exact absurd hcontra (Nat.succ_ne_zero m)
    · simpa only [Nat.add_assoc] using hm
  have hgmres_eq : ∀ m : ℕ, h (k₀ + m) = N.gmresAdaptiveIter η_tol ν₂ (h k₀) m :=
    fun m ↦ (hind m).1
  rcases htraj (N.gmresAdaptiveIter η_tol ν₂ (h k₀)) ⟨hk₀_feas, hk₀_ball⟩ (fun m hm ↦ by
    rw [gmresAdaptiveIter_succ, add_sub_cancel_left]
    exact gmresAdaptive_forcing_le N hm hη hν₂.le) with ⟨-, hqd, harm, hlim_g, hsup_g⟩
  have hh_lim : Tendsto h atTop (𝓝 hHat) := by
    rw [← tendsto_add_atTop_iff_nat k₀]
    exact hlim_g.congr fun m ↦ by rw [Nat.add_comm]; exact (hgmres_eq m).symm
  have hh_sup : Optimization.ConvergesQSuperlinearlyTo h hHat := by
    rw [Optimization.convergesQSuperlinearlyTo_iff]; intro r hr
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Optimization.convergesQSuperlinearlyTo_iff.mp hsup_g r hr)
    refine eventually_atTop.mpr ⟨k₀ + M, fun l hl ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right k₀ M) hl)
    have hstep_m := hM m (by omega)
    rwa [← hgmres_eq (m + 1), ← hgmres_eq m, ← Nat.add_assoc] at hstep_m
  exact ⟨hmode_all, hgmres_eq,
    fun m ↦ by simpa only [← hgmres_eq (m + 1), ← hgmres_eq m, Nat.add_assoc] using hqd m,
    fun m ↦ by simpa only [← hgmres_eq (m + 1), ← hgmres_eq m, Nat.add_assoc] using harm m,
    hh_lim, hh_sup⟩

end Papers.arxiv_2605_21843.LogitNetwork
