module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs
public import Papers.arxiv_2608_25349.SL2Dynamics
public import Papers.arxiv_2608_25349.LatticeGrid

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-Step Strong-Game Dynamics and Homogeneous Default Strategy

Formalization of the one-step matrix dynamics, sign-aligned horocycle expansion, cusp-recovery
estimates, and the homogeneous default strategy from Subsection 4.1 (`\label{subsec:default}`) of
Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid winning*
(`arXiv:2608.25349`):

- **One-step strong-game dynamics**: matrix factorization of Alice–Bob round transitions
  (`exists_oneStep_matrix_of_bobNext`), continuous-time intermediate-flow bridge
  (`exists_intermediate_matrix_of_mem_ball`), and uniform forward/inverse sup-norm bounds
  (`oneStepNormBound`, `norm_oneStep_mulVec_le`, `inv_mul_norm_le_oneStep_mulVec`).
- **Sign-aligned horocycle expansion**: extremal legal horocycle shifts (`signAlignedShift`) and
  strict norm expansion by `growthFactor α = (1 - 2 α) / √α > 1` for $0 < \alpha < 1/4$
  (`growthFactor_mul_norm_le_oneStep`).
- **Homogeneous default strategy and cusp recovery**: one-step homogeneous recovery
  (`homDefault_oneStep`), primitive cusp-recovery tracking (`cuspRecovery_oneStep`),
  uniqueness of short-vector shifts (`homDefaultShift_eq_signAlignedShift_of_lt_half`),
  compactness from a short primitive vector (`inHomCompact_of_primitive_lt_half`), and
  `lemma_homogeneous` (`\label{lem:homogeneous}`).

## Main declarations

- `oneStepNormBound`, `growthFactor`, `exists_oneStep_matrix_of_bobNext`,
  `exists_intermediate_matrix_of_mem_ball`, `norm_oneStep_mulVec_le`,
  `inv_mul_norm_le_oneStep_mulVec`
- `signAlignedShift`, `signAlignedShift_neg`, `abs_signAlignedShift_add`,
  `growthFactor_mul_norm_le_oneStep`
- `homZeta`, `homDefaultShift`, `homDefaultShift_eq_signAlignedShift_of_lt_half`,
  `inHomCompact_of_primitive_lt_half`, `homDefault_oneStep`, `cuspRecovery_oneStep`,
  `homDefaultAliceMove`, `homDefaultStrategy`, `bobMove_last_pos_and_alpha_lt`,
  `recurrence_corridor_and_recovery_fin`, `lemma_homogeneous`

## Source correspondence

- Subsection 4.1 (`\label{subsec:default}`, `arXiv:2608.25349`): Lemma 4.1
  (`\label{lem:homogeneous}`).

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### One-Step Strong-Game Dynamics and Matrix Distortion Bounds -/

section OneStepDynamics

/-- Uniform sup-norm operator bound $L(\alpha, \beta) = 3 / (\sqrt{\alpha} \sqrt{\beta})$ for
admissible one-step transition matrices and their inverses in the strong $(\alpha, \beta)$
game. -/
noncomputable def oneStepNormBound (α β : ℝ) : ℝ := 3 / (Real.sqrt α * Real.sqrt β)

/-- Definitional equality unfolding `oneStepNormBound`. -/
theorem oneStepNormBound_def (α β : ℝ) :
    oneStepNormBound α β = 3 / (Real.sqrt α * Real.sqrt β) := by rfl

/-- Positivity of `oneStepNormBound α β` for $\alpha, \beta > 0$. -/
theorem oneStepNormBound_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < oneStepNormBound α β :=
  div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hα) (Real.sqrt_pos.mpr hβ))

/-- For $0 < \alpha, \beta < 1$, `oneStepNormBound α β ≥ 1`. -/
theorem one_le_oneStepNormBound {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) : 1 ≤ oneStepNormBound α β := by
  rw [oneStepNormBound_def, one_le_div (mul_pos (Real.sqrt_pos.mpr hα0) (Real.sqrt_pos.mpr hβ0))]
  have h1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1.le
  have h2 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1.le
  nlinarith [Real.sqrt_nonneg α, Real.sqrt_nonneg β]

/-- One-step expansion factor $(1 - 2\alpha) / \sqrt{\alpha}$ for a sign-aligned horocycle
shift. -/
noncomputable def growthFactor (α : ℝ) : ℝ := (1 - 2 * α) / Real.sqrt α

/-- Definitional equality unfolding `growthFactor`. -/
theorem growthFactor_def (α : ℝ) : growthFactor α = (1 - 2 * α) / Real.sqrt α := by rfl

/-- Strict expansion `1 < growthFactor α` for $0 < \alpha < 1/4$. -/
theorem one_lt_growthFactor {α : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) : 1 < growthFactor α := by
  rw [growthFactor_def, one_lt_div (Real.sqrt_pos.mpr hα0)]
  have hsq : Real.sqrt α ^ 2 < (1 - 2 * α) ^ 2 := by rw [Real.sq_sqrt hα0.le]; nlinarith
  nlinarith [Real.sqrt_nonneg α]

private lemma exp_ballFlowTime_eq_inv_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (ballFlowTime ρ) = (Real.sqrt ρ)⁻¹ := by
  rw [exp_ballFlowTime hρ, Real.rpow_neg hρ.le, Real.sqrt_eq_rpow]

private lemma exp_neg_ballFlowTime_eq_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-ballFlowTime ρ) = Real.sqrt ρ := by
  rw [exp_neg_ballFlowTime hρ, Real.sqrt_eq_rpow]

private lemma exp_le_inv_sqrt_of_le_neg_half_log {c s : ℝ} (hc : 0 < c)
    (hs : s ≤ -(1 / 2 : ℝ) * Real.log c) : Real.exp s ≤ (Real.sqrt c)⁻¹ := by
  calc Real.exp s ≤ Real.exp (-(1 / 2 : ℝ) * Real.log c) := Real.exp_le_exp.mpr hs
    _ = Real.exp (ballFlowTime c) := by rw [ballFlowTime_def]
    _ = (Real.sqrt c)⁻¹ := exp_ballFlowTime_eq_inv_sqrt hc

private lemma abs_add_mul_le_two {α y z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |z + α * y| ≤ 2 := by
  calc |z + α * y| ≤ |z| + |α * y| := abs_add_le _ _
    _ = |z| + α * |y| := by rw [abs_mul, abs_of_pos hα0]
    _ ≤ 1 + 1 * 1 := by nlinarith [abs_nonneg y]
    _ = 2 := by norm_num

private lemma oneStep_mulVec_eq {α s y z : ℝ} (hα : 0 < α) (v : Fin 2 → ℝ) :
    (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z).1.mulVec v =
      vec2 (Real.exp s * (Real.sqrt α)⁻¹ * (v 0 - (z + α * y) * v 1))
        (Real.exp (-s) * Real.sqrt α * v 1) := by
  have hmul_sqrt : (Real.sqrt α)⁻¹ * α = Real.sqrt α := by
    have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    calc (Real.sqrt α)⁻¹ * α = (Real.sqrt α)⁻¹ * (Real.sqrt α * Real.sqrt α) := by
          rw [Real.mul_self_sqrt hα.le]
      _ = Real.sqrt α := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  simp only [sl2_mulVec_mul, horocycle_mulVec, diagFlow_mulVec, vec2_zero, vec2_one,
    exp_ballFlowTime_eq_inv_sqrt hα, exp_neg_ballFlowTime_eq_sqrt hα]
  congr 1
  · rw [show Real.sqrt α * v 1 = (Real.sqrt α)⁻¹ * α * v 1 by rw [hmul_sqrt]]; ring
  · ring

private lemma oneStep_inv_mulVec_eq {α s y z : ℝ} (hα : 0 < α) (w : Fin 2 → ℝ) :
    (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z)⁻¹.1.mulVec w =
      vec2 (Real.exp (-s) * Real.sqrt α * w 0 +
          (z + α * y) * (Real.exp s * (Real.sqrt α)⁻¹) * w 1)
        (Real.exp s * (Real.sqrt α)⁻¹ * w 1) := by
  have hinv :
      (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z)⁻¹ =
        horocycle (-z) * diagFlow (-ballFlowTime α) * horocycle (-y) * diagFlow (-s) := by
    simp only [mul_inv_rev, ← diagFlow_neg, ← horocycle_neg, mul_assoc]
  have hmul_sqrt : Real.sqrt α = α * (Real.sqrt α)⁻¹ := by
    have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    calc Real.sqrt α = Real.sqrt α * Real.sqrt α * (Real.sqrt α)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
      _ = α * (Real.sqrt α)⁻¹ := by rw [Real.mul_self_sqrt hα.le]
  rw [hinv]
  simp only [sl2_mulVec_mul, horocycle_mulVec, diagFlow_mulVec, vec2_zero, vec2_one,
    neg_neg, exp_ballFlowTime_eq_inv_sqrt hα, exp_neg_ballFlowTime_eq_sqrt hα]
  congr 1
  · have hterm : Real.sqrt α * (y * (Real.exp s * w 1)) =
        α * y * (Real.exp s * (Real.sqrt α)⁻¹) * w 1 := by
      conv_lhs => rw [hmul_sqrt]
      ring
    linarith [show Real.sqrt α * (Real.exp (-s) * w 0 + y * (Real.exp s * w 1)) +
        z * ((Real.sqrt α)⁻¹ * (Real.exp s * w 1)) =
      Real.exp (-s) * Real.sqrt α * w 0 + Real.sqrt α * (y * (Real.exp s * w 1)) +
        z * (Real.exp s * (Real.sqrt α)⁻¹) * w 1 by ring, hterm]
  · ring

/-- Uniform sup-norm upper bound for an admissible one-step transition matrix
$M = g_s u_y g_{t(\alpha)} u_z$: $\|M v\|_\infty \le L(\alpha, \beta) \|v\|_\infty$. -/
theorem norm_oneStep_mulVec_le {α β s y z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) (v : Fin 2 → ℝ) :
    ‖(diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z).1.mulVec v‖ ≤
      oneStepNormBound α β * ‖v‖ := by
  have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqα_le1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1.le
  have hexp_le : Real.exp s ≤ (Real.sqrt β)⁻¹ := exp_le_inv_sqrt_of_le_neg_half_log hβ0 hs1
  have hexp_neg_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcoeff : |z + α * y| ≤ 2 := abs_add_mul_le_two hα0 hα1 hy hz
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  have hprod : Real.exp s * (Real.sqrt α)⁻¹ ≤ (Real.sqrt α * Real.sqrt β)⁻¹ := by
    rw [mul_inv, mul_comm (Real.sqrt α)⁻¹]
    exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr hsqα_pos.le)
  rw [oneStep_mulVec_eq hα0 v, norm_vec2, max_le_iff]
  constructor
  · have hlin : |v 0 - (z + α * y) * v 1| ≤ 3 * ‖v‖ := calc
      |v 0 - (z + α * y) * v 1| ≤ |v 0| + |(z + α * y) * v 1| := abs_sub _ _
      _ = |v 0| + |z + α * y| * |v 1| := by rw [abs_mul]
      _ ≤ ‖v‖ + 2 * ‖v‖ := by nlinarith [abs_nonneg (v 1)]
      _ = 3 * ‖v‖ := by ring
    calc |Real.exp s * (Real.sqrt α)⁻¹ * (v 0 - (z + α * y) * v 1)|
        = Real.exp s * (Real.sqrt α)⁻¹ * |v 0 - (z + α * y) * v 1| := by
          rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos s) (inv_pos.mpr hsqα_pos))]
      _ ≤ (Real.sqrt α * Real.sqrt β)⁻¹ * (3 * ‖v‖) :=
          mul_le_mul hprod hlin (abs_nonneg _) (inv_nonneg.mpr (mul_pos hsqα_pos hsqβ_pos).le)
      _ = oneStepNormBound α β * ‖v‖ := by rw [oneStepNormBound_def]; ring
  · have h1 : 1 ≤ oneStepNormBound α β := one_le_oneStepNormBound hα0 hα1 hβ0 hβ1
    have hfac : Real.exp (-s) * Real.sqrt α ≤ 1 := by nlinarith [Real.exp_pos (-s), hsqα_pos]
    calc |Real.exp (-s) * Real.sqrt α * v 1|
        = Real.exp (-s) * Real.sqrt α * |v 1| := by
          rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos (-s)) hsqα_pos)]
      _ ≤ 1 * ‖v‖ := mul_le_mul hfac hv1 (abs_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _
      _ ≤ oneStepNormBound α β * ‖v‖ := by nlinarith [norm_nonneg v]

/-- Uniform sup-norm lower bound for an admissible one-step transition matrix
$M = g_s u_y g_{t(\alpha)} u_z$: $L(\alpha, \beta)^{-1} \|v\|_\infty \le \|M v\|_\infty$. -/
theorem inv_mul_norm_le_oneStep_mulVec {α β s y z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) (v : Fin 2 → ℝ) :
    (oneStepNormBound α β)⁻¹ * ‖v‖ ≤
      ‖(diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z).1.mulVec v‖ := by
  let M := diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z
  let w := M.1.mulVec v
  have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqα_le1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1.le
  have hsqβ_le1 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1.le
  have hexp_le : Real.exp s ≤ (Real.sqrt β)⁻¹ := exp_le_inv_sqrt_of_le_neg_half_log hβ0 hs1
  have hexp_neg_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinv_ge1 : 1 ≤ (Real.sqrt α * Real.sqrt β)⁻¹ := by
    rw [one_le_inv₀ (mul_pos hsqα_pos hsqβ_pos)]; nlinarith [hsqα_pos, hsqβ_pos]
  have hprod : Real.exp s * (Real.sqrt α)⁻¹ ≤ (Real.sqrt α * Real.sqrt β)⁻¹ := by
    rw [mul_inv, mul_comm (Real.sqrt α)⁻¹]
    exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr hsqα_pos.le)
  have hcoeff : |z + α * y| ≤ 2 := abs_add_mul_le_two hα0 hα1 hy hz
  have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 0
  have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 1
  have hinv_bd : ‖M⁻¹.1.mulVec w‖ ≤ oneStepNormBound α β * ‖w‖ := by
    rw [oneStep_inv_mulVec_eq hα0 w, norm_vec2, max_le_iff]
    constructor
    · have h1 : |Real.exp (-s) * Real.sqrt α * w 0| ≤ (Real.sqrt α * Real.sqrt β)⁻¹ * ‖w‖ := by
        rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos (-s)) hsqα_pos)]
        have hfac : Real.exp (-s) * Real.sqrt α ≤ 1 := by nlinarith [Real.exp_pos (-s), hsqα_pos]
        have ha : Real.exp (-s) * Real.sqrt α * |w 0| ≤ ‖w‖ := by
          simpa using mul_le_mul hfac hw0 (abs_nonneg _) zero_le_one
        nlinarith [norm_nonneg w]
      have h2 : |(z + α * y) * (Real.exp s * (Real.sqrt α)⁻¹) * w 1| ≤
          2 * (Real.sqrt α * Real.sqrt β)⁻¹ * ‖w‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos (Real.exp_pos s) (inv_pos.mpr hsqα_pos))]
        have hstep1 : |z + α * y| * (Real.exp s * (Real.sqrt α)⁻¹) ≤
            2 * (Real.sqrt α * Real.sqrt β)⁻¹ :=
          mul_le_mul hcoeff hprod (mul_pos (Real.exp_pos s) (inv_pos.mpr hsqα_pos)).le
            (by norm_num)
        exact mul_le_mul hstep1 hw1 (abs_nonneg _) (by positivity)
      calc |Real.exp (-s) * Real.sqrt α * w 0 +
              (z + α * y) * (Real.exp s * (Real.sqrt α)⁻¹) * w 1|
          ≤ |Real.exp (-s) * Real.sqrt α * w 0| +
              |(z + α * y) * (Real.exp s * (Real.sqrt α)⁻¹) * w 1| := abs_add_le _ _
        _ ≤ (Real.sqrt α * Real.sqrt β)⁻¹ * ‖w‖ +
              2 * (Real.sqrt α * Real.sqrt β)⁻¹ * ‖w‖ := add_le_add h1 h2
        _ = oneStepNormBound α β * ‖w‖ := by rw [oneStepNormBound_def]; ring
    · calc |Real.exp s * (Real.sqrt α)⁻¹ * w 1|
          = Real.exp s * (Real.sqrt α)⁻¹ * |w 1| := by
            rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos s) (inv_pos.mpr hsqα_pos))]
        _ ≤ (Real.sqrt α * Real.sqrt β)⁻¹ * ‖w‖ :=
            mul_le_mul hprod hw1 (abs_nonneg _) (inv_nonneg.mpr (mul_pos hsqα_pos hsqβ_pos).le)
        _ ≤ oneStepNormBound α β * ‖w‖ := by
            rw [oneStepNormBound_def]
            have : (Real.sqrt α * Real.sqrt β)⁻¹ ≤ 3 / (Real.sqrt α * Real.sqrt β) := by
              rw [inv_eq_one_div, div_le_div_iff_of_pos_right (mul_pos hsqα_pos hsqβ_pos)]
              norm_num
            exact mul_le_mul_of_nonneg_right this (norm_nonneg w)
  have hMw : M⁻¹.1.mulVec w = v := sl2_inv_mulVec M v
  rw [inv_mul_le_iff₀ (oneStepNormBound_pos hα0 hβ0)]
  rwa [hMw] at hinv_bd

/-- Matrix factorization of a Bob reply $B'$ to Alice's move
$A = B(x_0 + \rho z, \alpha \rho)$: there exist $s \in [0, -\frac{1}{2}\log\beta]$ and
$|y| \le 1$ such that $M = g_s u_y g_{t(\alpha)} u_z$ transforms both the homogeneous lattice
state and every inhomogeneous grid state from $B$ to $B'$. -/
theorem exists_oneStep_matrix_of_bobNext {α β z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {bm bm' : BobMove ℝ} (hbm : 0 < bm.radius)
    (hsub : bm'.toSet ⊆ (AliceMove.mk ⟨bm.center + bm.radius * z, α * bm.radius⟩).toSet)
    (hrad : β * (α * bm.radius) ≤ bm'.radius) (hbm' : 0 < bm'.radius) :
    ∃ s y : ℝ, 0 ≤ s ∧ s ≤ -(1 / 2 : ℝ) * Real.log β ∧ |y| ≤ 1 ∧
      ballHomState bm'.center bm'.radius =
        (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z) •
          ballHomState bm.center bm.radius ∧
      (∀ γ : ℝ, ballInhomState γ bm'.center bm'.radius =
        (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z) •
          ballInhomState γ bm.center bm.radius) := by
  let ρ' : ℝ := α * bm.radius
  have hρ' : 0 < ρ' := mul_pos hα hbm
  let r : ℝ := bm'.radius / ρ'
  have hr_pos : 0 < r := div_pos hbm' hρ'
  let y : ℝ := (bm'.center - (bm.center + bm.radius * z)) / ρ'
  let s : ℝ := ballFlowTime r
  have hcenter : (bm.center + bm.radius * z) + ρ' * y = bm'.center := by
    simp only [y]; field_simp [hρ'.ne']; ring
  have hrad_eq : r * ρ' = bm'.radius := div_mul_cancel₀ _ hρ'.ne'
  have hsub_cb : Metric.closedBall ((bm.center + bm.radius * z) + ρ' * y) (r * ρ') ⊆
      Metric.closedBall (bm.center + bm.radius * z) ρ' := by
    rw [hcenter, hrad_eq]
    simpa [BobMove.toSet_def, AliceMove.toSet_def, RapidBall.toSet_def] using hsub
  have hyr : |y| + r ≤ 1 := (closedBall_shift_subset_iff hρ' hr_pos).mp hsub_cb
  have hy_le : |y| ≤ 1 := by linarith
  have hr_le : r ≤ 1 := by linarith [abs_nonneg y]
  have hβ_le_r : β ≤ r := (le_div_iff₀ hρ').mpr hrad
  have hs0 : 0 ≤ s := by
    rw [show s = -(1 / 2 : ℝ) * Real.log r from ballFlowTime_def r]
    linarith [Real.log_nonpos hr_pos.le hr_le]
  have hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β := by
    rw [show s = -(1 / 2 : ℝ) * Real.log r from ballFlowTime_def r]
    linarith [Real.log_le_log hβ hβ_le_r]
  refine ⟨s, y, hs0, hs1, hy_le, ?_, fun γ ↦ ?_⟩
  · calc ballHomState bm'.center bm'.radius
        = ballHomState ((bm.center + bm.radius * z) + ρ' * y) (r * ρ') := by rw [hcenter, hrad_eq]
      _ = (diagFlow s * horocycle y) • ballHomState (bm.center + bm.radius * z) ρ' :=
          ballHomState_transition hρ' hr_pos
      _ = (diagFlow s * horocycle y) •
            ((diagFlow (ballFlowTime α) * horocycle z) • ballHomState bm.center bm.radius) := by
          rw [ballHomState_transition hbm hα]
      _ = (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z) •
            ballHomState bm.center bm.radius := by simp only [← mul_smul, mul_assoc]
  · calc ballInhomState γ bm'.center bm'.radius
        = ballInhomState γ ((bm.center + bm.radius * z) + ρ' * y) (r * ρ') := by
          rw [hcenter, hrad_eq]
      _ = (diagFlow s * horocycle y) • ballInhomState γ (bm.center + bm.radius * z) ρ' :=
          ballInhomState_transition hρ' hr_pos
      _ = (diagFlow s * horocycle y) •
            ((diagFlow (ballFlowTime α) * horocycle z) •
              ballInhomState γ bm.center bm.radius) := by
          rw [ballInhomState_transition hbm hα]
      _ = (diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z) •
            ballInhomState γ bm.center bm.radius := by simp only [← mul_smul, mul_assoc]

/-- Continuous-time intermediate-flow bridge: for any outcome point $x_\infty \in B$ and any time
$t \in [t(\rho), t(\rho')]$ with $\rho' \ge \beta \alpha \rho$, the continuous flow state
$g_t \Lambda_{x_\infty}^\gamma$ equals $(g_\tau u_w) \cdot H(B)$ with bounded distortion
$(2 / \sqrt{\beta \alpha})^{-1} \|v\|_\infty \le \|g_\tau u_w v\|_\infty$. -/
theorem exists_intermediate_matrix_of_mem_ball {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm bm' : BobMove ℝ} {xInf t : ℝ}
    (hbm : 0 < bm.radius) (hx : xInf ∈ bm.toSet) (hβrad : β * α * bm.radius ≤ bm'.radius)
    (ht0 : ballFlowTime bm.radius ≤ t) (ht1 : t ≤ ballFlowTime bm'.radius) :
    ∃ τ w : ℝ, 0 ≤ τ ∧ τ ≤ -(1 / 2 : ℝ) * Real.log (β * α) ∧ |w| ≤ 1 ∧
      diagFlow t • homLattice xInf =
        (diagFlow τ * horocycle w) • ballHomState bm.center bm.radius ∧
      (∀ γ : ℝ, diagFlow t • inhomGrid xInf γ =
        (diagFlow τ * horocycle w) • ballInhomState γ bm.center bm.radius) ∧
      (∀ v : Fin 2 → ℝ,
        (2 / Real.sqrt (β * α))⁻¹ * ‖v‖ ≤ ‖(diagFlow τ * horocycle w).1.mulVec v‖) := by
  let t₀ : ℝ := ballFlowTime bm.radius
  let τ : ℝ := t - t₀
  let w : ℝ := (xInf - bm.center) / bm.radius
  have hβα_pos : 0 < β * α := mul_pos hβ0 hα0
  have hβα_lt1 : β * α < 1 := by nlinarith
  have hbm'_pos : 0 < bm'.radius := lt_of_lt_of_le (mul_pos hβα_pos hbm) hβrad
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr ht0
  have hτ1 : τ ≤ -(1 / 2 : ℝ) * Real.log (β * α) := by
    have hlog : Real.log (β * α * bm.radius) ≤ Real.log bm'.radius :=
      Real.log_le_log (mul_pos hβα_pos hbm) hβrad
    have hft : ballFlowTime bm'.radius ≤ ballFlowTime (β * α * bm.radius) := by
      rw [ballFlowTime_def, ballFlowTime_def]; linarith
    linarith [ballFlowTime_mul hβα_pos hbm, ballFlowTime_def (β * α)]
  have hw_le : |w| ≤ 1 := by
    have hdist : |xInf - bm.center| ≤ bm.radius := by
      simpa [BobMove.mem_toSet_iff, Real.dist_eq] using hx
    rw [show w = (xInf - bm.center) / bm.radius from rfl, abs_div, abs_of_pos hbm, div_le_one hbm]
    exact hdist
  have hmat : diagFlow t * horocycle xInf =
      (diagFlow τ * horocycle w) * (diagFlow t₀ * horocycle bm.center) := by
    have hgt := game_transition_matrix t₀ τ bm.center w
    rw [exp_neg_two_mul_ballFlowTime hbm] at hgt
    have ht_eq : t₀ + τ = t := add_sub_cancel _ _
    have hx_eq : bm.center + bm.radius * w = xInf := by
      simp only [w]; field_simp [hbm.ne']; ring
    rwa [ht_eq, hx_eq] at hgt
  refine ⟨τ, w, hτ0, hτ1, hw_le, ?_, fun γ ↦ ?_, fun v ↦ ?_⟩
  · rw [ballHomState_def, homLattice_def, homLattice_def]
    change QuotientGroup.mk (diagFlow t * horocycle xInf) =
      QuotientGroup.mk ((diagFlow τ * horocycle w) * (diagFlow t₀ * horocycle bm.center))
    rw [hmat]
  · rw [ballInhomState_def, inhomGrid_def, inhomGrid_def, smul_mkGrid, smul_mkGrid, smul_mkGrid,
      hmat]
  · let G := diagFlow τ * horocycle w
    let u := G.1.mulVec v
    have hsq_pos : 0 < Real.sqrt (β * α) := Real.sqrt_pos.mpr hβα_pos
    have hsq_le1 : Real.sqrt (β * α) ≤ 1 := Real.sqrt_le_one.mpr hβα_lt1.le
    have hexp_le : Real.exp τ ≤ (Real.sqrt (β * α))⁻¹ :=
      exp_le_inv_sqrt_of_le_neg_half_log hβα_pos hτ1
    have hexp_neg_le1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hinv_ge1 : 1 ≤ (Real.sqrt (β * α))⁻¹ := (one_le_inv₀ hsq_pos).mpr hsq_le1
    have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
    have hu1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
    have hGinv : G⁻¹ = horocycle (-w) * diagFlow (-τ) := by
      simp only [G, mul_inv_rev, ← diagFlow_neg, ← horocycle_neg]
    have hbd : ‖G⁻¹.1.mulVec u‖ ≤ (2 / Real.sqrt (β * α)) * ‖u‖ := by
      rw [hGinv, sl2_mulVec_mul, diagFlow_mulVec, horocycle_mulVec, vec2_zero, vec2_one,
        neg_neg, neg_mul, sub_neg_eq_add, norm_vec2, max_le_iff]
      constructor
      · have h1 : |Real.exp (-τ) * u 0| ≤ (Real.sqrt (β * α))⁻¹ * ‖u‖ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (-τ))]
          have ha : Real.exp (-τ) * |u 0| ≤ ‖u‖ := by
            nlinarith [Real.exp_pos (-τ), abs_nonneg (u 0)]
          nlinarith [norm_nonneg u]
        have h2 : |w * (Real.exp τ * u 1)| ≤ (Real.sqrt (β * α))⁻¹ * ‖u‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos τ)]
          have h1' : |w| * Real.exp τ ≤ (Real.sqrt (β * α))⁻¹ := by
            nlinarith [abs_nonneg w, Real.exp_pos τ]
          calc |w| * (Real.exp τ * |u 1|) = (|w| * Real.exp τ) * |u 1| := by ring
            _ ≤ (Real.sqrt (β * α))⁻¹ * ‖u‖ :=
                mul_le_mul h1' hu1 (abs_nonneg _) (inv_nonneg.mpr hsq_pos.le)
        calc |Real.exp (-τ) * u 0 + w * (Real.exp τ * u 1)|
            ≤ |Real.exp (-τ) * u 0| + |w * (Real.exp τ * u 1)| := abs_add_le _ _
          _ ≤ (Real.sqrt (β * α))⁻¹ * ‖u‖ + (Real.sqrt (β * α))⁻¹ * ‖u‖ := add_le_add h1 h2
          _ = (2 / Real.sqrt (β * α)) * ‖u‖ := by ring
      · calc |Real.exp τ * u 1| = Real.exp τ * |u 1| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos τ)]
          _ ≤ (Real.sqrt (β * α))⁻¹ * ‖u‖ :=
              mul_le_mul hexp_le hu1 (abs_nonneg _) (inv_nonneg.mpr hsq_pos.le)
          _ ≤ (2 / Real.sqrt (β * α)) * ‖u‖ := by
              rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hsq_pos.le, norm_nonneg u]
    have hGu : G⁻¹.1.mulVec u = v := sl2_inv_mulVec G v
    rw [inv_mul_le_iff₀ (div_pos zero_lt_two hsq_pos)]
    rwa [hGu] at hbd

end OneStepDynamics

/-! ### Sign-Aligned Horocycle Expansion -/

section SignAlignedExpansion

/-- Extremal legal horocycle shift $\pm(1 - \alpha)$ chosen so that $v_0$ and $-z v_1$ have the
same sign, ensuring constructive interference in the expanding coordinate of
$g_{t(\alpha)} u_z v$. -/
noncomputable def signAlignedShift (α : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  @ite ℝ (0 ≤ v 0 * v 1) (Classical.propDecidable _) (-(1 - α)) (1 - α)

/-- Definitional equality unfolding `signAlignedShift`. -/
theorem signAlignedShift_def (α : ℝ) (v : Fin 2 → ℝ) :
    signAlignedShift α v =
      @ite ℝ (0 ≤ v 0 * v 1) (Classical.propDecidable _) (-(1 - α)) (1 - α) := by rfl

/-- Sign invariance `signAlignedShift α (-v) = signAlignedShift α v`. -/
theorem signAlignedShift_neg (α : ℝ) (v : Fin 2 → ℝ) :
    signAlignedShift α (-v) = signAlignedShift α v := by
  simp only [signAlignedShift_def, Pi.neg_apply, neg_mul_neg]

/-- Magnitude of `signAlignedShift α v` for $\alpha < 1$. -/
theorem abs_signAlignedShift {α : ℝ} (hα1 : α < 1) (v : Fin 2 → ℝ) :
    |signAlignedShift α v| = 1 - α := by
  rw [signAlignedShift_def]
  split_ifs
  · rw [abs_neg, abs_of_pos (sub_pos.mpr hα1)]
  · rw [abs_of_pos (sub_pos.mpr hα1)]

/-- `signAlignedShift α v` achieves the extremal legal bound $|z| + \alpha = 1$. -/
theorem abs_signAlignedShift_add {α : ℝ} (hα1 : α < 1) (v : Fin 2 → ℝ) :
    |signAlignedShift α v| + α = 1 := by rw [abs_signAlignedShift hα1 v]; ring

/-- `signAlignedShift α v` satisfies $|z| \le 1$ for $0 < \alpha < 1$. -/
theorem abs_signAlignedShift_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (v : Fin 2 → ℝ) :
    |signAlignedShift α v| ≤ 1 := by linarith [abs_signAlignedShift hα1 v]

private lemma abs_add_mul_of_mul_nonneg {a b c : ℝ} (hc : 0 ≤ c) (hab : 0 ≤ a * b) :
    |a + c * b| = |a| + c * |b| := by
  rcases mul_nonneg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by nlinarith)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by nlinarith)]; ring

/-- Sign-aligned expansion: for $0 < \alpha < 1/4$, $|y| \le 1$, $s \ge 0$, and
$z = \mathrm{signAlignedShift}\ \alpha\ v$, the one-step transition matrix
$M = g_s u_y g_{t(\alpha)} u_z$ expands $\|v\|_\infty$ by at least `growthFactor α`. -/
theorem growthFactor_mul_norm_le_oneStep {α s y : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hs : 0 ≤ s) (hy : |y| ≤ 1) (v : Fin 2 → ℝ) :
    growthFactor α * ‖v‖ ≤
      ‖(diagFlow s * horocycle y * diagFlow (ballFlowTime α) *
        horocycle (signAlignedShift α v)).1.mulVec v‖ := by
  have h1mα : 0 ≤ 1 - α := by linarith
  have h1m2α : 0 ≤ 1 - 2 * α := by linarith
  have hfirst_abs : |v 0 - signAlignedShift α v * v 1| = |v 0| + (1 - α) * |v 1| := by
    rw [signAlignedShift_def]
    split_ifs with h
    · rw [show v 0 - -(1 - α) * v 1 = v 0 + (1 - α) * v 1 by ring]
      exact abs_add_mul_of_mul_nonneg h1mα h
    · push Not at h
      rw [show v 0 - (1 - α) * v 1 = v 0 + (1 - α) * (-v 1) by ring, ← abs_neg (v 1)]
      exact abs_add_mul_of_mul_nonneg h1mα (by nlinarith)
  have hcoord : (1 - 2 * α) * ‖v‖ ≤ |v 0 - (signAlignedShift α v + α * y) * v 1| := by
    have hsplit : v 0 - (signAlignedShift α v + α * y) * v 1 =
        (v 0 - signAlignedShift α v * v 1) - α * y * v 1 := by ring
    have htri : |v 0 - signAlignedShift α v * v 1| - |α * y * v 1| ≤
        |v 0 - (signAlignedShift α v + α * y) * v 1| := by
      rw [hsplit]
      exact abs_sub_abs_le_abs_sub _ _
    have hpert : |α * y * v 1| ≤ α * |v 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hα0]
      have hay : α * |y| ≤ α := by nlinarith
      exact mul_le_mul_of_nonneg_right hay (abs_nonneg (v 1))
    have hcomb : |v 0| + (1 - 2 * α) * |v 1| ≤
        |v 0 - (signAlignedShift α v + α * y) * v 1| := by
      linarith [hfirst_abs, htri, hpert]
    rw [norm_eq_max_abs, mul_max_of_nonneg _ _ h1m2α, max_le_iff]
    exact ⟨by nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)],
      by linarith [abs_nonneg (v 0)]⟩
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hexp_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  rw [oneStep_mulVec_eq hα0 v, norm_vec2]
  refine le_trans ?_ (le_max_left _ _)
  rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos s) (inv_pos.mpr hsq_pos)), growthFactor_def,
    div_eq_mul_inv]
  have hscale : (Real.sqrt α)⁻¹ ≤ Real.exp s * (Real.sqrt α)⁻¹ := by
    nlinarith [inv_pos.mpr hsq_pos]
  calc (1 - 2 * α) * (Real.sqrt α)⁻¹ * ‖v‖
      = (Real.sqrt α)⁻¹ * ((1 - 2 * α) * ‖v‖) := by ring
    _ ≤ (Real.exp s * (Real.sqrt α)⁻¹) * |v 0 - (signAlignedShift α v + α * y) * v 1| :=
        mul_le_mul hscale hcoord (mul_nonneg h1m2α (norm_nonneg v))
          (mul_pos (Real.exp_pos s) (inv_pos.mpr hsq_pos)).le

end SignAlignedExpansion

/-! ### Homogeneous Default Move, Cusp Recovery, and Lemma 4.1 -/

section HomogeneousDefault

/-- Universal homogeneous recovery threshold $\zeta(\alpha, \beta) = 1 / (2 L(\alpha, \beta))$. -/
noncomputable def homZeta (α β : ℝ) : ℝ := 1 / (2 * oneStepNormBound α β)

/-- Definitional equality unfolding `homZeta`. -/
theorem homZeta_def (α β : ℝ) : homZeta α β = 1 / (2 * oneStepNormBound α β) := by rfl

/-- Positivity of `homZeta α β` for $\alpha, \beta > 0$. -/
theorem homZeta_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < homZeta α β :=
  div_pos zero_lt_one (mul_pos zero_lt_two (oneStepNormBound_pos hα hβ))

private lemma eq_int_smul_of_wedge2_eq_zero {Λ : UnimodularLattice2} {a u : Fin 2 → ℝ}
    (ha : IsPrimitiveLatticeVec Λ a) (hu : memLattice Λ u) (hlin : wedge2 a u = 0) :
    ∃ m : ℤ, u = (m : ℝ) • a := by
  obtain ⟨b, _, hab, hspan⟩ := ha.exists_unimodular_basis
  obtain ⟨m, n, hu_mn⟩ := (hspan u).mp hu
  have hcalc : wedge2 a u = (n : ℝ) := by
    rw [hu_mn, wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, hab]; ring
  have hn : n = 0 := Int.cast_eq_zero.mp (by linarith [hcalc, hlin] : (n : ℝ) = 0)
  exact ⟨m, by rw [hu_mn, hn]; simp⟩

/-- Homogeneous default horocycle shift: if $\Lambda$ contains a primitive vector $v$ with
$\|v\|_\infty < 1/2$, apply `signAlignedShift α` to one such vector; otherwise shift by $0$. -/
noncomputable def homDefaultShift (α : ℝ) (Λ : UnimodularLattice2) : ℝ :=
  @dite ℝ (∃ v : Fin 2 → ℝ, IsPrimitiveLatticeVec Λ v ∧ ‖v‖ < 1 / 2) (Classical.propDecidable _)
    (fun h ↦ signAlignedShift α h.choose) (fun _ ↦ 0)

/-- Definitional equality unfolding `homDefaultShift`. -/
theorem homDefaultShift_def (α : ℝ) (Λ : UnimodularLattice2) :
    homDefaultShift α Λ =
      @dite ℝ (∃ v : Fin 2 → ℝ, IsPrimitiveLatticeVec Λ v ∧ ‖v‖ < 1 / 2)
        (Classical.propDecidable _) (fun h ↦ signAlignedShift α h.choose) (fun _ ↦ 0) := by rfl

/-- Whenever $\Lambda$ contains a primitive vector $a$ with $\|a\|_\infty < 1/2$, every other
short primitive vector in $\Lambda$ equals $\pm a$, so `homDefaultShift α Λ` equals
`signAlignedShift α a`. -/
theorem homDefaultShift_eq_signAlignedShift_of_lt_half {α : ℝ} {Λ : UnimodularLattice2}
    {a : Fin 2 → ℝ} (ha : IsPrimitiveLatticeVec Λ a) (ha_lt : ‖a‖ < 1 / 2) :
    homDefaultShift α Λ = signAlignedShift α a := by
  have hshort : ∃ v : Fin 2 → ℝ, IsPrimitiveLatticeVec Λ v ∧ ‖v‖ < 1 / 2 := ⟨a, ha, ha_lt⟩
  let v := hshort.choose
  have hv_prim : IsPrimitiveLatticeVec Λ v := hshort.choose_spec.1
  have hv_lt : ‖v‖ < 1 / 2 := hshort.choose_spec.2
  have hshift : homDefaultShift α Λ = signAlignedShift α v := by
    rw [homDefaultShift_def]; split_ifs; rfl
  have hlin : wedge2 a v = 0 := by
    by_contra hne
    have h1 := one_le_abs_wedge2_of_memLattice ha.memLattice hv_prim.memLattice hne
    have h2 := abs_wedge2_le a v
    nlinarith [norm_nonneg a, norm_nonneg v]
  obtain ⟨m, hv_m⟩ := eq_int_smul_of_wedge2_eq_zero ha hv_prim.memLattice hlin
  obtain ⟨c, hc_mem, hvc, _⟩ := hv_prim.exists_unimodular_basis
  have hprod : (m : ℝ) * wedge2 a c = 1 := by rw [← wedge2_smul_left, ← hv_m, hvc]
  have hac_ne : wedge2 a c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; norm_num at hprod
  have hac_ge := one_le_abs_wedge2_of_memLattice ha.memLattice hc_mem hac_ne
  have hm_ne : m ≠ 0 := fun h0 ↦ hv_prim.ne_zero (by rw [hv_m, h0]; simp)
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
  have hprod_abs : |(m : ℝ)| * |wedge2 a c| = 1 := by rw [← abs_mul, hprod, abs_one]
  have hm_abs : |(m : ℝ)| = 1 := by nlinarith
  rw [hshift]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hm_abs with hm1 | hm1
  · rw [hv_m, hm1, one_smul]
  · rw [hv_m, hm1, neg_one_smul, signAlignedShift_neg]

/-- If $\Lambda$ contains a primitive vector $a$ with $r \le \|a\|_\infty < 1/2$, then
$\Lambda \in \mathcal{K}_r$. -/
theorem inHomCompact_of_primitive_lt_half {Λ : UnimodularLattice2} {a : Fin 2 → ℝ} {r : ℝ}
    (ha : IsPrimitiveLatticeVec Λ a) (ha_lt : ‖a‖ < 1 / 2) (hr : r ≤ ‖a‖) :
    Λ ∈ InHomCompact r := by
  refine mem_inHomCompact_iff.mpr fun w hw hw0 ↦ ?_
  by_cases hlin : wedge2 a w = 0
  · obtain ⟨m, hw_m⟩ := eq_int_smul_of_wedge2_eq_zero ha hw hlin
    have hm : m ≠ 0 := fun h0 ↦ hw0 (by rw [hw_m, h0]; simp)
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rw [hw_m, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg a]
  · have hw1 := one_le_abs_wedge2_of_memLattice ha.memLattice hw hlin
    have habs := abs_wedge2_le a w
    nlinarith [norm_nonneg a, norm_nonneg w]

/-- Legality bound $|z| + \alpha \le 1$ for `homDefaultShift`. -/
theorem abs_homDefaultShift_add_le {α : ℝ} (hα1 : α < 1) (Λ : UnimodularLattice2) :
    |homDefaultShift α Λ| + α ≤ 1 := by
  rw [homDefaultShift_def]
  split_ifs with h
  · exact (abs_signAlignedShift_add hα1 h.choose).le
  · simp [hα1.le]

/-- Unit bound $|z| \le 1$ for `homDefaultShift`. -/
theorem abs_homDefaultShift_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (Λ : UnimodularLattice2) :
    |homDefaultShift α Λ| ≤ 1 := by linarith [abs_homDefaultShift_add_le hα1 Λ]

/-- Legality of Alice's rescaled shift ball $B(x_0 + \rho z, \alpha \rho)$ inside $B(x_0, \rho)$
whenever $|z| + \alpha \le 1$ and $\alpha_n < \alpha$. -/
theorem isLegalAliceStep_shift {α z : ℝ} (hα0 : 0 < α) (hz : |z| + α ≤ 1)
    {bm : BobMove ℝ} (hr : 0 < bm.radius) (hba : bm.alpha < α) :
    IsLegalAliceStep bm ⟨⟨bm.center + bm.radius * z, α * bm.radius⟩⟩ := by
  rw [isLegalAliceStep_iff]
  refine ⟨?_, mul_le_mul_of_nonneg_right hba.le hr.le, mul_pos hα0 hr⟩
  simpa [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def] using
    (closedBall_shift_subset_iff hr hα0).mpr hz

/-- One-step homogeneous default recovery estimate: applying `homDefaultShift α Λ` moves
$\Lambda \in \mathcal{K}_\delta$ into
$\mathcal{K}_{\min(\zeta(\alpha, \beta),\, \mathrm{growthFactor}(\alpha)\,\delta)}$. -/
theorem homDefault_oneStep {α β δ s y : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β)
    (hy : |y| ≤ 1) {Λ : UnimodularLattice2} (hΛ : Λ ∈ InHomCompact δ) :
    (diagFlow s * horocycle y * diagFlow (ballFlowTime α) *
        horocycle (homDefaultShift α Λ)) • Λ ∈
      InHomCompact (min (homZeta α β) (growthFactor α * δ)) := by
  have hα1 : α < 1 := by linarith
  have hL_pos : 0 < oneStepNormBound α β := oneStepNormBound_pos hα0 hβ0
  have hz_le : |homDefaultShift α Λ| ≤ 1 := abs_homDefaultShift_le_one hα0 hα1 Λ
  let M := diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle (homDefaultShift α Λ)
  refine mem_inHomCompact_iff.mpr fun w hw hw0 ↦ ?_
  let u := M⁻¹.1.mulVec w
  have hu : memLattice Λ u := (memLattice_smul_iff_inv M Λ w).mp hw
  have hMu : M.1.mulVec u = w := sl2_mulVec_inv M w
  have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by rw [← hMu, h0, Matrix.mulVec_zero])
  by_cases hshort : ∃ v : Fin 2 → ℝ, IsPrimitiveLatticeVec Λ v ∧ ‖v‖ < 1 / 2
  · let v := hshort.choose
    have hv_prim : IsPrimitiveLatticeVec Λ v := hshort.choose_spec.1
    have hv_lt : ‖v‖ < 1 / 2 := hshort.choose_spec.2
    have hshift : homDefaultShift α Λ = signAlignedShift α v := by
      rw [homDefaultShift_def]
      split_ifs
      rfl
    by_cases hlin : wedge2 v u = 0
    · obtain ⟨m, hu_eq⟩ := eq_int_smul_of_wedge2_eq_zero hv_prim hu hlin
      have hm : m ≠ 0 := fun hm0 ↦ hu0 (by rw [hu_eq, hm0]; simp)
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hw_eq : w = (m : ℝ) • M.1.mulVec v := by
        rw [← hMu, hu_eq, Matrix.mulVec_smul]
      have hMv : growthFactor α * ‖v‖ ≤ ‖M.1.mulVec v‖ := by
        simpa [M, hshift] using growthFactor_mul_norm_le_oneStep hα0 hα4 hs0 hy v
      have hv_ge : δ ≤ ‖v‖ := mem_inHomCompact_iff.mp hΛ v hv_prim.memLattice hv_prim.ne_zero
      have hgf_pos : 0 < growthFactor α := lt_trans zero_lt_one (one_lt_growthFactor hα0 hα4)
      have hnorm : growthFactor α * δ ≤ ‖w‖ := by
        rw [hw_eq, norm_smul, Real.norm_eq_abs]
        calc growthFactor α * δ ≤ growthFactor α * ‖v‖ :=
              mul_le_mul_of_nonneg_left hv_ge hgf_pos.le
          _ ≤ ‖M.1.mulVec v‖ := hMv
          _ ≤ |(m : ℝ)| * ‖M.1.mulVec v‖ := by nlinarith [norm_nonneg (M.1.mulVec v)]
      exact (min_le_right _ _).trans hnorm
    · have hw1 : (1 : ℝ) ≤ |wedge2 v u| :=
        one_le_abs_wedge2_of_memLattice hv_prim.memLattice hu hlin
      have hMv_le : ‖M.1.mulVec v‖ ≤ oneStepNormBound α β * (1 / 2) :=
        (norm_oneStep_mulVec_le hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz_le v).trans
          (mul_le_mul_of_nonneg_left hv_lt.le hL_pos.le)
      have hwedge_bd : (1 : ℝ) ≤ oneStepNormBound α β * ‖w‖ := calc
        (1 : ℝ) ≤ |wedge2 v u| := hw1
        _ = |wedge2 (M.1.mulVec v) w| := by rw [← hMu, wedge2_mulVec_sl2]
        _ ≤ 2 * ‖M.1.mulVec v‖ * ‖w‖ := abs_wedge2_le _ _
        _ ≤ 2 * (oneStepNormBound α β * (1 / 2)) * ‖w‖ := by
            nlinarith [norm_nonneg w]
        _ = oneStepNormBound α β * ‖w‖ := by ring
      have hnorm : homZeta α β ≤ ‖w‖ := by
        rw [homZeta_def, div_le_iff₀ (mul_pos zero_lt_two hL_pos)]
        nlinarith [norm_nonneg w]
      exact (min_le_left _ _).trans hnorm
  · obtain ⟨a, d, hd_pos, ha_prim, hua⟩ := exists_primitive_dvd_of_memLattice hu hu0
    have ha_ge : (1 / 2 : ℝ) ≤ ‖a‖ := by
      by_contra hlt
      exact hshort ⟨a, ha_prim, lt_of_not_ge hlt⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
    have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := by
      rw [hua, norm_smul, Real.norm_eq_abs, abs_of_pos (Nat.cast_pos.mpr hd_pos)]
      nlinarith
    have hlow := inv_mul_norm_le_oneStep_mulVec hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz_le u
    have hnorm : homZeta α β ≤ ‖w‖ := by
      rw [← hMu]
      calc homZeta α β = (oneStepNormBound α β)⁻¹ * (1 / 2) := by
            rw [homZeta_def]; ring
        _ ≤ (oneStepNormBound α β)⁻¹ * ‖u‖ :=
            mul_le_mul_of_nonneg_left hu_ge (inv_nonneg.mpr hL_pos.le)
        _ ≤ ‖M.1.mulVec u‖ := hlow
    exact (min_le_left _ _).trans hnorm

/-- Cusp-recovery step tracking a short primitive vector $a \in \pi(H)$ with $\|a\|_\infty < 1/2$
and positive wedge separation $\Delta_a(H) \ge \kappa > 0$: applying `signAlignedShift α a`
preserves primitivity and wedge separation, expands $\|a\|_\infty$ by `growthFactor α`, maintains
grid avoidance $\mathcal{F}_{\kappa / L}$, and returns $\pi(M H)$ to a uniform compact set as soon
as $\|M a\|_\infty \ge 1/2$. -/
theorem cuspRecovery_oneStep {α β κ s y : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β)
    (hy : |y| ≤ 1) {H : UnimodularGrid} {a : Fin 2 → ℝ}
    (ha : IsPrimitiveLatticeVec (gridProj H) a) (ha_lt : ‖a‖ < 1 / 2)
    (hsep : κ ≤ wedgeSep a H) :
    let M := diagFlow s * horocycle y * diagFlow (ballFlowTime α) *
      horocycle (signAlignedShift α a)
    IsPrimitiveLatticeVec (gridProj (M • H)) (M.1.mulVec a) ∧
      growthFactor α * ‖a‖ ≤ ‖M.1.mulVec a‖ ∧
      ‖M.1.mulVec a‖ ≤ oneStepNormBound α β * ‖a‖ ∧
      κ ≤ wedgeSep (M.1.mulVec a) (M • H) ∧
      H ∈ InGridAvoidance κ ∧
      (M • H) ∈ InGridAvoidance (κ / oneStepNormBound α β) ∧
      (1 / 2 ≤ ‖M.1.mulVec a‖ →
        gridProj (M • H) ∈ InHomCompact (min (1 / 2) (1 / oneStepNormBound α β))) := by
  have hα1 : α < 1 := by linarith
  have hL_pos : 0 < oneStepNormBound α β := oneStepNormBound_pos hα0 hβ0
  have hz_le : |signAlignedShift α a| ≤ 1 := abs_signAlignedShift_le_one hα0 hα1 a
  intro M
  have ha' : IsPrimitiveLatticeVec (gridProj (M • H)) (M.1.mulVec a) := by
    rw [gridProj_smul]; exact ha.smul M
  have hMa_ge : growthFactor α * ‖a‖ ≤ ‖M.1.mulVec a‖ :=
    growthFactor_mul_norm_le_oneStep hα0 hα4 hs0 hy a
  have hMa_le : ‖M.1.mulVec a‖ ≤ oneStepNormBound α β * ‖a‖ :=
    norm_oneStep_mulVec_le hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz_le a
  have hsep' : κ ≤ wedgeSep (M.1.mulVec a) (M • H) := by
    rw [wedgeSep_smul]; exact hsep
  have hH_av : H ∈ InGridAvoidance κ := by
    refine mem_inGridAvoidance_iff.mpr fun h hh ↦ ?_
    have hw : κ ≤ 2 * ‖a‖ * ‖h‖ :=
      hsep.trans ((wedgeSep_le_abs_wedge2 a hh).trans (abs_wedge2_le a h))
    nlinarith [norm_nonneg h]
  have hH'_av : (M • H) ∈ InGridAvoidance (κ / oneStepNormBound α β) := by
    refine mem_inGridAvoidance_iff.mpr fun h' hh' ↦ ?_
    have hw : κ ≤ 2 * ‖M.1.mulVec a‖ * ‖h'‖ :=
      hsep'.trans ((wedgeSep_le_abs_wedge2 (M.1.mulVec a) hh').trans (abs_wedge2_le _ _))
    have hMa_half : ‖M.1.mulVec a‖ ≤ oneStepNormBound α β * (1 / 2) :=
      hMa_le.trans (mul_le_mul_of_nonneg_left ha_lt.le hL_pos.le)
    rw [div_le_iff₀ hL_pos]
    nlinarith [norm_nonneg h']
  refine ⟨ha', hMa_ge, hMa_le, hsep', hH_av, hH'_av, fun hhalf ↦ ?_⟩
  refine mem_inHomCompact_iff.mpr fun w hw hw0 ↦ ?_
  by_cases hlin : wedge2 (M.1.mulVec a) w = 0
  · obtain ⟨m, hw_eq⟩ := eq_int_smul_of_wedge2_eq_zero ha' hw hlin
    have hm : m ≠ 0 := fun hm0 ↦ hw0 (by rw [hw_eq, hm0]; simp)
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hnorm : (1 / 2 : ℝ) ≤ ‖w‖ := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg (M.1.mulVec a)]
    exact (min_le_left _ _).trans hnorm
  · have hw1 : (1 : ℝ) ≤ |wedge2 (M.1.mulVec a) w| :=
      one_le_abs_wedge2_of_memLattice ha'.memLattice hw hlin
    have hMa_half : ‖M.1.mulVec a‖ ≤ oneStepNormBound α β * (1 / 2) :=
      hMa_le.trans (mul_le_mul_of_nonneg_left ha_lt.le hL_pos.le)
    have hbd : (1 : ℝ) ≤ oneStepNormBound α β * ‖w‖ := calc
      (1 : ℝ) ≤ |wedge2 (M.1.mulVec a) w| := hw1
      _ ≤ 2 * ‖M.1.mulVec a‖ * ‖w‖ := abs_wedge2_le _ _
      _ ≤ 2 * (oneStepNormBound α β * (1 / 2)) * ‖w‖ := by nlinarith [norm_nonneg w]
      _ = oneStepNormBound α β * ‖w‖ := by ring
    exact (min_le_right _ _).trans ((div_le_iff₀ hL_pos).mpr (by linarith))

/-- Alice's homogeneous default move responding to Bob's ball `bm`. -/
noncomputable def homDefaultAliceMove (α : ℝ) (bm : BobMove ℝ) : AliceMove ℝ :=
  ⟨⟨bm.center + bm.radius * homDefaultShift α (ballHomState bm.center bm.radius), α * bm.radius⟩⟩

/-- Definitional equality unfolding `homDefaultAliceMove`. -/
theorem homDefaultAliceMove_def (α : ℝ) (bm : BobMove ℝ) :
    homDefaultAliceMove α bm =
      ⟨⟨bm.center + bm.radius * homDefaultShift α (ballHomState bm.center bm.radius),
        α * bm.radius⟩⟩ := by rfl

/-- Legality of `homDefaultAliceMove α bm`. -/
theorem isLegalAliceStep_homDefault {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {bm : BobMove ℝ}
    (hr : 0 < bm.radius) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (homDefaultAliceMove α bm) :=
  isLegalAliceStep_shift hα0 (abs_homDefaultShift_add_le hα1 _) hr hba

/-- Alice's memoryless homogeneous default strategy playing `homDefaultAliceMove α` at every
turn. -/
noncomputable def homDefaultStrategy (α : ℝ) : AliceStrategy ℝ :=
  fun n B _ ↦ homDefaultAliceMove α (B (Fin.last n))

/-- Definitional equality unfolding `homDefaultStrategy`. -/
theorem homDefaultStrategy_def (α : ℝ) :
    homDefaultStrategy α = fun n B _ ↦ homDefaultAliceMove α (B (Fin.last n)) := by rfl

/-- Evaluation of `homDefaultStrategy`. -/
@[simp]
theorem homDefaultStrategy_apply (α : ℝ) (n : ℕ) (B : Fin (n + 1) → BobMove ℝ)
    (A : Fin n → AliceMove ℝ) :
    homDefaultStrategy α n B A = homDefaultAliceMove α (B (Fin.last n)) := by rfl

/-- Along any legal finite game history, Bob's latest ball has positive radius and contraction
parameter strictly below $\alpha$. -/
theorem bobMove_last_pos_and_alpha_lt {α β : ℝ} {I₀ : Set ℝ} {n : ℕ}
    {B : Fin (n + 1) → BobMove ℝ} {A : Fin n → AliceMove ℝ}
    (h0 : IsLegalBobInit α I₀ (B 0))
    (hB : ∀ k : Fin n, IsLegalBobNext α β (A k) (B k.succ)) :
    0 < (B (Fin.last n)).radius ∧ (B (Fin.last n)).alpha < α := by
  rcases n with _ | m
  · exact ⟨(isLegalBobInit_iff.mp h0).2.1, (isLegalBobInit_iff.mp h0).2.2.2⟩
  · exact ⟨(isLegalBobNext_iff.mp (hB (Fin.last m))).2.2.1,
      (isLegalBobNext_iff.mp (hB (Fin.last m))).2.2.2.2⟩

/-- `homDefaultStrategy α` is legal on every initial set $I_0 \subseteq \mathbb{R}$. -/
theorem isLegalAliceStrategy_homDefault {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (I₀ : Set ℝ) :
    IsLegalAliceStrategy α β I₀ (homDefaultStrategy α) := by
  rw [isLegalAliceStrategy_iff]
  intro n B A h0 _ hB
  obtain ⟨hr, hba⟩ := bobMove_last_pos_and_alpha_lt h0 hB
  exact isLegalAliceStep_homDefault hα0 hα1 hr hba

/-- Finite-horizon corridor and recovery induction for a monotone predicate $P(k, r)$ satisfying
the one-step recurrence $r \mapsto \min(\zeta, g r)$ with growth factor $g > 1$. -/
theorem recurrence_corridor_and_recovery_fin {g ζ δ : ℝ} (hg : 1 < g) (hζ : 0 < ζ)
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (K : ℕ) (P : ℕ → ℝ → Prop),
      (∀ k r₁ r₂, k ≤ K → r₁ ≤ r₂ → P k r₂ → P k r₁) →
      P 0 δ →
      (∀ k r, k < K → 0 < r → P k r → P (k + 1) (min ζ (g * r))) →
      (∀ k ≤ K, P k (min ζ δ)) ∧ (∀ k, N ≤ k → k ≤ K → P k ζ) := by
  have hg_pos : 0 < g := lt_trans zero_lt_one hg
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hg) (ζ / δ)).exists
  have hN_mul : ζ ≤ g ^ N * δ := (div_le_iff₀ hδ).mp hN
  refine ⟨N, fun K P hanti hP0 hstep ↦ ?_⟩
  have hind : ∀ k ≤ K, P k (min ζ (g ^ k * δ)) := by
    intro k
    induction k with
    | zero => exact fun hk ↦ hanti 0 (min ζ (g ^ 0 * δ)) δ hk (by simp) hP0
    | succ k ih =>
      intro hk
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      have hr_pos : 0 < min ζ (g ^ k * δ) := lt_min hζ (mul_pos (pow_pos hg_pos k) hδ)
      have hnext := hstep k (min ζ (g ^ k * δ)) hk_lt hr_pos (ih hk_lt.le)
      have heq : min ζ (g * min ζ (g ^ k * δ)) = min ζ (g ^ (k + 1) * δ) := by
        rw [mul_min_of_nonneg _ _ hg_pos.le, ← min_assoc,
          min_eq_left (by nlinarith : ζ ≤ g * ζ), pow_succ', mul_assoc]
      rwa [heq] at hnext
  refine ⟨fun k hk ↦ ?_, fun k hNk hk ↦ ?_⟩
  · have hpow : (1 : ℝ) ≤ g ^ k := one_le_pow₀ hg.le
    exact hanti k (min ζ δ) (min ζ (g ^ k * δ)) hk
      (min_le_min_left ζ (by nlinarith)) (hind k hk)
  · have hge : ζ ≤ g ^ k * δ :=
      hN_mul.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.le hNk) hδ.le)
    exact hanti k ζ (min ζ (g ^ k * δ)) hk (le_min le_rfl hge) (hind k hk)

/-- **Lemma 4.1 (`\label{lem:homogeneous}`)**: for $0 < \alpha < 1/4$ and $0 < \beta < 1$, Alice
has a universal legal strategy `homDefaultStrategy α` and universal threshold
$\zeta = \mathrm{homZeta}\ \alpha\ \beta > 0$ such that from any initial compact set
$\mathcal{K}_\delta$ ($\delta > 0$), the homogeneous lattice enters and remains in
$\mathcal{K}_\zeta$ after finitely many rounds while remaining in a corridor $\mathcal{K}_\theta$
($\theta > 0$). -/
theorem lemma_homogeneous {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (σ : AliceStrategy ℝ) (ζ : ℝ), 0 < ζ ∧
      (∀ I₀, IsLegalAliceStrategy α β I₀ σ) ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ (θ : ℝ) (N : ℕ), 0 < θ ∧
        ∀ (I₀ : Set ℝ) (B : ℕ → BobMove ℝ),
          IsLegalPlay α β I₀ B (aliceMovesOfSeq σ B) →
          ballHomState (B 0).center (B 0).radius ∈ InHomCompact δ →
          (∀ n : ℕ, ballHomState (B n).center (B n).radius ∈ InHomCompact θ) ∧
          (∀ n ≥ N, ballHomState (B n).center (B n).radius ∈ InHomCompact ζ) := by
  have hα1 : α < 1 := by linarith
  have hζ_pos : 0 < homZeta α β := homZeta_pos hα0 hβ0
  refine ⟨homDefaultStrategy α, homZeta α β, hζ_pos,
    isLegalAliceStrategy_homDefault hα0 hα1, fun {δ} hδ ↦ ?_⟩
  obtain ⟨N, hrec⟩ :=
    recurrence_corridor_and_recovery_fin (one_lt_growthFactor hα0 hα4) hζ_pos hδ
  refine ⟨min (homZeta α β) δ, N, lt_min hζ_pos hδ, fun I₀ B hplay h0 ↦ ?_⟩
  have hplay' := isLegalPlay_iff.mp hplay
  have hstep_all : ∀ n r, 0 < r →
      ballHomState (B n).center (B n).radius ∈ InHomCompact r →
      ballHomState (B (n + 1)).center (B (n + 1)).radius ∈
        InHomCompact (min (homZeta α β) (growthFactor α * r)) := by
    intro n r _ hn
    have hrn : 0 < (B n).radius := by
      rcases n with _ | m
      · exact (isLegalBobInit_iff.mp hplay'.1).2.1
      · exact (isLegalBobNext_iff.mp (hplay'.2.2 m)).2.2.1
    have hAn : aliceMovesOfSeq (homDefaultStrategy α) B n = homDefaultAliceMove α (B n) := by
      rw [aliceMovesOfSeq_apply, homDefaultStrategy_apply]; rfl
    have hBn := hplay'.2.2 n
    rw [hAn, homDefaultAliceMove_def, isLegalBobNext_iff] at hBn
    obtain ⟨s, y, hs0, hs1, hy, hhom, _⟩ :=
      exists_oneStep_matrix_of_bobNext hα0 hβ0 hrn hBn.1 hBn.2.1 hBn.2.2.1
    rw [hhom]
    exact homDefault_oneStep hα0 hα4 hβ0 hβ1 hs0 hs1 hy hn
  have hrun := fun n ↦ hrec n (fun k r ↦ ballHomState (B k).center (B k).radius ∈ InHomCompact r)
    (fun _ _ _ _ hle hmem ↦ inHomCompact_anti hle hmem) h0 (fun k r _ hr hk ↦ hstep_all k r hr hk)
  exact ⟨fun n ↦ (hrun n).1 n le_rfl, fun n hnN ↦ (hrun n).2 n hnN le_rfl⟩

end HomogeneousDefault

end Papers.arxiv_2608_25349
