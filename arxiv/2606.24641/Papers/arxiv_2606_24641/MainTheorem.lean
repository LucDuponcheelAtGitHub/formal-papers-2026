module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24641.BoundaryLayer
public import Papers.arxiv_2606_24641.GenericTwoTimescale
public import Papers.arxiv_2606_24641.ReducedSystem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Recursive Feasibility and Exponential Stability for SMART-MPC

This module assembles the sampling-time sensitivity bounds, coupled boundary-layer Lyapunov
decrease, reduced-system discrete-time Lyapunov decrease, and sublevel-set margin results to
prove the main recursive feasibility and exponential stability theorem of `arXiv:2606.24641`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24641.compositeLyap_quadratic_bounds`
- `Papers.arxiv_2606_24641.one_step_feasibility_of_mem_compositeSublevel`
- `Papers.arxiv_2606_24641.IsSmartMPCClosedLoopStable`
- `Papers.arxiv_2606_24641.th_main_of_isPlantFlow`
- `Papers.arxiv_2606_24641.th_main`
- `Papers.arxiv_2606_24641.th_main_of_invariant`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` Section 3.2 and Section 4.4:
  - Equations `(35)`–`(37)`:
    `one_step_feasibility_of_mem_compositeSublevel`
  - Equation `(38)` and Theorem 1: `th_main`,
    `th_main_of_invariant`, `th_main_of_isPlantFlow`

## Formalization notes

In Theorem 1 of `arXiv:2606.24641v2`, `th_main` uses the mathematically sound
quantifier order `∃ κ_bar > 0, ∀ κ ≥ κ_bar, ∃ δ_bar > 0, ∀ δ ∈ (0, δ_bar)` (choosing `δ_bar`
after `κ`); see `Papers/arxiv_2606_24641/README.md` (`## Formalization Notes`).
-/

public section

open Metric Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2606_24641

/-! ### 1. Equilibrium Vanishing, Coordinate-Norm Equivalence, and Composite Quadratic Bounds -/

section CoordinateEquivalence

variable {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}

private theorem W_xStar_eq_zero {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hRed : ReducedStabilityAssumption P M hFast hMPC) :
    hRed.W hRed.xStar = 0 := by
  have hle := (hRed.W_bounds hRed.xStar_mem).2; rw [sub_self, norm_zero] at hle
  exact le_antisymm (by linarith) (hRed.W_nonneg hRed.xStar)

private theorem G_zero_eq_zero {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hRed : ReducedStabilityAssumption P M hFast hMPC) :
    hFast.G 0 = 0 := by
  have hx := hMPC.stateSet_subset hRed.xStar_mem.1
  have hu := hMPC.proj_mem (hMPC.zStar_mem hRed.xStar_mem)
  have hle := (hFast.G_bounds hx (hFast.xiEq_mem hx hu) hu).2; rw [sub_self, norm_zero] at hle
  exact le_antisymm (by linarith) (hFast.G_nonneg 0)

private theorem L_zero_eq_zero {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hRed : ReducedStabilityAssumption P M hFast hMPC) :
    hMPC.L 0 = 0 := by
  have hle := (hMPC.L_bounds (hMPC.zStar_mem hRed.xStar_mem) hRed.xStar_mem).2
  rw [sub_self, norm_zero] at hle; exact le_antisymm (by linarith) (hMPC.L_nonneg 0)

private theorem lyap_add_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : H → ℝ} {g : H → H} {L_grad : ℝ} (hL : 0 ≤ L_grad) (hV_nn : ∀ η : H, 0 ≤ V η)
    (hV0 : V 0 = 0) (hV_deriv : ∀ η : H, HasFDerivAt V (innerSL ℝ (g η)) η)
    (hg_lip : ∀ η η' : H, ‖g η - g η'‖ ≤ L_grad * ‖η - η'‖) (η Δ : H) :
    V (η + Δ) - V η ≤ (L_grad / 2) * (2 * (‖Δ‖ * ‖η‖) + ‖Δ‖ ^ 2) := by
  have habs := le_of_abs_le
    ((abs_sub_le_of_fderiv_lipschitz_min hL hV_nn hV0 hV_deriv hg_lip (η + Δ) η).2)
  have hsum : ‖η + Δ - 0‖ + ‖η - 0‖ ≤ 2 * ‖η‖ + ‖Δ‖ := by
    simp only [sub_zero]; linarith [norm_add_le η Δ]
  rw [show η + Δ - η = Δ by abel] at habs
  exact (habs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

private theorem prod3_norm_sq_le_sum {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] (a : A) (b : B) (c : C) :
    ‖(a, b, c)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  rw [Prod.norm_def, Prod.norm_def]
  rcases le_total ‖b‖ ‖c‖ with hbc | hcb
  · rw [max_eq_right hbc]
    rcases le_total ‖a‖ ‖c‖ with hac | hca
    · rw [max_eq_right hac]; nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    · rw [max_eq_left hca]; nlinarith [sq_nonneg ‖b‖, sq_nonneg ‖c‖]
  · rw [max_eq_left hcb]
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · rw [max_eq_right hab]; nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖c‖]
    · rw [max_eq_left hba]; nlinarith [sq_nonneg ‖b‖, sq_nonneg ‖c‖]

private theorem errorCoords_norm_sq_ge {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hRed : ReducedStabilityAssumption P M hFast hMPC) :
    let sStar : E × F × Z :=
      (hRed.xStar, hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)),
        hMPC.zStar hRed.xStar)
    ∃ c_eq > (0 : ℝ), ∀ ⦃s : E × F × Z⦄, s ∈ feasSet M ×ˢ P.domXi ×ˢ M.domZ →
      c_eq * ‖s - sStar‖ ^ 2 ≤
        ‖s.1 - hRed.xStar‖ ^ 2 + ‖s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)‖ ^ 2 +
          ‖s.2.2 - hMPC.zStar s.1‖ ^ 2 := by
  intro sStar
  let A_ξ : ℝ := hFast.L_xi * (1 + hMPC.L_proj * hMPC.L_zStar)
  let B_ξ : ℝ := hFast.L_xi * hMPC.L_proj
  let K_u : ℝ := 1 + 2 * hMPC.L_zStar ^ 2 + 3 * A_ξ ^ 2
  let K_q : ℝ := 2 + 3 * B_ξ ^ 2
  let K_eq : ℝ := max K_u (max 3 K_q)
  have hK_eq_pos : 0 < K_eq := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3)
    ((le_max_left 3 K_q).trans (le_max_right K_u _))
  refine ⟨1 / K_eq, one_div_pos.mpr hK_eq_pos, fun ⟨x, ξ, z⟩ ⟨hx, hξ, hz⟩ ↦ ?_⟩
  have hx_dom := hMPC.stateSet_subset hx.1
  have hxS_dom := hMPC.stateSet_subset hRed.xStar_mem.1
  have hzS_mem := hMPC.zStar_mem hRed.xStar_mem
  have hz_diff : ‖z - hMPC.zStar hRed.xStar‖ ≤
      ‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - hRed.xStar‖ := by
    have htri := norm_add_le (z - hMPC.zStar x) (hMPC.zStar x - hMPC.zStar hRed.xStar)
    rw [sub_add_sub_cancel] at htri; linarith [hMPC.zStar_lipschitz hx hRed.xStar_mem]
  have hxi_eq_diff : ‖hFast.xiEq x (M.proj z) - sStar.2.1‖ ≤
      A_ξ * ‖x - hRed.xStar‖ + B_ξ * ‖z - hMPC.zStar x‖ := by
    have h1 := hFast.xiEq_lipschitz hx_dom hxS_dom (hMPC.proj_mem hz) (hMPC.proj_mem hzS_mem)
    have h2 := norm_toLp_two_le_add (x - hRed.xStar) (M.proj z - M.proj (hMPC.zStar hRed.xStar))
    have h3 := (hMPC.proj_lipschitz hz hzS_mem).trans
      (mul_le_mul_of_nonneg_left hz_diff hMPC.L_proj_pos.le)
    exact ((h1.trans (mul_le_mul_of_nonneg_left h2 hFast.L_xi_pos.le)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right h3 _) hFast.L_xi_pos.le)).trans_eq
        (by dsimp [A_ξ, B_ξ]; ring)
  have hxi_diff : ‖ξ - sStar.2.1‖ ≤
      ‖ξ - hFast.xiEq x (M.proj z)‖ + A_ξ * ‖x - hRed.xStar‖ + B_ξ * ‖z - hMPC.zStar x‖ := by
    have htri := norm_add_le (ξ - hFast.xiEq x (M.proj z)) (hFast.xiEq x (M.proj z) - sStar.2.1)
    rw [sub_add_sub_cancel] at htri; linarith
  have hz_sq : ‖z - hMPC.zStar hRed.xStar‖ ^ 2 ≤
      2 * ‖z - hMPC.zStar x‖ ^ 2 + 2 * hMPC.L_zStar ^ 2 * ‖x - hRed.xStar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hz_diff 2
    nlinarith [sq_nonneg (‖z - hMPC.zStar x‖ - hMPC.L_zStar * ‖x - hRed.xStar‖)]
  have hxi_sq : ‖ξ - sStar.2.1‖ ^ 2 ≤
      3 * ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + 3 * A_ξ ^ 2 * ‖x - hRed.xStar‖ ^ 2 +
        3 * B_ξ ^ 2 * ‖z - hMPC.zStar x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hxi_diff 2
    nlinarith [sq_nonneg (‖ξ - hFast.xiEq x (M.proj z)‖ - A_ξ * ‖x - hRed.xStar‖),
      sq_nonneg (‖ξ - hFast.xiEq x (M.proj z)‖ - B_ξ * ‖z - hMPC.zStar x‖),
      sq_nonneg (A_ξ * ‖x - hRed.xStar‖ - B_ξ * ‖z - hMPC.zStar x‖)]
  have hprod : ‖(x, ξ, z) - sStar‖ ^ 2 ≤
      ‖x - hRed.xStar‖ ^ 2 + ‖ξ - sStar.2.1‖ ^ 2 + ‖z - hMPC.zStar hRed.xStar‖ ^ 2 :=
    prod3_norm_sq_le_sum (x - hRed.xStar) (ξ - sStar.2.1) (z - hMPC.zStar hRed.xStar)
  have h1 : ‖(x, ξ, z) - sStar‖ ^ 2 ≤ K_u * ‖x - hRed.xStar‖ ^ 2 +
      3 * ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + K_q * ‖z - hMPC.zStar x‖ ^ 2 := by
    dsimp [K_u, K_q]; linarith
  have hsum : ‖(x, ξ, z) - sStar‖ ^ 2 ≤ K_eq * (‖x - hRed.xStar‖ ^ 2 +
      ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2) := by
    have hK_u : K_u ≤ K_eq := le_max_left _ _
    have hK_p : (3 : ℝ) ≤ K_eq := (le_max_left _ _).trans (le_max_right _ _)
    have hK_q : K_q ≤ K_eq := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [sq_nonneg ‖x - hRed.xStar‖, sq_nonneg ‖ξ - hFast.xiEq x (M.proj z)‖,
      sq_nonneg ‖z - hMPC.zStar x‖]
  rw [one_div_mul_eq_div, div_le_iff₀ hK_eq_pos]; linarith

/-- Quadratic lower and upper bounds for `compositeLyap` in terms of `‖s - sStar‖ ^ 2` on the
admissible product domain `feasSet M ×ˢ P.domXi ×ˢ M.domZ`. -/
theorem compositeLyap_quadratic_bounds {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {κ : ℝ} (hκ : 0 < κ) :
    let sStar : E × F × Z :=
      (hRed.xStar, hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)),
        hMPC.zStar hRed.xStar)
    ∃ m_lo > (0 : ℝ), ∃ m_hi > (0 : ℝ),
      ∀ ⦃s : E × F × Z⦄, s ∈ feasSet M ×ˢ P.domXi ×ˢ M.domZ →
        m_lo * ‖s - sStar‖ ^ 2 ≤ compositeLyap hRed κ s ∧
        compositeLyap hRed κ s ≤ m_hi * ‖s - sStar‖ ^ 2 := by
  intro sStar
  obtain ⟨c_eq, hc_eq_pos, heq⟩ := errorCoords_norm_sq_ge hRed
  let c_min : ℝ := min hRed.c₁ (min hFast.a₁ (κ * hMPC.d₁))
  have hc_min_pos : 0 < c_min :=
    lt_min hRed.c₁_pos (lt_min hFast.a₁_pos (mul_pos hκ hMPC.d₁_pos))
  let C_p : ℝ := 1 + hFast.L_xi + hFast.L_xi * hMPC.L_proj
  let C_q : ℝ := 1 + hMPC.L_zStar
  let m_hi : ℝ := hRed.c₂ + hFast.a₂ * C_p ^ 2 + κ * hMPC.d₂ * C_q ^ 2
  have hm_hi_pos : 0 < m_hi := by
    have := hRed.c₂_pos; have := hFast.a₂_pos; have := hMPC.d₂_pos
    dsimp [m_hi, C_p, C_q]; positivity
  refine ⟨c_min * c_eq, mul_pos hc_min_pos hc_eq_pos, m_hi, hm_hi_pos,
    fun ⟨x, ξ, z⟩ ⟨hx, hξ, hz⟩ ↦ ?_⟩
  have hx_dom := hMPC.stateSet_subset hx.1
  have hxS_dom := hMPC.stateSet_subset hRed.xStar_mem.1
  have hzS_mem := hMPC.zStar_mem hRed.xStar_mem
  have hW := hRed.W_bounds hx
  have hG := hFast.G_bounds hx_dom hξ (hMPC.proj_mem hz)
  have hL := hMPC.L_bounds hz hx
  have hκL_lo := mul_le_mul_of_nonneg_left hL.1 hκ.le
  have hκL_hi := mul_le_mul_of_nonneg_left hL.2 hκ.le
  rw [compositeLyap_apply]
  refine ⟨?_, ?_⟩
  · have h1 : c_min ≤ hRed.c₁ := min_le_left _ _
    have h2 : c_min ≤ hFast.a₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : c_min ≤ κ * hMPC.d₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hsum_lo : c_min * (‖x - hRed.xStar‖ ^ 2 + ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 +
        ‖z - hMPC.zStar x‖ ^ 2) ≤
        hRed.W x + hFast.G (ξ - hFast.xiEq x (M.proj z)) + κ * hMPC.L (z - hMPC.zStar x) := by
      nlinarith [sq_nonneg ‖x - hRed.xStar‖, sq_nonneg ‖ξ - hFast.xiEq x (M.proj z)‖,
        sq_nonneg ‖z - hMPC.zStar x‖]
    have hmul := mul_le_mul_of_nonneg_left (heq ⟨hx, hξ, hz⟩) hc_min_pos.le
    linarith
  · have hnorm_x : ‖x - hRed.xStar‖ ≤ ‖(x, ξ, z) - sStar‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hnorm_ξ : ‖ξ - sStar.2.1‖ ≤ ‖(x, ξ, z) - sStar‖ := by
      rw [Prod.norm_def, Prod.norm_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hnorm_z : ‖z - hMPC.zStar hRed.xStar‖ ≤ ‖(x, ξ, z) - sStar‖ := by
      rw [Prod.norm_def, Prod.norm_def]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hq_le : ‖z - hMPC.zStar x‖ ≤ C_q * ‖(x, ξ, z) - sStar‖ := by
      have htri := norm_add_le (z - hMPC.zStar hRed.xStar) (hMPC.zStar hRed.xStar - hMPC.zStar x)
      rw [sub_add_sub_cancel] at htri
      have hlip : ‖hMPC.zStar hRed.xStar - hMPC.zStar x‖ ≤ hMPC.L_zStar * ‖x - hRed.xStar‖ := by
        rw [norm_sub_rev]; exact hMPC.zStar_lipschitz hx hRed.xStar_mem
      have hmul := mul_le_mul_of_nonneg_left hnorm_x hMPC.L_zStar_pos.le
      dsimp [C_q]; linarith
    have hp_le : ‖ξ - hFast.xiEq x (M.proj z)‖ ≤ C_p * ‖(x, ξ, z) - sStar‖ := by
      have htri : ‖ξ - hFast.xiEq x (M.proj z)‖ ≤
          ‖ξ - sStar.2.1‖ + ‖hFast.xiEq x (M.proj z) - sStar.2.1‖ := by
        rw [show ξ - hFast.xiEq x (M.proj z) =
            (ξ - sStar.2.1) - (hFast.xiEq x (M.proj z) - sStar.2.1) by abel]
        exact norm_sub_le _ _
      have h1 := hFast.xiEq_lipschitz hx_dom hxS_dom (hMPC.proj_mem hz) (hMPC.proj_mem hzS_mem)
      have h2 := norm_toLp_two_le_add (x - hRed.xStar) (M.proj z - M.proj (hMPC.zStar hRed.xStar))
      have h3 := (hMPC.proj_lipschitz hz hzS_mem).trans
        (mul_le_mul_of_nonneg_left hnorm_z hMPC.L_proj_pos.le)
      have hlip := (h1.trans (mul_le_mul_of_nonneg_left h2 hFast.L_xi_pos.le)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hnorm_x h3) hFast.L_xi_pos.le)
      dsimp [C_p]; linarith
    have hW_u := hW.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_x 2) hRed.c₂_pos.le)
    have hG_u := hG.2.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hp_le 2) hFast.a₂_pos.le)
    have hL_u : κ * hMPC.L (z - hMPC.zStar x) ≤ κ * hMPC.d₂ * C_q ^ 2 * ‖(x, ξ, z) - sStar‖ ^ 2 :=
      hκL_hi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hq_le 2)
        hMPC.d₂_pos.le) hκ.le).trans_eq (by ring))
    dsimp [m_hi]; linarith

end CoordinateEquivalence

/-! ### 2. One-Step Feasibility from the Composite Sublevel Set -/

section OneStepFeasibility

/-- For any `γ ∈ (0, γ_max)` and `η, κ > 0`, there exists a sampling-time threshold `δ̄₄ > 0`
and an intermediate feasible level `γ' > γ` with `Ω_W(γ') ⊆ feasSet M` such that every state in
the composite sublevel set `Ω_V(γ)` maps its sampled slow state into `Ω_W(γ') ⊆ feasSet M`. -/
theorem one_step_feasibility_of_mem_compositeSublevel
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {γ η κ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M))
    (hη : 0 < η) (hκ : 0 < κ) :
    ∃ δ_bar₄ > (0 : ℝ), ∃ γ' : ℝ, γ < γ' ∧ sublevelSet Set.univ hRed.W γ' ⊆ feasSet M ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₄ →
        ∀ ⦃s : E × F × Z⦄,
          s ∈ sublevelSet (feasSet M ×ˢ P.domXi ×ˢ M.domZ) (compositeLyap hRed κ) γ →
          sampledSlow P (η * δ) s.1 s.2.1 (M.proj s.2.2) δ ∈ sublevelSet Set.univ hRed.W γ' := by
  obtain ⟨γ', hγ_lt', hsub⟩ := exists_gt_sublevelSet_subset_of_lt_gammaMax hγ_lt
  obtain ⟨ρ, hρ_pos, hball⟩ := sublevelSet_ball_subset hRed hγ_pos.le hγ_lt' hsub
  obtain ⟨C_x, hC_x_pos, hdisp⟩ :=
    sampledSlow_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := 1)
  let M_γ : ℝ :=
    Real.sqrt (γ / hRed.c₁) + Real.sqrt (γ / hFast.a₁) + Real.sqrt (γ / (κ * hMPC.d₁))
  have hM_nn : 0 ≤ M_γ := by dsimp [M_γ]; positivity
  have hden_pos : 0 < C_x * M_γ + 1 := by positivity
  let δ_bar₄ : ℝ := min 1 (ρ / (C_x * M_γ + 1))
  refine ⟨δ_bar₄, lt_min zero_lt_one (div_pos hρ_pos hden_pos), γ', hγ_lt', hsub,
    fun δ hδ_pos hδ_lt ⟨x, ξ, z⟩ ⟨⟨hx, hξ, hz⟩, hV⟩ ↦ ?_⟩
  rw [compositeLyap_apply] at hV
  have hG_nn := hFast.G_nonneg (ξ - hFast.xiEq x (M.proj z))
  have hκL_nn := mul_nonneg hκ.le (hMPC.L_nonneg (z - hMPC.zStar x))
  have hW_nn := hRed.W_nonneg x
  have hx_sub : x ∈ sublevelSet Set.univ hRed.W γ :=
    mem_sublevelSet_iff.mpr ⟨Set.mem_univ x, by linarith⟩
  have hnorm_x : ‖x - hRed.xStar‖ ≤ Real.sqrt (γ / hRed.c₁) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      ((le_div_iff₀ hRed.c₁_pos).mpr (by linarith [(hRed.W_bounds hx).1])))
  have hnorm_p : ‖ξ - hFast.xiEq x (M.proj z)‖ ≤ Real.sqrt (γ / hFast.a₁) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ((le_div_iff₀ hFast.a₁_pos).mpr
      (by linarith [(hFast.G_bounds (hMPC.stateSet_subset hx.1) hξ (hMPC.proj_mem hz)).1])))
  have hnorm_q : ‖z - hMPC.zStar x‖ ≤ Real.sqrt (γ / (κ * hMPC.d₁)) := by
    have hbd := mul_le_mul_of_nonneg_left (hMPC.L_bounds hz hx).1 hκ.le
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      ((le_div_iff₀ (mul_pos hκ hMPC.d₁_pos)).mpr (by linarith)))
  have hstep : ‖sampledSlow P (η * δ) x ξ (M.proj z) δ - x‖ ≤ ρ := by
    have h1 := hdisp hδ_pos (lt_of_lt_of_le hδ_lt (min_le_left _ _)) hx hξ hz
    have h2 : δ * C_x * M_γ ≤ ρ := by
      have h := (lt_div_iff₀ hden_pos).mp (lt_of_lt_of_le hδ_lt (min_le_right _ _))
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left (by dsimp [M_γ]; linarith) (by positivity)).trans h2)
  exact hball hx_sub (mem_closedBall_iff_norm.mpr hstep)

end OneStepFeasibility

/-! ### 3. Composite Two-Timescale Lyapunov Decrease and Main Theorem -/

section MainTheorem

private theorem sylvester_step_threshold {c₃ b₃ δ_min K_x K_uv K_v : ℝ}
    (hc₃ : 0 < c₃) (hb₃ : 0 < b₃) (hδ_min : 0 < δ_min) (hK_x : 0 ≤ K_x) (hK_v : 0 ≤ K_v) :
    ∃ δ_bar > (0 : ℝ), δ_bar ≤ δ_min ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
        ∃ lam > (0 : ℝ), ∀ u v : ℝ,
          lam * (u ^ 2 + v ^ 2) ≤
            (δ * c₃ - δ ^ 2 * K_x) * u ^ 2 - δ * K_uv * u * v + (b₃ - δ * K_v) * v ^ 2 := by
  let δ_a : ℝ := c₃ / (2 * (K_x + 1))
  let δ_d : ℝ := b₃ / (2 * (K_v + 1))
  let δ_det : ℝ := (c₃ * b₃) / (K_uv ^ 2 + 1)
  let δ_bar : ℝ := min δ_min (min δ_a (min δ_d δ_det))
  refine ⟨δ_bar, lt_min hδ_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    min_le_left _ _, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_rest : δ < min δ_a (min δ_d δ_det) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  let a : ℝ := δ * c₃ - δ ^ 2 * K_x
  let b : ℝ := -(δ * K_uv) / 2
  let d : ℝ := b₃ - δ * K_v
  have ha_lo : δ * (c₃ / 2) < a := by
    have hmul : δ * (2 * (K_x + 1)) < c₃ :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hδ_rest (min_le_left _ _))
    have h2 : δ * (δ * K_x) < δ * (c₃ / 2) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    dsimp [a]; nlinarith
  have hd_lo : b₃ / 2 < d := by
    have hmul : δ * (2 * (K_v + 1)) < b₃ := (lt_div_iff₀ (by positivity)).mp
      (lt_of_lt_of_le hδ_rest ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [d]; linarith
  have hdet : b ^ 2 < a * d := by
    have hmul : δ * (K_uv ^ 2 + 1) < c₃ * b₃ := (lt_div_iff₀ (by positivity)).mp
      (lt_of_lt_of_le hδ_rest ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : (δ / 4) * (δ * K_uv ^ 2) < (δ / 4) * (c₃ * b₃) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hprod : δ * (c₃ / 2) * (b₃ / 2) < a * d :=
      mul_lt_mul'' ha_lo hd_lo (by positivity) (by positivity)
    dsimp [b]; linarith
  obtain ⟨lam, hlam_pos, hq⟩ := quadForm_ge_of_sylvester_pos (lt_trans (by positivity) ha_lo) hdet
  refine ⟨lam, hlam_pos, fun u v ↦ ?_⟩
  have h := hq u v
  have hrhs : a * u ^ 2 + 2 * b * u * v + d * v ^ 2 =
      (δ * c₃ - δ ^ 2 * K_x) * u ^ 2 - δ * K_uv * u * v + (b₃ - δ * K_v) * v ^ 2 := by
    dsimp [a, b, d]; ring
  linarith

private theorem slow_lyap_increment_bound
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {L_f L_f_tilde C_slow_man δ : ℝ}
    (hL_f : 0 < L_f) (hL_ft : 0 < L_f_tilde) (hC_sm : 0 < C_slow_man)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    {x x_plus x_red x_man : E} {ξ : F} {z : Z}
    (hx : x ∈ feasSet M) (hz : z ∈ M.domZ)
    (hW_red : hRed.W x_red - hRed.W x ≤ -δ * (hRed.c₃ / 2) * ‖x - hRed.xStar‖ ^ 2)
    (hred_disp : ‖x_red - x‖ ≤ δ * L_f_tilde * ‖x - hRed.xStar‖)
    (hman_red : ‖x_man - x_red‖ ≤ δ ^ 2 * C_slow_man * ‖x - hRed.xStar‖)
    (hplus_man : ‖x_plus - x_man‖ ≤ δ * L_f *
      ‖WithLp.toLp 2 (ξ - hFast.xiEq x (M.proj (hMPC.zStar x)), z - hMPC.zStar x)‖) :
    let u := ‖x - hRed.xStar‖
    let v := Real.sqrt (‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2)
    let C_sf := L_f * (2 + hFast.L_xi * hMPC.L_proj)
    let A_r := 2 * (1 + L_f_tilde) + C_slow_man
    hRed.W x_plus - hRed.W x ≤
      (-δ * (hRed.c₃ / 2) + δ ^ 2 * ((hRed.c₄ / 2) * (C_slow_man * A_r))) * u ^ 2 +
        δ * ((hRed.c₄ / 2) * (C_sf * A_r + C_slow_man * C_sf)) * u * v +
        δ * ((hRed.c₄ / 2) * C_sf ^ 2) * v ^ 2 := by
  intro u v C_sf A_r
  have hu_nn : 0 ≤ u := norm_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hp_le_v : ‖ξ - hFast.xiEq x (M.proj z)‖ ≤ v := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z - hMPC.zStar x‖]))
  have hq_le_v : ‖z - hMPC.zStar x‖ ≤ v := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ - hFast.xiEq x (M.proj z)‖]))
  have hξ_diff : ‖ξ - hFast.xiEq x (M.proj (hMPC.zStar x))‖ ≤
      ‖ξ - hFast.xiEq x (M.proj z)‖ + hFast.L_xi * hMPC.L_proj * ‖z - hMPC.zStar x‖ := by
    have htri := norm_add_le (ξ - hFast.xiEq x (M.proj z))
      (hFast.xiEq x (M.proj z) - hFast.xiEq x (M.proj (hMPC.zStar x)))
    rw [sub_add_sub_cancel] at htri
    have hx_dom := hMPC.stateSet_subset hx.1
    have hxi_lip := hFast.xiEq_lipschitz hx_dom hx_dom (hMPC.proj_mem hz)
      (hMPC.proj_mem (hMPC.zStar_mem hx))
    have hlp : ‖WithLp.toLp 2 (x - x, M.proj z - M.proj (hMPC.zStar x))‖ ≤
        ‖M.proj z - M.proj (hMPC.zStar x)‖ := by
      simpa only [sub_self, norm_zero, zero_add] using
        norm_toLp_two_le_add (x - x) (M.proj z - M.proj (hMPC.zStar x))
    have hcomb : ‖hFast.xiEq x (M.proj z) - hFast.xiEq x (M.proj (hMPC.zStar x))‖ ≤
        hFast.L_xi * hMPC.L_proj * ‖z - hMPC.zStar x‖ :=
      (hxi_lip.trans (mul_le_mul_of_nonneg_left
        (hlp.trans (hMPC.proj_lipschitz hz (hMPC.zStar_mem hx))) hFast.L_xi_pos.le)).trans_eq
        (by ring)
    linarith
  have hplus_man' : ‖x_plus - x_man‖ ≤ δ * C_sf * v := by
    have h1 := norm_toLp_two_le_add (ξ - hFast.xiEq x (M.proj (hMPC.zStar x))) (z - hMPC.zStar x)
    have hmul_q := mul_le_mul_of_nonneg_left hq_le_v (mul_pos hFast.L_xi_pos hMPC.L_proj_pos).le
    have h2 : ‖WithLp.toLp 2 (ξ - hFast.xiEq x (M.proj (hMPC.zStar x)), z - hMPC.zStar x)‖ ≤
        (2 + hFast.L_xi * hMPC.L_proj) * v := by linarith
    exact (hplus_man.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
      (by dsimp [C_sf]; ring)
  have hplus_red : ‖x_plus - x_red‖ ≤ δ ^ 2 * C_slow_man * u + δ * C_sf * v := by
    have htri := norm_add_le (x_plus - x_man) (x_man - x_red)
    rw [sub_add_sub_cancel] at htri; linarith
  have hred_star : ‖x_red - hRed.xStar‖ ≤ (1 + L_f_tilde) * u := by
    have htri := norm_add_le (x_red - x) (x - hRed.xStar)
    rw [sub_add_sub_cancel] at htri
    have h1 : δ * L_f_tilde * u ≤ L_f_tilde * u :=
      mul_le_mul_of_nonneg_right (by nlinarith) hu_nn
    linarith
  have hsum_star : ‖x_plus - hRed.xStar‖ + ‖x_red - hRed.xStar‖ ≤ A_r * u + δ * C_sf * v := by
    have htri := norm_add_le (x_plus - x_red) (x_red - hRed.xStar)
    rw [sub_add_sub_cancel] at htri
    have hδ_sq_le1 : δ ^ 2 ≤ 1 := by nlinarith
    have h1 : δ ^ 2 * C_slow_man * u ≤ C_slow_man * u :=
      mul_le_mul_of_nonneg_right (by nlinarith) hu_nn
    dsimp [A_r]; linarith
  have hW_diff := le_of_abs_le ((abs_sub_le_of_fderiv_lipschitz_min hRed.c₄_pos.le hRed.W_nonneg
    (W_xStar_eq_zero hRed) hRed.W_hasDeriv hRed.W_grad_lip x_plus x_red).2)
  have hC_sf_pos : 0 < C_sf := by
    have := hFast.L_xi_pos; have := hMPC.L_proj_pos; dsimp [C_sf]; positivity
  have hA_r_pos : 0 < A_r := by dsimp [A_r]; positivity
  have hprod := mul_le_mul hplus_red hsum_star (by positivity) (by positivity)
  have hpoly : (δ ^ 2 * C_slow_man * u + δ * C_sf * v) * (A_r * u + δ * C_sf * v) ≤
      δ ^ 2 * (C_slow_man * A_r) * u ^ 2 +
        δ * (C_sf * A_r + C_slow_man * C_sf) * u * v + δ * C_sf ^ 2 * v ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (show δ ^ 3 ≤ δ by nlinarith)
      (show 0 ≤ C_slow_man * C_sf * u * v by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show δ ^ 2 ≤ δ by nlinarith)
      (show 0 ≤ C_sf ^ 2 * v ^ 2 by positivity)
    linarith [show (δ ^ 2 * C_slow_man * u + δ * C_sf * v) * (A_r * u + δ * C_sf * v) =
      δ ^ 2 * (C_slow_man * A_r) * u ^ 2 + δ * (C_sf * A_r) * u * v +
        δ ^ 3 * (C_slow_man * C_sf * u * v) + δ ^ 2 * (C_sf ^ 2 * v ^ 2) by ring]
  have hW_pert := (hW_diff.trans_eq (mul_assoc _ _ _)).trans
    (mul_le_mul_of_nonneg_left (hprod.trans hpoly) (div_nonneg hRed.c₄_pos.le zero_le_two))
  linarith

private theorem bl_shift_increment_bound
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {κ C_x K_bl_v K_bl_x δ : ℝ} (hκ : 0 < κ) (hC_x : 0 < C_x) (hK_v : 0 ≤ K_bl_v)
    (hK_x : 0 ≤ K_bl_x) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) {x x_plus : E} {ξ ξ_plus : F} {z : Z}
    (hx : x ∈ feasSet M) (hx_plus : x_plus ∈ feasSet M) (hz : z ∈ M.domZ)
    (hdisp : ‖x_plus - x‖ ≤ δ * C_x *
      (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖))
    (hbl_norm : ‖ξ_plus - hFast.xiEq x (M.proj (M.alg z x))‖ ≤
      K_bl_v * (‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) +
        δ * K_bl_x * ‖x - hRed.xStar‖) :
    let u := ‖x - hRed.xStar‖
    let v := Real.sqrt (‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2)
    let D_xi := hFast.L_xi * C_x
    let D_z := hMPC.L_zStar * C_x
    let z_plus := M.alg z x
    blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x_plus (M.proj z_plus)) (z_plus - hMPC.zStar x_plus) -
      blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x (M.proj z_plus)) (z_plus - hMPC.zStar x) ≤
      δ ^ 2 * ((hFast.a₄ / 2) * (2 * D_xi * K_bl_x + D_xi ^ 2) +
          κ * (hMPC.d₄ / 2) * D_z ^ 2) * u ^ 2 +
        δ * ((hFast.a₄ / 2) * (4 * D_xi * (K_bl_v + K_bl_x) + 4 * D_xi ^ 2) +
          κ * (hMPC.d₄ / 2) * (2 * D_z * hMPC.L_alg + 4 * D_z ^ 2)) * u * v +
        δ * ((hFast.a₄ / 2) * (8 * D_xi * K_bl_v + 4 * D_xi ^ 2) +
          κ * (hMPC.d₄ / 2) * (4 * D_z * hMPC.L_alg + 4 * D_z ^ 2)) * v ^ 2 := by
  intro u v D_xi D_z z_plus
  have hu_nn : 0 ≤ u := norm_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
  have hp_le_v : ‖ξ - hFast.xiEq x (M.proj z)‖ ≤ v := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z - hMPC.zStar x‖]))
  have hq_le_v : ‖z - hMPC.zStar x‖ ≤ v := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ - hFast.xiEq x (M.proj z)‖]))
  have hdisp_uv : ‖x_plus - x‖ ≤ δ * C_x * (u + 2 * v) :=
    hdisp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hbl_uv : ‖ξ_plus - hFast.xiEq x (M.proj z_plus)‖ ≤ 2 * K_bl_v * v + δ * K_bl_x * u :=
    hbl_norm.trans (by nlinarith)
  let Δ_xi : F := hFast.xiEq x (M.proj z_plus) - hFast.xiEq x_plus (M.proj z_plus)
  let Δ_z : Z := hMPC.zStar x - hMPC.zStar x_plus
  have hΔ_xi : ‖Δ_xi‖ ≤ δ * D_xi * (u + 2 * v) := by
    have hz_p := hMPC.alg_mem hz hx
    have h1 := hFast.xiEq_lipschitz (hMPC.stateSet_subset hx.1) (hMPC.stateSet_subset hx_plus.1)
      (hMPC.proj_mem hz_p) (hMPC.proj_mem hz_p)
    have h2 : ‖WithLp.toLp 2 (x - x_plus, M.proj z_plus - M.proj z_plus)‖ ≤ ‖x_plus - x‖ := by
      rw [← norm_sub_rev x x_plus]
      simpa only [sub_self, norm_zero, add_zero] using
        norm_toLp_two_le_add (x - x_plus) (M.proj z_plus - M.proj z_plus)
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hdisp_uv) hFast.L_xi_pos.le)).trans_eq
      (by dsimp [D_xi]; ring)
  have hΔ_z : ‖Δ_z‖ ≤ δ * D_z * (u + 2 * v) := by
    have h1 : ‖Δ_z‖ ≤ hMPC.L_zStar * ‖x_plus - x‖ := by
      simpa only [norm_sub_rev] using hMPC.zStar_lipschitz hx hx_plus
    exact (h1.trans (mul_le_mul_of_nonneg_left hdisp_uv hMPC.L_zStar_pos.le)).trans_eq
      (by dsimp [D_z]; ring)
  have hzt_bl : ‖z_plus - hMPC.zStar x‖ ≤ hMPC.L_alg * v := by
    have h1 : ‖z_plus - hMPC.zStar x‖ ≤
        hMPC.L_alg * ‖WithLp.toLp 2 (z - hMPC.zStar x, x - x)‖ := by
      simpa only [← hMPC.zStar_fixed hx] using hMPC.alg_lipschitz hz (hMPC.zStar_mem hx) hx hx
    have h2 : ‖WithLp.toLp 2 (z - hMPC.zStar x, x - x)‖ ≤ ‖z - hMPC.zStar x‖ := by
      simpa only [sub_self, norm_zero, add_zero] using
        norm_toLp_two_le_add (z - hMPC.zStar x) (x - x)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hq_le_v) hMPC.L_alg_pos.le)
  have hD_xi_pos : 0 < D_xi := mul_pos hFast.L_xi_pos hC_x
  have hD_z_pos : 0 < D_z := mul_pos hMPC.L_zStar_pos hC_x
  have hG_step : hFast.G (ξ_plus - hFast.xiEq x_plus (M.proj z_plus)) -
      hFast.G (ξ_plus - hFast.xiEq x (M.proj z_plus)) ≤
      (hFast.a₄ / 2) * (δ ^ 2 * (2 * D_xi * K_bl_x + D_xi ^ 2) * u ^ 2 +
        δ * (4 * D_xi * (K_bl_v + K_bl_x) + 4 * D_xi ^ 2) * u * v +
        δ * (8 * D_xi * K_bl_v + 4 * D_xi ^ 2) * v ^ 2) := by
    rw [show ξ_plus - hFast.xiEq x_plus (M.proj z_plus) =
        (ξ_plus - hFast.xiEq x (M.proj z_plus)) + Δ_xi by dsimp [Δ_xi]; abel]
    have hbase := lyap_add_sub_le hFast.a₄_pos.le hFast.G_nonneg (G_zero_eq_zero hRed)
      hFast.G_hasDeriv hFast.G_grad_lip (ξ_plus - hFast.xiEq x (M.proj z_plus)) Δ_xi
    have hp1 := mul_le_mul hΔ_xi hbl_uv (norm_nonneg _) (by positivity)
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_xi 2
    have hlin1 := mul_le_mul_of_nonneg_right hδ_sq_le
      (show 0 ≤ 4 * D_xi * K_bl_x * u * v by positivity)
    have hlin2 := mul_le_mul_of_nonneg_right hδ_sq_le
      (show 0 ≤ 4 * D_xi ^ 2 * u * v + 4 * D_xi ^ 2 * v ^ 2 by positivity)
    have hinner : 2 * (‖Δ_xi‖ * ‖ξ_plus - hFast.xiEq x (M.proj z_plus)‖) + ‖Δ_xi‖ ^ 2 ≤
        δ ^ 2 * (2 * D_xi * K_bl_x + D_xi ^ 2) * u ^ 2 +
          δ * (4 * D_xi * (K_bl_v + K_bl_x) + 4 * D_xi ^ 2) * u * v +
          δ * (8 * D_xi * K_bl_v + 4 * D_xi ^ 2) * v ^ 2 := by
      linarith [show 2 * (δ * D_xi * (u + 2 * v) * (2 * K_bl_v * v + δ * K_bl_x * u)) +
            (δ * D_xi * (u + 2 * v)) ^ 2 =
          δ ^ 2 * (2 * D_xi * K_bl_x + D_xi ^ 2) * u ^ 2 + δ * (4 * D_xi * K_bl_v) * u * v +
            δ ^ 2 * (4 * D_xi * K_bl_x * u * v) + δ * (8 * D_xi * K_bl_v) * v ^ 2 +
            δ ^ 2 * (4 * D_xi ^ 2 * u * v + 4 * D_xi ^ 2 * v ^ 2) by ring]
    exact hbase.trans (mul_le_mul_of_nonneg_left hinner (div_nonneg hFast.a₄_pos.le zero_le_two))
  have hL_step : κ * (hMPC.L (z_plus - hMPC.zStar x_plus) - hMPC.L (z_plus - hMPC.zStar x)) ≤
      κ * (hMPC.d₄ / 2) * (δ ^ 2 * D_z ^ 2 * u ^ 2 +
        δ * (2 * D_z * hMPC.L_alg + 4 * D_z ^ 2) * u * v +
        δ * (4 * D_z * hMPC.L_alg + 4 * D_z ^ 2) * v ^ 2) := by
    rw [show z_plus - hMPC.zStar x_plus = (z_plus - hMPC.zStar x) + Δ_z by dsimp [Δ_z]; abel]
    have hbase := lyap_add_sub_le hMPC.d₄_pos.le hMPC.L_nonneg (L_zero_eq_zero hRed)
      hMPC.L_hasDeriv hMPC.L_grad_lip (z_plus - hMPC.zStar x) Δ_z
    have hp1 := mul_le_mul hΔ_z hzt_bl (norm_nonneg _) (by positivity)
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_z 2
    have hlin := mul_le_mul_of_nonneg_right hδ_sq_le
      (show 0 ≤ 4 * D_z ^ 2 * u * v + 4 * D_z ^ 2 * v ^ 2 by positivity)
    have hinner : 2 * (‖Δ_z‖ * ‖z_plus - hMPC.zStar x‖) + ‖Δ_z‖ ^ 2 ≤
        δ ^ 2 * D_z ^ 2 * u ^ 2 + δ * (2 * D_z * hMPC.L_alg + 4 * D_z ^ 2) * u * v +
          δ * (4 * D_z * hMPC.L_alg + 4 * D_z ^ 2) * v ^ 2 := by
      linarith [show 2 * (δ * D_z * (u + 2 * v) * (hMPC.L_alg * v)) + (δ * D_z * (u + 2 * v)) ^ 2 =
          δ ^ 2 * D_z ^ 2 * u ^ 2 + δ * (2 * D_z * hMPC.L_alg) * u * v +
            δ * (4 * D_z * hMPC.L_alg) * v ^ 2 +
            δ ^ 2 * (4 * D_z ^ 2 * u * v + 4 * D_z ^ 2 * v ^ 2) by ring]
    have h1 := hbase.trans
      (mul_le_mul_of_nonneg_left hinner (div_nonneg hMPC.d₄_pos.le zero_le_two))
    exact (mul_le_mul_of_nonneg_left h1 hκ.le).trans_eq (by ring)
  rw [blLyap_apply, blLyap_apply]
  linarith

/-- Recursive feasibility and exponential stability conclusion of Theorem 1
for the interconnected plant `P` and MPC optimizer `M` at sublevel `γ` and timescale ratio `η`. -/
@[expose] def IsSmartMPCClosedLoopStable
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) (γ η : ℝ) : Prop :=
  ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar ≤ κ →
    ∃ δ_bar > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
      let Ω := sublevelSet (feasSet M ×ˢ P.domXi ×ˢ M.domZ) (compositeLyap hRed κ) γ
      let sStar : E × F × Z :=
        (hRed.xStar, hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)),
          hMPC.zStar hRed.xStar)
      (∃ lam > (0 : ℝ), ∀ s ∈ Ω,
        compositeLyap hRed κ (interconnectedStep P M (η * δ) δ s) - compositeLyap hRed κ s ≤
          -lam * (‖s.1 - hRed.xStar‖ ^ 2 +
            ‖s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)‖ ^ 2 +
            ‖s.2.2 - hMPC.zStar s.1‖ ^ 2)) ∧
      ((∀ s ∈ Ω, interconnectedStep P M (η * δ) δ s ∈ Ω) ∧
        (∀ s₀ ∈ Ω, ∀ t : ℕ, (interconnectedTraj P M (η * δ) δ s₀ t).1 ∈ feasSet M)) ∧
      IsExpStableIn (interconnectedStep P M (η * δ) δ) Ω sStar

/-- Definitional equality for `IsSmartMPCClosedLoopStable`. -/
theorem isSmartMPCClosedLoopStable_def
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) (γ η : ℝ) :
    IsSmartMPCClosedLoopStable hRed γ η =
      (∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar ≤ κ →
        ∃ δ_bar > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
          let Ω := sublevelSet (feasSet M ×ˢ P.domXi ×ˢ M.domZ) (compositeLyap hRed κ) γ
          let sStar : E × F × Z :=
            (hRed.xStar, hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)),
              hMPC.zStar hRed.xStar)
          (∃ lam > (0 : ℝ), ∀ s ∈ Ω,
            compositeLyap hRed κ (interconnectedStep P M (η * δ) δ s) -
                compositeLyap hRed κ s ≤
              -lam * (‖s.1 - hRed.xStar‖ ^ 2 +
                ‖s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)‖ ^ 2 +
                ‖s.2.2 - hMPC.zStar s.1‖ ^ 2)) ∧
          ((∀ s ∈ Ω, interconnectedStep P M (η * δ) δ s ∈ Ω) ∧
            (∀ s₀ ∈ Ω, ∀ t : ℕ, (interconnectedTraj P M (η * δ) δ s₀ t).1 ∈ feasSet M)) ∧
          IsExpStableIn (interconnectedStep P M (η * δ) δ) Ω sStar) := rfl

/-- Unfolded characterization of `IsSmartMPCClosedLoopStable`. -/
@[simp, grind =]
theorem isSmartMPCClosedLoopStable_iff
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    {hRed : ReducedStabilityAssumption P M hFast hMPC} {γ η : ℝ} :
    IsSmartMPCClosedLoopStable hRed γ η ↔
      ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar ≤ κ →
        ∃ δ_bar > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
          let Ω := sublevelSet (feasSet M ×ˢ P.domXi ×ˢ M.domZ) (compositeLyap hRed κ) γ
          let sStar : E × F × Z :=
            (hRed.xStar, hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)),
              hMPC.zStar hRed.xStar)
          (∃ lam > (0 : ℝ), ∀ s ∈ Ω,
            compositeLyap hRed κ (interconnectedStep P M (η * δ) δ s) -
                compositeLyap hRed κ s ≤
              -lam * (‖s.1 - hRed.xStar‖ ^ 2 +
                ‖s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)‖ ^ 2 +
                ‖s.2.2 - hMPC.zStar s.1‖ ^ 2)) ∧
          ((∀ s ∈ Ω, interconnectedStep P M (η * δ) δ s ∈ Ω) ∧
            (∀ s₀ ∈ Ω, ∀ t : ℕ, (interconnectedTraj P M (η * δ) δ s₀ t).1 ∈ feasSet M)) ∧
          IsExpStableIn (interconnectedStep P M (η * δ) δ) Ω sStar := Iff.rfl

/-- Recursive feasibility and exponential stability of the interconnected sampled-data plant and
reduced-order suboptimal MPC optimizer: for every `γ ∈ (0, γ_max)` and timescale ratio `η > 0`,
there exists `κ̄ > 0` such that for every `κ ≥ κ̄`, there exists a sampling-time threshold
`δ̄ > 0` such that for all `δ ∈ (0, δ̄)` with `ε = η δ`, the composite Lyapunov function strictly
decreases quadratically on `Ω_V(γ)`, the sublevel set `Ω_V(γ)` is forward invariant (ensuring
recursive feasibility for all steps), and the closed-loop equilibrium is exponentially stable
within `Ω_V(γ)`. -/
theorem th_main_of_isPlantFlow
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {γ η : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M))
    (hη : 0 < η) :
    IsSmartMPCClosedLoopStable hRed γ η := by
  obtain ⟨κ₀, hκ₀_pos, C_ux, hC_ux_nn, C_uv, hC_uv_nn, K_bl_v, hK_bl_v_nn, K_bl_x, hK_bl_x_nn,
    hBL⟩ := coupled_bl_lyap_decrease hFlow hLip hFast hMPC hRed hη zero_lt_one
  obtain ⟨δ_bar₁, hδ₁_pos, L_f, hL_f_pos, _, _, L_f_tilde, hL_ft_pos, hSI⟩ :=
    lemma_single_int hFlow hLip hFast hMPC hRed hη
  obtain ⟨δ_bar₃, hδ₃_pos, hRS⟩ :=
    lemma_rs hLip hFast hMPC hRed hγ_pos hγ_lt (half_pos hRed.c₃_pos) (half_lt_self hRed.c₃_pos)
  obtain ⟨C_x, hC_x_pos, hDisp⟩ :=
    sampledSlow_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := 1)
  obtain ⟨C_slow_man, hC_sm_pos, hSlowMan⟩ :=
    sampledSlow_sub_sampledReduced_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := 1)
  obtain ⟨c_eq, hc_eq_pos, hEqNorm⟩ := errorCoords_norm_sq_ge hRed
  refine ⟨κ₀ + 1, by linarith, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := hκ₀_pos.trans (by linarith)
  obtain ⟨_, _, _, _, b₃, hb₃_pos, hBL_κ⟩ := hBL (by linarith)
  obtain ⟨δ_bar₄, hδ₄_pos, _, _, hsub', hFeas⟩ :=
    one_step_feasibility_of_mem_compositeSublevel hFlow hLip hFast hMPC hRed hγ_pos hγ_lt hη hκ_pos
  obtain ⟨m_lo, hm_lo_pos, m_hi, hm_hi_pos, hQuad⟩ := compositeLyap_quadratic_bounds hRed hκ_pos
  let C_sf : ℝ := L_f * (2 + hFast.L_xi * hMPC.L_proj)
  let A_r : ℝ := 2 * (1 + L_f_tilde) + C_slow_man
  let D_xi : ℝ := hFast.L_xi * C_x
  let D_z : ℝ := hMPC.L_zStar * C_x
  let K_x : ℝ := (hRed.c₄ / 2) * (C_slow_man * A_r) + C_ux +
    (hFast.a₄ / 2) * (2 * D_xi * K_bl_x + D_xi ^ 2) + κ * (hMPC.d₄ / 2) * D_z ^ 2
  let K_uv : ℝ := (hRed.c₄ / 2) * (C_sf * A_r + C_slow_man * C_sf) +
    (hFast.a₄ / 2) * (4 * D_xi * (K_bl_v + K_bl_x) + 4 * D_xi ^ 2) +
    κ * (hMPC.d₄ / 2) * (2 * D_z * hMPC.L_alg + 4 * D_z ^ 2)
  let K_v : ℝ := (hRed.c₄ / 2) * C_sf ^ 2 + C_uv +
    (hFast.a₄ / 2) * (8 * D_xi * K_bl_v + 4 * D_xi ^ 2) +
    κ * (hMPC.d₄ / 2) * (4 * D_z * hMPC.L_alg + 4 * D_z ^ 2)
  have hK_x_nn : 0 ≤ K_x := by
    have := hRed.c₄_pos; have := hFast.a₄_pos; have := hMPC.d₄_pos
    have := hFast.L_xi_pos; have := hMPC.L_zStar_pos; dsimp [K_x, A_r, D_xi, D_z]; positivity
  have hK_v_nn : 0 ≤ K_v := by
    have := hRed.c₄_pos; have := hFast.a₄_pos; have := hMPC.d₄_pos
    have := hFast.L_xi_pos; have := hMPC.L_proj_pos; have := hMPC.L_zStar_pos
    have := hMPC.L_alg_pos; dsimp [K_v, C_sf, D_xi, D_z]; positivity
  let δ_min : ℝ := min 1 (min δ_bar₁ (min δ_bar₃ δ_bar₄))
  obtain ⟨δ_bar, hδ_bar_pos, hδ_bar_le, hSylv⟩ := sylvester_step_threshold (half_pos hRed.c₃_pos)
    hb₃_pos (lt_min zero_lt_one (lt_min hδ₁_pos (lt_min hδ₃_pos hδ₄_pos))) hK_x_nn (K_uv := K_uv)
    hK_v_nn
  refine ⟨δ_bar, hδ_bar_pos, fun δ hδ_pos hδ_lt ↦ ?_⟩
  intro Ω sStar
  have hδ_lt_min : δ < δ_min := lt_of_lt_of_le hδ_lt hδ_bar_le
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
  have hδ_lt1' : δ < δ_bar₁ := lt_of_lt_of_le hδ_lt_min ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt3 : δ < δ_bar₃ := lt_of_lt_of_le hδ_lt_min
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_lt4 : δ < δ_bar₄ := lt_of_lt_of_le hδ_lt_min
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨lam, hlam_pos, hQuadForm⟩ := hSylv hδ_pos hδ_lt
  have hDec : ∀ s ∈ Ω,
      compositeLyap hRed κ (interconnectedStep P M (η * δ) δ s) - compositeLyap hRed κ s ≤
        -lam * (‖s.1 - hRed.xStar‖ ^ 2 + ‖s.2.1 - hFast.xiEq s.1 (M.proj s.2.2)‖ ^ 2 +
          ‖s.2.2 - hMPC.zStar s.1‖ ^ 2) := by
    rintro ⟨x, ξ, z⟩ ⟨⟨hx, hξ, hz⟩, hV⟩
    let x_plus : E := sampledSlow P (η * δ) x ξ (M.proj z) δ
    let ξ_plus : F := sampledFast P (η * δ) x ξ (M.proj z) δ
    let z_plus : Z := M.alg z x
    have hx_sub : x ∈ sublevelSet Set.univ hRed.W γ := by
      rw [compositeLyap_apply] at hV
      exact mem_sublevelSet_iff.mpr ⟨Set.mem_univ x,
        by linarith [hFast.G_nonneg (ξ - hFast.xiEq x (M.proj z)),
          mul_nonneg hκ_pos.le (hMPC.L_nonneg (z - hMPC.zStar x))]⟩
    have hx_plus_feas : x_plus ∈ feasSet M := hsub' (hFeas hδ_pos hδ_lt4 ⟨⟨hx, hξ, hz⟩, hV⟩)
    obtain ⟨⟨xR, hxR⟩, hW_red_all⟩ := hRS hδ_pos hδ_lt3 hx_sub
    have hSI_x := hSI hδ_pos hδ_lt1' hx
    have hxi_man_mem := hFast.xiEq_mem (hMPC.stateSet_subset hx.1)
      (hMPC.proj_mem (hMPC.zStar_mem hx))
    have hΔW := slow_lyap_increment_bound hRed hL_f_pos hL_ft_pos hC_sm_pos hδ_pos hδ_lt1 hx hz
      (hW_red_all hxR) (hSI_x.2 hxR) (hSlowMan hδ_pos hδ_lt1 hx hxR)
      (hSI_x.1 hξ hxi_man_mem hz (hMPC.zStar_mem hx)).1
    have hBL_s := hBL_κ hδ_pos hδ_lt1 hx hξ hz
    have hΔU_shift := bl_shift_increment_bound hRed hκ_pos hC_x_pos hK_bl_v_nn hK_bl_x_nn
      hδ_pos hδ_lt1 hx hx_plus_feas hz (hDisp hδ_pos hδ_lt1 hx hξ hz) hBL_s.2.2.2
    let u : ℝ := ‖x - hRed.xStar‖
    let v : ℝ := Real.sqrt (‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2)
    have hv_sq : v ^ 2 = ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hq_uv := hQuadForm u v
    rw [interconnectedStep_apply, compositeLyap_apply, compositeLyap_apply]
    change (hRed.W x_plus + hFast.G (ξ_plus - hFast.xiEq x_plus (M.proj z_plus)) +
        κ * hMPC.L (z_plus - hMPC.zStar x_plus)) -
      (hRed.W x + hFast.G (ξ - hFast.xiEq x (M.proj z)) + κ * hMPC.L (z - hMPC.zStar x)) ≤ _
    have hBL_dec : blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x (M.proj z_plus))
          (z_plus - hMPC.zStar x) -
        blLyap hFast hMPC κ (ξ - hFast.xiEq x (M.proj z)) (z - hMPC.zStar x) ≤
        -b₃ * v ^ 2 + C_ux * δ ^ 2 * u ^ 2 + C_uv * δ * v ^ 2 := by rw [hv_sq]; exact hBL_s.2.2.1
    have hsplit : (hRed.W x_plus + hFast.G (ξ_plus - hFast.xiEq x_plus (M.proj z_plus)) +
          κ * hMPC.L (z_plus - hMPC.zStar x_plus)) -
        (hRed.W x + hFast.G (ξ - hFast.xiEq x (M.proj z)) + κ * hMPC.L (z - hMPC.zStar x)) =
        (hRed.W x_plus - hRed.W x) +
        (blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x (M.proj z_plus)) (z_plus - hMPC.zStar x) -
          blLyap hFast hMPC κ (ξ - hFast.xiEq x (M.proj z)) (z - hMPC.zStar x)) +
        (blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x_plus (M.proj z_plus))
            (z_plus - hMPC.zStar x_plus) -
          blLyap hFast hMPC κ (ξ_plus - hFast.xiEq x (M.proj z_plus))
            (z_plus - hMPC.zStar x)) := by simp only [blLyap_apply]; ring
    have hsum_alg :
        ((-δ * (hRed.c₃ / 2) + δ ^ 2 * ((hRed.c₄ / 2) * (C_slow_man * A_r))) * u ^ 2 +
            δ * ((hRed.c₄ / 2) * (C_sf * A_r + C_slow_man * C_sf)) * u * v +
            δ * ((hRed.c₄ / 2) * C_sf ^ 2) * v ^ 2) +
          (-b₃ * v ^ 2 + C_ux * δ ^ 2 * u ^ 2 + C_uv * δ * v ^ 2) +
          (δ ^ 2 * ((hFast.a₄ / 2) * (2 * D_xi * K_bl_x + D_xi ^ 2) +
              κ * (hMPC.d₄ / 2) * D_z ^ 2) * u ^ 2 +
            δ * ((hFast.a₄ / 2) * (4 * D_xi * (K_bl_v + K_bl_x) + 4 * D_xi ^ 2) +
              κ * (hMPC.d₄ / 2) * (2 * D_z * hMPC.L_alg + 4 * D_z ^ 2)) * u * v +
            δ * ((hFast.a₄ / 2) * (8 * D_xi * K_bl_v + 4 * D_xi ^ 2) +
              κ * (hMPC.d₄ / 2) * (4 * D_z * hMPC.L_alg + 4 * D_z ^ 2)) * v ^ 2) =
        -((δ * (hRed.c₃ / 2) - δ ^ 2 * K_x) * u ^ 2 - δ * K_uv * u * v +
          (b₃ - δ * K_v) * v ^ 2) := by dsimp [K_x, K_uv, K_v]; ring
    rw [show ‖x - hRed.xStar‖ ^ 2 + ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 + ‖z - hMPC.zStar x‖ ^ 2 =
      u ^ 2 + v ^ 2 by rw [hv_sq]; dsimp [u]; ring]
    linarith
  have hΩ_inv : ∀ s ∈ Ω, interconnectedStep P M (η * δ) δ s ∈ Ω := by
    rintro ⟨x, ξ, z⟩ hs
    have hx := hs.1.1; have hξ := hs.1.2.1; have hz := hs.1.2.2
    have hξ_plus : sampledFast P (η * δ) x ξ (M.proj z) δ ∈ P.domXi := by
      rw [sampledFast_eq_flow_snd hFlow hLip (mul_pos hη hδ_pos)
        (hMPC.stateSet_subset hx.1) hξ (hMPC.proj_mem hz) hδ_pos.le]
      exact (hFlow.flow_mem (mul_pos hη hδ_pos) (hMPC.stateSet_subset hx.1) hξ
        (hMPC.proj_mem hz) hδ_pos.le).2
    have hdec := hDec (x, ξ, z) hs
    have hsq_nn : 0 ≤ ‖x - hRed.xStar‖ ^ 2 + ‖ξ - hFast.xiEq x (M.proj z)‖ ^ 2 +
        ‖z - hMPC.zStar x‖ ^ 2 := by positivity
    exact ⟨⟨hsub' (hFeas hδ_pos hδ_lt4 hs), hξ_plus, hMPC.alg_mem hz hx⟩,
      by have hV_cur : compositeLyap hRed κ (x, ξ, z) ≤ γ := hs.2; nlinarith⟩
  have hRecFeas : ∀ s₀ ∈ Ω, ∀ t : ℕ, (interconnectedTraj P M (η * δ) δ s₀ t).1 ∈ feasSet M := by
    intro s₀ hs₀ t
    have hmem : interconnectedTraj P M (η * δ) δ s₀ t ∈ Ω := by
      induction t with
      | zero => simpa only [interconnectedTraj_zero] using hs₀
      | succ k ih => rw [interconnectedTraj_succ]; exact hΩ_inv _ ih
    exact hmem.1.1
  have hsStar_mem : sStar ∈ Ω := by
    have hzS := hMPC.zStar_mem hRed.xStar_mem
    refine ⟨⟨hRed.xStar_mem,
      hFast.xiEq_mem (hMPC.stateSet_subset hRed.xStar_mem.1) (hMPC.proj_mem hzS), hzS⟩, ?_⟩
    rw [compositeLyap_apply, sub_self, sub_self, W_xStar_eq_zero hRed, G_zero_eq_zero hRed,
      L_zero_eq_zero hRed]; linarith
  exact ⟨⟨lam, hlam_pos, hDec⟩, ⟨hΩ_inv, hRecFeas⟩,
    exp_decay_of_lyap_norm_decrease hm_lo_pos hm_hi_pos (mul_pos hlam_pos hc_eq_pos) hsStar_mem
      (fun s hs ↦ hΩ_inv s hs) (fun s hs ↦ hQuad hs.1) fun s hs ↦ by
        have h1 := hDec s hs; have h2 := hEqNorm hs.1; nlinarith⟩

/-- Recursive feasibility and exponential stability of the interconnected sampled-data plant and
reduced-order suboptimal MPC optimizer on complete spaces `(E, F)` with canonical global
Picard-Lindelöf flow `plantFlow fc gc` (discharging any external `IsPlantFlow` or
`IsFrozenFastFlow` hypothesis). -/
theorem th_main
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {domU : Set U} {fc : E → F → U → E} {gc : E → F → U → F}
    {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness (PlantDynamics.ofUniv domU fc gc))
    (hFast : FastSubsystemAssumption (PlantDynamics.ofUniv domU fc gc))
    (hMPC : MPCOptimizerAssumption (PlantDynamics.ofUniv domU fc gc) M)
    (hRed : ReducedStabilityAssumption (PlantDynamics.ofUniv domU fc gc) M hFast hMPC)
    {γ η : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M))
    (hη : 0 < η) :
    IsSmartMPCClosedLoopStable hRed γ η :=
  th_main_of_isPlantFlow (isPlantFlow_ofUniv hLip) hLip hFast hMPC hRed hγ_pos hγ_lt hη

/-- Recursive feasibility and exponential stability of the interconnected sampled-data plant and
reduced-order suboptimal MPC optimizer on forward-invariant domains `domX × domXi` equipped with
the canonical Picard-Lindelöf flow `plantFlow fc gc` (discharging any external `IsPlantFlow`
witness binder). -/
theorem th_main_of_invariant
    {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {domX : Set E} {domXi : Set F} {domU : Set U}
    {fc : E → F → U → E} {gc : E → F → U → F}
    {M : MPCOptimizerSystem E U Z} {L_fc L_gc : ℝ}
    (hfc_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖fc x ξ u - fc x' ξ' u‖ ≤ L_fc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hgc_lip : ∀ u ∈ domU, ∀ x x' : E, ∀ ξ ξ' : F,
      ‖gc x ξ u - gc x' ξ' u‖ ≤ L_gc * ‖WithLp.toLp 2 (x - x', ξ - ξ')‖)
    (hinv : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, x ∈ domX → ∀ ⦃ξ : F⦄, ξ ∈ domXi →
      ∀ ⦃u : U⦄, u ∈ domU → ∀ ⦃s : ℝ⦄, 0 ≤ s →
        (plantFlow fc gc ε x ξ u s).1 ∈ domX ∧ (plantFlow fc gc ε x ξ u s).2 ∈ domXi)
    (hLip : PlantSlowness
      { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc,
        flow := plantFlow fc gc })
    (hFast : FastSubsystemAssumption
      { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc,
        flow := plantFlow fc gc })
    (hMPC : MPCOptimizerAssumption
      { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc,
        flow := plantFlow fc gc } M)
    (hRed : ReducedStabilityAssumption
      { domX := domX, domXi := domXi, domU := domU, fc := fc, gc := gc,
        flow := plantFlow fc gc } M hFast hMPC)
    {γ η : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M))
    (hη : 0 < η) :
    IsSmartMPCClosedLoopStable hRed γ η :=
  th_main_of_isPlantFlow (isPlantFlow_plantFlow hfc_lip hgc_lip hinv)
    hLip hFast hMPC hRed hγ_pos hγ_lt hη

end MainTheorem

end Papers.arxiv_2606_24641
