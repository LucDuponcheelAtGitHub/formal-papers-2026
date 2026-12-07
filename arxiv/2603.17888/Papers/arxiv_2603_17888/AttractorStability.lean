module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_17888.Stability

import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Nonlinear Lyapunov Asymptotic Stability and Attracting Domains for the Averaged System

Reusable nonlinear stability and basin-of-attraction foundations for the resonant averaged
Maxwell--Bloch vector field `avgResField` on `ℂ × ℂ`, supporting Theorem `\label{t1}`(ii) and
Corollary `\label{cin}`(ii) of A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics
for the Maxwell--Bloch equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **Nonlinear Lyapunov asymptotic stability (`IsAsymptoticallyStable`)**:
   standard `ε`--`δ` Lyapunov stability for forward solutions on `[0, T]` (`T ≥ 0`) combined with
   local asymptotic attraction on `[0, ∞)`, proved for every Hurwitz-stable stationary state via
   Poincaré--Lyapunov local exponential decay
   (`isAsymptoticallyStable_avgResField_of_isHurwitzStable`).
2. **Automatic trajectory boundedness without positive invariance
   (`bounded_of_continuousOn_tendsto`)**:
   every continuous `[0, ∞)` trajectory converging to `(M_r, Q_r)` is globally bounded on
   `[0, ∞)` without assuming positive invariance of the initial domain `D`.
3. **Local attracting ball and global trajectory existence
   (`exists_attracting_ball_of_isAsymptoticallyStable`)**:
   using `TauCeti.centeredRadialRetraction` and `TauCeti.flowOfLipschitz`, any nonlinearly
   Lyapunov asymptotically stable state `(M_r, Q_r)` admits a bounded open neighborhood
   `ball (M_r, Q_r) δ₀` whose forward orbits exist globally on `[0, ∞)`, stay inside
   `ball (M_r, Q_r) 1`, and converge to `(M_r, Q_r)`.
4. **Uniform orbit bounds over compact subsets of the basin of attraction
   (`uniform_bound_on_compact_of_isAsymptoticallyStable`)**:
   combining Lipschitz flow continuous dependence with local Lyapunov trapping yields a single
   uniform closed-ball bound across all forward orbits starting in any compact subset `K` of the
   domain of attraction.

## Main declarations

- `IsAsymptoticallyStable`, `isAsymptoticallyStable_def`, `isAsymptoticallyStable_iff`.
- `isAsymptoticallyStable_avgResField_of_isHurwitzStable`.
- `bounded_of_continuousOn_tendsto`.
- `exists_attracting_ball_of_isAsymptoticallyStable`.
- `uniform_bound_on_compact_of_isAsymptoticallyStable`.

## Source correspondence

- Theorem `\label{t1}`(ii), Corollary `\label{cin}`(ii):
  `IsAsymptoticallyStable`, `exists_attracting_ball_of_isAsymptoticallyStable`,
  `uniform_bound_on_compact_of_isAsymptoticallyStable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_17888

/-- Nonlinear **Lyapunov asymptotic stability** of a point `Y_r : ℂ × ℂ` for an autonomous vector
field `v : (ℂ × ℂ) → (ℂ × ℂ)`: `Y_r` is Lyapunov stable for forward solutions on `[0, T]`
(`T ≥ 0`) and attracts forward solutions on `[0, ∞)` starting sufficiently close to `Y_r`. -/
def IsAsymptoticallyStable (v : (ℂ × ℂ) → (ℂ × ℂ)) (Y_r : ℂ × ℂ) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ →
    ∀ T ≥ (0 : ℝ), ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (v (Y τ)) (Icc 0 T) τ) →
      ∀ τ ∈ Icc 0 T, ‖Y τ - Y_r‖ < ε) ∧
  (∃ δ₀ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ₀ →
    ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y (v (Y τ)) (Ici 0) τ) →
      Tendsto Y atTop (𝓝 Y_r))

/-- Definitional expansion of `IsAsymptoticallyStable`. -/
lemma isAsymptoticallyStable_def (v : (ℂ × ℂ) → (ℂ × ℂ)) (Y_r : ℂ × ℂ) :
    IsAsymptoticallyStable v Y_r =
      ((∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ →
        ∀ T ≥ (0 : ℝ), ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
          (∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (v (Y τ)) (Icc 0 T) τ) →
          ∀ τ ∈ Icc 0 T, ‖Y τ - Y_r‖ < ε) ∧
      (∃ δ₀ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ₀ →
        ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
          (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y (v (Y τ)) (Ici 0) τ) →
          Tendsto Y atTop (𝓝 Y_r))) := rfl

@[simp, grind =]
lemma isAsymptoticallyStable_iff {v : (ℂ × ℂ) → (ℂ × ℂ)} {Y_r : ℂ × ℂ} :
    IsAsymptoticallyStable v Y_r ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ →
        ∀ T ≥ (0 : ℝ), ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
          (∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (v (Y τ)) (Icc 0 T) τ) →
          ∀ τ ∈ Icc 0 T, ‖Y τ - Y_r‖ < ε) ∧
      (∃ δ₀ > (0 : ℝ), ∀ Y₀, ‖Y₀ - Y_r‖ < δ₀ →
        ∀ Y : ℝ → ℂ × ℂ, Y 0 = Y₀ →
          (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y (v (Y τ)) (Ici 0) τ) →
          Tendsto Y atTop (𝓝 Y_r)) := Iff.rfl

private lemma avgResField_sol_unique_on_Icc (P : MBEParams) (Ae : ℂ) {T : ℝ} (_hT : 0 ≤ T)
    {Y₁ Y₂ : ℝ → ℂ × ℂ} (h0 : Y₁ 0 = Y₂ 0)
    (hY₁ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ τ)) (Icc 0 T) τ)
    (hY₂ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Y₂ (avgResField P Ae (Y₂ τ)) (Icc 0 T) τ) :
    ∀ τ ∈ Icc 0 T, Y₁ τ = Y₂ τ := by
  have hcont₁ : ContinuousOn Y₁ (Icc 0 T) := fun τ hτ ↦ (hY₁ τ hτ).continuousWithinAt
  have hcont₂ : ContinuousOn Y₂ (Icc 0 T) := fun τ hτ ↦ (hY₂ τ hτ).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hcont₁).isBounded.subset_closedBall
    (0 : ℂ × ℂ)
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hcont₂).isBounded.subset_closedBall
    (0 : ℂ × ℂ)
  let R : ℝ := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨K_lip, hK_lip⟩ := lipschitzOnWith_avgResField P Ae hR
  let w_cut : (ℂ × ℂ) → (ℂ × ℂ) := avgResField P Ae ∘ TauCeti.radialRetraction R
  have hw_cut : LipschitzWith (K_lip * 2) w_cut := hK_lip.comp_radialRetraction hR
  have hint₁ : IsIntegralCurveOn Y₁ (fun _ z ↦ w_cut z) (Icc 0 T) := fun τ hτ ↦ by
    have hmem : ‖Y₁ τ‖ ≤ R := mem_closedBall_zero_iff.1 <|
      closedBall_subset_closedBall ((le_max_left R₁ R₂).trans (le_max_left _ _))
        (hR₁ ⟨τ, hτ, rfl⟩)
    dsimp [w_cut]
    rw [TauCeti.radialRetraction_of_norm_le hmem]
    exact hY₁ τ hτ
  have hint₂ : IsIntegralCurveOn Y₂ (fun _ z ↦ w_cut z) (Icc 0 T) := fun τ hτ ↦ by
    have hmem : ‖Y₂ τ‖ ≤ R := mem_closedBall_zero_iff.1 <|
      closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ _))
        (hR₂ ⟨τ, hτ, rfl⟩)
    dsimp [w_cut]
    rw [TauCeti.radialRetraction_of_norm_le hmem]
    exact hY₂ τ hτ
  intro τ hτ
  have hsub : uIcc 0 τ ⊆ Icc 0 T := (uIcc_of_le hτ.1).trans_subset (Icc_subset_Icc_right hτ.2)
  rw [TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hw_cut hint₁ hsub,
    TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hw_cut hint₂ hsub, h0]

/-- Every Hurwitz-stable stationary state `(M_r, Q_r)` of `avgResField P Ae` is nonlinearly
Lyapunov asymptotically stable (`IsAsymptoticallyStable`). -/
theorem isAsymptoticallyStable_avgResField_of_isHurwitzStable {P : MBEParams} {Ae M_r Q_r : ℂ}
    (hharm : avgResField P Ae (M_r, Q_r) = 0)
    (hstab : (avgResFDeriv P Ae M_r Q_r).IsHurwitzStable) :
    IsAsymptoticallyStable (avgResField P Ae) (M_r, Q_r) := by
  let Y_r : ℂ × ℂ := (M_r, Q_r)
  let R : ℝ := ‖Y_r‖ + 1
  have hR : 0 ≤ R := by positivity
  have hsub : closedBall Y_r 1 ⊆ closedBall (0 : ℂ × ℂ) R := fun Z hZ ↦ by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hZ
    calc ‖Z‖ = ‖Y_r + (Z - Y_r)‖ := by congr 1; abel
      _ ≤ ‖Y_r‖ + ‖Z - Y_r‖ := norm_add_le _ _
      _ ≤ ‖Y_r‖ + 1 := add_le_add le_rfl hZ
  obtain ⟨K_lip, hK_lip⟩ := lipschitzOnWith_avgResField P Ae hR
  let v_cut : (ℂ × ℂ) → (ℂ × ℂ) := avgResField P Ae ∘ TauCeti.centeredRadialRetraction Y_r 1
  have hv_cut : LipschitzWith (K_lip * 2) v_cut :=
    (hK_lip.mono hsub).comp_centeredRadialRetraction zero_le_one
  have hv_eq : v_cut =ᶠ[𝓝 Y_r] avgResField P Ae :=
    (TauCeti.centeredRadialRetraction_eventuallyEq_id (mem_ball_self zero_lt_one)).fun_comp
      (avgResField P Ae)
  have hv0 : v_cut Y_r = 0 := by
    dsimp [v_cut]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_self zero_le_one)]
    exact hharm
  have hfderiv : HasFDerivAt v_cut (avgResFDeriv P Ae M_r Q_r) Y_r :=
    (hasFDerivAt_avgResField P Ae M_r Q_r).congr_of_eventuallyEq hv_eq
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · let r₀ : ℝ := min ε 1
    have hr₀ : 0 < r₀ := lt_min hε zero_lt_one
    obtain ⟨δ, hδ, _, _, _, _, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr₀ hv0 hfderiv hstab
    refine ⟨δ, hδ.1, fun Y₀ hY₀ T hT Y hY0 hY_deriv τ hτ ↦ ?_⟩
    let Z : ℝ → ℂ × ℂ := fun s ↦ TauCeti.flowOfLipschitz v_cut hv_cut s Y₀
    have hZ_cont : ContinuousOn Z (Ici 0) :=
      ((TauCeti.flowOfLipschitz v_cut hv_cut).continuous continuous_id
        continuous_const).continuousOn
    have hZ_deriv_cut : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Z (v_cut (Z s)) (Ici 0) s :=
      fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ s).hasDerivWithinAt
    have hZ0 : Z 0 = Y₀ := Flow.map_zero_apply _ Y₀
    have hZ0_lt : ‖Z 0 - Y_r‖ < δ := by rwa [hZ0]
    have hZ_ball : ∀ s ≥ (0 : ℝ), ‖Z s - Y_r‖ < r₀ :=
      fun s hs ↦ (hdec Z hZ_cont hZ_deriv_cut hZ0_lt s hs).1
    have hZ_Icc : ∀ s ∈ Icc 0 T, HasDerivWithinAt Z (avgResField P Ae (Z s)) (Icc 0 T) s :=
      fun s hs ↦ by
        have hmem : Z s ∈ closedBall Y_r 1 := by
          rw [mem_closedBall, dist_eq_norm]
          exact (hZ_ball s hs.1).le.trans (min_le_right ε 1)
        have hd := (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ s).hasDerivWithinAt (s := Icc 0 T)
        dsimp [v_cut] at hd
        rwa [TauCeti.centeredRadialRetraction_of_mem_closedBall hmem] at hd
    have heq := avgResField_sol_unique_on_Icc P Ae hT (hY0.trans hZ0.symm) hY_deriv hZ_Icc τ hτ
    rw [heq]
    exact (hZ_ball τ hτ.1).trans_le (min_le_left ε 1)
  · obtain ⟨δ₀, hδ₀, K, _, α, hα, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable zero_lt_one hv0 hfderiv hstab
    refine ⟨δ₀, hδ₀.1, fun Y₀ hY₀ Y hY0 hY_deriv ↦ ?_⟩
    let Z : ℝ → ℂ × ℂ := fun s ↦ TauCeti.flowOfLipschitz v_cut hv_cut s Y₀
    have hZ_cont : ContinuousOn Z (Ici 0) :=
      ((TauCeti.flowOfLipschitz v_cut hv_cut).continuous continuous_id
        continuous_const).continuousOn
    have hZ_deriv_cut : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Z (v_cut (Z s)) (Ici 0) s :=
      fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ s).hasDerivWithinAt
    have hZ0 : Z 0 = Y₀ := Flow.map_zero_apply _ Y₀
    have hZ0_lt : ‖Z 0 - Y_r‖ < δ₀ := by rwa [hZ0]
    have hZ_dec := fun s hs ↦ hdec Z hZ_cont hZ_deriv_cut hZ0_lt s hs
    have heq_Ici : ∀ τ ≥ (0 : ℝ), Y τ = Z τ := fun τ hτ ↦ by
      have hY_Icc : ∀ s ∈ Icc 0 τ, HasDerivWithinAt Y (avgResField P Ae (Y s)) (Icc 0 τ) s :=
        fun s hs ↦ (hY_deriv s hs.1).mono Icc_subset_Ici_self
      have hZ_Icc : ∀ s ∈ Icc 0 τ, HasDerivWithinAt Z (avgResField P Ae (Z s)) (Icc 0 τ) s :=
        fun s hs ↦ by
          have hmem : Z s ∈ closedBall Y_r 1 := by
            rw [mem_closedBall, dist_eq_norm]; exact (hZ_dec s hs.1).1.le
          have hd :=
            (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ s).hasDerivWithinAt (s := Icc 0 τ)
          dsimp [v_cut] at hd
          rwa [TauCeti.centeredRadialRetraction_of_mem_closedBall hmem] at hd
      exact avgResField_sol_unique_on_Icc P Ae hτ (hY0.trans hZ0.symm) hY_Icc hZ_Icc τ
        ⟨hτ, le_rfl⟩
    have hlim_exp : Tendsto (fun τ : ℝ ↦ K * Real.exp (-α * τ) * ‖Z 0 - Y_r‖) atTop (𝓝 0) := by
      have hneg : Tendsto (fun τ : ℝ ↦ -α * τ) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hα) tendsto_id
      simpa only [Function.comp_def, mul_zero, zero_mul] using
        ((Real.tendsto_exp_atBot.comp hneg).const_mul K).mul_const ‖Z 0 - Y_r‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_) hlim_exp
    rw [heq_Ici τ hτ]
    exact (hZ_dec τ hτ).2

/-- Every curve `Y₁ : ℝ → ℂ × ℂ` continuous on `[0, ∞)` that converges as `τ → ∞` is globally
bounded on `[0, ∞)`. -/
theorem bounded_of_continuousOn_tendsto {Y₁ : ℝ → ℂ × ℂ} {Y_r : ℂ × ℂ}
    (hcont : ContinuousOn Y₁ (Ici 0)) (hlim : Tendsto Y₁ atTop (𝓝 Y_r)) :
    ∃ B ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), Y₁ τ ∈ closedBall (0 : ℂ × ℂ) B := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  let T₀ : ℝ := max T 0
  have hcont_Icc : ContinuousOn Y₁ (Icc 0 T₀) := hcont.mono Icc_subset_Ici_self
  obtain ⟨R₁, hR₁⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_Icc).isBounded.subset_closedBall (0 : ℂ × ℂ)
  let B : ℝ := max (max R₁ 0) (‖Y_r‖ + 1)
  refine ⟨B, le_trans (le_max_right R₁ 0) (le_max_left _ _), fun τ hτ ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hle : τ ≤ T₀
  · have hmem : Y₁ τ ∈ closedBall (0 : ℂ × ℂ) R₁ := hR₁ ⟨τ, ⟨hτ, hle⟩, rfl⟩
    exact (mem_closedBall_zero_iff.1 hmem).trans
      ((le_max_left R₁ 0).trans (le_max_left _ _))
  · push Not at hle
    have hlt := hT τ ((le_max_left T 0).trans hle.le)
    rw [dist_eq_norm] at hlt
    calc ‖Y₁ τ‖ = ‖Y_r + (Y₁ τ - Y_r)‖ := by congr 1; abel
      _ ≤ ‖Y_r‖ + ‖Y₁ τ - Y_r‖ := norm_add_le _ _
      _ ≤ ‖Y_r‖ + 1 := by linarith
      _ ≤ B := le_max_right _ _

/-- **Local attracting ball and global trajectory existence**: if `(M_r, Q_r)` is nonlinearly
Lyapunov asymptotically stable (`IsAsymptoticallyStable`) for `avgResField P Ae`, then cutting off
`avgResField P Ae` via `TauCeti.centeredRadialRetraction` and evolving via `TauCeti.flowOfLipschitz`
yields `δ₀ ∈ (0, 1)` such that every initial state `Y₀ ∈ ball (M_r, Q_r) δ₀` admits a global
forward trajectory on `[0, ∞)` staying inside `ball (M_r, Q_r) 1` and converging to `(M_r, Q_r)`. -/
theorem exists_attracting_ball_of_isAsymptoticallyStable {P : MBEParams} {Ae M_r Q_r : ℂ}
    (hasymp : IsAsymptoticallyStable (avgResField P Ae) (M_r, Q_r)) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ Y₀ ∈ ball (M_r, Q_r) δ₀,
      ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
        (∀ τ ≥ (0 : ℝ), Y₁ τ ∈ ball (M_r, Q_r) 1) ∧
        (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ τ)) (Ici 0) τ) ∧
        Tendsto Y₁ atTop (𝓝 (M_r, Q_r)) := by
  let Y_r : ℂ × ℂ := (M_r, Q_r)
  obtain ⟨δ₁, hδ₁, hlyap⟩ := hasymp.1 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hattr_loc⟩ := hasymp.2
  let δ₀ : ℝ := min (min δ₁ δ₂) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hδ₀_lt : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let R : ℝ := ‖Y_r‖ + 1
  have hR : 0 ≤ R := by positivity
  have hsub : closedBall Y_r 1 ⊆ closedBall (0 : ℂ × ℂ) R := fun Z hZ ↦ by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hZ
    calc ‖Z‖ = ‖Y_r + (Z - Y_r)‖ := by congr 1; abel
      _ ≤ ‖Y_r‖ + ‖Z - Y_r‖ := norm_add_le _ _
      _ ≤ ‖Y_r‖ + 1 := add_le_add le_rfl hZ
  obtain ⟨K_lip, hK_lip⟩ := lipschitzOnWith_avgResField P Ae hR
  let v_cut : (ℂ × ℂ) → (ℂ × ℂ) := avgResField P Ae ∘ TauCeti.centeredRadialRetraction Y_r 1
  have hv_cut : LipschitzWith (K_lip * 2) v_cut :=
    (hK_lip.mono hsub).comp_centeredRadialRetraction zero_le_one
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, fun Y₀ hY₀ ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hY₀
  let Y₁ : ℝ → ℂ × ℂ := fun τ ↦ TauCeti.flowOfLipschitz v_cut hv_cut τ Y₀
  have hY₁0 : Y₁ 0 = Y₀ := Flow.map_zero_apply _ Y₀
  have hY₁_cont : Continuous Y₁ :=
    (TauCeti.flowOfLipschitz v_cut hv_cut).continuous continuous_id continuous_const
  have hY₁_ball : ∀ τ ≥ (0 : ℝ), Y₁ τ ∈ ball Y_r 1 := fun τ hτ ↦ by
    rw [mem_ball, dist_eq_norm]
    by_contra hnot
    let S : Set ℝ := {s ∈ Icc 0 τ | 1 ≤ ‖Y₁ s - Y_r‖}
    have hS_closed : IsClosed S :=
      (hY₁_cont.sub continuous_const).norm.continuousOn.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let t_star := sInf S
    have hmem : t_star ∈ S := hS_closed.csInf_mem ⟨τ, ⟨hτ, le_rfl⟩, not_lt.1 hnot⟩
      ⟨0, fun _ hs ↦ hs.1.1⟩
    have h0_lt : ‖Y₁ 0 - Y_r‖ < 1 := by rw [hY₁0]; exact hY₀.trans hδ₀_lt
    have ht_pos : 0 < t_star := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
      linarith [hmem.2, h0 ▸ h0_lt]
    have hlt_before : ∀ s ∈ Ico 0 t_star, ‖Y₁ s - Y_r‖ < 1 := fun s hs ↦ by
      by_contra hns
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.1 hns⟩)
    have hle_on : ∀ s ∈ Icc 0 t_star, Y₁ s ∈ closedBall Y_r 1 := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm]
      rcases hs.2.eq_or_lt with hst_eq | hst
      · rw [hst_eq]
        have hne : (𝓝[Ico 0 t_star] t_star).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
        exact le_of_tendsto
          (((hY₁_cont.sub continuous_const).norm.continuousAt).continuousWithinAt)
          (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_before u hu).le)
      · exact (hlt_before s ⟨hs.1, hst⟩).le
    have hderiv_on : ∀ s ∈ Icc 0 t_star,
        HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ s)) (Icc 0 t_star) s := fun s hs ↦ by
      have hd := (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ s).hasDerivWithinAt
        (s := Icc 0 t_star)
      dsimp [v_cut] at hd
      rwa [TauCeti.centeredRadialRetraction_of_mem_closedBall (hle_on s hs)] at hd
    have hY₀_δ₁ : ‖Y₀ - Y_r‖ < δ₁ :=
      hY₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_tstar := hlyap Y₀ hY₀_δ₁ t_star ht_pos.le Y₁ hY₁0 hderiv_on t_star
      ⟨ht_pos.le, le_rfl⟩
    linarith [hmem.2]
  have hY₁_deriv : ∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ τ)) (Ici 0) τ :=
    fun τ hτ ↦ by
      have hmem : Y₁ τ ∈ closedBall Y_r 1 := ball_subset_closedBall (hY₁_ball τ hτ)
      have hd := (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Y₀ τ).hasDerivWithinAt (s := Ici 0)
      dsimp [v_cut] at hd
      rwa [TauCeti.centeredRadialRetraction_of_mem_closedBall hmem] at hd
  have hY₀_δ₂ : ‖Y₀ - Y_r‖ < δ₂ :=
    hY₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨Y₁, hY₁0, hY₁_ball, hY₁_deriv, hattr_loc Y₀ hY₀_δ₂ Y₁ hY₁0 hY₁_deriv⟩

/-- **Uniform orbit bound over compact subsets of the basin of attraction**: if `(M_r, Q_r)` is
nonlinearly Lyapunov asymptotically stable (`IsAsymptoticallyStable`) for `avgResField P Ae` and
every point of a compact set `K ⊆ ℂ × ℂ` admits a global forward trajectory converging to
`(M_r, Q_r)`, then all such trajectories starting in `K` are uniformly bounded in a single closed
ball `closedBall 0 B` without requiring positive invariance of `K`. -/
theorem uniform_bound_on_compact_of_isAsymptoticallyStable {P : MBEParams} {Ae M_r Q_r : ℂ}
    (hasymp : IsAsymptoticallyStable (avgResField P Ae) (M_r, Q_r))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hattr : ∀ Y₀ ∈ K, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r))) :
    ∃ B ≥ (0 : ℝ), ∀ Y₀ ∈ K, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), Y₁ τ ∈ closedBall (0 : ℂ × ℂ) B) ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁ (avgResField P Ae (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r)) := by
  let Y_r : ℂ × ℂ := (M_r, Q_r)
  obtain ⟨δ₀, hδ₀, hball_attr⟩ := exists_attracting_ball_of_isAsymptoticallyStable hasymp
  have hloc : ∀ Y₀ ∈ K, ∃ η > (0 : ℝ), ∃ R_loc ≥ (0 : ℝ),
      ∀ Z₀ ∈ K, Z₀ ∈ ball Y₀ η →
        ∃ Z₁ : ℝ → ℂ × ℂ, Z₁ 0 = Z₀ ∧
          (∀ τ ≥ (0 : ℝ), Z₁ τ ∈ closedBall (0 : ℂ × ℂ) R_loc) ∧
          (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Z₁ (avgResField P Ae (Z₁ τ)) (Ici 0) τ) ∧
          Tendsto Z₁ atTop (𝓝 Y_r) := fun Y₀ hY₀K ↦ by
    obtain ⟨Y₁, hY₁0, hY₁_deriv, hY₁_lim⟩ := hattr Y₀ hY₀K
    have hY₁_cont : ContinuousOn Y₁ (Ici 0) := fun τ hτ ↦ (hY₁_deriv τ hτ).continuousWithinAt
    obtain ⟨T_raw, hT_raw⟩ := Metric.tendsto_atTop.1 hY₁_lim (δ₀ / 2) (half_pos hδ₀.1)
    let T : ℝ := max T_raw 0
    have hT : 0 ≤ T := le_max_right _ _
    have hYT_close : ‖Y₁ T - Y_r‖ < δ₀ / 2 := by
      simpa [dist_eq_norm] using hT_raw T (le_max_left _ _)
    have hY₁_Icc : ContinuousOn Y₁ (Icc 0 T) := hY₁_cont.mono Icc_subset_Ici_self
    obtain ⟨R₁, hR₁⟩ :=
      (isCompact_Icc.image_of_continuousOn hY₁_Icc).isBounded.subset_closedBall (0 : ℂ × ℂ)
    let R_cut : ℝ := max (max R₁ 0) (‖Y_r‖ + 1) + 2
    have hR_cut : 0 < R_cut := by positivity
    obtain ⟨K_cut, hK_cut⟩ := lipschitzOnWith_avgResField P Ae hR_cut.le
    let v_cut : (ℂ × ℂ) → (ℂ × ℂ) := avgResField P Ae ∘ TauCeti.radialRetraction R_cut
    have hv_cut : LipschitzWith (K_cut * 2) v_cut := hK_cut.comp_radialRetraction hR_cut.le
    let L_exp : ℝ := Real.exp (((K_cut * 2 : ℝ≥0) : ℝ) * T)
    have hL_pos : 0 < L_exp := Real.exp_pos _
    let ε_step : ℝ := min 1 (δ₀ / 2)
    have hε_step : 0 < ε_step := lt_min zero_lt_one (half_pos hδ₀.1)
    let η : ℝ := ε_step / (2 * L_exp)
    have hη : 0 < η := div_pos hε_step (by positivity)
    refine ⟨η, hη, R_cut, hR_cut.le, fun Z₀ hZ₀K hZ₀_ball ↦ ?_⟩
    obtain ⟨Z₁, hZ₁0, hZ₁_deriv, hZ₁_lim⟩ := hattr Z₀ hZ₀K
    refine ⟨Z₁, hZ₁0, fun τ hτ ↦ ?_, hZ₁_deriv, hZ₁_lim⟩
    let φ : ℝ → ℂ × ℂ := fun s ↦ TauCeti.flowOfLipschitz v_cut hv_cut s Z₀
    let ψ : ℝ → ℂ × ℂ := fun s ↦ TauCeti.flowOfLipschitz v_cut hv_cut s Y₀
    have hY₁_eq_ψ : ∀ s ∈ Icc 0 T, Y₁ s = ψ s := fun s hs ↦ by
      have hintY : IsIntegralCurveOn Y₁ (fun _ z ↦ v_cut z) (Icc 0 T) := fun u hu ↦ by
        have hmem : ‖Y₁ u‖ ≤ R_cut := by
          have h1 : ‖Y₁ u‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hR₁ ⟨u, hu, rfl⟩)
          have h2 : R₁ ≤ max (max R₁ 0) (‖Y_r‖ + 1) :=
            (le_max_left R₁ 0).trans (le_max_left _ _)
          dsimp [R_cut]; linarith
        dsimp [v_cut]
        rw [TauCeti.radialRetraction_of_norm_le hmem]
        exact (hY₁_deriv u hu.1).mono Icc_subset_Ici_self
      have hsub : uIcc 0 s ⊆ Icc 0 T := (uIcc_of_le hs.1).trans_subset (Icc_subset_Icc_right hs.2)
      rw [TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv_cut hintY hsub, hY₁0]
    have hφ_sub_Y₁ : ∀ s ∈ Icc 0 T, ‖φ s - Y₁ s‖ < ε_step := fun s hs ↦ by
      rw [hY₁_eq_ψ s hs]
      have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv_cut s).dist_le_mul Z₀ Y₀
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le,
        abs_of_nonneg hs.1] at hlip
      have hexp_le : Real.exp (((K_cut * 2 : ℝ≥0) : ℝ) * s) ≤ L_exp :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      have hd_lt : ‖Z₀ - Y₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hZ₀_ball
      calc ‖φ s - ψ s‖
          ≤ Real.exp (((K_cut * 2 : ℝ≥0) : ℝ) * s) * ‖Z₀ - Y₀‖ := hlip
        _ ≤ L_exp * ‖Z₀ - Y₀‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ < L_exp * η := mul_lt_mul_of_pos_left hd_lt hL_pos
        _ = ε_step / 2 := by dsimp [η]; field_simp [hL_pos.ne']
        _ < ε_step := half_lt_self hε_step
    have hφ_norm : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ R_cut := fun s hs ↦ by
      have h1 : ‖Y₁ s‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hR₁ ⟨s, hs, rfl⟩)
      have h2 : R₁ ≤ max (max R₁ 0) (‖Y_r‖ + 1) :=
        (le_max_left R₁ 0).trans (le_max_left _ _)
      have h3 : ‖φ s - Y₁ s‖ < 1 := (hφ_sub_Y₁ s hs).trans_le (min_le_left _ _)
      calc ‖φ s‖ = ‖Y₁ s + (φ s - Y₁ s)‖ := by congr 1; abel
        _ ≤ ‖Y₁ s‖ + ‖φ s - Y₁ s‖ := norm_add_le _ _
        _ ≤ R_cut := by dsimp [R_cut]; linarith
    have hZ₁_eq_φ : ∀ s ∈ Icc 0 T, Z₁ s = φ s := by
      have hZ_Icc : ∀ s ∈ Icc 0 T, HasDerivWithinAt Z₁ (avgResField P Ae (Z₁ s)) (Icc 0 T) s :=
        fun s hs ↦ (hZ₁_deriv s hs.1).mono Icc_subset_Ici_self
      have hφ_Icc : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (avgResField P Ae (φ s)) (Icc 0 T) s :=
        fun s hs ↦ by
          have hd :=
            (TauCeti.hasDerivAt_flowOfLipschitz hv_cut Z₀ s).hasDerivWithinAt (s := Icc 0 T)
          dsimp [v_cut] at hd
          rwa [TauCeti.radialRetraction_of_norm_le (hφ_norm s hs)] at hd
      exact avgResField_sol_unique_on_Icc P Ae hT
        (hZ₁0.trans (Flow.map_zero_apply _ Z₀).symm) hZ_Icc hφ_Icc
    by_cases hτT : τ ≤ T
    · rw [mem_closedBall_zero_iff, hZ₁_eq_φ τ ⟨hτ, hτT⟩]
      exact hφ_norm τ ⟨hτ, hτT⟩
    · push Not at hτT
      have hZT_mem : Z₁ T ∈ ball Y_r δ₀ := by
        rw [mem_ball, dist_eq_norm, hZ₁_eq_φ T ⟨hT, le_rfl⟩]
        have h1 : ‖φ T - Y₁ T‖ < δ₀ / 2 :=
          (hφ_sub_Y₁ T ⟨hT, le_rfl⟩).trans_le (min_le_right _ _)
        calc ‖φ T - Y_r‖ = ‖(φ T - Y₁ T) + (Y₁ T - Y_r)‖ := by congr 1; abel
          _ ≤ ‖φ T - Y₁ T‖ + ‖Y₁ T - Y_r‖ := norm_add_le _ _
          _ < δ₀ / 2 + δ₀ / 2 := add_lt_add h1 hYT_close
          _ = δ₀ := add_halves δ₀
      obtain ⟨W_attr, hW0, hW_ball, hW_deriv, _⟩ := hball_attr (Z₁ T) hZT_mem
      let W : ℝ → ℂ × ℂ := fun s ↦ Z₁ (s + T)
      have hW_Icc : ∀ s ∈ Icc 0 (τ - T), HasDerivWithinAt W (avgResField P Ae (W s))
          (Icc 0 (τ - T)) s := fun s hs ↦ by
        have hmaps : MapsTo (fun u : ℝ ↦ u + T) (Icc 0 (τ - T)) (Ici 0) :=
          fun u hu ↦ add_nonneg hu.1 hT
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ u + T) 1 (Icc 0 (τ - T)) s :=
          ((hasDerivAt_id s).add_const T).hasDerivWithinAt
        exact ((hZ₁_deriv (s + T) (add_nonneg hs.1 hT)).scomp s hlin hmaps).congr_deriv
          (by simp [W])
      have hWa_Icc : ∀ s ∈ Icc 0 (τ - T), HasDerivWithinAt W_attr (avgResField P Ae (W_attr s))
          (Icc 0 (τ - T)) s := fun s hs ↦ (hW_deriv s hs.1).mono Icc_subset_Ici_self
      have heq_W := avgResField_sol_unique_on_Icc P Ae (sub_nonneg.2 hτT.le)
        (by dsimp [W]; rw [zero_add, hW0]) hW_Icc hWa_Icc (τ - T) ⟨sub_nonneg.2 hτT.le, le_rfl⟩
      have hZτ_eq : Z₁ τ = W_attr (τ - T) := by
        dsimp [W] at heq_W; rwa [sub_add_cancel] at heq_W
      have hb := hW_ball (τ - T) (sub_nonneg.2 hτT.le)
      rw [mem_ball, dist_eq_norm] at hb
      rw [mem_closedBall_zero_iff, hZτ_eq]
      have h2 : ‖Y_r‖ + 1 ≤ max (max R₁ 0) (‖Y_r‖ + 1) := le_max_right _ _
      calc ‖W_attr (τ - T)‖ = ‖Y_r + (W_attr (τ - T) - Y_r)‖ := by congr 1; abel
        _ ≤ ‖Y_r‖ + ‖W_attr (τ - T) - Y_r‖ := norm_add_le _ _
        _ ≤ R_cut := by dsimp [R_cut]; linarith
  choose! η hη R_loc hR_loc hZ_spec using hloc
  obtain ⟨s, hcov⟩ :=
    hK.elim_finite_subcover (fun y : K ↦ ball (y : ℂ × ℂ) (η y)) (fun _ ↦ isOpen_ball)
      (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hη y hy)⟩)
  let B : ℝ := ∑ y ∈ s, R_loc (y : ℂ × ℂ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun y _ ↦ hR_loc (y : ℂ × ℂ) y.prop
  refine ⟨B, hB, fun Z₀ hZ₀K ↦ ?_⟩
  obtain ⟨y, hy_mem, hZ₀_ball⟩ := mem_iUnion₂.1 (hcov hZ₀K)
  obtain ⟨Z₁, hZ₁0, hZ₁_bd, hZ₁_deriv, hZ₁_lim⟩ :=
    hZ_spec (y : ℂ × ℂ) y.prop Z₀ hZ₀K hZ₀_ball
  have hle_B : R_loc (y : ℂ × ℂ) ≤ B :=
    Finset.single_le_sum (f := fun z : K ↦ R_loc (z : ℂ × ℂ))
      (fun z _ ↦ hR_loc (z : ℂ × ℂ) z.prop) hy_mem
  exact ⟨Z₁, hZ₁0, fun τ hτ ↦ closedBall_subset_closedBall hle_B (hZ₁_bd τ hτ),
    hZ₁_deriv, hZ₁_lim⟩

end Papers.arxiv_2603_17888
