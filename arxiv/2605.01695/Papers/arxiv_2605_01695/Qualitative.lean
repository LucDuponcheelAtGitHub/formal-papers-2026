/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
  Title: Relaxation dynamics of the Inertial Winfree model
  Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
  Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To (CC BY 4.0)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
  Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
  Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs

import Papers.arxiv_2605_01695.QualitativeFirstOrder
import Papers.arxiv_2605_01695.Tikhonov
import Papers.arxiv_2605_01695.Pathwise

/-!
# Qualitative Zero-Inertia Synchronization

Formalizes Section 5 and Theorem 1.3 of Moreno-Earle, Ryoo,
and To, *Relaxation dynamics of the Inertial Winfree model* (`arXiv:2605.01695v1`), combining
first-order Winfree synchronization (`QualitativeFirstOrder`), quantitative Tikhonov approximation
(`Tikhonov`), partial oscillator death (`Pathwise`), and Łojasiewicz convergence (`Lojasiewicz`).
-/

open Filter Topology

namespace Papers.arxiv_2605_01695

public section

/-! ### 3. Qualitative Zero-Inertia Synchronization (Theorem 1.3) -/

/-- **Qualitative zero-inertia synchronization (unit-$\varepsilon$ helper)**: given $M_0 < \pi$
and $\varepsilon \in (0, 1)$, there exist positive constants $a, b, c > 0$ depending only on $M_0$
and $\varepsilon$ (uniform in $N$ and $\Theta^0$) such that whenever $N > 0$,
$\|\Theta^0\|_\infty \le M_0$, $\|\mathcal{V}\|_\infty / \kappa < a$, $m\kappa < b$, and
$\|\Omega^0\|_\infty / \kappa < c$, any solution $\Theta(t)$ of the inertial Winfree system
exhibits oscillator death and satisfies $\lim_{t \to \infty} R(t) > 2 - \varepsilon$. -/
private theorem qualitative_zero_inertia_sync_unit {M₀ ε : ℝ} (hM₀ : M₀ < Real.pi)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      ∀ {N : ℕ}, 0 < N →
        ∀ {θ₀ ν ω₀ : Fin N → ℝ} {κ m : ℝ} {θ : ℝ → Fin N → ℝ},
          ‖θ₀‖ ≤ M₀ →
          0 < κ → 0 < m →
          IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
          ‖ν‖ / κ < a →
          m * κ < b →
          ‖ω₀‖ / κ < c →
          HasOscillatorDeath θ ∧
          ∃ RInf : ℝ, Tendsto (fun t ↦ orderParam (θ t)) atTop (𝓝 RInf) ∧ 2 - ε < RInf := by
  -- Pick `δ > 0` small enough so `2 * δ < π / 2` and `1 - ε / 4 < cos (2 * δ)`
  have hcos_at0 : ContinuousAt (fun s : ℝ ↦ Real.cos (2 * s)) 0 := by fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cos⟩ := Metric.eventually_nhds_iff.mp
    (hcos_at0.eventually (Ioi_mem_nhds (by simp; linarith [hε.1] : 1 - ε / 4 < Real.cos (2 * 0))))
  let δ : ℝ := min (δ₁ / 2) (Real.pi / 8)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨α, αInf, hα_Ioo, hM₀_lt_α, hαInf_Ioo, hα_eq, hαInf_lt_δ⟩ :=
    exists_alpha_with_small_alphaInf hM₀ hδ_pos
  have h2αInf_pos : 0 < 2 * αInf := by linarith [hαInf_Ioo.1]
  have h2αInf_lt_pi2 : 2 * αInf < Real.pi / 2 := by
    have : δ ≤ Real.pi / 8 := min_le_right _ _
    linarith [Real.pi_pos]
  have hcos_2αInf : 1 - ε / 4 < Real.cos (2 * αInf) := by
    have hdist : dist αInf 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hαInf_Ioo.1]
      have : δ ≤ δ₁ / 2 := min_le_left _ _
      linarith
    exact hδ₁_cos hdist
  have hsin_2αInf_pos : 0 < Real.sin (2 * αInf) :=
    Real.sin_pos_of_pos_of_lt_pi h2αInf_pos (h2αInf_lt_pi2.trans (by linarith [Real.pi_pos]))
  let U : ℝ := winfreeUnimodal α
  have hU_pos : 0 < U :=
    winfreeUnimodal_pos_of_mem_Ioo
      ⟨(by positivity : (0 : ℝ) < Real.pi / 3).trans hα_Ioo.1, hα_Ioo.2⟩
  let T_star : ℝ := 2 * Real.pi / U
  have hTstar_pos : 0 < T_star := by positivity
  let ρ : ℝ := 2 - ε / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hε.2]
  let denom_pod : ℝ := ρ * (1 - Real.exp (-1))
  have h1m_exp1_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hdenom_pos : 0 < denom_pod := by positivity
  let c : ℝ := (Real.sin (2 * αInf) * denom_pod) / 4
  have hc_pos : 0 < c := by positivity
  let a : ℝ := min (U / 2) ((Real.sin (2 * αInf) * denom_pod) / 4)
  have ha_pos : 0 < a := by positivity
  -- Choose `b > 0` small for `T ≥ m`, Tikhonov phase `< αInf`, and POD bound `≤ sin (2 * αInf)`
  let b₁ : ℝ := T_star
  let b₂ : ℝ := αInf / ((a + c + 2) * Real.exp (4 * T_star))
  let b₃ : ℝ := (Real.sin (2 * αInf) * denom_pod / 4) / (c * Real.exp (-1) + a + 2)
  let b : ℝ := min (min b₁ b₂) b₃
  have hb_pos : 0 < b := by
    have hb1 : 0 < b₁ := hTstar_pos
    have hb2 : 0 < b₂ := div_pos hαInf_Ioo.1 (by positivity)
    have hb3 : 0 < b₃ := by dsimp [b₃]; positivity
    positivity
  refine ⟨a, b, c, ha_pos, hb_pos, hc_pos, ?_⟩
  intro N hN θ₀ ν ω₀ κ m θ hθ₀ hκ hm hθ hν_lt_a hmk_lt_b hω_lt_c
  have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  -- Step 1: First-order synchronization at `T := T_star / κ`
  let θ_fo := firstOrderWinfreeSol ν hκ.le θ₀
  have hsol_fo : IsFirstOrderWinfreeSol ν κ θ₀ θ_fo :=
    isFirstOrderWinfreeSol_firstOrderWinfreeSol ν hκ.le θ₀
  have hν_lt_U : ‖ν‖ / κ < U := hν_lt_a.trans_le ((min_le_left _ _).trans (by linarith [hU_pos]))
  have hinit_α : ∀ i : Fin N, θ₀ i ∈ Set.Icc (-α) α := fun i ↦ by
    have h0 := norm_le_pi_norm θ₀ i
    rw [Real.norm_eq_abs] at h0
    have hi : |θ₀ i| < α := (h0.trans hθ₀).trans_lt hM₀_lt_α
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le⟩
  obtain ⟨_, _, hpart3⟩ := ha_park_ryoo_first_order_sync hN hα_Ioo hαInf_Ioo hα_eq hκ hν_lt_U
  obtain ⟨T_fo, _, hTfo_le, _, hTfo_in, _⟩ := hpart3 hsol_fo hinit_α
  let T : ℝ := T_star / κ
  have hT_pos : 0 < T := by positivity
  have hTfo_le_T : T_fo ≤ T := by
    have hν_U2 : ‖ν‖ < κ * (U / 2) := by
      have h := (div_lt_iff₀ hκ).mp (hν_lt_a.trans_le (min_le_left _ _))
      linarith
    have hsub_ge : κ * U / 2 ≤ κ * U - ‖ν‖ := by linarith
    have h1 : Real.pi / (κ * U - ‖ν‖) ≤ Real.pi / (κ * U / 2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsub_ge
    have h2 : Real.pi / (κ * U / 2) = T := by
      dsimp [T, T_star]; field_simp [hκ.ne', hU_pos.ne']
    linarith
  have hfo_T_Ioo : ∀ i : Fin N, θ_fo T i ∈ Set.Ioo (-αInf) αInf :=
    hTfo_in T hTfo_le_T
  have hm_le_T : m ≤ T := by
    have hmk_le_Tstar : m * κ ≤ T_star :=
      hmk_lt_b.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hκ]
    exact hmk_le_Tstar
  -- Step 2: Tikhonov phase bound at `T` gives `θ T ∈ (-2 * αInf, 2 * αInf)^N`
  have htik := tikhonov_phase_bound hκ hm hθ hsol_fo hT_pos.le
  have hω_sub_ν : ‖ω₀ - ν‖ ≤ (c + a) * κ := by
    have h1 : ‖ω₀‖ ≤ c * κ := ((div_lt_iff₀ hκ).mp hω_lt_c).le
    have h2 : ‖ν‖ ≤ a * κ := ((div_lt_iff₀ hκ).mp hν_lt_a).le
    calc ‖ω₀ - ν‖ ≤ ‖ω₀‖ + ‖ν‖ := norm_sub_le _ _
      _ ≤ (c + a) * κ := by linarith
  have h4κT : 4 * κ * T = 4 * T_star := by
    dsimp [T]; field_simp [hκ.ne']
  have htik_lt : m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T) < αInf := by
    have h1 : m * (‖ω₀ - ν‖ + 2 * κ) ≤ (m * κ) * (a + c + 2) := by
      have : ‖ω₀ - ν‖ + 2 * κ ≤ (a + c + 2) * κ := by linarith
      calc m * (‖ω₀ - ν‖ + 2 * κ) ≤ m * ((a + c + 2) * κ) :=
            mul_le_mul_of_nonneg_left this hm.le
        _ = (m * κ) * (a + c + 2) := by ring
    have hmk_b2 : m * κ < b₂ := hmk_lt_b.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T)
        ≤ ((m * κ) * (a + c + 2)) * Real.exp (4 * T_star) := by
          rw [h4κT]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ < (b₂ * (a + c + 2)) * Real.exp (4 * T_star) := by
          have : 0 < (a + c + 2) * Real.exp (4 * T_star) := by positivity
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hmk_b2 (by positivity))
            (Real.exp_pos _)
      _ = αInf := by
          dsimp [b₂]
          field_simp [(by positivity : (a + c + 2) * Real.exp (4 * T_star) ≠ 0)]
  have hθT_abs : ∀ i : Fin N, |θ T i| < 2 * αInf := by
    intro i
    have h0 := norm_le_pi_norm (θ T - θ_fo T) i
    rw [Real.norm_eq_abs] at h0
    have hd : |θ T i - θ_fo T i| < αInf := h0.trans_lt (htik.trans htik_lt)
    have hfo_i : |θ_fo T i| < αInf := abs_lt.mpr (hfo_T_Ioo i)
    have htri : |θ T i| ≤ |θ T i - θ_fo T i| + |θ_fo T i| := by
      calc |θ T i| = |(θ T i - θ_fo T i) + θ_fo T i| := by ring_nf
        _ ≤ |θ T i - θ_fo T i| + |θ_fo T i| := abs_add_le _ _
    linarith
  -- Step 3: Partial oscillator death criterion (Proposition 4.3)
  -- at `t₀ = T`, `η = 1`, `ρ = 2 - ε / 2`
  let x : ℝ := Real.cos (2 * αInf)
  have hx_pos : 0 < x := by dsimp [x]; linarith [hε.2]
  have hx_lt1 : x < 1 := by
    dsimp [x]
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (h2αInf_lt_pi2.le.trans (by linarith [Real.pi_pos])) h2αInf_pos
  have hx_lo : -1 < x := by linarith
  have hcos_T : ∀ i : Fin N, x < Real.cos (θ T i) := by
    intro i
    rw [← Real.cos_abs (θ T i)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (h2αInf_lt_pi2.le.trans (by linarith [Real.pi_pos])) (hθT_abs i)
  have hinit_sum : 2 * ρ / (1 + |x|) <
      (1 / (N : ℝ)) * ∑ i ∈ (Finset.univ : Finset (Fin N)), (1 + Real.cos (θ T i)) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_gt : (N : ℝ) * (1 + x) < ∑ i : Fin N, (1 + Real.cos (θ T i)) := by
      calc (N : ℝ) * (1 + x) = ∑ _i : Fin N, (1 + x) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
        _ < ∑ i : Fin N, (1 + Real.cos (θ T i)) :=
            Finset.sum_lt_sum_of_nonempty hfin_ne fun i _ ↦ by linarith [hcos_T i]
    have havg_gt : 1 + x < (1 / (N : ℝ)) * ∑ i ∈ Finset.univ, (1 + Real.cos (θ T i)) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hN_pos]
      linarith
    have hquad : 2 * ρ / (1 + |x|) < 1 + x := by
      rw [abs_of_pos hx_pos, div_lt_iff₀ (by linarith)]
      have h1x : 2 - ε / 4 < 1 + x := by dsimp [x]; linarith
      have hsq1 : (2 - ε / 4) ^ 2 ≤ (1 + x) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hε.2]) h1x.le 2
      have hsq2 : 2 * ρ < (2 - ε / 4) ^ 2 := by
        dsimp [ρ]
        have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
        linarith [show (2 - ε / 4) ^ 2 = 4 - ε + ε ^ 2 / 16 by ring]
      have hsq_eq : (1 + x) * (1 + x) = (1 + x) ^ 2 := by ring
      linarith
    linarith
  have hpod_bd : PartialTrappingBound ν κ m ω₀ Finset.univ 1 ρ x := by
    rw [PartialTrappingBound_def, partialFieldBound_def]
    simp only [Finset.card_univ, Fintype.card_fin, sub_self, zero_div, add_zero,
      max_self, mul_one, subsetSupNorm_univ]
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [div_self hN_ne, one_mul]
    have h1x2 : 1 - x ^ 2 = Real.sin (2 * αInf) ^ 2 := by
      dsimp [x]; linarith [Real.sin_sq (2 * αInf)]
    rw [h1x2]
    have hMF : fieldBound ν κ ≤ ‖ν‖ + 2 * κ := le_rfl
    have hnum_le :
        (‖ω₀‖ * Real.exp (-1) + ‖ν‖ + 2 * κ * (m * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ))) /
          (κ * ρ * (1 - Real.exp (-1))) ≤ Real.sin (2 * αInf) := by
      have hω_le : ‖ω₀‖ ≤ c * κ := ((div_lt_iff₀ hκ).mp hω_lt_c).le
      have hν_le : ‖ν‖ ≤ a * κ := ((div_lt_iff₀ hκ).mp hν_lt_a).le
      have hmk_le : m * κ ≤ b₃ := hmk_lt_b.le.trans (min_le_right _ _)
      have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      have hnum1 : ‖ω₀‖ * Real.exp (-1) + ‖ν‖ +
          2 * κ * (m * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ)) ≤
          κ * (c * Real.exp (-1) + a + 2 * b₃ * (c * Real.exp (-1) + a + 2)) := by
        have hstep : 2 * κ * (m * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ)) =
            2 * (m * κ) * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ) := by ring
        rw [hstep]
        have hinner : ‖ω₀‖ * Real.exp (-1) + fieldBound ν κ ≤ (c * Real.exp (-1) + a + 2) * κ := by
          have : ‖ω₀‖ * Real.exp (-1) ≤ (c * κ) * Real.exp (-1) :=
            mul_le_mul_of_nonneg_right hω_le hexp_nn
          linarith
        have hprod : 2 * (m * κ) * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ) ≤
            2 * b₃ * ((c * Real.exp (-1) + a + 2) * κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmk_le zero_le_two) hinner
            (by have := fieldBound_nonneg ν hκ.le; positivity) (by positivity)
        have h1 : ‖ω₀‖ * Real.exp (-1) ≤ (c * κ) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right hω_le hexp_nn
        linarith
      have hden_eq : κ * ρ * (1 - Real.exp (-1)) = κ * denom_pod := by
        dsimp [denom_pod]; ring
      rw [hden_eq]
      calc (‖ω₀‖ * Real.exp (-1) + ‖ν‖ + 2 * κ * (m * (‖ω₀‖ * Real.exp (-1) + fieldBound ν κ))) /
              (κ * denom_pod)
          ≤ (κ * (c * Real.exp (-1) + a + 2 * b₃ * (c * Real.exp (-1) + a + 2))) /
              (κ * denom_pod) :=
            div_le_div_of_nonneg_right hnum1 (by positivity)
        _ = (c * Real.exp (-1) + a + 2 * b₃ * (c * Real.exp (-1) + a + 2)) / denom_pod :=
            mul_div_mul_left _ _ hκ.ne'
        _ ≤ Real.sin (2 * αInf) := by
            rw [div_le_iff₀ hdenom_pos]
            have ha_le : a ≤ (Real.sin (2 * αInf) * denom_pod) / 4 := min_le_right _ _
            have hce_le : c * Real.exp (-1) ≤ (Real.sin (2 * αInf) * denom_pod) / 4 := by
              have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
              dsimp [c]
              exact (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)).trans_eq (mul_one _)
            have h2 : 2 * b₃ * (c * Real.exp (-1) + a + 2) =
                (Real.sin (2 * αInf) * denom_pod) / 2 := by
              dsimp [b₃]
              field_simp [(by positivity : c * Real.exp (-1) + a + 2 ≠ 0)]
              ring
            linarith [hsin_2αInf_pos, hdenom_pos]
    exact pow_le_pow_left₀ (by
      have := norm_nonneg ω₀; have := norm_nonneg ν; have := fieldBound_nonneg ν hκ.le; positivity)
      hnum_le 2
  obtain ⟨hR_ge, _, _, _⟩ := partial_oscillator_death hN hκ hm hθ zero_lt_one
    (by rw [one_mul]; exact hm_le_T) hρ_pos hx_lo hx_lt1 (Finset.subset_univ Finset.univ)
    hpod_bd (fun i _ ↦ (hcos_T i).le) hinit_sum
  -- Uniform boundedness of `θ` on `[0, ∞)` from `[0, T]` compactness + `[T, ∞)` trapping
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hTm_pos : 0 < T / m := by positivity
  have hTm_mul : (T / m) * m = T := div_mul_cancel₀ T hm.ne'
  have h1_le_Tm : 1 ≤ T / m := (one_le_div hm).mpr hm_le_T
  have hR_top : ∀ t ∈ trappingInterval (T / m) m ⊤, ρ ≤ partialOrderParam Finset.univ (θ t) := by
    intro t ht
    rw [trappingInterval_def, hTm_mul] at ht
    exact hR_ge t ht.1
  obtain ⟨_, _, hdisp_4pi⟩ := partial_trapping hN hκ hm hθ hTm_pos hρ_pos
    (WithTop.coe_lt_top _) hR_top hx_lo hx_lt1
    (hpod_bd.mono_eta hN hκ hm zero_lt_one h1_le_Tm hρ_pos)
  have hcoord_bdd : ∀ i : Fin N, ∃ M_i : ℝ, ∀ t ≥ 0, |θ t i| ≤ M_i := by
    intro i
    have hcomp_Icc : IsCompact ((fun t ↦ |θ t i|) '' Set.Icc (0 : ℝ) T) :=
      isCompact_Icc.image_of_continuousOn
        ((continuous_abs.comp ((continuous_apply i).comp hθ_cont)).continuousOn)
    obtain ⟨M₀, hM₀⟩ := hcomp_Icc.bddAbove
    refine ⟨max M₀ (|θ T i| + 4 * Real.pi), fun t ht ↦ ?_⟩
    rcases le_or_gt t T with hle | hgt
    · exact (hM₀ ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have hT_mem : T ∈ trappingInterval (T / m) m ⊤ := by
        rw [trappingInterval_def]; simp [hTm_mul]
      have ht_mem : t ∈ trappingInterval (T / m) m ⊤ := by
        rw [trappingInterval_def]; simp [hTm_mul, hgt.le]
      have hd := hdisp_4pi i (Finset.mem_univ i) T hT_mem t ht_mem
      have habs_le : |θ t i| ≤ |θ T i| + 4 * Real.pi := by
        have htri : |θ t i| ≤ |θ T i| + |θ t i - θ T i| := by
          calc |θ t i| = |θ T i + (θ t i - θ T i)| := by ring_nf
            _ ≤ |θ T i| + |θ t i - θ T i| := abs_add_le _ _
        linarith
      exact habs_le.trans (le_max_right _ _)
  choose M_coord hM_coord using hcoord_bdd
  let M_tot : ℝ := (Finset.univ : Finset (Fin N)).sup' hfin_ne M_coord
  have hM_tot_nn : 0 ≤ M_tot := by
    obtain ⟨i₀, _⟩ := hfin_ne
    exact (abs_nonneg (θ 0 i₀)).trans
      ((hM_coord i₀ 0 le_rfl).trans (Finset.le_sup' M_coord (Finset.mem_univ i₀)))
  have hθ_bdd : ∃ B : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ B := by
    refine ⟨M_tot, fun t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg hM_tot_nn]
    intro i
    rw [Real.norm_eq_abs]
    exact (hM_coord i t ht).trans (Finset.le_sup' M_coord (Finset.mem_univ i))
  obtain ⟨θInf, _, hθ_to_θInf, hv_lim, _⟩ :=
    inertial_winfree_lojasiewicz_convergence hN hκ.le hm hθ hθ_bdd
  have hdeath : HasOscillatorDeath θ := by
    refine ⟨θInf, fun i ↦ ?_⟩
    refine ⟨((continuous_apply i).continuousAt.tendsto).comp hθ_to_θInf, ?_⟩
    simpa [Function.comp_def] using ((continuous_apply i).continuousAt.tendsto).comp hv_lim
  have hR_cont : Continuous (orderParam (N := N)) := by
    rw [funext orderParam_def]; fun_prop
  have hR_lim : Tendsto (fun t ↦ orderParam (θ t)) atTop (𝓝 (orderParam θInf)) :=
    (hR_cont.tendsto θInf).comp hθ_to_θInf
  have hRInf_ge : ρ ≤ orderParam θInf :=
    ge_of_tendsto hR_lim (eventually_atTop.mpr ⟨T, fun t ht ↦ by
      simpa [partialOrderParam_univ] using hR_ge t ht⟩)
  refine ⟨hdeath, orderParam θInf, hR_lim, ?_⟩
  dsimp [ρ] at hRInf_ge
  linarith [hε.1]

/-- **Qualitative zero-inertia synchronization**: given a phase bound $M_0 < \pi$ and
$\varepsilon > 0$, there exist positive constants $a, b, c > 0$ depending only on $M_0$ and
$\varepsilon$ (uniform in the system size $N$ and initial phase configuration $\Theta^0$ with
$\|\Theta^0\|_\infty \le M_0$) such that whenever $N > 0$, $\|\Theta^0\|_\infty \le M_0$,
$\|\mathcal{V}\|_\infty / \kappa < a$, $m\kappa < b$, and $\|\Omega^0\|_\infty / \kappa < c$,
any solution $\Theta(t)$ of the inertial Winfree system exhibits oscillator death and satisfies
$\lim_{t \to \infty} R(t) > 2 - \varepsilon$. -/
theorem qualitative_zero_inertia_sync {M₀ ε : ℝ} (hM₀ : M₀ < Real.pi) (hε : 0 < ε) :
    ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      ∀ {N : ℕ}, 0 < N →
        ∀ {θ₀ ν ω₀ : Fin N → ℝ} {κ m : ℝ} {θ : ℝ → Fin N → ℝ},
          ‖θ₀‖ ≤ M₀ →
          0 < κ → 0 < m →
          IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
          ‖ν‖ / κ < a →
          m * κ < b →
          ‖ω₀‖ / κ < c →
          HasOscillatorDeath θ ∧
          ∃ RInf : ℝ, Tendsto (fun t ↦ orderParam (θ t)) atTop (𝓝 RInf) ∧ 2 - ε < RInf := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨a, b, c, ha, hb, hc, hmain⟩ :=
    qualitative_zero_inertia_sync_unit hM₀ ⟨hε'_pos, hε'_lt1⟩
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  intro N hN θ₀ ν ω₀ κ m θ hθ₀ hκ hm hθ hν hmk hω
  obtain ⟨hdeath, RInf, hR_lim, hR_gt⟩ := hmain hN hθ₀ hκ hm hθ hν hmk hω
  have hε'_le : ε' ≤ ε := min_le_left _ _
  exact ⟨hdeath, RInf, hR_lim, by linarith⟩

/-- Specialization of `qualitative_zero_inertia_sync` to $M_0 = \|\Theta^0\|_\infty$ for a
given configuration $\Theta^0 \in (-\pi, \pi)^N$: the resulting thresholds $a, b, c > 0$ depend
only on $\|\Theta^0\|_\infty$ and $\varepsilon$, applying uniformly across all $N' > 0$ and
$\widetilde{\Theta}^0 \in \mathbb{R}^{N'}$ with $\|\widetilde{\Theta}^0\|_\infty \le
\|\Theta^0\|_\infty$. -/
theorem qualitative_zero_inertia_sync_of_mem_Ioo {N : ℕ} {θ₀ : Fin N → ℝ}
    (hθ₀ : ∀ i : Fin N, θ₀ i ∈ Set.Ioo (-Real.pi) Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      ∀ {N' : ℕ}, 0 < N' →
        ∀ {θ₀' ν ω₀ : Fin N' → ℝ} {κ m : ℝ} {θ : ℝ → Fin N' → ℝ},
          ‖θ₀'‖ ≤ ‖θ₀‖ →
          0 < κ → 0 < m →
          IsInertialWinfreeSol ν κ m θ₀' ω₀ θ →
          ‖ν‖ / κ < a →
          m * κ < b →
          ‖ω₀‖ / κ < c →
          HasOscillatorDeath θ ∧
          ∃ RInf : ℝ, Tendsto (fun t ↦ orderParam (θ t)) atTop (𝓝 RInf) ∧ 2 - ε < RInf := by
  have hnorm_lt : ‖θ₀‖ < Real.pi := by
    rw [pi_norm_lt_iff Real.pi_pos]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr (hθ₀ i)
  exact qualitative_zero_inertia_sync hnorm_lt hε

end

end Papers.arxiv_2605_01695
