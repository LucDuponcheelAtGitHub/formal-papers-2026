module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02568.CriticalLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Existence of Travelling-Wave Solutions (`c ≥ \bar c`)

Assembles Schauder's fixed-point theorem (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`)
for `c > \bar c` and the normalized Fang–Zhao limiting argument (`CriticalLimit` + `Vanishing`)
for `c = \bar c` to prove the main travelling-wave existence theorem for `\eqref{ODE_B}` and
`\eqref{eqn:immune}`, together with a concrete intended-domain witness.

## Main declarations

* `exists_travellingWaveOde_of_gt`: existence, `I ≤ B`, boundedness, `(-∞)` limit, and
  nontriviality for supercritical speeds `c > \bar c` (`main.tex:2038`, Step 1).
* `exists_travellingWaveOde_of_eq`: normalized Fang–Zhao limiting solution at the critical speed
  `c = \bar c` (`main.tex:2040-2225`, Steps 2–5).
* `exists_travellingWaveOde`: combined existence in `(B, I, V)` variables for `c ≥ \bar c`
  (`main.tex:2032-2034`).
* `mainTheorem`: main travelling-wave existence theorem for `\eqref{eqn:immune}` in `(C, I, V)`
  variables (`main.tex:916-917`).
* `mainTheorem_witness`: concrete non-vacuity check at `(D, a, γ, θ) = (1, 1, 1, 2)` for both
  critical and supercritical speeds.

## Source correspondence

* `main.tex:916-917`: Theorem `\label{mainTHeorem}` in `(C, I, V)` variables.
* `main.tex:2032-2227`: Theorem at `c ≥ \bar c` in `(B, I, V)` variables.

## Formalization notes

* `main.tex:2040-2225` (Step 2–5 at `c = \bar c`) omits normalizing spatial translations before
  extracting the limiting wave and claims `B(\xi_n) \to 0` without ruling out collapse;
  `exists_travellingWaveOde_of_eq` normalizes `B_n(\xi_n) = (1 - a \gamma / \theta) / 2` and rules
  out both collapse and non-vanishing tails as `\xi \to -\infty` via `eq_zero_of_bounded_ode_of_le`
  and `nontrivial_IV_of_normalized_ode`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2601_02568

private lemma deriv2_differentiable_of_contDiff2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  have hd1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv u) := by
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u at hu
    exact (contDiff_succ_iff_deriv.mp hu).2.2.differentiable (by simp)
  exact ⟨hd1, hd2⟩

private lemma isTravellingWaveOde_shift {D a γ θ c : ℝ} {B I V : ℝ → ℝ}
    (hode : IsTravellingWaveOde D a γ θ c B I V) (s : ℝ) :
    IsTravellingWaveOde D a γ θ c
      (fun ξ ↦ B (ξ + s)) (fun ξ ↦ I (ξ + s)) (fun ξ ↦ V (ξ + s)) := by
  have shift_ops : ∀ {u : ℝ → ℝ}, ContDiff ℝ 2 u →
      ContDiff ℝ 2 (fun ξ ↦ u (ξ + s)) ∧
      (∀ ξ : ℝ, deriv (fun x ↦ u (x + s)) ξ = deriv u (ξ + s)) ∧
      (∀ ξ : ℝ, deriv (deriv (fun x ↦ u (x + s))) ξ = deriv (deriv u) (ξ + s)) := by
    intro u hu
    obtain ⟨hd1, hd2⟩ := deriv2_differentiable_of_contDiff2 hu
    have hcd : ContDiff ℝ 2 (fun ξ ↦ u (ξ + s)) :=
      hu.comp (contDiff_id.add contDiff_const)
    have hd_fn : ∀ x : ℝ, deriv (fun y ↦ u (y + s)) x = deriv u (x + s) := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + s) 1 x := by
        simpa using (hasDerivAt_id x).add_const s
      have hc : HasDerivAt (fun y ↦ u (y + s)) (deriv u (x + s) * 1) x := by
        simpa [Function.comp_def] using (hd1 (x + s)).hasDerivAt.comp x hlin
      simpa using hc.deriv
    have hd2_fn : ∀ x : ℝ, deriv (deriv (fun y ↦ u (y + s))) x = deriv (deriv u) (x + s) :=
      fun x ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ y + s) 1 x := by
          simpa using (hasDerivAt_id x).add_const s
        have hc : HasDerivAt (fun y ↦ deriv u (y + s)) (deriv (deriv u) (x + s) * 1) x := by
          simpa [Function.comp_def] using (hd2 (x + s)).hasDerivAt.comp x hlin
        have heq : deriv (fun y ↦ u (y + s)) = fun y ↦ deriv u (y + s) := funext hd_fn
        rw [heq]
        simpa using hc.deriv
    exact ⟨hcd, hd_fn, hd2_fn⟩
  rw [isTravellingWaveOde_def] at hode ⊢
  obtain ⟨hBcd, hIcd, hVcd, heq⟩ := hode
  obtain ⟨hB', hdB1, hdB2⟩ := shift_ops hBcd
  obtain ⟨hI', hdI1, hdI2⟩ := shift_ops hIcd
  obtain ⟨hV', hdV1, hdV2⟩ := shift_ops hVcd
  refine ⟨hB', hI', hV', fun ξ ↦ ?_⟩
  rw [hdB1, hdB2, hdI1, hdI2, hdV1, hdV2]
  exact heq (ξ + s)

private lemma tendsto_exp_mul_atBot {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (ρ * ξ)) atBot (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
  refine eventually_atBot.mpr ⟨b / ρ, fun ξ hξ ↦ ?_⟩
  calc
    ρ * ξ ≤ ρ * (b / ρ) := mul_le_mul_of_nonneg_left hξ hρ.le
    _ = b := mul_div_cancel₀ b hρ.ne'

/-- Supercritical travelling-wave existence (`c > \bar c`, `main.tex:2038` Step 1): Schauder's
fixed-point theorem on `Γ̃` yields a bounded `C²` solution `(B, I, V)` of `\eqref{ODE_B}` with
`I ≤ B`, `(B, I, V)(-∞) = (0, 0, 0)`, and strict positivity in every component. -/
theorem exists_travellingWaveOde_of_gt {D a γ θ c : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hc : admissibleSpeedBar D a γ θ < c) :
    ∃ B I V : ℝ → ℝ,
      IsTravellingWaveOde D a γ θ c B I V ∧
      (∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, I ξ ≤ B ξ) ∧
      Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) ∧
      (∃ ξ : ℝ, 0 < B ξ) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := by
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  obtain ⟨ρ, hρ, hceq, hgt⟩ := exists_rho_eps_of_gt_admissibleSpeedBar hD ha hγ hθ hc
  subst hceq
  set ε : ℝ := min ((admissibleRhoBar D a γ θ - ρ) / 2) (ρ / 2)
  have hε : ε ∈ Ioo 0 (min (admissibleRhoBar D a γ θ - ρ) ρ) :=
    ⟨lt_min (half_pos (sub_pos.mpr hρ.2)) (half_pos hρ.1),
      lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hρ.2)))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ.1))⟩
  have hε_adm : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ) :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ := (hgt ε hε_adm).2
  obtain ⟨κ, hκ0, hκ1, hκ_A2, hκ_θγ, hR_bound⟩ :=
    exists_tight_kappa hD ha hγ hθ hρ hε hc_lt
  set α : ℝ := alphaMin a γ θ
  have hα_pos : 0 < α := alphaMin_pos hγ hθ0
  have hαD : 0 < α / D := div_pos hα_pos hD
  set c := speedCurve D a γ θ ρ
  set r₁ := ODE.driftDecayRate (-c / D) (α / D)
  set r₃ := ODE.driftDecayRate (-c) α
  have hr_min : 0 < min r₁ r₃ := lt_min (ODE.driftDecayRate_pos hαD) (ODE.driftDecayRate_pos hα_pos)
  set μ : ℝ := min r₁ r₃ / 2
  have hμ : 0 < μ := half_pos hr_min
  have hμ1 : μ < r₁ := (half_lt_self hr_min).trans_le (min_le_left _ _)
  have hμ2 : μ < r₃ := (half_lt_self hr_min).trans_le (min_le_right _ _)
  obtain ⟨Φ, hΦ_mem, hΦ_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_ovtGammaTilde D a γ θ ρ ε κ μ)
    (convex_ovtGammaTilde D a γ θ ρ ε κ μ)
    (ovtGammaTilde_nonempty hD ha hγ hθ hρ hε_adm hκ0 hκ1 hκ_A2 hκ_θγ hμ.le)
    (continuousOn_ovtOp_ovtGammaTilde hD ha hγ hθ le_rfl hμ hμ1 hμ2)
    (mapsTo_ovtOp_ovtGammaTilde hD ha hγ hθ hρ hε hc_lt hκ0 hκ1 hκ_A2 hκ_θγ hR_bound le_rfl hμ.le)
    (isCompact_closure_ovtOp_image hD ha hγ hθ le_rfl hμ)
  rw [mem_ovtGammaTilde_iff] at hΦ_mem
  let B : ℝ → ℝ := fun ξ ↦ (Φ ξ).1
  let I : ℝ → ℝ := fun ξ ↦ (Φ ξ).2.1
  let V : ℝ → ℝ := fun ξ ↦ (Φ ξ).2.2
  have hBIV_bdd : ∀ ξ : ℝ,
      0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ := fun ξ ↦
    ovtGamma_bounds hΦ_mem.1 ξ
  have hbdd_norm : BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖) := by
    refine ⟨max 1 (θ / γ), ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := hBIV_bdd t
    change max ‖(Φ t).1‖ (max ‖(Φ t).2.1‖ ‖(Φ t).2.2‖) ≤ max 1 (θ / γ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hB0, abs_of_nonneg hI0, abs_of_nonneg hV0]
    exact max_le (hB1.trans (le_max_left _ _))
      (max_le (hI1.trans (le_max_left _ _)) (hV1.trans (le_max_right _ _)))
  have hB_cont : Continuous B := continuous_fst.comp Φ.continuous_toFun
  have hI_cont : Continuous I := continuous_fst.comp (continuous_snd.comp Φ.continuous_toFun)
  have hV_cont : Continuous V := continuous_snd.comp (continuous_snd.comp Φ.continuous_toFun)
  let h₁ : ℝ → ℝ := fun t ↦ ovtF1 α (B t) (I t) (V t) / D
  let h₂ : ℝ → ℝ := fun t ↦ ovtF2 a α (B t) (I t) (V t) / D
  let h₃ : ℝ → ℝ := fun t ↦ ovtF3 γ θ α (I t) (V t)
  have h1_cont : Continuous h₁ := by
    have heq : h₁ = fun t ↦ (α * B t + (-B t + B t ^ 2 - B t * I t -
        B t * V t + I t + V t)) / D := by
      ext t; dsimp only [h₁]; rw [ovtF1_def, ovtSmallF1_def]
    rw [heq]
    exact ((continuous_const.mul hB_cont).add (((((hB_cont.neg.add (hB_cont.pow 2)).sub
      (hB_cont.mul hI_cont)).sub (hB_cont.mul hV_cont)).add hI_cont).add hV_cont)).div_const D
  have h2_cont : Continuous h₂ := by
    have heq : h₂ = fun t ↦ (α * I t + (-a * I t + (1 - B t) * V t)) / D := by
      ext t; dsimp only [h₂]; rw [ovtF2_def, ovtSmallF2_def]
    rw [heq]
    exact ((continuous_const.mul hI_cont).add ((continuous_const.mul hI_cont).add
      ((continuous_const.sub hB_cont).mul hV_cont))).div_const D
  have h3_cont : Continuous h₃ := by
    have heq : h₃ = fun t ↦ α * V t + (θ * I t - γ * V t) := by
      ext t; dsimp only [h₃]; rw [ovtF3_def, ovtSmallF3_def]
    rw [heq]
    exact (continuous_const.mul hV_cont).add
      ((continuous_const.mul hI_cont).sub (continuous_const.mul hV_cont))
  set M_V : ℝ := θ / γ
  set K₁ : ℝ := ((|α| + 1) * 1 + 1 ^ 2 + 1 * 1 + 1 * M_V + 1 + M_V) / D
  set K₂ : ℝ := ((|α| + |a|) * 1 + (1 + 1) * M_V) / D
  set K₃ : ℝ := (|α| + |γ|) * M_V + |θ| * 1
  have hb_exp : ∀ t : ℝ, |h₁ t| ≤ K₁ * Real.exp (0 * |t|) ∧
      |h₂ t| ≤ K₂ * Real.exp (0 * |t|) ∧ |h₃ t| ≤ K₃ * Real.exp (0 * |t|) := fun t ↦ by
    have hb := ovtF_abs_bounds (a := a) (γ := γ) (θ := θ) (α := α) hD
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).1]; exact (hBIV_bdd z).2.1)
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).2.2.1]; exact (hBIV_bdd z).2.2.2.1)
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).2.2.2.2.1]; exact (hBIV_bdd z).2.2.2.2.2) t
    rw [zero_mul, Real.exp_zero, mul_one, mul_one, mul_one]
    exact hb
  have h1_bd : ∀ t : ℝ, |h₁ t| ≤ K₁ * Real.exp (0 * |t|) := fun t ↦ (hb_exp t).1
  have h2_bd : ∀ t : ℝ, |h₂ t| ≤ K₂ * Real.exp (0 * |t|) := fun t ↦ (hb_exp t).2.1
  have h3_bd : ∀ t : ℝ, |h₃ t| ≤ K₃ * Real.exp (0 * |t|) := fun t ↦ (hb_exp t).2.2
  have hres : ∀ ξ : ℝ, B ξ = ODE.driftResolvent (-c / D) (α / D) h₁ ξ ∧
      I ξ = ODE.driftResolvent (-c / D) (α / D) h₂ ξ ∧
      V ξ = ODE.driftResolvent (-c) α h₃ ξ := fun ξ ↦ by
    have heq_op : ovtOp a γ θ c α D μ hD hα_pos hμ.le Φ ξ = Φ ξ := by
      rw [hΦ_fix.eq]
    rw [ovtOp_apply_of_bdd hD hα_pos hμ.le hbdd_norm ξ] at heq_op
    have h1 := congr_arg Prod.fst heq_op
    have h2 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq_op
    have h3 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq_op
    exact ⟨h1.symm.trans (by rw [ovtOp1_def]),
      h2.symm.trans (by rw [ovtOp2_def]),
      h3.symm.trans (by rw [ovtOp3_def])⟩
  have hBeq : B = ODE.driftResolvent (-c / D) (α / D) h₁ := funext fun x ↦ (hres x).1
  have hIeq : I = ODE.driftResolvent (-c / D) (α / D) h₂ := funext fun x ↦ (hres x).2.1
  have hVeq : V = ODE.driftResolvent (-c) α h₃ := funext fun x ↦ (hres x).2.2
  have hode : IsTravellingWaveOde D a γ θ c B I V := by
    rw [isTravellingWaveOde_def]
    refine ⟨?_, ?_, ?_, fun ξ ↦ ?_⟩
    · rw [hBeq]
      exact ODE.contDiff_driftResolvent_of_abs_le_exp hαD (ODE.driftDecayRate_pos hαD)
        h1_cont h1_bd
    · rw [hIeq]
      exact ODE.contDiff_driftResolvent_of_abs_le_exp hαD (ODE.driftDecayRate_pos hαD)
        h2_cont h2_bd
    · rw [hVeq]
      exact ODE.contDiff_driftResolvent_of_abs_le_exp hα_pos (ODE.driftDecayRate_pos hα_pos)
        h3_cont h3_bd
    · have hode1 := ODE.ode_driftResolvent_of_abs_le_exp (v := -c / D) hαD
        (ODE.driftDecayRate_pos (v := -c / D) hαD) h1_cont h1_bd ξ
      have hode2 := ODE.ode_driftResolvent_of_abs_le_exp (v := -c / D) hαD
        (ODE.driftDecayRate_pos (v := -c / D) hαD) h2_cont h2_bd ξ
      have hode3 := ODE.ode_driftResolvent_of_abs_le_exp (v := -c) hα_pos
        (ODE.driftDecayRate_pos (v := -c) hα_pos) h3_cont h3_bd ξ
      rw [← hBeq] at hode1; rw [← hIeq] at hode2; rw [← hVeq] at hode3
      dsimp only [h₁] at hode1; dsimp only [h₂] at hode2; dsimp only [h₃] at hode3
      rw [ovtF1_def] at hode1; rw [ovtF2_def] at hode2; rw [ovtF3_def] at hode3
      refine ⟨?_, ?_, ?_⟩
      · have := congr_arg (· * D) hode1
        field_simp [hD.ne'] at this
        linarith
      · have := congr_arg (· * D) hode2
        field_simp [hD.ne'] at this
        linarith
      · linarith
  have hexp_t : Tendsto (fun ξ : ℝ ↦ Real.exp (ρ * ξ)) atBot (𝓝 0) := tendsto_exp_mul_atBot hρ.1
  have hBt : Tendsto B atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hexp_t.const_mul (upperA1 D a c ρ))
      (fun ξ ↦ (hBIV_bdd ξ).1) (fun ξ ↦ ?_)
    exact ((mem_ovtGamma_iff.mp hΦ_mem.1) ξ).2.1.trans (by rw [upperB_apply]; exact min_le_left _ _)
  have hIt : Tendsto I atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hexp_t.const_mul (upperA2 D a c ρ))
      (fun ξ ↦ (hBIV_bdd ξ).2.2.1) (fun ξ ↦ ?_)
    exact ((mem_ovtGamma_iff.mp hΦ_mem.1) ξ).2.2.2.1.trans
      (by rw [upperI_apply]; exact min_le_left _ _)
  have hVt : Tendsto V atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_t
      (fun ξ ↦ (hBIV_bdd ξ).2.2.2.2.1) (fun ξ ↦ ?_)
    exact ((mem_ovtGamma_iff.mp hΦ_mem.1) ξ).2.2.2.2.2.trans
      (by rw [upperV_apply]; exact min_le_left _ _)
  obtain ⟨ξ₂, _, hI_low_pos⟩ := (lower_piecewise_sign_counterexample hD ha hγ hθ hρ hε_adm hκ0).2
  have hI_pos : 0 < I ξ₂ := hI_low_pos.trans_le ((mem_ovtGamma_iff.mp hΦ_mem.1) ξ₂).2.2.1
  have hB_pos : 0 < B ξ₂ := hI_pos.trans_le (hΦ_mem.2 ξ₂)
  set ξ₃ : ℝ := lowerXi3 ε κ - 1
  have hV_low_pos : 0 < lowerV ρ ε κ ξ₃ := by
    have hle : ξ₃ ≤ lowerXi3 ε κ := (sub_one_lt _).le
    rw [lowerV_eq_exp_of_le hε.1 hκ0 hle]
    have hid : κ * Real.exp (ρ * ξ₃) - Real.exp ((ρ + ε) * ξ₃) =
        Real.exp (ρ * ξ₃) * (κ - Real.exp (ε * ξ₃)) := by
      rw [add_mul, Real.exp_add]; ring
    rw [hid]
    have hlt : ε * ξ₃ < Real.log κ := by
      have heps_eq : ε * lowerXi3 ε κ = Real.log κ := by
        rw [lowerXi3_def, ← mul_assoc, mul_one_div_cancel hε.1.ne', one_mul]
      nlinarith [hε.1, show ξ₃ < lowerXi3 ε κ from sub_one_lt _]
    have hexp_lt : Real.exp (ε * ξ₃) < κ := by
      simpa [Real.exp_log hκ0] using Real.exp_lt_exp.mpr hlt
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hexp_lt)
  have hV_pos : 0 < V ξ₃ := hV_low_pos.trans_le ((mem_ovtGamma_iff.mp hΦ_mem.1) ξ₃).2.2.2.2.1
  have hBIV_tend : Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact hBt.prodMk (hIt.prodMk hVt)
  exact ⟨B, I, V, hode, hBIV_bdd, hΦ_mem.2, hBIV_tend,
    ⟨ξ₂, hB_pos⟩, ⟨ξ₂, hI_pos⟩, ⟨ξ₃, hV_pos⟩⟩

/-- Critical-speed travelling-wave existence (`c = \bar c`, `main.tex:2040-2225` Steps 2–5):
normalizes supercritical approximations at `B_n(ξ_n) = (1 - a γ / θ) / 2` to prevent collapse to
`(0, 0, 0)` and rules out non-vanishing tails as `ξ → -∞` via `eq_zero_of_bounded_ode_of_le`. -/
theorem exists_travellingWaveOde_of_eq {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) :
    let c := admissibleSpeedBar D a γ θ
    ∃ B I V : ℝ → ℝ,
      IsTravellingWaveOde D a γ θ c B I V ∧
      (∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, I ξ ≤ B ξ) ∧
      Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) ∧
      (∃ ξ : ℝ, 0 < B ξ) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := by
  intro cBar
  have hcBar_pos : 0 < cBar := admissibleSpeedBar_pos hD ha hγ hθ
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  set δ₀ : ℝ := (1 - a * γ / θ) / 2
  have hδ₀_pos : 0 < δ₀ := by
    have hlt : a * γ / θ < 1 := (div_lt_one hθ0).mpr hθ
    dsimp only [δ₀]; linarith
  have hδ₀_lt : δ₀ < 1 := by
    have hpos : 0 < a * γ / θ := div_pos (mul_pos ha hγ) hθ0
    dsimp only [δ₀]; linarith
  have hδ₀_mem : δ₀ ∈ Ioo 0 1 := ⟨hδ₀_pos, hδ₀_lt⟩
  let cseq : ℕ → ℝ := fun n ↦ cBar + 1 / (n + 1 : ℝ)
  have hcseq_gt : ∀ n : ℕ, cBar < cseq n := fun n ↦ by
    dsimp only [cseq]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
  have hcseq_ge : ∀ n : ℕ, cBar ≤ cseq n := fun n ↦ (hcseq_gt n).le
  have hcseq_tend : Tendsto cseq atTop (𝓝 cBar) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hadd : Tendsto (fun n : ℕ ↦ cBar + 1 / (n + 1 : ℝ)) atTop (𝓝 (cBar + 0)) :=
      (tendsto_const_nhds (x := cBar)).add h1
    simpa [cseq] using hadd
  have hex_n : ∀ n : ℕ, ∃ B I V : ℝ → ℝ,
      IsTravellingWaveOde D a γ θ (cseq n) B I V ∧
      (∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, I ξ ≤ B ξ) ∧
      Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) ∧
      (∃ ξ : ℝ, 0 < B ξ) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := fun n ↦
    exists_travellingWaveOde_of_gt hD ha hγ hθ (hcseq_gt n)
  let B₀ : ℕ → ℝ → ℝ := fun n ↦ (hex_n n).choose
  let I₀ : ℕ → ℝ → ℝ := fun n ↦ (hex_n n).choose_spec.choose
  let V₀ : ℕ → ℝ → ℝ := fun n ↦ (hex_n n).choose_spec.choose_spec.choose
  have hspec_n : ∀ n : ℕ,
      IsTravellingWaveOde D a γ θ (cseq n) (B₀ n) (I₀ n) (V₀ n) ∧
      (∀ ξ : ℝ, 0 ≤ B₀ n ξ ∧ B₀ n ξ ≤ 1 ∧ 0 ≤ I₀ n ξ ∧ I₀ n ξ ≤ 1 ∧
        0 ≤ V₀ n ξ ∧ V₀ n ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, I₀ n ξ ≤ B₀ n ξ) ∧
      Tendsto (fun ξ ↦ (B₀ n ξ, I₀ n ξ, V₀ n ξ)) atBot (𝓝 (0, 0, 0)) ∧
      (∃ ξ : ℝ, 0 < B₀ n ξ) := fun n ↦
    let hs := (hex_n n).choose_spec.choose_spec.choose_spec
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  let S : ℕ → Set ℝ := fun n ↦ { ξ : ℝ | δ₀ ≤ B₀ n ξ }
  have hS_props : ∀ n : ℕ, ∃ ξₙ : ℝ, B₀ n ξₙ = δ₀ ∧ ∀ ξ ≤ 0, B₀ n (ξ + ξₙ) ≤ δ₀ := fun n ↦ by
    obtain ⟨hode_n, hbdd_n, _, htend_n, ⟨ξ_pos, hBpos⟩⟩ := hspec_n n
    have hB_cont : Continuous (B₀ n) := by
      have h' := hode_n
      rw [isTravellingWaveOde_def] at h'
      exact h'.1.continuous
    have hS_ne : (S n).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hle : ∀ ξ : ℝ, B₀ n ξ ≤ (1 - a * γ / θ) / 2 := fun ξ ↦ by
        by_contra hgt
        push Not at hgt
        have hmem : ξ ∈ S n := hgt.le
        rw [hempty] at hmem
        exact hmem
      have hzero := eq_zero_of_bounded_ode_of_le hD ha hγ hθ (lt_trans hcBar_pos (hcseq_gt n))
        hode_n ⟨1, by rintro _ ⟨x, rfl⟩; exact (hbdd_n x).2.1⟩
        ⟨1, by rintro _ ⟨x, rfl⟩; exact (hbdd_n x).2.2.2.1⟩
        ⟨θ / γ, by rintro _ ⟨x, rfl⟩; exact (hbdd_n x).2.2.2.2.2⟩
        (fun x ↦ ⟨(hbdd_n x).1, (hbdd_n x).2.2.1, (hbdd_n x).2.2.2.2.1⟩) hle ξ_pos
      linarith [hzero.1]
    have hBt_n : Tendsto (B₀ n) atBot (𝓝 0) :=
      (continuous_fst.continuousAt.tendsto).comp htend_n
    obtain ⟨R, hR⟩ := eventually_atBot.mp (hBt_n.eventually (Iio_mem_nhds hδ₀_pos))
    have hS_bdd : BddBelow (S n) := ⟨R, fun ξ hξ ↦ by
      by_contra hlt
      push Not at hlt
      exact absurd (hR ξ hlt.le) (not_lt.mpr hξ)⟩
    have hS_closed : IsClosed (S n) := isClosed_Ici.preimage hB_cont
    set ξₙ : ℝ := sInf (S n)
    have hξ_mem : ξₙ ∈ S n := hS_closed.csInf_mem hS_ne hS_bdd
    have hlt_lt : ∀ x : ℝ, x < ξₙ → B₀ n x < δ₀ := fun x hx ↦ by
      by_contra hnot
      push Not at hnot
      exact notMem_of_lt_csInf hx hS_bdd hnot
    have hB_le_val : B₀ n ξₙ ≤ δ₀ := by
      have ht_seq : Tendsto (fun k : ℕ ↦ B₀ n (ξₙ - 1 / (k + 1 : ℝ))) atTop (𝓝 (B₀ n ξₙ)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsub : Tendsto (fun k : ℕ ↦ ξₙ - 1 / (k + 1 : ℝ)) atTop (𝓝 (ξₙ - 0)) :=
          (tendsto_const_nhds (x := ξₙ)).sub h1
        rw [sub_zero] at hsub
        exact hB_cont.continuousAt.tendsto.comp hsub
      exact le_of_tendsto ht_seq (Eventually.of_forall fun k ↦
        (hlt_lt _ (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])).le)
    refine ⟨ξₙ, le_antisymm hB_le_val hξ_mem, fun ξ hξ ↦ ?_⟩
    rcases eq_or_lt_of_le hξ with rfl | hlt
    · simpa using hB_le_val
    · exact (hlt_lt (ξ + ξₙ) (by linarith)).le
  let ξ_shift : ℕ → ℝ := fun n ↦ (hS_props n).choose
  let Bseq : ℕ → ℝ → ℝ := fun n ξ ↦ B₀ n (ξ + ξ_shift n)
  let Iseq : ℕ → ℝ → ℝ := fun n ξ ↦ I₀ n (ξ + ξ_shift n)
  let Vseq : ℕ → ℝ → ℝ := fun n ξ ↦ V₀ n (ξ + ξ_shift n)
  obtain ⟨φ, B, I, V, hφ_mono, hode, hBIV_bdd, hpt⟩ :=
    exists_subseq_travellingWaveOde_limit hD ha hγ hθ hcBar_pos hcseq_tend hcseq_ge
      (fun n ↦ isTravellingWaveOde_shift (hspec_n n).1 (ξ_shift n))
      (fun n ξ ↦ (hspec_n n).2.1 (ξ + ξ_shift n))
  have hB0 : B 0 = δ₀ := by
    have ht_const : Tendsto (fun k : ℕ ↦ Bseq (φ k) 0) atTop (𝓝 δ₀) := by
      refine Tendsto.congr (fun k ↦ ?_) tendsto_const_nhds
      dsimp only [Bseq]
      rw [zero_add]
      exact ((hS_props (φ k)).choose_spec.1).symm
    exact tendsto_nhds_unique (hpt 0).1 ht_const
  have hB_le : ∀ ξ ≤ 0, B ξ ≤ δ₀ := fun ξ hξ ↦
    le_of_tendsto (hpt ξ).1 (Eventually.of_forall fun k ↦ (hS_props (φ k)).choose_spec.2 ξ hξ)
  have hI_le_B : ∀ ξ : ℝ, I ξ ≤ B ξ := fun ξ ↦
    le_of_tendsto_of_tendsto (hpt ξ).2.1 (hpt ξ).1
      (Eventually.of_forall fun k ↦ (hspec_n (φ k)).2.2.1 (ξ + ξ_shift (φ k)))
  obtain ⟨hB_ex, hI_ex, hV_ex⟩ := nontrivial_IV_of_normalized_ode hD ha hγ hcBar_pos.le hδ₀_mem
    hode hBIV_bdd hB0 hB_le
  have h_atBot : Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) := by
    by_contra hnot
    obtain ⟨U, hU_nhds, hU_not⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hfreq : ∀ R : ℝ, ∃ s ≤ R, ε ≤ dist (B s, I s, V s) (0, 0, 0) := by
      intro R
      rw [Filter.frequently_atBot] at hU_not
      obtain ⟨s, hs, hnotin⟩ := hU_not R
      refine ⟨s, hs, ?_⟩
      by_contra hlt
      push Not at hlt
      exact hnotin (hball (by simpa [Metric.mem_ball] using hlt))
    let s : ℕ → ℝ := fun k ↦ (hfreq (-(k : ℝ))).choose
    have hs_le : ∀ k : ℕ, s k ≤ -(k : ℝ) := fun k ↦ (hfreq (-(k : ℝ))).choose_spec.1
    have hs_far : ∀ k : ℕ, ε ≤ dist (B (s k), I (s k), V (s k)) (0, 0, 0) :=
      fun k ↦ (hfreq (-(k : ℝ))).choose_spec.2
    obtain ⟨ψ, B_lim, I_lim, V_lim, hψ_mono, hode_lim, hbdd_lim, hpt_lim⟩ :=
      exists_subseq_travellingWaveOde_limit hD ha hγ hθ hcBar_pos
        (tendsto_const_nhds (x := cBar)) (fun _ ↦ le_rfl)
        (fun k ↦ isTravellingWaveOde_shift hode (s k))
        (fun k ξ ↦ hBIV_bdd (ξ + s k))
    have hB_lim_le : ∀ ξ : ℝ, B_lim ξ ≤ δ₀ := fun ξ ↦ by
      obtain ⟨K, hK⟩ := exists_nat_ge ξ
      refine le_of_tendsto (hpt_lim ξ).1 ?_
      rw [eventually_atTop]
      refine ⟨K, fun k hk ↦ ?_⟩
      have hψk : (K : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hk.trans (hψ_mono.id_le k)
      have harg : ξ + s (ψ k) ≤ 0 := by linarith [hs_le (ψ k)]
      exact hB_le (ξ + s (ψ k)) harg
    have hzero := eq_zero_of_bounded_ode_of_le hD ha hγ hθ hcBar_pos hode_lim
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hbdd_lim x).2.1⟩
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hbdd_lim x).2.2.2.1⟩
      ⟨θ / γ, by rintro _ ⟨x, rfl⟩; exact (hbdd_lim x).2.2.2.2.2⟩
      (fun x ↦ ⟨(hbdd_lim x).1, (hbdd_lim x).2.2.1, (hbdd_lim x).2.2.2.2.1⟩) hB_lim_le
    have h0_tend : Tendsto (fun k : ℕ ↦ (B (s (ψ k)), I (s (ψ k)), V (s (ψ k))))
        atTop (𝓝 (0, 0, 0)) := by
      obtain ⟨htB0, htI0, htV0⟩ := hpt_lim 0
      rw [(hzero 0).1] at htB0
      rw [(hzero 0).2.1] at htI0
      rw [(hzero 0).2.2] at htV0
      simp_rw [zero_add] at htB0 htI0 htV0
      rw [nhds_prod_eq, nhds_prod_eq]
      exact htB0.prodMk (htI0.prodMk htV0)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h0_tend.eventually (Metric.ball_mem_nhds (0, 0, 0) hε))
    have hdist_lt : dist (B (s (ψ K)), I (s (ψ K)), V (s (ψ K))) (0, 0, 0) < ε :=
      by simpa [Metric.mem_ball] using hK K le_rfl
    linarith [hs_far (ψ K)]
  exact ⟨B, I, V, hode, hBIV_bdd, hI_le_B, h_atBot, hB_ex, hI_ex, hV_ex⟩

/-- Combined travelling-wave ODE existence (`main.tex:2032-2034`) for all `c ≥ \bar c`. -/
theorem exists_travellingWaveOde {D a γ θ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hc : admissibleSpeedBar D a γ θ ≤ c) :
    ∃ B I V : ℝ → ℝ,
      IsTravellingWaveOde D a γ θ c B I V ∧
      (∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, I ξ ≤ B ξ) ∧
      Tendsto (fun ξ ↦ (B ξ, I ξ, V ξ)) atBot (𝓝 (0, 0, 0)) ∧
      (∃ ξ : ℝ, 0 < B ξ) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := by
  rcases lt_or_eq_of_le hc with hgt | rfl
  · exact exists_travellingWaveOde_of_gt hD ha hγ hθ hgt
  · exact exists_travellingWaveOde_of_eq hD ha hγ hθ

/-- Main Theorem (`\label{mainTHeorem}`, `main.tex:916-917`): assuming `0 < D, a, γ` and
`a * γ < θ`, for every wave speed `c ≥ \bar c` the non-dimensional PDE `\eqref{eqn:immune}`
admits a bounded, nonnegative, nontrivial travelling-wave solution `(C(x + c t), I(x + c t),
V(x + c t))` with `C + I ≤ 1`, `C ≤ 1`, `V ≤ θ / γ`, and `(C, I, V)(-∞) = (1, 0, 0)`. -/
theorem mainTheorem {D a γ θ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hc : admissibleSpeedBar D a γ θ ≤ c) :
    ∃ C I V : ℝ → ℝ,
      IsOneDimOvtPDE D a γ θ
        (fun x t ↦ C (x + c * t)) (fun x t ↦ I (x + c * t)) (fun x t ↦ V (x + c * t)) ∧
      (∀ ξ : ℝ, 0 ≤ C ξ ∧ C ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ C ξ + I ξ ≤ 1 ∧
        0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      Tendsto (fun ξ ↦ (C ξ, I ξ, V ξ)) atBot (𝓝 (1, 0, 0)) ∧
      (∃ ξ : ℝ, C ξ < 1) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := by
  obtain ⟨B, I, V, hode, hbdd, hIB, htend, ⟨ξB, hBpos⟩, hIex, hVex⟩ :=
    exists_travellingWaveOde hD ha hγ hθ hc
  refine ⟨fun ξ ↦ 1 - B ξ, I, V, isOneDimOvtPDE_travellingWave_of_ode hode, fun ξ ↦ ?_, ?_,
    ⟨ξB, by linarith⟩, hIex, hVex⟩
  · obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := hbdd ξ
    exact ⟨by linarith, by linarith, hI0, hI1, by linarith [hIB ξ], hV0, hV1⟩
  · have hBt : Tendsto B atBot (𝓝 0) := (continuous_fst.continuousAt.tendsto).comp htend
    have hIt : Tendsto I atBot (𝓝 0) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp htend
    have hVt : Tendsto V atBot (𝓝 0) :=
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp htend
    have hCt : Tendsto (fun ξ ↦ 1 - B ξ) atBot (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hBt
    rw [nhds_prod_eq, nhds_prod_eq]
    exact hCt.prodMk (hIt.prodMk hVt)

/-- Intended-domain joint non-vacuity check for `mainTheorem` at `(D, a, γ, θ) = (1, 1, 1, 2)`
at both the critical speed `c = \bar c` and supercritical speed `c = \bar c + 1`. -/
theorem mainTheorem_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * 1 < 2 ∧
    (∃ C I V : ℝ → ℝ,
      IsOneDimOvtPDE 1 1 1 2
        (fun x t ↦ C (x + admissibleSpeedBar 1 1 1 2 * t))
        (fun x t ↦ I (x + admissibleSpeedBar 1 1 1 2 * t))
        (fun x t ↦ V (x + admissibleSpeedBar 1 1 1 2 * t)) ∧
      Tendsto (fun ξ ↦ (C ξ, I ξ, V ξ)) atBot (𝓝 (1, 0, 0)) ∧
      (∃ ξ : ℝ, C ξ < 1) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ)) ∧
    (∃ C I V : ℝ → ℝ,
      IsOneDimOvtPDE 1 1 1 2
        (fun x t ↦ C (x + (admissibleSpeedBar 1 1 1 2 + 1) * t))
        (fun x t ↦ I (x + (admissibleSpeedBar 1 1 1 2 + 1) * t))
        (fun x t ↦ V (x + (admissibleSpeedBar 1 1 1 2 + 1) * t)) ∧
      Tendsto (fun ξ ↦ (C ξ, I ξ, V ξ)) atBot (𝓝 (1, 0, 0)) ∧
      (∃ ξ : ℝ, C ξ < 1) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ)) := by
  have hD : (0 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hθ : (1 : ℝ) * 1 < 2 := by norm_num
  obtain ⟨C₁, I₁, V₁, hpde₁, -, htend₁, hC₁, hI₁, hV₁⟩ := mainTheorem hD ha hγ hθ le_rfl
  obtain ⟨C₂, I₂, V₂, hpde₂, -, htend₂, hC₂, hI₂, hV₂⟩ :=
    mainTheorem hD ha hγ hθ
      (by linarith : admissibleSpeedBar 1 1 1 2 ≤ admissibleSpeedBar 1 1 1 2 + 1)
  exact ⟨hD, ha, hγ, hθ, ⟨C₁, I₁, V₁, hpde₁, htend₁, hC₁, hI₁, hV₁⟩,
    ⟨C₂, I₂, V₂, hpde₂, htend₂, hC₂, hI₂, hV₂⟩⟩

end Papers.arxiv_2601_02568
