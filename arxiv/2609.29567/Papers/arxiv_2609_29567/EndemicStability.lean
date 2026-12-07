module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A Mathematical Study of
   an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard
   Numerical Schemes", arXiv:2609.29567v1, https://arxiv.org/abs/2609.29567v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2609_29567.EndemicLocalAndDulac
public import Papers.arxiv_2609_29567.PositivityAndDFE

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Asymptotic Stability of the Disease-Endemic Equilibrium (Theorem 2.2)

This module completes the proof of Theorem 2.2 from Section 2 of Manh Tuan
Hoang, *A Mathematical Study of an SIS Epidemic Model: Global Asymptotic Stability Analysis and
Construction of Nonstandard Numerical Schemes* (`arXiv:2609.29567v1`): whenever $\mathcal{R}_0 > 1$,
the unique positive disease-endemic equilibrium $E_* = (S_*, I_*)$ is globally asymptotically
stable for every trajectory with $S(0) \ge 0$ and $I(0) > 0$.

## Main declarations

* `Papers.arxiv_2609_29567.exists_pos_lowerBound_I_of_one_lt_basicReproNumber`: uniform
  persistence of the infectious compartment $I(t)$ whenever $\mathcal{R}_0 > 1$, $S(0) \ge 0$, and
  $I(0) > 0$.
* `Papers.arxiv_2609_29567.dfeIN_notMem_omegaLimitSet_of_one_lt_basicReproNumber`: exclusion of
  the disease-free equilibrium $\widehat{E}_0 = (0, \Lambda / \mu)$ from the $\omega$-limit set
  in $(I, N)$ coordinates.
* `Papers.arxiv_2609_29567.tendsto_dee_of_one_lt_basicReproNumber`: global convergence
  $(S(t), I(t)) \to E_*$ as $t \to +\infty$ for all initial data with $S(0) \ge 0$ and $I(0) > 0$.
* `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_dee`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_nonnegQuadrant_posI_dee`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStableIN_dee`: global asymptotic stability of
  $E_*$ on $\Omega \cap \{I > 0\}$ and $\mathbb{R}_+^2 \cap \{I > 0\}$ and of $\widehat{E}_*$ on
  $\widehat{\Omega} \cap \{I > 0\}$.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567v1`), Section 2, Theorem 2.2 (lines 290–321).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2609_29567

private lemma tendsto_mul_exp_neg_atTop (C r T : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-r * (t - T))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -r * (t - T)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith)
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)

private lemma inf_exp_lowerBound {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 ≤ (x 0).2) {s₀ u : ℝ} (hs₀ : 0 ≤ s₀) (hsu : s₀ ≤ u) :
    (x s₀).2 * Real.exp (-(p.μ + p.δ + p.γ) * (u - s₀)) ≤ (x u).2 := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  let m : ℝ := p.μ + p.δ + p.γ
  let v : ℝ → ℝ := fun τ ↦ (x s₀).2 * Real.exp (-m * (τ - s₀)) - (x τ).2
  have hv_cont : ContinuousOn v (Icc s₀ u) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).sub
      (continuous_snd.comp_continuousOn (hx_cont.mono (fun τ hτ ↦ hs₀.trans hτ.1)))
  have hv_der : ∀ s ∈ Ico s₀ u, HasDerivWithinAt v
      ((x s₀).2 * (-m * Real.exp (-m * (s - s₀))) - (sisField p (x s)).2) (Ici s) s := by
    intro s hs
    have hlin : HasDerivAt (fun τ : ℝ ↦ -m * (τ - s₀)) (-m) s := by
      simpa using ((hasDerivAt_id s).sub_const s₀).const_mul (-m)
    have hexp_d : HasDerivAt (fun τ ↦ (x s₀).2 * Real.exp (-m * (τ - s₀)))
        ((x s₀).2 * (-m * Real.exp (-m * (s - s₀)))) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul (x s₀).2
    have hI_d : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x s)).2 (Ici s) s :=
      HasDerivWithinAt.mono ((hx.2.2 s (hs₀.trans hs.1)).snd) (Ici_subset_Ici.mpr (hs₀.trans hs.1))
    exact hexp_d.hasDerivWithinAt.sub hI_d
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := m)
    hv_cont hv_der
    (fun s hs ↦ by
      have hnn := hnonneg s (hs₀.trans hs.1)
      have hden : 0 < satDenom p.b ((x s).1 + (x s).2) :=
        satDenom_pos p.b_pos (by linarith [hnn.1, hnn.2])
      have hβ := p.β_pos
      have hinc : 0 ≤ p.β * (x s).1 * (x s).2 / satDenom p.b ((x s).1 + (x s).2) := by
        have hS := hnn.1; have hI := hnn.2; positivity
      have hrhs : -m * (x s).2 ≤ (sisField p (x s)).2 := by
        rw [sisField_snd p (x s).1 (x s).2]
        rw [satDenom_apply] at hinc ⊢
        dsimp [m]; linarith
      change (x s₀).2 * (-m * Real.exp (-m * (s - s₀))) - (sisField p (x s)).2 ≤
        -m * ((x s₀).2 * Real.exp (-m * (s - s₀)) - (x s).2)
      linarith)
    ⟨hsu, le_rfl⟩
  have hv0 : v s₀ = 0 := by simp [v]
  rw [hv0, zero_mul] at hgr
  dsimp [v, m] at hgr
  linarith

private lemma totalPop_lower_of_inf_le {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 ≤ (x 0).2) {η₀ η s₀ u : ℝ}
    (hη_pos : 0 < η) (hη₀_bound : η₀ ≤ p.μ * η / (4 * p.δ))
    (hs₀ : 0 ≤ s₀) (hsu : s₀ ≤ u) (hI_le : ∀ τ ∈ Icc s₀ u, (x τ).2 ≤ η₀) :
    (p.Λ / p.μ - η / 4) - ((x u).1 + (x u).2) ≤
      (p.Λ / p.μ) * Real.exp (-p.μ * (u - s₀)) := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hΛ := p.Λ_pos
  let N_tar : ℝ := p.Λ / p.μ - η / 4
  let w : ℝ → ℝ := fun τ ↦ N_tar - ((x τ).1 + (x τ).2)
  have hw_cont : ContinuousOn w (Icc s₀ u) :=
    continuousOn_const.sub ((continuous_fst.add continuous_snd).comp_continuousOn
      (hx_cont.mono fun τ hτ ↦ hs₀.trans hτ.1))
  have hw_der : ∀ s ∈ Ico s₀ u, HasDerivWithinAt w
      (-(p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2)) (Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_totalPop (hx.2.2 s (hs₀.trans hs.1))).const_sub _).mono
      (Ici_subset_Ici.mpr (hs₀.trans hs.1))
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := p.μ)
    hw_cont hw_der
    (fun s hs ↦ by
      have hIs : (x s).2 ≤ η₀ := hI_le s ⟨hs.1, hs.2.le⟩
      have hδI : p.δ * (x s).2 ≤ p.μ * η / 4 := by
        have h1 : p.δ * (x s).2 ≤ p.δ * (p.μ * η / (4 * p.δ)) :=
          mul_le_mul_of_nonneg_left (hIs.trans hη₀_bound) hδ.le
        have h2 : p.δ * (p.μ * η / (4 * p.δ)) = p.μ * η / 4 := by field_simp [hδ.ne']
        linarith
      have hΛ_eq : p.Λ = p.μ * (p.Λ / p.μ) := (mul_div_cancel₀ _ hμ.ne').symm
      change -(p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2) ≤
        -p.μ * (N_tar - ((x s).1 + (x s).2))
      dsimp [N_tar]; linarith)
    ⟨hsu, le_rfl⟩
  rw [← neg_mul] at hgr
  have hNs₀ : 0 ≤ (x s₀).1 + (x s₀).2 := by
    have hnn := hnonneg s₀ hs₀; linarith [hnn.1, hnn.2]
  have hw0_le : w s₀ ≤ p.Λ / p.μ := by dsimp [w, N_tar]; linarith
  have hexp_nonneg : 0 ≤ Real.exp (-p.μ * (u - s₀)) := (Real.exp_pos _).le
  have hw_u : w u ≤ (p.Λ / p.μ) * Real.exp (-p.μ * (u - s₀)) :=
    hgr.trans (mul_le_mul_of_nonneg_right hw0_le hexp_nonneg)
  dsimp [w, N_tar] at hw_u
  exact hw_u

private lemma inf_exp_growth_of_rate {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 ≤ (x 0).2) {r a b : ℝ} (_hr : 0 < r)
    (hab : a ≤ b) (ha : 0 ≤ a)
    (hrate : ∀ s ∈ Ico a b, r ≤ p.β * (x s).1 / satDenom p.b ((x s).1 + (x s).2) -
      (p.μ + p.δ + p.γ)) :
    (x a).2 * Real.exp (r * (b - a)) ≤ (x b).2 := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  let v : ℝ → ℝ := fun τ ↦ (x a).2 * Real.exp (r * (τ - a)) - (x τ).2
  have hv_cont : ContinuousOn v (Icc a b) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).sub
      (continuous_snd.comp_continuousOn (hx_cont.mono fun τ hτ ↦ ha.trans hτ.1))
  have hv_der : ∀ s ∈ Ico a b, HasDerivWithinAt v
      ((x a).2 * (r * Real.exp (r * (s - a))) - (sisField p (x s)).2) (Ici s) s := by
    intro s hs
    have hlin : HasDerivAt (fun τ : ℝ ↦ r * (τ - a)) r s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul r
    have hexp_d : HasDerivAt (fun τ ↦ (x a).2 * Real.exp (r * (τ - a)))
        ((x a).2 * (r * Real.exp (r * (s - a)))) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul (x a).2
    have hI_d : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x s)).2 (Ici s) s :=
      HasDerivWithinAt.mono ((hx.2.2 s (ha.trans hs.1)).snd) (Ici_subset_Ici.mpr (ha.trans hs.1))
    exact hexp_d.hasDerivWithinAt.sub hI_d
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -r)
    hv_cont hv_der
    (fun s hs ↦ by
      have hIs : 0 ≤ (x s).2 := (hnonneg s (ha.trans hs.1)).2
      have hr_s := hrate s hs
      have hmul : r * (x s).2 ≤
          (p.β * (x s).1 / satDenom p.b ((x s).1 + (x s).2) - (p.μ + p.δ + p.γ)) * (x s).2 :=
        mul_le_mul_of_nonneg_right hr_s hIs
      have heq_rhs : (sisField p (x s)).2 =
          (p.β * (x s).1 / satDenom p.b ((x s).1 + (x s).2) - (p.μ + p.δ + p.γ)) * (x s).2 := by
        rw [sisField_snd]; ring
      change (x a).2 * (r * Real.exp (r * (s - a))) - (sisField p (x s)).2 ≤
        -(-r) * ((x a).2 * Real.exp (r * (s - a)) - (x s).2)
      linarith)
    ⟨hab, le_rfl⟩
  have hv0 : v a = 0 := by simp [v]
  rw [hv0, zero_mul] at hgr
  dsimp [v] at hgr
  linarith

/-! ### 1. Uniform Persistence of the Infectious Compartment when `ℛ₀ > 1` -/

/-- **Uniform persistence**: whenever `1 < basicReproNumber p`, every global forward ODE
solution `(S(t), I(t))` of `sisField p` with `S(0) ≥ 0` and `I(0) > 0` admits a strictly positive
eventual lower bound `I(t) ≥ ε₀ > 0` for all sufficiently large `t`. -/
theorem exists_pos_lowerBound_I_of_one_lt_basicReproNumber {p : SISParams}
    (hR0 : 1 < basicReproNumber p) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 < (x 0).2) :
    ∃ ε₀ > 0, ∃ T₁ ≥ 1, ∀ t ≥ T₁, ε₀ ≤ (x t).2 := by
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hγ := p.γ_nonneg
  have hβ := p.β_pos; have hΛ := p.Λ_pos
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  have hI_cont : ContinuousOn (fun s ↦ (x s).2) (Ici 0) := continuous_snd.comp_continuousOn hx_cont
  let r : ℝ := p.β * satRatio p.b (p.Λ / p.μ) - (p.μ + p.δ + p.γ)
  have hr_pos : 0 < r := sub_pos.mpr ((one_lt_basicReproNumber_iff p).mp hR0)
  let g : ℝ × ℝ → ℝ := fun w ↦ p.β * (w.2 - w.1) / satDenom p.b w.2 - (p.μ + p.δ + p.γ)
  have hg_cont : ContinuousAt g (dfeIN p) := by
    have hN₀ : 0 < p.Λ / p.μ := div_pos hΛ hμ
    have hrad : 0 < 1 + 2 * p.b * (p.Λ / p.μ) := by have := p.b_pos; positivity
    have hd_sat : ContinuousAt (satDenom p.b) (dfeIN p).2 :=
      (hasDerivAt_satDenom p.b_pos hrad).continuousAt
    have hden_cont : ContinuousAt (fun w : ℝ × ℝ ↦ satDenom p.b w.2) (dfeIN p) :=
      hd_sat.comp (continuous_snd.continuousAt (x := dfeIN p))
    have hnum_cont : ContinuousAt (fun w : ℝ × ℝ ↦ p.β * (w.2 - w.1)) (dfeIN p) :=
      continuous_const.continuousAt.mul
        (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
    exact (hnum_cont.div hden_cont (satDenom_ne_zero p.b_pos hN₀.le)).sub
      (continuous_const (y := p.μ + p.δ + p.γ)).continuousAt
  have hg0 : g (dfeIN p) = r := by
    dsimp [g, r]; ring
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg_cont (r / 2) (by positivity)
  let η₀ : ℝ := min (η / 2) (p.μ * η / (4 * p.δ))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_half : η₀ ≤ η / 2 := min_le_left _ _
  have hη₀_bound : η₀ ≤ p.μ * η / (4 * p.δ) := min_le_right _ _
  have hlim_N : Tendsto (fun t : ℝ ↦ (((x 0).1 + (x 0).2) - p.Λ / p.μ) * Real.exp (-p.μ * t))
      atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_atTop (((x 0).1 + (x 0).2) - p.Λ / p.μ) p.μ 0 hμ
  have hT₁_ev := (tendsto_order.mp hlim_N).2 (η / 2) (by positivity)
  rw [eventually_atTop] at hT₁_ev
  obtain ⟨T₁_raw, hT₁_raw⟩ := hT₁_ev
  let T₁ : ℝ := max T₁_raw 1
  have hT₁_ge_one : 1 ≤ T₁ := le_max_right _ _
  have hT₁_nonneg : 0 ≤ T₁ := le_trans zero_le_one hT₁_ge_one
  have hN_hi : ∀ t ≥ T₁, (x t).1 + (x t).2 < p.Λ / p.μ + η / 2 := fun t ht ↦ by
    have htb := (totalPop_bounds hx hS0 hI0.le t (hT₁_nonneg.trans ht)).2
    have hexp := hT₁_raw t (le_trans (le_max_left T₁_raw 1) ht)
    linarith
  let ΔT : ℝ := max 0 ((1 / p.μ) * Real.log (8 * p.Λ / (p.μ * η) + 1))
  have hΔT_nonneg : 0 ≤ ΔT := le_max_left _ _
  have hexp_ΔT : (p.Λ / p.μ) * Real.exp (-p.μ * ΔT) < η / 4 := by
    have harg_pos : 0 < 8 * p.Λ / (p.μ * η) + 1 := by positivity
    have hle_log : (1 / p.μ) * Real.log (8 * p.Λ / (p.μ * η) + 1) ≤ ΔT := le_max_right _ _
    have hmul_le : Real.log (8 * p.Λ / (p.μ * η) + 1) ≤ p.μ * ΔT := by
      have h1 := mul_le_mul_of_nonneg_left hle_log hμ.le
      have h2 : p.μ * ((1 / p.μ) * Real.log (8 * p.Λ / (p.μ * η) + 1)) =
          Real.log (8 * p.Λ / (p.μ * η) + 1) := by field_simp [hμ.ne']
      linarith
    have hexp_le : Real.exp (-p.μ * ΔT) ≤ (8 * p.Λ / (p.μ * η) + 1)⁻¹ := by
      rw [show -p.μ * ΔT = -(p.μ * ΔT) by ring, Real.exp_neg]
      exact inv_anti₀ harg_pos (Real.exp_log harg_pos ▸ Real.exp_le_exp.mpr hmul_le)
    have hN₀_pos : 0 < p.Λ / p.μ := div_pos hΛ hμ
    have hprod : (p.Λ / p.μ) * (8 * p.Λ / (p.μ * η) + 1)⁻¹ < η / 4 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ harg_pos]
      have hident : (η / 4) * (8 * p.Λ / (p.μ * η) + 1) = 2 * (p.Λ / p.μ) + η / 4 := by
        field_simp [hμ.ne', hη_pos.ne']; ring
      linarith
    exact (mul_le_mul_of_nonneg_left hexp_le hN₀_pos.le).trans_lt hprod
  have hrate_on : ∀ {s₀ u : ℝ}, T₁ ≤ s₀ → s₀ + ΔT ≤ u →
      (∀ τ ∈ Icc s₀ u, (x τ).2 ≤ η₀) →
      r / 2 ≤ p.β * (x u).1 / satDenom p.b ((x u).1 + (x u).2) - (p.μ + p.δ + p.γ) := by
    intro s₀ u hs₀ hΔ hI_ub
    have hs₀_nonneg : 0 ≤ s₀ := hT₁_nonneg.trans hs₀
    have hu_ge_s₀ : s₀ ≤ u := by linarith
    have hu_ge_T₁ : T₁ ≤ u := by linarith
    have hlow := totalPop_lower_of_inf_le hx hS0 hI0.le hη_pos hη₀_bound hs₀_nonneg hu_ge_s₀ hI_ub
    have hexp_mono : (p.Λ / p.μ) * Real.exp (-p.μ * (u - s₀)) ≤
        (p.Λ / p.μ) * Real.exp (-p.μ * ΔT) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hΛ.le hμ.le)
      nlinarith
    have hSu_nonneg : 0 ≤ (x u).1 := (nonneg_of_isGlobalForwardODESol hx hS0 hI0.le u
      (hT₁_nonneg.trans hu_ge_T₁)).1
    have hIu_le : (x u).2 ≤ η₀ := hI_ub u ⟨hu_ge_s₀, le_rfl⟩
    have hNu_lo : p.Λ / p.μ - η / 2 < (x u).1 + (x u).2 := by
      linarith [hlow, hexp_mono, hexp_ΔT, hSu_nonneg, hIu_le, hη₀_half]
    have hNu_hi : (x u).1 + (x u).2 < p.Λ / p.μ + η / 2 := hN_hi u hu_ge_T₁
    have hIu_nonneg : 0 ≤ (x u).2 := (nonneg_of_isGlobalForwardODESol hx hS0 hI0.le u
      (hT₁_nonneg.trans hu_ge_T₁)).2
    have hdist : dist (siToIN (x u)) (dfeIN p) < η := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [siToIN_apply, dfeIN_fst, dfeIN_snd, sub_zero, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg hIu_nonneg]; linarith
      · rw [abs_lt]; constructor <;> linarith
    have hg_close := hη hdist
    rw [hg0, Real.dist_eq, abs_lt] at hg_close
    have hg_eq : g (siToIN (x u)) =
        p.β * (x u).1 / satDenom p.b ((x u).1 + (x u).2) - (p.μ + p.δ + p.γ) := by
      simp only [g, siToIN_apply]; ring
    linarith [hg_close.1]
  have hexists_t₁ : ∃ t₁ ≥ T₁, η₀ ≤ (x t₁).2 := by
    by_contra hall; push Not at hall
    have hI_TΔ_pos : 0 < (x (T₁ + ΔT)).2 :=
      (strictPos_of_isGlobalForwardODESol hx hS0 hI0 (T₁ + ΔT) (by linarith)).2
    have hlim_grow : Tendsto (fun t : ℝ ↦ (x (T₁ + ΔT)).2 * Real.exp (r / 2 * (t - (T₁ + ΔT))))
        atTop atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ r / 2 * (t - (T₁ + ΔT))) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          (tendsto_atTop_add_const_right atTop (-(T₁ + ΔT)) tendsto_id)
      exact Tendsto.const_mul_atTop hI_TΔ_pos (Real.tendsto_exp_atTop.comp h1)
    have hev := (tendsto_atTop.mp hlim_grow) (η₀ + 1)
    rw [eventually_atTop] at hev
    obtain ⟨t_raw, ht_raw⟩ := hev
    let t := max t_raw (T₁ + ΔT)
    have ht_ge_T₁ : T₁ ≤ t := by linarith [le_max_right t_raw (T₁ + ΔT)]
    have ht_ge_TΔ : T₁ + ΔT ≤ t := le_max_right _ _
    have ht_gt := ht_raw t (le_max_left _ _)
    have hgrow := inf_exp_growth_of_rate hx hS0 hI0.le (r := r / 2) (by positivity)
      ht_ge_TΔ (by linarith) fun s hs ↦
        hrate_on le_rfl hs.1 fun τ hτ ↦ (hall τ (le_trans (by linarith) hτ.1)).le
    linarith [hall t ht_ge_T₁]
  obtain ⟨t₁, ht₁_ge_T₁, ht₁_I⟩ := hexists_t₁
  have ht₁_nonneg : 0 ≤ t₁ := hT₁_nonneg.trans ht₁_ge_T₁
  let ε₀ : ℝ := η₀ * Real.exp (-(p.μ + p.δ + p.γ) * ΔT)
  have hε₀_pos : 0 < ε₀ := mul_pos hη₀_pos (Real.exp_pos _)
  have hε₀_le_η₀ : ε₀ ≤ η₀ := by
    have hexp1 : Real.exp (-(p.μ + p.δ + p.γ) * ΔT) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [ε₀]; nlinarith
  refine ⟨ε₀, hε₀_pos, t₁, le_trans hT₁_ge_one ht₁_ge_T₁, fun t ht ↦ ?_⟩
  by_cases hIt : η₀ ≤ (x t).2
  · exact hε₀_le_η₀.trans hIt
  · push Not at hIt
    let S_set : Set ℝ := {s ∈ Icc t₁ t | η₀ ≤ (x s).2}
    have ht₁_mem : t₁ ∈ S_set := ⟨⟨le_rfl, ht⟩, ht₁_I⟩
    have hS_ne : S_set.Nonempty := ⟨t₁, ht₁_mem⟩
    have hS_bdd : BddAbove S_set := ⟨t, fun s hs ↦ hs.1.2⟩
    let s₀ := sSup S_set
    have hs₀_mem : s₀ ∈ Icc t₁ t := ⟨le_csSup hS_bdd ht₁_mem, csSup_le hS_ne fun s hs ↦ hs.1.2⟩
    have hs₀_ge_η₀ : η₀ ≤ (x s₀).2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hI_cont s₀ (ht₁_nonneg.trans hs₀_mem.1)) ε hε
      let a := max t₁ (s₀ - δ / 2)
      by_cases ha_lt : a < s₀
      · obtain ⟨s, hs_mem, ha_lt_s⟩ := exists_lt_of_lt_csSup hS_ne ha_lt
        have hs_le_s₀ : s ≤ s₀ := le_csSup hS_bdd hs_mem
        have hs_dist : dist s s₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith [le_max_right t₁ (s₀ - δ / 2)]
        have hval := hδ (ht₁_nonneg.trans hs_mem.1.1) hs_dist
        rw [Real.dist_eq, abs_lt] at hval
        linarith [hs_mem.2]
      · have hs₀_eq : s₀ = t₁ := by
          rcases le_max_iff.mp (not_lt.mp ha_lt) with hs₀_le_t₁ | hs₀_le_sub
          · exact le_antisymm hs₀_le_t₁ hs₀_mem.1
          · linarith
        rw [hs₀_eq]; linarith
    have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀_mem.2 fun heq ↦ by
      rw [heq] at hs₀_ge_η₀; linarith
    have hI_after : ∀ τ ∈ Icc s₀ t, (x τ).2 ≤ η₀ := by
      intro τ hτ
      by_cases hτ_eq : τ = s₀
      · subst hτ_eq
        have hev_r : ∀ᶠ u in 𝓝[Ioi s₀] s₀, (x u).2 ≤ η₀ := by
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨t - s₀, by linarith, fun u hu hus ↦ ?_⟩
          have hu_gt : s₀ < u := hus
          rw [Real.dist_eq, abs_lt] at hu
          by_contra hgt; push Not at hgt
          have hu_mem : u ∈ S_set := ⟨⟨hs₀_mem.1.trans hu_gt.le, by linarith⟩, hgt.le⟩
          have hu_le : u ≤ s₀ := le_csSup hS_bdd hu_mem
          linarith
        have hlim := hI_cont s₀ (ht₁_nonneg.trans hs₀_mem.1)
        have hlim' : Tendsto (fun u ↦ (x u).2) (𝓝[Ioi s₀] s₀) (𝓝 (x s₀).2) :=
          hlim.mono_left (nhdsWithin_mono s₀ fun u hu ↦
            ht₁_nonneg.trans (hs₀_mem.1.trans (le_of_lt hu)))
        exact le_of_tendsto hlim' hev_r
      · have hlt : s₀ < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ_eq)
        by_contra hgt; push Not at hgt
        have hτ_mem : τ ∈ S_set := ⟨⟨hs₀_mem.1.trans hτ.1, hτ.2⟩, hgt.le⟩
        linarith [le_csSup hS_bdd hτ_mem]
    have hs₀_nonneg : 0 ≤ s₀ := ht₁_nonneg.trans hs₀_mem.1
    by_cases ht_le_Δ : t ≤ s₀ + ΔT
    · have hdrop := inf_exp_lowerBound hx hS0 hI0.le hs₀_nonneg hs₀_mem.2
      have hexp_mono : Real.exp (-(p.μ + p.δ + p.γ) * ΔT) ≤
          Real.exp (-(p.μ + p.δ + p.γ) * (t - s₀)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul : η₀ * Real.exp (-(p.μ + p.δ + p.γ) * ΔT) ≤
          (x s₀).2 * Real.exp (-(p.μ + p.δ + p.γ) * (t - s₀)) :=
        mul_le_mul hs₀_ge_η₀ hexp_mono (Real.exp_pos _).le (by linarith)
      dsimp [ε₀]; linarith
    · push Not at ht_le_Δ
      have hdrop := inf_exp_lowerBound hx hS0 hI0.le hs₀_nonneg (by linarith : s₀ ≤ s₀ + ΔT)
      have h_at_Δ : ε₀ ≤ (x (s₀ + ΔT)).2 := by
        have h1 : (x s₀).2 * Real.exp (-(p.μ + p.δ + p.γ) * ((s₀ + ΔT) - s₀)) =
            (x s₀).2 * Real.exp (-(p.μ + p.δ + p.γ) * ΔT) := by ring_nf
        rw [h1] at hdrop
        have hmul : ε₀ ≤ (x s₀).2 * Real.exp (-(p.μ + p.δ + p.γ) * ΔT) :=
          mul_le_mul_of_nonneg_right hs₀_ge_η₀ (Real.exp_pos _).le
        linarith
      have hgrow := inf_exp_growth_of_rate hx hS0 hI0.le (r := r / 2) (by positivity)
        ht_le_Δ.le (by linarith) fun s hs ↦
          hrate_on (ht₁_ge_T₁.trans hs₀_mem.1) hs.1 fun τ hτ ↦
            hI_after τ ⟨by linarith [hτ.1], hτ.2.trans hs.2.le⟩
      have hexp_ge_one : 1 ≤ Real.exp (r / 2 * (t - (s₀ + ΔT))) :=
        Real.one_le_exp (by positivity)
      nlinarith

/-! ### 2. Exclusion of DFE from `ω`-Limit Set and Global Convergence to DEE -/

/-- Whenever `1 < basicReproNumber p`, `0 ≤ (x 0).1`, and `0 < (x 0).2`, the disease-free
equilibrium `dfeIN p = (0, Λ / μ)` does not belong to the `ω`-limit set of `t ↦ siToIN (x t)`. -/
theorem dfeIN_notMem_omegaLimitSet_of_one_lt_basicReproNumber {p : SISParams}
    (hR0 : 1 < basicReproNumber p) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 < (x 0).2) :
    dfeIN p ∉ ODE.omegaLimitSet (fun t ↦ siToIN (x t)) := by
  obtain ⟨ε₀, hε₀, T₁, _, hlb⟩ :=
    exists_pos_lowerBound_I_of_one_lt_basicReproNumber hR0 hx hS0 hI0
  intro hmem
  rw [ODE.mem_omegaLimitSet_iff_exists_seq] at hmem
  obtain ⟨t, ht_top, ht_lim⟩ := hmem
  have hfst_lim : Tendsto (fun n ↦ (siToIN (x (t n))).1) atTop (𝓝 (dfeIN p).1) :=
    (continuous_fst.tendsto (dfeIN p)).comp ht_lim
  rw [dfeIN_fst] at hfst_lim
  obtain ⟨n, htn, hlt⟩ :=
    ((ht_top.eventually (eventually_ge_atTop T₁)).and
      ((tendsto_order.mp hfst_lim).2 ε₀ hε₀)).exists
  have hge := hlb (t n) htn
  simp only [siToIN_apply] at hlt
  linarith

section VolterraLyapunov

open MeasureTheory

private noncomputable def deePsi (p : SISParams) (N : ℝ) : ℝ :=
  (N - (deeIN p).1) / satDenom p.b N

private lemma strictMonoOn_satDenom {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (satDenom b) (Ici 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have h1 : 0 ≤ 1 + 2 * b * N₁ := by have : 0 ≤ N₁ := hN₁; nlinarith
  have h2 : 1 + 2 * b * N₁ < 1 + 2 * b * N₂ := by nlinarith
  have hsq : Real.sqrt (1 + 2 * b * N₁) < Real.sqrt (1 + 2 * b * N₂) :=
    Real.sqrt_lt_sqrt h1 h2
  rw [satDenom_apply, satDenom_apply]
  nlinarith

private lemma strictMonoOn_deePsi {p : SISParams} (hR0 : 1 < basicReproNumber p) :
    StrictMonoOn (deePsi p) (Ici 0) := by
  have hIstar : 0 < (deeIN p).1 := (deeIN_spec hR0).1
  intro N₁ hN₁ N₂ hN₂ hlt
  have hrat : satRatio p.b N₁ < satRatio p.b N₂ := satRatio_lt_satRatio p.b_pos hN₁ hlt
  have hden1 : 0 < satDenom p.b N₁ := satDenom_pos p.b_pos hN₁
  have hden_lt : satDenom p.b N₁ < satDenom p.b N₂ :=
    strictMonoOn_satDenom p.b_pos hN₁ hN₂ hlt
  have hinv : (deeIN p).1 / satDenom p.b N₂ < (deeIN p).1 / satDenom p.b N₁ :=
    div_lt_div_of_pos_left hIstar hden1 hden_lt
  have hrew : ∀ N, deePsi p N = satRatio p.b N - (deeIN p).1 / satDenom p.b N := fun N ↦ by
    dsimp only [deePsi]; rw [satRatio_apply]; ring
  rw [hrew N₁, hrew N₂]
  linarith

private lemma continuousOn_satDenom_Ici {b : ℝ} :
    ContinuousOn (satDenom b) (Ici 0) := by
  have heq : satDenom b = fun N ↦ 1 + b * N + Real.sqrt (1 + 2 * b * N) :=
    funext (satDenom_apply b)
  rw [heq]
  exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))

private lemma continuousOn_deePsi {p : SISParams} :
    ContinuousOn (deePsi p) (Ici 0) :=
  (continuousOn_id.sub continuousOn_const).div continuousOn_satDenom_Ici
    fun _ hN ↦ satDenom_ne_zero p.b_pos hN

private noncomputable def deeLyapV1 (p : SISParams) (I : ℝ) : ℝ :=
  p.δ * (I - (deeIN p).1 - (deeIN p).1 * Real.log (I / (deeIN p).1))

private noncomputable def deeLyapV2 (p : SISParams) (N : ℝ) : ℝ :=
  p.β * ∫ v in (deeIN p).2..N, (deePsi p v - deePsi p (deeIN p).2)

private noncomputable def deeLyap (p : SISParams) (y : ℝ × ℝ) : ℝ :=
  deeLyapV1 p y.1 + deeLyapV2 p y.2

private noncomputable def deeDissip (p : SISParams) (y : ℝ × ℝ) : ℝ :=
  p.δ * p.β / satDenom p.b y.2 * (y.1 - (deeIN p).1) ^ 2 +
    p.β * p.μ * (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2)

private lemma deeLyap_nonneg {p : SISParams} (hR0 : 1 < basicReproNumber p)
    {y : ℝ × ℝ} (hI : 0 < y.1) (hN : 0 ≤ y.2) : 0 ≤ deeLyap p y := by
  obtain ⟨hIstar, hIstar_lt_Nstar, _, _⟩ := deeIN_spec hR0
  have hNstar : 0 ≤ (deeIN p).2 := (hIstar.trans hIstar_lt_Nstar).le
  have hpsi_mono := (strictMonoOn_deePsi hR0).monotoneOn
  have hV1 : 0 ≤ deeLyapV1 p y.1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hI hIstar)
    have hmul : (deeIN p).1 * Real.log (y.1 / (deeIN p).1) ≤ y.1 - (deeIN p).1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hIstar.le
      have h2 : (deeIN p).1 * (y.1 / (deeIN p).1 - 1) = y.1 - (deeIN p).1 := by
        field_simp [hIstar.ne']
      linarith
    have hδ := p.δ_pos
    dsimp [deeLyapV1]; nlinarith
  have hV2 : 0 ≤ deeLyapV2 p y.2 := by
    dsimp [deeLyapV2]
    refine mul_nonneg p.β_pos.le ?_
    rcases le_total (deeIN p).2 y.2 with hle | hle
    · refine intervalIntegral.integral_nonneg hle fun v hv ↦ ?_
      have hv0 : 0 ≤ v := hNstar.trans hv.1
      linarith [hpsi_mono hNstar hv0 hv.1]
    · rw [intervalIntegral.integral_symm]
      have hneg : ∫ v in y.2..(deeIN p).2, (deePsi p v - deePsi p (deeIN p).2) ≤ 0 := by
        have hpos : 0 ≤ ∫ v in y.2..(deeIN p).2, (deePsi p (deeIN p).2 - deePsi p v) :=
          intervalIntegral.integral_nonneg hle fun v hv ↦ by
            have hv0 : 0 ≤ v := hN.trans hv.1
            linarith [hpsi_mono hv0 hNstar hv.2]
        have hsub :
            (∫ v in y.2..(deeIN p).2, (deePsi p (deeIN p).2 - deePsi p v)) =
              -(∫ v in y.2..(deeIN p).2, (deePsi p v - deePsi p (deeIN p).2)) := by
          rw [← intervalIntegral.integral_neg]
          congr 1; ext v; ring
        linarith
      linarith
  dsimp [deeLyap]; linarith

private lemma deeDissip_nonneg {p : SISParams} (hR0 : 1 < basicReproNumber p)
    {y : ℝ × ℝ} (hN : 0 ≤ y.2) : 0 ≤ deeDissip p y := by
  obtain ⟨hIstar, hIstar_lt_Nstar, _, _⟩ := deeIN_spec hR0
  have hNstar : 0 ≤ (deeIN p).2 := (hIstar.trans hIstar_lt_Nstar).le
  have hden := satDenom_pos p.b_pos hN
  have hterm1 : 0 ≤ p.δ * p.β / satDenom p.b y.2 * (y.1 - (deeIN p).1) ^ 2 := by
    have hδ := p.δ_pos; have hβ := p.β_pos; positivity
  have hprod : 0 ≤ (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2) := by
    rcases le_total (deeIN p).2 y.2 with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr ((strictMonoOn_deePsi hR0).monotoneOn hNstar hN hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr ((strictMonoOn_deePsi hR0).monotoneOn hN hNstar hle))
  have hterm2 : 0 ≤ p.β * p.μ * (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2) := by
    rw [mul_assoc (p.β * p.μ)]
    exact mul_nonneg (mul_pos p.β_pos p.μ_pos).le hprod
  unfold deeDissip; linarith

private lemma deeDissip_pos_of_ne {p : SISParams} (hR0 : 1 < basicReproNumber p)
    {y : ℝ × ℝ} (hN : 0 ≤ y.2) (hne : y ≠ deeIN p) : 0 < deeDissip p y := by
  obtain ⟨hIstar, hIstar_lt_Nstar, _, _⟩ := deeIN_spec hR0
  have hNstar : 0 ≤ (deeIN p).2 := (hIstar.trans hIstar_lt_Nstar).le
  have hden := satDenom_pos p.b_pos hN
  have hδ := p.δ_pos; have hβ := p.β_pos; have hμ := p.μ_pos
  have hterm1_nn : 0 ≤ p.δ * p.β / satDenom p.b y.2 * (y.1 - (deeIN p).1) ^ 2 := by positivity
  have hterm2_nn :
      0 ≤ p.β * p.μ * (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2) := by
    rw [mul_assoc (p.β * p.μ)]
    refine mul_nonneg (mul_pos hβ hμ).le ?_
    rcases le_total (deeIN p).2 y.2 with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr ((strictMonoOn_deePsi hR0).monotoneOn hNstar hN hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr ((strictMonoOn_deePsi hR0).monotoneOn hN hNstar hle))
  unfold deeDissip
  by_cases h1 : y.1 ≠ (deeIN p).1
  · have hpos1 : 0 < p.δ * p.β / satDenom p.b y.2 * (y.1 - (deeIN p).1) ^ 2 :=
      mul_pos (div_pos (mul_pos hδ hβ) hden) (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))
    linarith
  · push Not at h1
    have h2 : y.2 ≠ (deeIN p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
    have hprod_pos : 0 < (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2) := by
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
          (sub_neg.mpr (strictMonoOn_deePsi hR0 hN hNstar hlt))
      · exact mul_pos (sub_pos.mpr hgt)
          (sub_pos.mpr (strictMonoOn_deePsi hR0 hNstar hN hgt))
    have hpos2 :
        0 < p.β * p.μ * (y.2 - (deeIN p).2) * (deePsi p y.2 - deePsi p (deeIN p).2) := by
      rw [mul_assoc (p.β * p.μ)]
      exact mul_pos (mul_pos hβ hμ) hprod_pos
    linarith

private lemma hasDerivAt_deeLyap_comp {p : SISParams} (hR0 : 1 < basicReproNumber p)
    {y : ℝ → ℝ × ℝ} {t : ℝ} (hy : HasDerivAt y (sisINField p (y t)) t)
    (hI : 0 < (y t).1) (hN : 0 < (y t).2) :
    HasDerivAt (fun s ↦ deeLyap p (y s)) (-deeDissip p (y t)) t := by
  obtain ⟨hIstar, hIstar_lt_Nstar, _, hdee_eq⟩ := deeIN_spec hR0
  have hNstar_pos : 0 < (deeIN p).2 := hIstar.trans hIstar_lt_Nstar
  have heq1 : p.β * ((deeIN p).2 - (deeIN p).1) * (deeIN p).1 / satDenom p.b (deeIN p).2 -
      (p.μ + p.δ + p.γ) * (deeIN p).1 = 0 := congrArg Prod.fst hdee_eq
  have hμδγ : p.μ + p.δ + p.γ = p.β * deePsi p (deeIN p).2 := by
    have h1 : (p.β * deePsi p (deeIN p).2 - (p.μ + p.δ + p.γ)) * (deeIN p).1 = 0 := by
      unfold deePsi
      have hring : p.β * ((deeIN p).2 - (deeIN p).1) * (deeIN p).1 / satDenom p.b (deeIN p).2 =
          p.β * (((deeIN p).2 - (deeIN p).1) / satDenom p.b (deeIN p).2) * (deeIN p).1 := by ring
      linarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  have heq2 : p.Λ - p.μ * (deeIN p).2 - p.δ * (deeIN p).1 = 0 := congrArg Prod.snd hdee_eq
  have hV1_deriv : HasDerivAt (deeLyapV1 p) (p.δ * ((y t).1 - (deeIN p).1) / (y t).1) (y t).1 := by
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / (deeIN p).1) (1 / (deeIN p).1) (y t).1 :=
      (hasDerivAt_id (y t).1).div_const (deeIN p).1
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u / (deeIN p).1))
        ((1 / (deeIN p).1) / ((y t).1 / (deeIN p).1)) (y t).1 :=
      hdiv.log (div_pos hI hIstar).ne'
    have hinner : HasDerivAt
        (fun u : ℝ ↦ u - (deeIN p).1 - (deeIN p).1 * Real.log (u / (deeIN p).1))
        (1 - (deeIN p).1 * ((1 / (deeIN p).1) / ((y t).1 / (deeIN p).1))) (y t).1 :=
      ((hasDerivAt_id (y t).1).sub_const (deeIN p).1).sub (hlog.const_mul (deeIN p).1)
    have hfull := hinner.const_mul p.δ
    refine hfull.congr_deriv ?_
    field_simp [hI.ne', hIstar.ne']
  have hV2_deriv : HasDerivAt (deeLyapV2 p)
      (p.β * (deePsi p (y t).2 - deePsi p (deeIN p).2)) (y t).2 := by
    have hcont_sub : ContinuousOn (fun v ↦ deePsi p v - deePsi p (deeIN p).2) (Ici 0) :=
      continuousOn_deePsi.sub continuousOn_const
    have huIcc_sub : uIcc (deeIN p).2 (y t).2 ⊆ Ici (0 : ℝ) := fun v hv ↦ by
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hNstar_pos.le.trans h1
      · exact hN.le.trans h1
    have hInt : IntervalIntegrable (fun v ↦ deePsi p v - deePsi p (deeIN p).2) volume
        (deeIN p).2 (y t).2 :=
      (hcont_sub.mono huIcc_sub).intervalIntegrable
    have hcont_at : ContinuousAt (fun v ↦ deePsi p v - deePsi p (deeIN p).2) (y t).2 :=
      hcont_sub.continuousAt (Ici_mem_nhds hN)
    have hmeas : StronglyMeasurableAtFilter (fun v ↦ deePsi p v - deePsi p (deeIN p).2)
        (𝓝 (y t).2) volume :=
      (hcont_sub.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi (y t).2 hN
    exact (intervalIntegral.integral_hasDerivAt_right hInt hmeas hcont_at).const_mul p.β
  have hd1 := hV1_deriv.comp t hy.fst
  have hd2 := hV2_deriv.comp t hy.snd
  refine (hd1.add hd2).congr_deriv ?_
  have hden_ne : satDenom p.b (y t).2 ≠ 0 := satDenom_ne_zero p.b_pos hN.le
  rw [sisINField_fst, sisINField_snd, hμδγ]
  dsimp [deeDissip, deePsi]
  have hΛ : p.Λ = p.μ * (deeIN p).2 + p.δ * (deeIN p).1 := by linarith
  rw [hΛ]
  field_simp [hI.ne', hden_ne]
  ring

end VolterraLyapunov

/-- **Global convergence to the endemic equilibrium**: whenever
`1 < basicReproNumber p`, every global forward ODE solution `(S(t), I(t))` of `sisField p` with
`S(0) ≥ 0` and `I(0) > 0` converges to `dee p = (S_*, I_*)` as `t → +∞`. -/
theorem tendsto_dee_of_one_lt_basicReproNumber {p : SISParams}
    (hR0 : 1 < basicReproNumber p) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 < (x 0).2) :
    Tendsto x atTop (𝓝 (dee p)) := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0.le
  obtain ⟨ε₀, hε₀, T₁, hT₁_one, hlb⟩ :=
    exists_pos_lowerBound_I_of_one_lt_basicReproNumber hR0 hx hS0 hI0
  have hT₁_nonneg : 0 ≤ T₁ := le_trans zero_le_one hT₁_one
  let y : ℝ → ℝ × ℝ := fun t ↦ siToIN (x t)
  let R : ℝ := max 2 (max ((y 0).2) (p.Λ / p.μ) + 1)
  have hy_box : ∀ t ≥ 0, 0 ≤ (y t).1 ∧ (y t).1 ≤ (y t).2 ∧ (y t).2 ≤ R := by
    intro t ht
    have hnn := hnonneg t ht
    have htb := (totalPop_bounds hx hS0 hI0.le t ht).2
    have hexp : Real.exp (-p.μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by have := p.μ_pos; nlinarith)
    have hN_le : (y t).2 ≤ max ((y 0).2) (p.Λ / p.μ) := by
      simp only [y, siToIN_apply] at htb ⊢
      rcases le_total ((x 0).1 + (x 0).2) (p.Λ / p.μ) with hle | hge
      · have h1 : (((x 0).1 + (x 0).2) - p.Λ / p.μ) * Real.exp (-p.μ * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
        exact le_trans (by linarith) (le_max_right _ _)
      · have h1 : (((x 0).1 + (x 0).2) - p.Λ / p.μ) * Real.exp (-p.μ * t) ≤
            ((x 0).1 + (x 0).2) - p.Λ / p.μ := by nlinarith
        exact le_trans (by linarith) (le_max_left _ _)
    refine ⟨by simpa [y] using hnn.2, by simp only [y, siToIN_apply]; linarith [hnn.1, hnn.2], ?_⟩
    exact hN_le.trans (le_trans (by linarith) (le_max_right 2 _))
  let K : Set (ℝ × ℝ) := Icc ε₀ R ×ˢ Icc ε₀ R
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hy_mem_K : ∀ t ≥ T₁, y t ∈ K := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT₁_nonneg.trans ht
    have hb := hy_box t ht0
    have hlow : ε₀ ≤ (y t).1 := by simpa [y] using hlb t ht
    exact ⟨⟨hlow, hb.2.1.trans hb.2.2⟩, ⟨hlow.trans hb.2.1, hb.2.2⟩⟩
  have hy_deriv : ∀ t ≥ T₁, HasDerivAt y (sisINField p (y t)) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₁_one.trans ht)
    have hd := siToIN.hasFDerivAt.comp_hasDerivAt t
      ((hx.2.2 t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos))
    have hconj := siToIN_conj_sisField p (y t)
    simp only [y, ContinuousLinearEquiv.symm_apply_apply] at hconj
    change HasDerivAt y (siToIN (sisField p (x t))) t at hd
    rwa [hconj] at hd
  let V : ℝ → ℝ := fun t ↦ deeLyap p (y t)
  let V' : ℝ → ℝ := fun t ↦ -deeDissip p (y t)
  have hV_deriv : ∀ t ≥ T₁, HasDerivAt V (V' t) t := fun t ht ↦ by
    have hmem := hy_mem_K t ht
    exact hasDerivAt_deeLyap_comp hR0 (hy_deriv t ht)
      (hε₀.trans_le hmem.1.1) (hε₀.trans_le hmem.2.1)
  have hV_cont : ContinuousOn V (Ici T₁) :=
    fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
  have hV_anti : AntitoneOn V (Ici T₁) := fun a ha b _ hab ↦ by
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hV_cont.mono fun s hs ↦ ha.trans hs)
      (fun s hs ↦ (hV_deriv s (ha.trans hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hmem := hy_mem_K s (ha.trans hs)
        have hnn := deeDissip_nonneg hR0 (hε₀.le.trans hmem.2.1)
        simp only [V', neg_zero, zero_mul]
        linarith)
      hab
    simpa using hgr
  have hV_bdd : BddBelow (V '' Ici T₁) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmem := hy_mem_K t ht
    exact deeLyap_nonneg hR0 (hε₀.trans_le hmem.1.1) (hε₀.le.trans hmem.2.1)
  have hV_lim : ∃ L : ℝ, Tendsto V atTop (𝓝 L) := by
    let L : ℝ := sInf (V '' Ici T₁)
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hne : (V '' Ici T₁).Nonempty := ⟨V T₁, T₁, le_rfl, rfl⟩
    obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨T, fun s hs ↦ ?_⟩
    have hs1 : T₁ ≤ s := hT.trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hV_bdd ⟨s, hs1, rfl⟩))]
    linarith [hV_anti hT hs1 hs]
  obtain ⟨L, hVL⟩ := hV_lim
  have hK_N_nonneg : ∀ u ∈ K, (0 : ℝ) ≤ u.2 := fun u hu ↦ hε₀.le.trans hu.2.1
  have hfield_cont : ContinuousOn (sisINField p) K := by
    have hden_cont : ContinuousOn (fun u : ℝ × ℝ ↦ satDenom p.b u.2) K :=
      continuousOn_satDenom_Ici.comp continuousOn_snd fun u hu ↦ hK_N_nonneg u hu
    have hfst : ContinuousOn (fun u : ℝ × ℝ ↦ (sisINField p u).1) K := by
      rw [sisINField_def]
      exact (((continuousOn_const.mul (continuousOn_snd.sub continuousOn_fst)).mul
        continuousOn_fst).div hden_cont fun u hu ↦
          satDenom_ne_zero p.b_pos (hK_N_nonneg u hu)).sub
        (continuousOn_const.mul continuousOn_fst)
    have hsnd : ContinuousOn (fun u : ℝ × ℝ ↦ (sisINField p u).2) K := by
      rw [sisINField_def]
      exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_snd)).sub
        (continuousOn_const.mul continuousOn_fst)
    exact hfst.prodMk hsnd
  obtain ⟨M, hMK⟩ := (hK_compact.image_of_continuousOn hfield_cont).isBounded.exists_norm_le
  have hy_uc : UniformContinuousOn y (Ici T₁) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / M', div_pos hε hM'_pos, fun s hs t ht hdist ↦ ?_⟩
    have hlip := (convex_Ici T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hy_deriv r hr).hasDerivWithinAt)
      (fun r hr ↦ hMK (sisINField p (y r)) ⟨y r, hy_mem_K r hr, rfl⟩)
      ht hs
    rw [Real.norm_eq_abs] at hlip
    rw [dist_eq_norm]
    calc ‖y s - y t‖ ≤ M * |s - t| := hlip
      _ ≤ M' * |s - t| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
      _ < M' * (ε / M') := mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hdist) hM'_pos
      _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
  have hD_cont : ContinuousOn (deeDissip p) K := by
    have hden_cont : ContinuousOn (fun u : ℝ × ℝ ↦ satDenom p.b u.2) K :=
      continuousOn_satDenom_Ici.comp continuousOn_snd fun u hu ↦ hK_N_nonneg u hu
    have hpsi_cont : ContinuousOn (fun u : ℝ × ℝ ↦ deePsi p u.2) K :=
      continuousOn_deePsi.comp continuousOn_snd fun u hu ↦ hK_N_nonneg u hu
    unfold deeDissip
    exact ((continuousOn_const.div hden_cont fun u hu ↦
        satDenom_ne_zero p.b_pos (hK_N_nonneg u hu)).mul
      ((continuousOn_fst.sub continuousOn_const).pow 2)).add
      ((continuousOn_const.mul (continuousOn_snd.sub continuousOn_const)).mul
        (hpsi_cont.sub continuousOn_const))
  have hV'_uc : UniformContinuousOn V' (Ici T₁) :=
    (hK_compact.uniformContinuousOn_of_continuous hD_cont.neg).comp hy_uc hy_mem_K
  have hV'_lim : Tendsto V' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hV_cont hVL
      (fun t ht ↦ (hV_deriv t ht).hasDerivWithinAt) hV'_uc
  have hD_lim : Tendsto (fun t ↦ deeDissip p (y t)) atTop (𝓝 0) := by
    simpa [V'] using hV'_lim.neg
  have hy_lim : Tendsto y atTop (𝓝 (deeIN p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Kε : Set (ℝ × ℝ) := K ∩ {u : ℝ × ℝ | ε ≤ dist u (deeIN p)}
    have hKε_compact : IsCompact Kε :=
      hK_compact.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    by_cases hne : Kε.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := hKε_compact.exists_isMinOn hne (hD_cont.mono inter_subset_left)
      have hu₀_ne : u₀ ≠ deeIN p := fun heq ↦ by
        have hle : ε ≤ dist u₀ (deeIN p) := hu₀.2
        rw [heq, dist_self] at hle; linarith
      have hm_pos : 0 < deeDissip p u₀ :=
        deeDissip_pos_of_ne hR0 (hK_N_nonneg u₀ hu₀.1) hu₀_ne
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hD_lim (deeDissip p u₀) hm_pos
      refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
      by_contra hnot
      have hge : ε ≤ dist (y t) (deeIN p) := not_lt.mp hnot
      have hmem : y t ∈ Kε := ⟨hy_mem_K t ((le_max_left T₁ T₂).trans ht), hge⟩
      have hle_min : deeDissip p u₀ ≤ deeDissip p (y t) := hmin hmem
      have hlt := hT₂ t ((le_max_right T₁ T₂).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (deeDissip_nonneg hR0 (hK_N_nonneg _ hmem.1))]
        at hlt
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨T₁, fun t ht ↦ ?_⟩
      by_contra hnot
      have hmem : y t ∈ Kε := ⟨hy_mem_K t ht, not_lt.mp hnot⟩
      rw [hne] at hmem
      exact hmem
  have hx_lim := (siToIN.symm.continuous.tendsto (deeIN p)).comp hy_lim
  simpa [y, deeIN_def, Function.comp_def] using hx_lim

/-! ### 3. Global Asymptotic Stability Theorems for `dee` and `deeIN` -/

/-- **Theorem 2.2**: when `1 < basicReproNumber p`, the disease-endemic
equilibrium `dee p = (S_*, I_*)` is globally asymptotically stable in
`{x ∈ feasibleRegion p | 0 < x.2}` for `sisField p`. -/
theorem isGloballyAsymptoticallyStable_dee {p : SISParams}
    (hR0 : 1 < basicReproNumber p) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p)
      {x ∈ feasibleRegion p | 0 < x.2} (dee p) :=
  ⟨⟨dee_mem_feasibleRegion hR0, (dee_spec hR0).2.1⟩,
    (isLocallyAsymptoticallyStable_dee hR0).isLyapunovStable,
    fun _ hx hx0 ↦ tendsto_dee_of_one_lt_basicReproNumber hR0 hx hx0.1.1 hx0.2⟩

/-- **Theorem 2.2** (full positive-infectious quadrant): when
`1 < basicReproNumber p`, `dee p = (S_*, I_*)` is globally asymptotically stable in
`{x ∈ nonnegQuadrant | 0 < x.2}` for `sisField p`. -/
theorem isGloballyAsymptoticallyStable_nonnegQuadrant_posI_dee {p : SISParams}
    (hR0 : 1 < basicReproNumber p) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p)
      {x ∈ nonnegQuadrant | 0 < x.2} (dee p) :=
  ⟨⟨⟨(dee_spec hR0).1.le, (dee_spec hR0).2.1.le⟩, (dee_spec hR0).2.1⟩,
    (isLocallyAsymptoticallyStable_dee hR0).isLyapunovStable,
    fun _ hx hx0 ↦ tendsto_dee_of_one_lt_basicReproNumber hR0 hx hx0.1.1 hx0.2⟩

/-- **Theorem 2.2** (`(I, N)` coordinates): when `1 < basicReproNumber p`,
`deeIN p = (I_*, N_*)` is globally asymptotically stable in
`{y ∈ feasibleRegionIN p | 0 < y.1}` for `sisINField p`. -/
theorem isGloballyAsymptoticallyStableIN_dee {p : SISParams}
    (hR0 : 1 < basicReproNumber p) :
    ODE.IsGloballyAsymptoticallyStableIn (sisINField p)
      {y ∈ feasibleRegionIN p | 0 < y.1} (deeIN p) := by
  refine ⟨⟨?_, (deeIN_spec hR0).1⟩,
    (isLocallyAsymptoticallyStable_deeIN hR0).isLyapunovStable, fun y hy hy0 ↦ ?_⟩
  · rw [deeIN_def, siToIN_mem_feasibleRegionIN_iff]
    exact dee_mem_feasibleRegion hR0
  · let x : ℝ → ℝ × ℝ := fun t ↦ siToIN.symm (y t)
    have hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
        have hd : HasDerivWithinAt (fun τ ↦ siToIN.symm (y τ))
            (siToIN.symm (sisINField p (y t))) (Ici 0) t :=
          siToIN.symm.hasFDerivAt.comp_hasDerivWithinAt t (hy.2.2 t ht)
        have hy_eq : y t = siToIN (siToIN.symm (y t)) := (siToIN.apply_symm_apply (y t)).symm
        rw [hy_eq, sisField_conj_sisINField] at hd; exact hd⟩
    have hS0 : 0 ≤ (x 0).1 := by
      obtain ⟨_, hIN, _, _⟩ := hy0.1
      simp only [x, siToIN_symm_apply]; linarith
    have hI0 : 0 < (x 0).2 := by simpa [x] using hy0.2
    have hy_lim : Tendsto (fun t ↦ siToIN (x t)) atTop (𝓝 (siToIN (dee p))) :=
      (siToIN.continuous.tendsto (dee p)).comp
        (tendsto_dee_of_one_lt_basicReproNumber hR0 hx hS0 hI0)
    simp only [x, ContinuousLinearEquiv.apply_symm_apply] at hy_lim
    rwa [← deeIN_def] at hy_lim

end Papers.arxiv_2609_29567
