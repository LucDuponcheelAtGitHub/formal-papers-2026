module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17400.Strategyproofness

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Concavity and Explicit Global $\varepsilon$-Strategyproofness Constants

This module formalizes Appendix B.5 and Appendix C of `arXiv:2606.17400v1`:
- Interior slot-width smoothness (`lem:width_smoothness`, `eq:width_smoothness`) and convergence
  of peak slot occupancy to $\nu^{\mathrm{peak}} / \mu$.
- Shape function $\phi(z) = (z - 1)(2z - 1)/z^2$ (`phi`), slotwise concavity coefficient
  $\kappa_g$ (`SlotGrid.kappaG`), exact factor-1 smoothness correction `concavityRemainder`
  (`eq:Rnu_def`), strict discrete concavity (`lem:g_concavity`, `cor:g_concavity_uniform`), and
  concavity telescoping (`eq:Dk_telescoped`, `eq:g_kstar_bound`).
- Explicit global constant $C_\varepsilon$ (`eq:eps_constants`) and the global quadratic bound
  `thm:eps_quadratic_global` (`eq:eps_quadratic_global`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 4.3 (Theorem 1, Eq. (33)--(34), `paper.tex:1482-1509`),
  Appendix B.5 (Lemma 5, Lemma 6, Corollary 1, Eq. (60)--(64), Eq. (86)--(87),
  `paper.tex:2669-2760`), and Appendix C (Eq. (107), `paper.tex:3391-3508`).

## Formalization Notes

- Lemma 5 (`paper.tex:2669-2700`) states $|W_\Delta(s_{i+1}) - W_\Delta(s_i)| \le L_\nu
  \Delta^2 / \mu$ for all adjacent active slots, overlooking jumps across $\theta^\pm$ when
  $\nu(\theta^\pm) > 0$. `widthSmoothness_interior` restricts to interior adjacent slots
  contained in $[\theta^-, \theta^+]$, matching `counterexample_lem_width_smoothness`.
- Lemma 6 (`paper.tex:2710-2742`, `2765-2776`) claims $\kappa_g(s_i) > 0$ for every active slot
  $d(s_i) > 0$; however, $\phi(z)$ decreases from $+\infty$ to $0$ on $(0, 1/2)$, so lightly loaded
  active slots with $W_\Delta(s_i) < \Delta$ can have $\kappa_g(s_i) < 0$ (witnessed by
  `counterexample_lem_g_concavity`). `kappaG_ge_of_congested` / `kappaG_pos_of_congested` restrict
  to congested slots ($W_\Delta(s_i) \ge \Delta$), and `marginalGain_second_diff_le`,
  `marginalGain_second_diff_uniform` (Corollary 1, `paper.tex:2744-2760`), and
  `epsStrategyproofParam_le_quadratic` (Theorem 1) are formulated on $\mathcal{T} = [0, T]$
  ($t_0 = 0$, matching `(C3)--(C4)` on $[-T, T]$). See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

private lemma integral_pow_unit (n : ℕ) :
    (∫ v in (0 : ℝ)..1, (v : ℝ) ^ n) = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (v ^ n) v := fun v _ ↦ by
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) v).div_const ((n : ℝ) + 1) using 1
    push_cast; field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow n).intervalIntegrable 0 1)]
  simp

private lemma integral_id_unit : (∫ v in (0 : ℝ)..1, (v : ℝ)) = 1 / 2 := by
  have h := integral_pow_unit 1; norm_num at h; exact h

private lemma integral_sq_unit : (∫ v in (0 : ℝ)..1, (v : ℝ) ^ 2) = 1 / 3 := by
  have h := integral_pow_unit 2; norm_num at h; exact h

namespace SlotGrid

/-! ### Appendix B.5: Width Smoothness, Discrete Concavity, and Global Bound -/

/-- Interior slot-width smoothness (`lem:width_smoothness`, `eq:width_smoothness`): for any pair
of adjacent slots whose closures lie inside $[\theta^-, \theta^+]$,
$|W_\Delta(s_{i+1}) - W_\Delta(s_i)| \le L_\nu \Delta^2 / \mu$. -/
theorem widthSmoothness_interior {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) {i : ℕ}
    (hL : d.thetaMin ≤ g.slotLeft i) (hR : g.slotRight (i + 1) ≤ d.thetaMax) :
    |g.slotWidth d (i + 1) - g.slotWidth d i| ≤ d.lipConst * g.delta ^ 2 / d.mu := by
  rw [g.slotWidth_def, g.slotWidth_def, ← sub_div, abs_div, abs_of_pos d.mu_pos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt d.mu_pos)
  have hd_eq : ∀ m : ℕ, g.slotDemand d m = ∫ u in (0 : ℝ)..g.delta, d.nu (g.slotLeft m + u) := by
    intro m
    rw [g.slotDemand_def]
    have hc := intervalIntegral.integral_comp_add_left d.nu (g.slotLeft m)
      (a := (0 : ℝ)) (b := g.delta)
    rw [add_zero, show g.slotLeft m + g.delta = g.slotRight m by
      rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]; ring] at hc
    exact hc.symm
  have hint_m : ∀ m : ℕ, IntervalIntegrable (fun u ↦ d.nu (g.slotLeft m + u)) volume 0 g.delta :=
    fun m ↦ by
      simpa using (d.intervalIntegrable_nu (g.slotLeft m) (g.slotLeft m + g.delta)).comp_add_left
        (g.slotLeft m)
  rw [hd_eq (i + 1), hd_eq i, ← intervalIntegral.integral_sub (hint_m (i + 1)) (hint_m i)]
  have hd_nn : 0 ≤ g.delta := le_of_lt g.delta_pos
  calc |∫ u in (0 : ℝ)..g.delta, (d.nu (g.slotLeft (i + 1) + u) - d.nu (g.slotLeft i + u))|
      ≤ ∫ u in (0 : ℝ)..g.delta, |d.nu (g.slotLeft (i + 1) + u) - d.nu (g.slotLeft i + u)| :=
        intervalIntegral.abs_integral_le_integral_abs hd_nn
    _ ≤ ∫ _u in (0 : ℝ)..g.delta, d.lipConst * g.delta := by
        refine intervalIntegral.integral_mono_on hd_nn ((hint_m (i + 1)).sub (hint_m i)).abs
          intervalIntegrable_const fun u hu ↦ ?_
        have hstep : g.slotLeft (i + 1) = g.slotLeft i + g.delta := by
          rw [g.slotLeft_def, g.slotLeft_def]; push_cast; ring
        have hright1 : g.slotLeft (i + 1) + g.delta = g.slotRight (i + 1) := by
          rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]; ring
        have hmem1 : g.slotLeft (i + 1) + u ∈ Icc d.thetaMin d.thetaMax :=
          ⟨by linarith [hu.1, g.delta_pos], by linarith [hu.2, hright1]⟩
        have hmem2 : g.slotLeft i + u ∈ Icc d.thetaMin d.thetaMax :=
          ⟨by linarith [hu.1], by linarith [hu.2, hstep, hright1, g.delta_pos]⟩
        have hlip := d.nu_lipschitz _ hmem1 _ hmem2
        have hdiff : (g.slotLeft (i + 1) + u) - (g.slotLeft i + u) = g.delta := by linarith
        rwa [hdiff, abs_of_pos g.delta_pos] at hlip
    _ = d.lipConst * g.delta ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Uniform upper bound on slot occupancy ratio (`lem:width_smoothness`). -/
theorem slotWidth_div_delta_le_peakRatio {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.slotWidth d i / g.delta ≤ d.peakRate / d.mu :=
  (div_le_iff₀ g.delta_pos).mpr (g.slotWidth_le_peakRatio_mul_delta d i)

/-- Peak slot occupancy lower bound (`lem:width_smoothness`): whenever $2\Delta \le \theta^+ -
\theta^-$, some slot $i < M$ attains occupancy ratio within $2 L_\nu \Delta / \mu$ of
$\nu^{\mathrm{peak}}/\mu$, establishing $\max_{i < M} d(s_i)/(\mu\Delta) \to
\nu^{\mathrm{peak}}/\mu$ as $\Delta \to 0$. -/
theorem exists_slotWidth_div_delta_ge {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (hΔ : 2 * g.delta ≤ d.supportWidth) :
    ∃ i < g.M, d.peakRate / d.mu - 2 * d.lipConst * g.delta / d.mu ≤
      g.slotWidth d i / g.delta := by
  have hd : 0 < g.delta := g.delta_pos
  have hsw : 2 * g.delta ≤ d.thetaMax - d.thetaMin := by rwa [d.supportWidth_def] at hΔ
  set i₀ := Nat.ceil (d.thetaMin / g.delta)
  set fMax := Nat.floor (d.thetaMax / g.delta)
  have hfMax_ge : 2 ≤ fMax := Nat.le_floor (by
    have h2 : (2 : ℝ) ≤ d.thetaMax / g.delta :=
      (le_div_iff₀ hd).mpr (by linarith [d.thetaMin_nonneg])
    exact_mod_cast h2)
  set i₁ := fMax - 1
  have hi1_succ : i₁ + 1 = fMax := Nat.sub_add_cancel (by omega)
  have hi0_lo : d.thetaMin ≤ g.slotLeft i₀ := by
    rw [g.slotLeft_def, ← div_le_iff₀ hd]; exact Nat.le_ceil _
  have hi0_hi : g.slotLeft i₀ < d.thetaMin + g.delta := by
    have hlt := (mul_lt_mul_iff_left₀ hd).mpr
      (Nat.ceil_lt_add_one (div_nonneg d.thetaMin_nonneg (le_of_lt hd)))
    rw [g.slotLeft_def]; rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hd), one_mul] at hlt
  have hi1_hi : g.slotRight i₁ ≤ d.thetaMax := by
    rw [g.slotRight_def, hi1_succ, ← le_div_iff₀ hd]
    exact Nat.floor_le (div_nonneg (le_trans d.thetaMin_nonneg (le_of_lt d.thetaMin_lt_thetaMax))
      (le_of_lt hd))
  have hi1_lo : d.thetaMax < g.slotRight i₁ + g.delta := by
    have hlt := (mul_lt_mul_iff_left₀ hd).mpr (Nat.lt_floor_add_one (d.thetaMax / g.delta))
    rw [g.slotRight_def, hi1_succ]; rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hd), one_mul] at hlt
  have hi1_lt_M : i₁ < g.M := by
    have h1 : ((i₁ + 1 : ℕ) : ℝ) ≤ (g.M : ℝ) := (mul_le_mul_iff_left₀ hd).mp (by
      rw [g.M_mul_delta, ← g.slotRight_def]; exact le_trans hi1_hi d.thetaMax_le_T)
    have : i₁ + 1 ≤ g.M := by exact_mod_cast h1
    omega
  have hi0_le_i1 : i₀ ≤ i₁ := by
    have h1 : (i₀ : ℝ) < ((i₁ + 1 : ℕ) : ℝ) := (mul_lt_mul_iff_left₀ hd).mp (by
      rw [← g.slotLeft_def, ← g.slotRight_def]; linarith)
    have : i₀ < i₁ + 1 := by exact_mod_cast h1
    omega
  obtain ⟨θs, hθs_mem, hθs_peak⟩ := d.exists_peakRate
  have hθs0T : θs ∈ Icc 0 T :=
    ⟨le_trans d.thetaMin_nonneg hθs_mem.1, le_trans hθs_mem.2 d.thetaMax_le_T⟩
  set r := (g.roundIdx θs).1
  have hr_mem : θs ∈ Icc (g.slotLeft r) (g.slotRight r) := by
    have hbd := abs_le.mp (by simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθs0T)
    rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  set i := min i₁ (max i₀ r)
  have hi_ge : i₀ ≤ i := le_min hi0_le_i1 (le_max_left i₀ r)
  have hi_le : i ≤ i₁ := min_le_left i₁ (max i₀ r)
  have hslot_sub : Icc (g.slotLeft i) (g.slotRight i) ⊆ Icc d.thetaMin d.thetaMax := fun θ hθ ↦ by
    have h1 : g.slotLeft i₀ ≤ g.slotLeft i := by
      rw [g.slotLeft_def, g.slotLeft_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi_ge) (le_of_lt hd)
    have h2 : g.slotRight i ≤ g.slotRight i₁ := by
      rw [g.slotRight_def, g.slotRight_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hi_le) (le_of_lt hd)
    exact ⟨le_trans hi0_lo (le_trans h1 hθ.1), le_trans hθ.2 (le_trans h2 hi1_hi)⟩
  have hdist : ∀ θ ∈ Icc (g.slotLeft i) (g.slotRight i), |θ - θs| ≤ 2 * g.delta := fun θ hθ ↦ by
    have hlen : g.slotRight i - g.slotLeft i = g.delta := by
      rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]; ring
    by_cases h1 : r < i₀
    · have hi_eq : i = i₀ := by dsimp [i]; omega
      rw [hi_eq] at hθ hlen
      have hr_le : g.slotRight r ≤ g.slotLeft i₀ := by
        rw [g.slotRight_def, g.slotLeft_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h1) (le_of_lt hd)
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hr_mem.2, hθs_mem.1, hi0_hi]
    · by_cases h2 : i₁ < r
      · have hi_eq : i = i₁ := by dsimp [i]; omega
        rw [hi_eq] at hθ hlen
        have hr_ge : g.slotRight i₁ ≤ g.slotLeft r := by
          rw [g.slotRight_def, g.slotLeft_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h2) (le_of_lt hd)
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hr_mem.1, hθs_mem.2, hi1_lo]
      · have hi_eq : i = r := by dsimp [i]; omega
        rw [hi_eq] at hθ hlen
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hr_mem.1, hr_mem.2, hd]
  refine ⟨i, lt_of_le_of_lt hi_le hi1_lt_M, ?_⟩
  rw [g.slotWidth_def, g.slotDemand_def, div_div]
  have hint_ge : (d.peakRate - 2 * d.lipConst * g.delta) * g.delta ≤
      ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ := by
    calc (d.peakRate - 2 * d.lipConst * g.delta) * g.delta
        = ∫ _θ in g.slotLeft i..g.slotRight i, (d.peakRate - 2 * d.lipConst * g.delta) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, g.slotLeft_eq_slotCenter_sub,
              g.slotRight_eq_slotCenter_add]; ring
      _ ≤ ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ :=
            intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
              intervalIntegrable_const (d.intervalIntegrable_nu _ _) fun θ hθ ↦ by
                have hlip := d.nu_lipschitz θ (hslot_sub hθ) θs hθs_mem
                rw [hθs_peak] at hlip
                have hmul := mul_le_mul_of_nonneg_left (hdist θ hθ) d.lipConst_nonneg
                linarith [(abs_le.mp hlip).1]
  have hdiv := div_le_div_of_nonneg_right hint_ge (le_of_lt (mul_pos d.mu_pos hd))
  have hsimp : (d.peakRate - 2 * d.lipConst * g.delta) * g.delta / (d.mu * g.delta) =
      d.peakRate / d.mu - 2 * d.lipConst * g.delta / d.mu := by
    field_simp [ne_of_gt d.mu_pos, ne_of_gt hd]
  linarith

end SlotGrid

/-- Peakedness-to-curvature threshold function $\phi(z) = (z - 1)(2z - 1) / z^2$
(`eq:kappa_g_positivity`, `app:regime`). -/
@[expose] noncomputable def phi (z : ℝ) : ℝ := (z - 1) * (2 * z - 1) / z ^ 2

theorem phi_def (z : ℝ) : phi z = (z - 1) * (2 * z - 1) / z ^ 2 := rfl

/-- Equivalent parameterization $\phi(z) = \eta + \eta^2$ with $\eta = 1 - 1/z$
(`eq:cc_regime`, `app:regime`). -/
theorem phi_eq_eta {z : ℝ} (hz : z ≠ 0) : phi z = (1 - 1 / z) + (1 - 1 / z) ^ 2 := by
  rw [phi_def]; field_simp [hz]; ring

theorem strictMonoOn_phi : StrictMonoOn phi (Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hypos : 0 < y := lt_trans hxpos hxy
  rw [phi_eq_eta (ne_of_gt hxpos), phi_eq_eta (ne_of_gt hypos)]
  set η₁ := 1 - 1 / x
  set η₂ := 1 - 1 / y
  have h1_nn : 0 ≤ η₁ := sub_nonneg.mpr ((div_le_one hxpos).mpr hx)
  have h12 : η₁ < η₂ := by dsimp [η₁, η₂]; linarith [one_div_lt_one_div_of_lt hxpos hxy]
  nlinarith

theorem phi_lt_three_quarters {z : ℝ} (hz : z ∈ Ioo (1 : ℝ) 2) : phi z < 3 / 4 := by
  have hzpos : 0 < z := lt_trans zero_lt_one hz.1
  rw [phi_eq_eta (ne_of_gt hzpos)]
  have h1 : 0 < 1 - 1 / z := sub_pos.mpr ((div_lt_one hzpos).mpr hz.1)
  have h2 : 1 - 1 / z < 1 / 2 := by linarith [one_div_lt_one_div_of_lt hzpos hz.2]
  nlinarith

/-- Abstract discrete concavity telescoping lemma (`eq:Dk_telescoped`, `eq:g_kstar_bound`):
if `g_seq 0 = 0`, its forward differences `D j = g_seq (j + 1) - g_seq j` satisfy the linear
seed `D j ≤ C₀ * (j + 1)` and strict discrete concavity `D k - D (k - 1) ≤ -γ` with `γ > 0`,
then for `kBar = ⌈C₀ / γ⌉` and every `k ≤ N`,
`g_seq k ≤ (kBar * (kBar + 1) / 2) * C₀`. -/
theorem telescoping_bound_of_concavity {gSeq : ℕ → ℝ} {N : ℕ} {C₀ γ : ℝ}
    (h0 : gSeq 0 = 0) (hC0 : 0 ≤ C₀) (hγ : 0 < γ)
    (hseed : ∀ j < N, gSeq (j + 1) - gSeq j ≤ C₀ * ((j : ℝ) + 1))
    (hconc : ∀ k, 1 ≤ k → k < N →
      (gSeq (k + 1) - gSeq k) - (gSeq k - gSeq (k - 1)) ≤ -γ) :
    ∀ k ≤ N, gSeq k ≤ ((Nat.ceil (C₀ / γ) : ℝ) * ((Nat.ceil (C₀ / γ) : ℝ) + 1) / 2) * C₀ := by
  set kBar := Nat.ceil (C₀ / γ)
  have hD_le : ∀ k < N, gSeq (k + 1) - gSeq k ≤ C₀ - (k : ℝ) * γ := fun k ↦ by
    induction k with
    | zero => intro hk; simpa using hseed 0 hk
    | succ k ih =>
      intro hk1
      have h1 := ih (Nat.lt_of_succ_lt hk1)
      have h2 := hconc (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk1
      simp only [Nat.add_sub_cancel] at h2
      push_cast; linarith
  have hD_nonpos : ∀ k, kBar ≤ k → k < N → gSeq (k + 1) - gSeq k ≤ 0 := fun k hk hkN ↦ by
    have h1 := hD_le k hkN
    have h3 : C₀ ≤ (k : ℝ) * γ :=
      (div_le_iff₀ hγ).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hk))
    linarith
  have hsum_range : ∀ m : ℕ, (∑ j ∈ Finset.range m, ((j : ℝ) + 1)) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hle_prefix : ∀ m ≤ kBar, m ≤ N →
      gSeq m ≤ ((kBar : ℝ) * ((kBar : ℝ) + 1) / 2) * C₀ := fun m hmk hmN ↦ by
    have htel : gSeq m = ∑ j ∈ Finset.range m, (gSeq (j + 1) - gSeq j) := by
      clear hmk hmN
      induction m with
      | zero => simp [h0]
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [htel]
    calc ∑ j ∈ Finset.range m, (gSeq (j + 1) - gSeq j)
        ≤ ∑ j ∈ Finset.range m, C₀ * ((j : ℝ) + 1) :=
          Finset.sum_le_sum fun j hj ↦ hseed j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmN)
      _ ≤ ∑ j ∈ Finset.range kBar, C₀ * ((j : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk)
            (fun j _ _ ↦ mul_nonneg hC0 (by positivity))
      _ = C₀ * ∑ j ∈ Finset.range kBar, ((j : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
      _ = ((kBar : ℝ) * ((kBar : ℝ) + 1) / 2) * C₀ := by rw [hsum_range]; ring
  have hdec : ∀ r : ℕ, kBar + r ≤ N → gSeq (kBar + r) ≤ gSeq kBar := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hrN
      have hstep := hD_nonpos (kBar + r) (Nat.le_add_right kBar r) (by omega)
      have hprev := ih (by omega)
      rw [← Nat.add_assoc]; linarith
  intro k hkN
  by_cases hle : k ≤ kBar
  · exact hle_prefix k hle hkN
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hle)
    exact le_trans (hdec r hkN) (hle_prefix kBar le_rfl (by omega))

namespace SlotGrid

/-- Slotwise discrete concavity coefficient $\kappa_g(s_i) = \ddot{c}_{\min} W_i^2 -
\ddot{c}_{\max} (W_i - \Delta)(2W_i - \Delta)$ (`eq:kappa_g_def`). -/
@[expose] noncomputable def kappaG {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (i : ℕ) : ℝ :=
  c.ddotMin * g.slotWidth d i ^ 2 -
    c.ddotMax * (g.slotWidth d i - g.delta) * (2 * g.slotWidth d i - g.delta)

theorem kappaG_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (i : ℕ) :
    g.kappaG d c i =
      c.ddotMin * g.slotWidth d i ^ 2 -
        c.ddotMax * (g.slotWidth d i - g.delta) * (2 * g.slotWidth d i - g.delta) := rfl

/-- Factorization $\kappa_g(s_i) = \ddot{c}_{\max} W_i^2 [\ddot{c}_{\min}/\ddot{c}_{\max} -
\phi(W_i/\Delta)]$ (`paper.tex:2767`). -/
theorem kappaG_eq_factor {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i : ℕ} (hw : g.slotWidth d i ≠ 0) :
    g.kappaG d c i =
      c.ddotMax * g.slotWidth d i ^ 2 *
        (c.ddotMin / c.ddotMax - phi (g.slotWidth d i / g.delta)) := by
  rw [g.kappaG_def d c, phi_def]
  have hd : g.delta ≠ 0 := ne_of_gt g.delta_pos
  have hc : c.ddotMax ≠ 0 := ne_of_gt (c.ddotMax_pos g.T_pos)
  field_simp [hw, hd, hc]

/-- Quantitative lower bound and positivity of $\kappa_g(s_i)$ on any congested slot
($W_\Delta(s_i) \ge \Delta$) under the curvature condition
$\phi(\nu^{\mathrm{peak}}/\mu) < \ddot{c}_{\min}/\ddot{c}_{\max}$
(`eq:kappa_g_positivity`). -/
theorem kappaG_ge_of_congested {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i : ℕ} (hcong : g.delta ≤ g.slotWidth d i)
    (hcurv : phi (d.peakRate / d.mu) < c.ddotMin / c.ddotMax) :
    c.ddotMax * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)) * g.delta ^ 2 ≤
      g.kappaG d c i := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  have hw_pos : 0 < g.slotWidth d i := lt_of_lt_of_le g.delta_pos hcong
  rw [g.kappaG_eq_factor d c (ne_of_gt hw_pos)]
  have h1 : 1 ≤ g.slotWidth d i / g.delta := (one_le_div g.delta_pos).mpr hcong
  have h2 : g.slotWidth d i / g.delta ≤ d.peakRate / d.mu := g.slotWidth_div_delta_le_peakRatio d i
  have hphi : phi (g.slotWidth d i / g.delta) ≤ phi (d.peakRate / d.mu) :=
    strictMonoOn_phi.monotoneOn h1 (le_trans h1 h2) h2
  have hmargin : 0 < c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu) := sub_pos.mpr hcurv
  have hsq : g.delta ^ 2 ≤ g.slotWidth d i ^ 2 := by nlinarith [g.delta_pos]
  calc c.ddotMax * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)) * g.delta ^ 2
      = (c.ddotMax * g.delta ^ 2) * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)) := by ring
    _ ≤ (c.ddotMax * g.slotWidth d i ^ 2) *
          (c.ddotMin / c.ddotMax - phi (g.slotWidth d i / g.delta)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (le_of_lt hdmax_pos))
          (by linarith) (le_of_lt hmargin) (mul_nonneg (le_of_lt hdmax_pos) (sq_nonneg _))

theorem kappaG_pos_of_congested {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i : ℕ} (hcong : g.delta ≤ g.slotWidth d i)
    (hcurv : phi (d.peakRate / d.mu) < c.ddotMin / c.ddotMax) :
    0 < g.kappaG d c i := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  have hge := g.kappaG_ge_of_congested d c hcong hcurv
  have hpos : 0 < c.ddotMax * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)) * g.delta ^ 2 :=
    mul_pos (mul_pos hdmax_pos (sub_pos.mpr hcurv)) (sq_pos_of_pos g.delta_pos)
  linarith

/-- Explicit smoothness correction $R_\nu(\Delta) = (\dot{c}_{\max} L_\nu / \mu)\Delta^2 +
\mathcal{O}(\Delta^3)$ in the discrete concavity bound (`eq:Rnu_def`). -/
@[expose] noncomputable def concavityRemainder {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) : ℝ :=
  (c.cDotMax * d.lipConst / d.mu) * g.delta ^ 2 +
    4 * c.ddotMax * (d.peakRate / d.mu) * (d.lipConst / d.mu) * g.delta ^ 3 +
    (1 / 3) * c.ddotMax * (d.lipConst / d.mu) ^ 2 * g.delta ^ 4

theorem concavityRemainder_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.concavityRemainder d c =
      (c.cDotMax * d.lipConst / d.mu) * g.delta ^ 2 +
        4 * c.ddotMax * (d.peakRate / d.mu) * (d.lipConst / d.mu) * g.delta ^ 3 +
        (1 / 3) * c.ddotMax * (d.lipConst / d.mu) ^ 2 * g.delta ^ 4 := rfl

private lemma abs_profileDeriv_sub_le_cDotMax_of_hcurv {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (hcurv : phi (d.peakRate / d.mu) < c.ddotMin / c.ddotMax)
    {θ s : ℝ} (hθ : θ ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |c.profileDeriv (θ - d.cumArrivalOffset s) -
        c.profileDeriv (s - d.cumArrivalOffset s)| ≤ c.cDotMax := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos d.T_pos
  set a := d.cumArrivalOffset s
  have ha0 : 0 ≤ a := d.cumArrivalOffset_nonneg s
  have haT : a ≤ T := d.cumArrivalOffset_le_T s
  set η := 1 - d.mu / d.peakRate
  have hcurv_mul : c.ddotMax * η ≤ c.ddotMin := by
    have hphi := phi_eq_eta (ne_of_gt (div_pos d.peakRate_pos d.mu_pos))
    have h1 : 1 - 1 / (d.peakRate / d.mu) = η := by simp [η]
    rw [h1] at hphi
    have hη_le : η ≤ c.ddotMin / c.ddotMax := by linarith [sq_nonneg η, hphi, hcurv]
    have hmul := (le_div_iff₀ hdmax_pos).mp hη_le
    linarith only [hmul]
  have hcancel : ∀ x : ℝ, (d.peakRate / d.mu) * x * (d.mu / d.peakRate) = x := fun x ↦ by
    field_simp [ne_of_gt d.mu_pos, ne_of_gt d.peakRate_pos]
  have ha_sub_s : a - s ≤ η * a := by
    have h1 : a ≤ (d.peakRate / d.mu) * s := by
      have hsub := d.cumArrivalOffset_sub_le hs.1
      rwa [d.cumArrivalOffset_zero, sub_zero, sub_zero] at hsub
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos d.mu_pos d.peakRate_pos))
    rw [hcancel] at h2; dsimp [η]; linarith
  have hs_sub_a : s - a ≤ η * (T - a) := by
    have h1 : T - a ≤ (d.peakRate / d.mu) * (T - s) := by
      have hsub := d.cumArrivalOffset_sub_le hs.2; rwa [d.cumArrivalOffset_T] at hsub
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos d.mu_pos d.peakRate_pos))
    rw [hcancel] at h2; dsimp [η]; linarith
  have hu_mem : θ - a ∈ Icc (-T) T := ⟨by linarith [hθ.1, haT], by linarith [hθ.2, ha0]⟩
  have hy_mem : s - a ∈ Icc (-T) T := ⟨by linarith [hs.1, haT], by linarith [hs.2, ha0]⟩
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [d.T_pos], le_of_lt d.T_pos⟩
  have hT_mem : T ∈ Icc (-T) T := ⟨by linarith [d.T_pos], le_rfl⟩
  have hnT_mem : (-T : ℝ) ∈ Icc (-T) T := ⟨le_rfl, by linarith [d.T_pos]⟩
  have hfu_bd : |c.profileDeriv (θ - a)| ≤ c.cDotMax := by
    rw [c.profileDeriv_def]; exact c.profileDeriv_bound _ hu_mem
  have hfy_bd : |c.profileDeriv (s - a)| ≤ c.cDotMax := by
    rw [c.profileDeriv_def]; exact c.profileDeriv_bound _ hy_mem
  have hfT : c.profileDeriv T ≤ c.cDotMax := by
    have h := c.profileDeriv_bound T hT_mem
    rw [← c.profileDeriv_def] at h; exact (abs_le.mp h).2
  have hfnT : -c.cDotMax ≤ c.profileDeriv (-T) := by
    have h := c.profileDeriv_bound (-T) hnT_mem
    rw [← c.profileDeriv_def] at h; exact (abs_le.mp h).1
  rcases le_total 0 (θ - a) with hu0 | hu0 <;> rcases le_total 0 (s - a) with hy0 | hy0
  · have h1 : 0 ≤ c.profileDeriv (θ - a) := c.profileDeriv_zero ▸ c.monotone_profileDeriv hu0
    have h2 : 0 ≤ c.profileDeriv (s - a) := c.profileDeriv_zero ▸ c.monotone_profileDeriv hy0
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hfu_bd).2, (abs_le.mp hfy_bd).2]
  · have h1 : 0 ≤ c.profileDeriv (θ - a) := c.profileDeriv_zero ▸ c.monotone_profileDeriv hu0
    have h2 : c.profileDeriv (s - a) ≤ 0 := c.profileDeriv_zero ▸ c.monotone_profileDeriv hy0
    rw [abs_of_nonneg (by linarith)]
    have hlow := (c.profileDeriv_sub_bounds hu_mem hT_mem hu_mem.2).1
    have hup := (c.profileDeriv_sub_bounds hy_mem h0T hy0).2
    rw [c.profileDeriv_zero, zero_sub, zero_sub] at hup
    have hlow' := le_trans (mul_le_mul_of_nonneg_left (by linarith [hθ.2] : a ≤ T - (θ - a))
      (le_of_lt c.ddotMin_pos)) hlow
    have hup' : -c.profileDeriv (s - a) ≤ c.ddotMax * (η * a) := by
      have hsub := mul_le_mul_of_nonneg_left ha_sub_s (le_of_lt hdmax_pos)
      linarith only [hup, hsub]
    have hmargin : 0 ≤ (c.ddotMin - c.ddotMax * η) * a := mul_nonneg (sub_nonneg.mpr hcurv_mul) ha0
    linarith only [hlow', hup', hfT, hmargin]
  · have h1 : c.profileDeriv (θ - a) ≤ 0 := c.profileDeriv_zero ▸ c.monotone_profileDeriv hu0
    have h2 : 0 ≤ c.profileDeriv (s - a) := c.profileDeriv_zero ▸ c.monotone_profileDeriv hy0
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hlow := (c.profileDeriv_sub_bounds hnT_mem hu_mem hu_mem.1).1
    have hup := (c.profileDeriv_sub_bounds h0T hy_mem hy0).2
    rw [c.profileDeriv_zero, sub_zero, sub_zero] at hup
    have hlow' := le_trans (mul_le_mul_of_nonneg_left
      (by linarith [hθ.1] : T - a ≤ (θ - a) - (-T)) (le_of_lt c.ddotMin_pos)) hlow
    have hup' := le_trans hup (mul_le_mul_of_nonneg_left hs_sub_a (le_of_lt hdmax_pos))
    have hmargin : 0 ≤ (c.ddotMin - c.ddotMax * η) * (T - a) :=
      mul_nonneg (sub_nonneg.mpr hcurv_mul) (sub_nonneg.mpr haT)
    linarith only [hlow', hup', hfnT, hmargin]
  · have h1 : c.profileDeriv (θ - a) ≤ 0 := c.profileDeriv_zero ▸ c.monotone_profileDeriv hu0
    have h2 : c.profileDeriv (s - a) ≤ 0 := c.profileDeriv_zero ▸ c.monotone_profileDeriv hy0
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hfu_bd).1, (abs_le.mp hfy_bd).1]

private lemma eqCost_second_diff_ge {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k + 1 < g.M)
    (hcong : g.delta ≤ g.slotWidth d k) :
    -c.ddotMax * g.slotWidth d k * (g.slotWidth d k - g.delta) ≤
      g.eqCost d c.toScheduleCostBase 0 (k + 1) -
        2 * g.eqCost d c.toScheduleCostBase 0 k +
        g.eqCost d c.toScheduleCostBase 0 (k - 1) := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hkM0 : k < g.M := Nat.lt_of_succ_lt hkM
  have hkm1M : k - 1 < g.M := lt_trans (Nat.sub_lt hk1 zero_lt_one) hkM0
  have h1 := g.eqCost_sub_succ d c.toScheduleCostBase 0 k
  have h2 := g.eqCost_sub_succ d c.toScheduleCostBase 0 (k - 1)
  rw [hk_succ] at h2
  set ξ₁ := g.slotCenter k - g.slotEnd d 0 k
  set ξ₀ := g.slotCenter (k - 1) - g.slotEnd d 0 (k - 1)
  have hs1 : g.slotCenter (k + 1) - g.slotEnd d 0 k = ξ₁ + g.delta := by
    rw [g.slotCenter_succ]; dsimp [ξ₁]; ring
  have hs0 : g.slotCenter k - g.slotEnd d 0 (k - 1) = ξ₀ + g.delta := by
    have := g.slotCenter_succ (k - 1); rw [hk_succ] at this; dsimp [ξ₀]; linarith
  have hξ_diff : ξ₀ - ξ₁ = g.slotWidth d k - g.delta := by
    have hsc : g.slotCenter k = g.slotCenter (k - 1) + g.delta := by
      have := g.slotCenter_succ (k - 1); rwa [hk_succ] at this
    have hend : g.slotEnd d 0 k - g.slotEnd d 0 (k - 1) = g.slotWidth d k := by
      rw [g.slotEnd_def d 0 (k - 1), hk_succ]; exact g.slotEnd_sub_slotStart d 0 k
    dsimp [ξ₀, ξ₁]; linarith
  have hftc : ∀ ξ : ℝ, c.profile (ξ + g.delta) - c.profile ξ =
      ∫ u in (0 : ℝ)..g.delta, c.profileDeriv (ξ + u) := fun ξ ↦ by
    have hd : ∀ u ∈ uIcc (0 : ℝ) g.delta,
        HasDerivAt (fun x ↦ c.profile (ξ + x)) (c.profileDeriv (ξ + u)) u := fun u _ ↦ by
      simpa [Function.comp_def, mul_one] using
        (c.hasDerivAt_profile (ξ + u)).comp u ((hasDerivAt_id u).const_add ξ)
    have hint : IntervalIntegrable (fun u ↦ c.profileDeriv (ξ + u)) volume 0 g.delta :=
      (c.continuous_profileDeriv.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    simpa [add_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  have hdiff_eq : g.eqCost d c.toScheduleCostBase 0 (k + 1) -
      2 * g.eqCost d c.toScheduleCostBase 0 k + g.eqCost d c.toScheduleCostBase 0 (k - 1) =
      -(∫ u in (0 : ℝ)..g.delta, (c.profileDeriv (ξ₀ + u) - c.profileDeriv (ξ₁ + u))) := by
    have hstep : g.eqCost d c.toScheduleCostBase 0 (k + 1) -
        2 * g.eqCost d c.toScheduleCostBase 0 k + g.eqCost d c.toScheduleCostBase 0 (k - 1) =
        (c.profile (ξ₁ + g.delta) - c.profile ξ₁) -
          (c.profile (ξ₀ + g.delta) - c.profile ξ₀) := by
      simp only [c.cost_def] at h1 h2; rw [hs1] at h1; rw [hs0] at h2; linarith
    have hint0 : IntervalIntegrable (fun u ↦ c.profileDeriv (ξ₀ + u)) volume 0 g.delta :=
      (c.continuous_profileDeriv.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hint1 : IntervalIntegrable (fun u ↦ c.profileDeriv (ξ₁ + u)) volume 0 g.delta :=
      (c.continuous_profileDeriv.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [hstep, hftc ξ₁, hftc ξ₀,
      ← neg_sub (∫ u in (0 : ℝ)..g.delta, c.profileDeriv (ξ₀ + u)),
      ← intervalIntegral.integral_sub hint0 hint1]
  rw [hdiff_eq]
  have hint_sub : IntervalIntegrable (fun u ↦ c.profileDeriv (ξ₀ + u) - c.profileDeriv (ξ₁ + u))
      volume 0 g.delta :=
    ((c.continuous_profileDeriv.comp (continuous_const.add continuous_id)).sub
      (c.continuous_profileDeriv.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hend_mem : ∀ j : ℕ, j < g.M → g.slotEnd d 0 j ∈ Icc 0 T := fun j hj ↦ by
    have h0 : 0 ≤ g.slotEnd d 0 j := by
      have hstart0 : 0 ≤ g.slotStart d 0 j := by
        simpa using g.monotone_slotStart d 0 (Nat.zero_le j)
      exact le_trans hstart0 (g.slotStart_le_slotEnd d 0 j)
    have hT : g.slotEnd d 0 j ≤ T := by
      have hM := g.slotStart_M d 0
      rw [zero_add] at hM
      rw [g.slotEnd_def]
      exact le_trans (g.monotone_slotStart d 0 (Nat.succ_le_of_lt hj)) hM.le
    exact ⟨h0, hT⟩
  have hek := hend_mem k hkM0
  have hekm := hend_mem (k - 1) hkm1M
  have hsk := g.slotCenter_mem_Icc hkM0
  have hsk1 := g.slotCenter_mem_Icc hkM
  have hskm := g.slotCenter_mem_Icc hkm1M
  have hup : (∫ u in (0 : ℝ)..g.delta, (c.profileDeriv (ξ₀ + u) - c.profileDeriv (ξ₁ + u))) ≤
      c.ddotMax * (g.slotWidth d k - g.delta) * g.delta := by
    calc (∫ u in (0 : ℝ)..g.delta, (c.profileDeriv (ξ₀ + u) - c.profileDeriv (ξ₁ + u)))
        ≤ ∫ _u in (0 : ℝ)..g.delta, c.ddotMax * (g.slotWidth d k - g.delta) := by
            refine intervalIntegral.integral_mono_on (le_of_lt g.delta_pos) hint_sub
              intervalIntegrable_const fun u hu ↦ ?_
            have hξ₁_mem : ξ₁ + u ∈ Icc (-T) T :=
              ⟨by dsimp [ξ₁]; linarith [hsk.1, hek.2, hu.1],
               by linarith [hu.2, hs1, hsk1.2, hek.1]⟩
            have hξ₀_mem : ξ₀ + u ∈ Icc (-T) T :=
              ⟨by dsimp [ξ₀]; linarith [hskm.1, hekm.2, hu.1],
               by linarith [hu.2, hs0, hsk.2, hekm.1]⟩
            have hb := (c.profileDeriv_sub_bounds hξ₁_mem hξ₀_mem (by linarith)).2
            rwa [show (ξ₀ + u) - (ξ₁ + u) = g.slotWidth d k - g.delta by linarith] at hb
      _ = c.ddotMax * (g.slotWidth d k - g.delta) * g.delta := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hle_W : c.ddotMax * (g.slotWidth d k - g.delta) * g.delta ≤
      c.ddotMax * g.slotWidth d k * (g.slotWidth d k - g.delta) := by
    have hmul := mul_le_mul_of_nonneg_left hcong (mul_nonneg (le_of_lt hdmax_pos)
      (sub_nonneg.mpr hcong))
    linarith only [hmul]
  linarith only [hup, hle_W]

private lemma pointwise_AB_diff_lb {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T)
    {Wk δn δp Δ e M_W θ sk ak astar v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e) (hΔ : 0 < Δ) (hcong : Δ ≤ Wk) (hWk_le : Wk ≤ M_W)
    (hδn : |δn| ≤ e) (hδp : |δp| ≤ e) (hastar : astar ∈ Icc ak (ak + Wk))
    (hderiv_star : |c.profileDeriv (θ - astar) - c.profileDeriv (sk - astar)| ≤ c.cDotMax)
    (hz₀_mem : θ - ak - v * Wk ∈ Icc (-T) T)
    (hy₀_mem : sk - ak - v * Wk ∈ Icc (-T) T)
    (hAn_mem : θ - ak - v * Wk + (-Wk - v * δn) ∈ Icc (-T) T)
    (hAp_mem : θ - ak - v * Wk + (Wk - (1 - v) * δp) ∈ Icc (-T) T)
    (hBn_mem : sk - ak - v * Wk + (-(Wk - Δ) - v * δn) ∈ Icc (-T) T)
    (hBp_mem : sk - ak - v * Wk + ((Wk - Δ) - (1 - v) * δp) ∈ Icc (-T) T)
    (hθstar_mem : θ - astar ∈ Icc (-T) T)
    (hskstar_mem : sk - astar ∈ Icc (-T) T) :
    c.ddotMin * Wk ^ 2 - c.ddotMax * (Wk - Δ) ^ 2 -
        (c.cDotMax + 4 * c.ddotMax * M_W) * e -
        (c.ddotMax / 2) * (v ^ 2 + (1 - v) ^ 2) * e ^ 2 ≤
      (c.profile (θ - ak - v * Wk + (-Wk - v * δn)) - 2 * c.profile (θ - ak - v * Wk) +
        c.profile (θ - ak - v * Wk + (Wk - (1 - v) * δp))) -
      (c.profile (sk - ak - v * Wk + (-(Wk - Δ) - v * δn)) - 2 * c.profile (sk - ak - v * Wk) +
        c.profile (sk - ak - v * Wk + ((Wk - Δ) - (1 - v) * δp))) := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos hT
  have hdmin_le : c.ddotMin ≤ c.ddotMax := c.ddotMin_le_ddotMax hT
  set z₀ := θ - ak - v * Wk; set y₀ := sk - ak - v * Wk
  set hAn := -Wk - v * δn; set hAp := Wk - (1 - v) * δp
  set hBn := -(Wk - Δ) - v * δn; set hBp := (Wk - Δ) - (1 - v) * δp
  have htAn := (c.profile_taylor_bounds hz₀_mem hAn_mem).1
  have htAp := (c.profile_taylor_bounds hz₀_mem hAp_mem).1
  have htBn := (c.profile_taylor_bounds hy₀_mem hBn_mem).2
  have htBp := (c.profile_taylor_bounds hy₀_mem hBp_mem).2
  rw [add_sub_cancel_left] at htAn htAp htBn htBp
  set hlin := -(v * δn + (1 - v) * δp)
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hWk_nn : 0 ≤ Wk := le_trans (le_of_lt hΔ) hcong
  have hhlin_abs : |hlin| ≤ e := by
    rw [show hlin = -(v * δn + (1 - v) * δp) from rfl, abs_neg]
    calc |v * δn + (1 - v) * δp| ≤ |v * δn| + |(1 - v) * δp| := abs_add_le _ _
      _ = v * |δn| + (1 - v) * |δp| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg h1v]
      _ ≤ v * e + (1 - v) * e :=
          add_le_add (mul_le_mul_of_nonneg_left hδn hv.1) (mul_le_mul_of_nonneg_left hδp h1v)
      _ = e := by ring
  have hcross_abs : |v * δn - (1 - v) * δp| ≤ e := by
    calc |v * δn - (1 - v) * δp| ≤ |v * δn| + |(1 - v) * δp| := abs_sub _ _
      _ = v * |δn| + (1 - v) * |δp| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg h1v]
      _ ≤ v * e + (1 - v) * e :=
          add_le_add (mul_le_mul_of_nonneg_left hδn hv.1) (mul_le_mul_of_nonneg_left hδp h1v)
      _ = e := by ring
  have hshift : |astar - (ak + v * Wk)| ≤ Wk := by
    rw [abs_le]; constructor <;> nlinarith only [hv.1, hv.2, hastar.1, hastar.2, hWk_nn]
  have hderiv_v : |c.profileDeriv z₀ - c.profileDeriv y₀| ≤ c.cDotMax + 2 * c.ddotMax * M_W := by
    have hz := c.abs_profileDeriv_sub_le hθstar_mem hz₀_mem
    have hy := c.abs_profileDeriv_sub_le hskstar_mem hy₀_mem
    rw [show z₀ - (θ - astar) = astar - (ak + v * Wk) by dsimp [z₀]; ring, abs_sub_comm] at hz
    rw [show y₀ - (sk - astar) = astar - (ak + v * Wk) by dsimp [y₀]; ring, abs_sub_comm] at hy
    have h1 := le_trans hz (mul_le_mul_of_nonneg_left hshift (le_of_lt hdmax_pos))
    have h2 := le_trans hy (mul_le_mul_of_nonneg_left hshift (le_of_lt hdmax_pos))
    have htri : |c.profileDeriv z₀ - c.profileDeriv y₀| ≤
        |c.profileDeriv z₀ - c.profileDeriv (θ - astar)| +
        |c.profileDeriv (θ - astar) - c.profileDeriv (sk - astar)| +
        |c.profileDeriv y₀ - c.profileDeriv (sk - astar)| := by
      have t1 := abs_add_le (c.profileDeriv z₀ - c.profileDeriv (θ - astar))
        (c.profileDeriv (θ - astar) - c.profileDeriv (sk - astar))
      have t2 := abs_add_le ((c.profileDeriv z₀ - c.profileDeriv (θ - astar)) +
        (c.profileDeriv (θ - astar) - c.profileDeriv (sk - astar)))
        (c.profileDeriv (sk - astar) - c.profileDeriv y₀)
      rw [show (c.profileDeriv z₀ - c.profileDeriv (θ - astar)) +
        (c.profileDeriv (θ - astar) - c.profileDeriv (sk - astar)) +
        (c.profileDeriv (sk - astar) - c.profileDeriv y₀) =
        c.profileDeriv z₀ - c.profileDeriv y₀ by ring,
        abs_sub_comm (c.profileDeriv (sk - astar))] at t2
      linarith only [t1, t2]
    have hWbd := mul_le_mul_of_nonneg_left hWk_le (le_of_lt hdmax_pos)
    rw [abs_sub_comm] at h1 h2
    linarith only [htri, h1, h2, hderiv_star, hWbd]
  have hlin_bd : -((c.cDotMax + 2 * c.ddotMax * M_W) * e) ≤
      (c.profileDeriv z₀ - c.profileDeriv y₀) * hlin := by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    have hnn : 0 ≤ c.cDotMax + 2 * c.ddotMax * M_W :=
      add_nonneg c.cDotMax_nonneg
        (mul_nonneg (by linarith [hdmax_pos]) (le_trans hWk_nn hWk_le))
    exact mul_le_mul hderiv_v hhlin_abs (abs_nonneg _) hnn
  have hA_quad : c.ddotMin * Wk ^ 2 - c.ddotMax * M_W * e ≤
      (c.ddotMin / 2) * (hAn ^ 2 + hAp ^ 2) := by
    have hid : hAn ^ 2 + hAp ^ 2 =
        2 * Wk ^ 2 + 2 * Wk * (v * δn - (1 - v) * δp) + (v * δn) ^ 2 + ((1 - v) * δp) ^ 2 := by
      dsimp [hAn, hAp]; ring
    have hA_sq : 2 * Wk ^ 2 - 2 * Wk * e ≤ hAn ^ 2 + hAp ^ 2 := by
      have hc := (abs_le.mp hcross_abs).1
      nlinarith only [hid, hc, sq_nonneg (v * δn), sq_nonneg ((1 - v) * δp), hWk_nn]
    have h1 : c.ddotMin * Wk ^ 2 - c.ddotMin * Wk * e ≤ (c.ddotMin / 2) * (hAn ^ 2 + hAp ^ 2) := by
      nlinarith only [hA_sq, c.ddotMin_pos]
    have h2 : c.ddotMin * Wk * e ≤ c.ddotMax * M_W * e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hdmin_le hWk_le hWk_nn (le_of_lt hdmax_pos)) he
    linarith only [h1, h2]
  have hB_quad : (c.ddotMax / 2) * (hBn ^ 2 + hBp ^ 2) ≤
      c.ddotMax * (Wk - Δ) ^ 2 + c.ddotMax * M_W * e +
        (c.ddotMax / 2) * (v ^ 2 + (1 - v) ^ 2) * e ^ 2 := by
    have hid : hBn ^ 2 + hBp ^ 2 =
        2 * (Wk - Δ) ^ 2 + 2 * (Wk - Δ) * (v * δn - (1 - v) * δp) +
          v ^ 2 * δn ^ 2 + (1 - v) ^ 2 * δp ^ 2 := by dsimp [hBn, hBp]; ring
    have hc := (abs_le.mp hcross_abs).2
    have hδn2 : δn ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg δn, hδn]) hδn
    have hδp2 : δp ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg δp, hδp]) hδp
    have hWd : 0 ≤ Wk - Δ := sub_nonneg.mpr hcong
    have hB_sq : hBn ^ 2 + hBp ^ 2 ≤
        2 * (Wk - Δ) ^ 2 + 2 * (Wk - Δ) * e + (v ^ 2 + (1 - v) ^ 2) * e ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hc hWd
      have hm2 := mul_le_mul_of_nonneg_left hδn2 (sq_nonneg v)
      have hm3 := mul_le_mul_of_nonneg_left hδp2 (sq_nonneg (1 - v))
      linarith only [hid, hm1, hm2, hm3]
    have h1 : (c.ddotMax / 2) * (hBn ^ 2 + hBp ^ 2) ≤
        c.ddotMax * (Wk - Δ) ^ 2 + c.ddotMax * (Wk - Δ) * e +
          (c.ddotMax / 2) * (v ^ 2 + (1 - v) ^ 2) * e ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hB_sq
        (div_nonneg (le_of_lt hdmax_pos) (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [hm]
    have h2 : c.ddotMax * (Wk - Δ) * e ≤ c.ddotMax * M_W * e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hWk_le, hΔ]) (le_of_lt hdmax_pos)) he
    linarith only [h1, h2]
  have hsum_lin : c.profileDeriv z₀ * hAn + c.profileDeriv z₀ * hAp -
      (c.profileDeriv y₀ * hBn + c.profileDeriv y₀ * hBp) =
      (c.profileDeriv z₀ - c.profileDeriv y₀) * hlin := by dsimp [hAn, hAp, hBn, hBp, hlin]; ring
  linarith only [htAn, htAp, htBn, htBp, hsum_lin, hlin_bd, hA_quad, hB_quad]

/-- Strict discrete concavity second-difference bound (`lem:g_concavity`, `eq:D_second_diff`):
under the curvature condition $\phi(\nu^{\mathrm{peak}}/\mu) < \ddot{c}_{\min}/\ddot{c}_{\max}$,
for any $\theta \in [0, T]$ and any interior congested slot $k$ ($1 \le k$, $k + 1 < M$,
$[\theta^-, \theta^+] \supseteq [(k-1)\Delta, (k+2)\Delta]$, $W_\Delta(s_k) \ge \Delta$),
$D(k) - D(k - 1) \le -\kappa_g(s_k) + R_\nu(\Delta)$ with exact leading smoothness coefficient
$(\dot{c}_{\max} L_\nu / \mu)\Delta^2$. -/
theorem marginalGain_second_diff_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (hcurv : phi (d.peakRate / d.mu) < c.ddotMin / c.ddotMax)
    {θ : ℝ} (hθ : θ ∈ Icc 0 T) {k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k + 1 < g.M)
    (hL : d.thetaMin ≤ g.slotLeft (k - 1)) (hR : g.slotRight (k + 1) ≤ d.thetaMax)
    (hcong : g.delta ≤ g.slotWidth d k) :
    g.marginalGain d c.toScheduleCostBase 0 θ k -
        g.marginalGain d c.toScheduleCostBase 0 θ (k - 1) ≤
      -g.kappaG d c k + g.concavityRemainder d c := by
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hkM0 : k < g.M := Nat.lt_of_succ_lt hkM
  have hkm1M : k - 1 < g.M := lt_trans (Nat.sub_lt hk1 zero_lt_one) hkM0
  have hD2C : g.marginalGain d c.toScheduleCostBase 0 θ k -
      g.marginalGain d c.toScheduleCostBase 0 θ (k - 1) =
      -(g.decisionCost d c.toScheduleCostBase 0 (k + 1) θ -
        2 * g.decisionCost d c.toScheduleCostBase 0 k θ +
        g.decisionCost d c.toScheduleCostBase 0 (k - 1) θ) := by
    rw [marginalGain_def, marginalGain_def, hk_succ]; ring
  rw [hD2C]
  let F : ℝ → ℝ → ℝ := fun W z ↦ ∫ v in (0 : ℝ)..1, c.profile (z - v * W)
  have hC_decomp : ∀ j < g.M, g.decisionCost d c.toScheduleCostBase 0 j θ =
      F (g.slotWidth d j) (θ - g.slotStart d 0 j) + g.eqCost d c.toScheduleCostBase 0 j -
        F (g.slotWidth d j) (g.slotCenter j - g.slotStart d 0 j) := by
    intro j hj
    rw [g.decisionCost_eq_unit_integral d c.toScheduleCostBase 0 hj θ]
    have hcongr : ∀ v ∈ uIcc (0 : ℝ) 1,
        c.cost θ (g.slotStart d 0 j + v * g.slotWidth d j) +
          g.toll d c.toScheduleCostBase 0 (g.slotStart d 0 j + v * g.slotWidth d j) =
        c.profile ((θ - g.slotStart d 0 j) - v * g.slotWidth d j) +
          g.eqCost d c.toScheduleCostBase 0 j -
          c.profile ((g.slotCenter j - g.slotStart d 0 j) - v * g.slotWidth d j) := by
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      have hw := g.slotWidth_nonneg d j
      have hmem : g.slotStart d 0 j + v * g.slotWidth d j ∈
          Icc (g.slotStart d 0 j) (g.slotEnd d 0 j) :=
        ⟨by nlinarith [hv.1], by rw [g.slotEnd_eq_slotStart_add]; nlinarith [hv.2]⟩
      rw [g.toll_eq_on_slot d c.toScheduleCostBase 0 hj hmem, c.cost_def, c.cost_def]
      rw [show θ - (g.slotStart d 0 j + v * g.slotWidth d j) =
          (θ - g.slotStart d 0 j) - v * g.slotWidth d j by ring,
        show g.slotCenter j - (g.slotStart d 0 j + v * g.slotWidth d j) =
          (g.slotCenter j - g.slotStart d 0 j) - v * g.slotWidth d j by ring]
      ring
    have hint : ∀ z : ℝ, IntervalIntegrable
        (fun v ↦ c.profile (z - v * g.slotWidth d j)) volume 0 1 := fun z ↦
      (c.continuous_profile.comp
        (continuous_const.sub (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub ((hint _).add intervalIntegrable_const) (hint _),
      intervalIntegral.integral_add (hint _) intervalIntegrable_const]
    simp [F]
  set e := d.lipConst * g.delta ^ 2 / d.mu
  have he_nn : 0 ≤ e :=
    div_nonneg (mul_nonneg d.lipConst_nonneg (sq_nonneg _)) (le_of_lt d.mu_pos)
  set Wk := g.slotWidth d k; set Wp := g.slotWidth d (k - 1); set Wn := g.slotWidth d (k + 1)
  have hδp : |Wk - Wp| ≤ e := by
    have hR' : g.slotRight k ≤ d.thetaMax := le_trans (by
      rw [g.slotRight_def, g.slotRight_def]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt g.delta_pos)) hR
    have h := g.widthSmoothness_interior d (i := k - 1) hL (by rwa [hk_succ])
    rwa [hk_succ] at h
  have hδn : |Wn - Wk| ≤ e := by
    have hL' : d.thetaMin ≤ g.slotLeft k := le_trans hL (by
      rw [g.slotLeft_def, g.slotLeft_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (le_of_lt g.delta_pos))
    exact g.widthSmoothness_interior d hL' hR
  set ak := g.slotStart d 0 k; set sk := g.slotCenter k
  have ha_next : g.slotStart d 0 (k + 1) = ak + Wk := by
    rw [← g.slotEnd_def]; exact g.slotEnd_eq_slotStart_add d 0 k
  have ha_prev : ak = g.slotStart d 0 (k - 1) + Wp := by
    have := g.slotEnd_eq_slotStart_add d 0 (k - 1); rwa [g.slotEnd_def, hk_succ] at this
  have hs_next : g.slotCenter (k + 1) = sk + g.delta := g.slotCenter_succ k
  have hs_prev : sk = g.slotCenter (k - 1) + g.delta := by
    have := g.slotCenter_succ (k - 1); rwa [hk_succ] at this
  have hWk_le : Wk ≤ (d.peakRate / d.mu) * g.delta := g.slotWidth_le_peakRatio_mul_delta d k
  set astar := d.cumArrivalOffset sk
  have hastar_mem : astar ∈ Icc ak (ak + Wk) := by
    have hL_eq : ak = d.cumArrivalOffset (g.slotLeft k) := by
      dsimp [ak]; rw [g.slotStart_def, zero_add, g.cumSlotWidth_eq_cumArrivalOffset]
    have hR_eq : ak + Wk = d.cumArrivalOffset (g.slotRight k) := by
      rw [← g.slotEnd_eq_slotStart_add, g.slotEnd_def, g.slotStart_def, zero_add,
        g.cumSlotWidth_eq_cumArrivalOffset, ← g.slotRight_eq_slotLeft_succ]
    exact ⟨hL_eq ▸ d.monotone_cumArrivalOffset
        (by rw [g.slotLeft_eq_slotCenter_sub]; linarith [g.delta_pos]),
      hR_eq ▸ d.monotone_cumArrivalOffset
        (by rw [g.slotRight_eq_slotCenter_add]; linarith [g.delta_pos])⟩
  have hderiv_star := abs_profileDeriv_sub_le_cDotMax_of_hcurv d c hcurv hθ
    (g.slotCenter_mem_Icc hkM0)
  let hA : ℝ → ℝ := fun v ↦
    c.profile (θ - g.slotStart d 0 (k + 1) - v * Wn) -
      2 * c.profile (θ - ak - v * Wk) + c.profile (θ - g.slotStart d 0 (k - 1) - v * Wp)
  let hB : ℝ → ℝ := fun v ↦
    c.profile (g.slotCenter (k + 1) - g.slotStart d 0 (k + 1) - v * Wn) -
      2 * c.profile (sk - ak - v * Wk) +
      c.profile (g.slotCenter (k - 1) - g.slotStart d 0 (k - 1) - v * Wp)
  let lb : ℝ → ℝ := fun v ↦
    c.ddotMin * Wk ^ 2 - c.ddotMax * (Wk - g.delta) ^ 2 -
      (c.cDotMax + 4 * c.ddotMax * ((d.peakRate / d.mu) * g.delta)) * e -
      (c.ddotMax / 2) * (v ^ 2 + (1 - v) ^ 2) * e ^ 2
  have hint_prof : ∀ z W : ℝ, IntervalIntegrable (fun v ↦ c.profile (z - v * W)) volume 0 1 :=
    fun z W ↦ (c.continuous_profile.comp
      (continuous_const.sub (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint_A : IntervalIntegrable hA volume 0 1 :=
    ((hint_prof _ _).sub ((hint_prof _ _).const_mul 2)).add (hint_prof _ _)
  have hint_B : IntervalIntegrable hB volume 0 1 :=
    ((hint_prof _ _).sub ((hint_prof _ _).const_mul 2)).add (hint_prof _ _)
  have hint_quad_fn : IntervalIntegrable
      (fun v : ℝ ↦ (c.ddotMax / 2) * (v ^ 2 + (1 - v) ^ 2) * e ^ 2) volume 0 1 :=
    ((continuous_const.mul ((continuous_pow 2).add
      ((continuous_const.sub continuous_id).pow 2))).mul continuous_const).intervalIntegrable 0 1
  have hslot_pos_mem : ∀ j < g.M, ∀ v ∈ Icc (0 : ℝ) 1,
      g.slotStart d 0 j + v * g.slotWidth d j ∈ Icc 0 T := fun j hj v hv ↦ by
    have hw := g.slotWidth_nonneg d j
    have h0 : 0 ≤ g.slotStart d 0 j := by simpa using g.monotone_slotStart d 0 (Nat.zero_le j)
    have hT : g.slotEnd d 0 j ≤ T := by
      have hM := g.slotStart_M d 0
      rw [zero_add] at hM
      rw [g.slotEnd_def]
      exact le_trans (g.monotone_slotStart d 0 (Nat.succ_le_of_lt hj)) hM.le
    exact ⟨by nlinarith [hv.1], by rw [g.slotEnd_eq_slotStart_add] at hT; nlinarith [hv.2]⟩
  have hpointwise : ∀ v ∈ Icc (0 : ℝ) 1, lb v ≤ hA v - hB v := fun v hv ↦ by
    have hsk0 := g.slotCenter_mem_Icc hkM0
    have hsk1 := g.slotCenter_mem_Icc hkM
    have hskm := g.slotCenter_mem_Icc hkm1M
    have hpt_k := hslot_pos_mem k hkM0 v hv
    have hpt_n := hslot_pos_mem (k + 1) hkM v hv
    have hpt_p := hslot_pos_mem (k - 1) hkm1M v hv
    have hastar_0T : astar ∈ Icc 0 T :=
      ⟨d.cumArrivalOffset_nonneg _, d.cumArrivalOffset_le_T _⟩
    have hz₀_mem : θ - ak - v * Wk ∈ Icc (-T) T := by
      rw [show θ - ak - v * Wk = θ - (g.slotStart d 0 k + v * g.slotWidth d k) by
        dsimp [ak, Wk]; ring]
      exact ⟨by linarith [hθ.1, hpt_k.2], by linarith [hθ.2, hpt_k.1]⟩
    have hy₀_mem : sk - ak - v * Wk ∈ Icc (-T) T := by
      rw [show sk - ak - v * Wk = sk - (g.slotStart d 0 k + v * g.slotWidth d k) by
        dsimp [ak, Wk]; ring]
      exact ⟨by linarith [hsk0.1, hpt_k.2], by linarith [hsk0.2, hpt_k.1]⟩
    have hAn_eq : θ - ak - v * Wk + (-Wk - v * (Wn - Wk)) =
        θ - (g.slotStart d 0 (k + 1) + v * g.slotWidth d (k + 1)) := by linarith [ha_next]
    have hAp_eq : θ - ak - v * Wk + (Wk - (1 - v) * (Wk - Wp)) =
        θ - (g.slotStart d 0 (k - 1) + v * g.slotWidth d (k - 1)) := by linarith [ha_prev]
    have hBn_eq : sk - ak - v * Wk + (-(Wk - g.delta) - v * (Wn - Wk)) =
        g.slotCenter (k + 1) - (g.slotStart d 0 (k + 1) + v * g.slotWidth d (k + 1)) := by
      linarith [ha_next, hs_next]
    have hBp_eq : sk - ak - v * Wk + (Wk - g.delta - (1 - v) * (Wk - Wp)) =
        g.slotCenter (k - 1) - (g.slotStart d 0 (k - 1) + v * g.slotWidth d (k - 1)) := by
      linarith [ha_prev, hs_prev]
    have hAn_mem : θ - ak - v * Wk + (-Wk - v * (Wn - Wk)) ∈ Icc (-T) T := by
      rw [hAn_eq]; exact ⟨by linarith [hθ.1, hpt_n.2], by linarith [hθ.2, hpt_n.1]⟩
    have hAp_mem : θ - ak - v * Wk + (Wk - (1 - v) * (Wk - Wp)) ∈ Icc (-T) T := by
      rw [hAp_eq]; exact ⟨by linarith [hθ.1, hpt_p.2], by linarith [hθ.2, hpt_p.1]⟩
    have hBn_mem : sk - ak - v * Wk + (-(Wk - g.delta) - v * (Wn - Wk)) ∈ Icc (-T) T := by
      rw [hBn_eq]; exact ⟨by linarith [hsk1.1, hpt_n.2], by linarith [hsk1.2, hpt_n.1]⟩
    have hBp_mem : sk - ak - v * Wk + (Wk - g.delta - (1 - v) * (Wk - Wp)) ∈ Icc (-T) T := by
      rw [hBp_eq]; exact ⟨by linarith [hskm.1, hpt_p.2], by linarith [hskm.2, hpt_p.1]⟩
    have hθstar_mem : θ - astar ∈ Icc (-T) T :=
      ⟨by linarith [hθ.1, hastar_0T.2], by linarith [hθ.2, hastar_0T.1]⟩
    have hskstar_mem : sk - astar ∈ Icc (-T) T :=
      ⟨by linarith [hsk0.1, hastar_0T.2], by linarith [hsk0.2, hastar_0T.1]⟩
    have hpt := pointwise_AB_diff_lb c g.T_pos hv he_nn g.delta_pos hcong hWk_le hδn hδp
      hastar_mem hderiv_star hz₀_mem hy₀_mem hAn_mem hAp_mem hBn_mem hBp_mem
      hθstar_mem hskstar_mem
    dsimp [lb, hA, hB]
    rwa [show θ - ak - v * Wk + (-Wk - v * (Wn - Wk)) = θ - g.slotStart d 0 (k + 1) - v * Wn
        by linarith [ha_next],
      show θ - ak - v * Wk + (Wk - (1 - v) * (Wk - Wp)) = θ - g.slotStart d 0 (k - 1) - v * Wp
        by linarith [ha_prev],
      show sk - ak - v * Wk + (-(Wk - g.delta) - v * (Wn - Wk)) =
        g.slotCenter (k + 1) - g.slotStart d 0 (k + 1) - v * Wn by linarith [ha_next, hs_next],
      show sk - ak - v * Wk + (Wk - g.delta - (1 - v) * (Wk - Wp)) =
        g.slotCenter (k - 1) - g.slotStart d 0 (k - 1) - v * Wp by linarith [ha_prev, hs_prev]]
      at hpt
  have hint_quad : (∫ v in (0 : ℝ)..1, (v ^ 2 + (1 - v) ^ 2)) = 2 / 3 := by
    have h1 : IntervalIntegrable (fun v : ℝ ↦ v ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun v : ℝ ↦ (1 - v) ^ 2) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
    have hsq2 : (∫ v in (0 : ℝ)..1, (1 - v) ^ 2) = 1 / 3 := by
      have hcongr : ∀ v ∈ uIcc (0 : ℝ) 1, (1 - v) ^ 2 = (1 : ℝ) - 2 * v + v ^ 2 := fun v _ ↦ by ring
      have h2v : IntervalIntegrable (fun v : ℝ ↦ (2 : ℝ) * v) volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      have hsub : IntervalIntegrable (fun v : ℝ ↦ (1 : ℝ) - 2 * v) volume 0 1 :=
        intervalIntegrable_const.sub h2v
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hsub h1,
        intervalIntegral.integral_sub intervalIntegrable_const h2v,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        integral_id_unit, integral_sq_unit]
      norm_num
    rw [intervalIntegral.integral_add h1 h2, integral_sq_unit, hsq2]; norm_num
  have hlb_eval : (∫ v in (0 : ℝ)..1, lb v) =
      c.ddotMin * Wk ^ 2 - c.ddotMax * (Wk - g.delta) ^ 2 -
        (c.cDotMax + 4 * c.ddotMax * (d.peakRate / d.mu) * g.delta) * e -
        (1 / 3) * c.ddotMax * e ^ 2 := by
    dsimp [lb]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_quad_fn,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hint_quad]
    ring
  have hAB_int : (∫ v in (0 : ℝ)..1, lb v) ≤ (∫ v in (0 : ℝ)..1, hA v) -
      (∫ v in (0 : ℝ)..1, hB v) := by
    rw [← intervalIntegral.integral_sub hint_A hint_B]
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const.sub hint_quad_fn) (hint_A.sub hint_B) hpointwise
  have hA_int_eq : (∫ v in (0 : ℝ)..1, hA v) =
      F Wn (θ - g.slotStart d 0 (k + 1)) - 2 * F Wk (θ - ak) +
        F Wp (θ - g.slotStart d 0 (k - 1)) := by
    dsimp [hA, F]
    rw [intervalIntegral.integral_add ((hint_prof _ _).sub ((hint_prof _ _).const_mul 2))
        (hint_prof _ _),
      intervalIntegral.integral_sub (hint_prof _ _) ((hint_prof _ _).const_mul 2),
      intervalIntegral.integral_const_mul]
  have hB_int_eq : (∫ v in (0 : ℝ)..1, hB v) =
      F Wn (g.slotCenter (k + 1) - g.slotStart d 0 (k + 1)) - 2 * F Wk (sk - ak) +
        F Wp (g.slotCenter (k - 1) - g.slotStart d 0 (k - 1)) := by
    dsimp [hB, F]
    rw [intervalIntegral.integral_add ((hint_prof _ _).sub ((hint_prof _ _).const_mul 2))
        (hint_prof _ _),
      intervalIntegral.integral_sub (hint_prof _ _) ((hint_prof _ _).const_mul 2),
      intervalIntegral.integral_const_mul]
  have hlam := g.eqCost_second_diff_ge d c hk1 hkM hcong
  have hC_next := hC_decomp (k + 1) hkM
  have hC_curr := hC_decomp k hkM0
  have hC_prev := hC_decomp (k - 1) hkm1M
  have hrem_eq : g.concavityRemainder d c =
      c.cDotMax * e + 4 * c.ddotMax * (d.peakRate / d.mu) * g.delta * e +
        (1 / 3) * c.ddotMax * e ^ 2 := by
    rw [concavityRemainder_def]; dsimp [e]; ring
  have hkappa_alg : g.kappaG d c k =
      c.ddotMin * Wk ^ 2 - c.ddotMax * Wk * (Wk - g.delta) - c.ddotMax * (Wk - g.delta) ^ 2 := by
    rw [kappaG_def]; ring
  linarith only [hAB_int, hlb_eval, hA_int_eq, hB_int_eq, hlam, hC_next, hC_curr, hC_prev,
    hrem_eq, hkappa_alg]

/-- Uniform discrete concavity corollary (`cor:g_concavity_uniform`, `eq:smoothness_threshold`):
under the curvature margin $m = \ddot{c}_{\min}/\ddot{c}_{\max} - \phi(\nu^{\mathrm{peak}}/\mu)
> 0$ and the $\Delta$-independent smoothness threshold $\dot{c}_{\max} L_\nu / \mu <
\ddot{c}_{\max} m$, there exists $\Delta_{\max} > 0$ depending only on $(d, c)$ such that for
all slot grids with $\Delta \le \Delta_{\max}$, every interior congested step $k$ satisfies a
uniform strict concavity bound with positive margin $\gamma \Delta^2$. -/
theorem marginalGain_second_diff_uniform {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    (hcurv : phi (d.peakRate / d.mu) < c.ddotMin / c.ddotMax)
    (hsmooth : c.cDotMax * d.lipConst / d.mu <
      c.ddotMax * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu))) :
    ∃ Δmax > 0, ∀ (g : SlotGrid T), g.delta ≤ Δmax →
      ∀ θ ∈ Icc 0 T, ∀ k : ℕ, 1 ≤ k → k + 1 < g.M →
        d.thetaMin ≤ g.slotLeft (k - 1) → g.slotRight (k + 1) ≤ d.thetaMax →
        g.delta ≤ g.slotWidth d k →
        g.marginalGain d c.toScheduleCostBase 0 θ k -
            g.marginalGain d c.toScheduleCostBase 0 θ (k - 1) ≤
          -((c.ddotMax * (c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)) -
              c.cDotMax * d.lipConst / d.mu) / 2) * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos d.T_pos
  set m := c.ddotMin / c.ddotMax - phi (d.peakRate / d.mu)
  set gap := c.ddotMax * m - c.cDotMax * d.lipConst / d.mu
  have hgap : 0 < gap := sub_pos.mpr hsmooth
  set B₁ := 4 * c.ddotMax * (d.peakRate / d.mu) * (d.lipConst / d.mu)
  set B₂ := (1 / 3) * c.ddotMax * (d.lipConst / d.mu) ^ 2
  have hB1 : 0 ≤ B₁ := by
    have := d.peakRate_pos; have := d.mu_pos; have := d.lipConst_nonneg
    positivity
  have hB2 : 0 ≤ B₂ := by
    have := d.mu_pos; have := d.lipConst_nonneg; positivity
  refine ⟨min 1 ((gap / 2) / (B₁ + B₂ + 1)),
    lt_min zero_lt_one (div_pos (half_pos hgap) (by linarith)), ?_⟩
  intro g hg θ hθ k hk1 hkM hL hR hcong
  have hsec := g.marginalGain_second_diff_le d c hcurv hθ hk1 hkM hL hR hcong
  have hkap := g.kappaG_ge_of_congested d c hcong hcurv
  have hd_pos : 0 < g.delta := g.delta_pos
  have hd1 : g.delta ≤ 1 := le_trans hg (min_le_left _ _)
  have hlin : (B₁ + B₂ + 1) * g.delta ≤ gap / 2 :=
    (le_div_iff₀' (by linarith)).mp (le_trans hg (min_le_right _ _))
  have hd_sq : g.delta ^ 2 ≤ g.delta := by nlinarith
  have hrem_split : g.concavityRemainder d c =
      (c.cDotMax * d.lipConst / d.mu + (B₁ * g.delta + B₂ * g.delta ^ 2)) * g.delta ^ 2 := by
    rw [concavityRemainder_def]; dsimp [B₁, B₂]; ring
  have hho : B₁ * g.delta + B₂ * g.delta ^ 2 ≤ gap / 2 := by nlinarith
  have hrem_le : g.concavityRemainder d c ≤
      (c.cDotMax * d.lipConst / d.mu + gap / 2) * g.delta ^ 2 := by
    rw [hrem_split]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg g.delta)
  have hfinal : -(c.ddotMax * m * g.delta ^ 2) +
      (c.cDotMax * d.lipConst / d.mu + gap / 2) * g.delta ^ 2 = -(gap / 2) * g.delta ^ 2 := by
    dsimp [gap]; ring
  linarith only [hsec, hkap, hrem_le, hfinal]

/-- Equivalence of the peakedness condition $\eta = 1 - \mu / \nu^{\mathrm{peak}} \in (0, 1/2)$
(`eq:cc_regime`) and $\nu^{\mathrm{peak}} / \mu \in (1, 2)$ (`eq:peak_shape_condition`). -/
theorem eta_mem_Ioo_iff {T : ℝ} (d : DemandDensity T) :
    1 - d.mu / d.peakRate ∈ Ioo (0 : ℝ) (1 / 2) ↔ d.peakRate / d.mu ∈ Ioo (1 : ℝ) 2 := by
  have hp := d.peakRate_pos; have hm := d.mu_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(one_lt_div hm).mpr ((div_lt_one hp).mp (by linarith)), (div_lt_iff₀ hm).mpr ?_⟩
    have := (lt_div_iff₀ hp).mp (by linarith : 1 / 2 < d.mu / d.peakRate); linarith
  · rintro ⟨h1, h2⟩
    refine ⟨sub_pos.mpr ((div_lt_one hp).mpr ((one_lt_div hm).mp h1)), ?_⟩
    have := (lt_div_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hm).mp h2] :
      (1 / 2 : ℝ) * d.peakRate < d.mu)
    linarith

/-- Explicit global $\varepsilon$-strategyproofness constant $C_\varepsilon =
\frac{\bar{k}(\bar{k}+1)}{2}\,\ddot{c}_{\max}\,(\nu^{\mathrm{peak}}/\mu)$
(`eq:eps_constants`, `paper.tex:3492-3501`). -/
@[expose] noncomputable def epsConstant {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    (kBar : ℕ) : ℝ :=
  ((kBar : ℝ) * ((kBar : ℝ) + 1) / 2) * c.ddotMax * (d.peakRate / d.mu)

theorem epsConstant_def {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) (kBar : ℕ) :
    epsConstant d c kBar =
      ((kBar : ℝ) * ((kBar : ℝ) + 1) / 2) * c.ddotMax * (d.peakRate / d.mu) := rfl

/-- Global $\mathcal{O}(\Delta^2)$ bound on $\varepsilon^*(\Delta)$ (`thm:eps_quadratic_global`,
`eq:eps_quadratic_global`, `eq:eps_constants`) on $\mathcal{T} = [0, T]$: under the curvature
condition $\ddot{c}_{\min}/\ddot{c}_{\max} > \eta + \eta^2$ (with
$\eta = 1 - \mu/\nu^{\mathrm{peak}}$), setting $\bar{k} = \lceil (1 - \eta) / m \rceil$ for
$m = \ddot{c}_{\min}/\ddot{c}_{\max} - (\eta + \eta^2)$, we have $C_\varepsilon > 0$ and
$\varepsilon^*(\Delta) \le C_\varepsilon \Delta^2$ for every slot grid `g` at $t_0 = 0$. -/
theorem epsStrategyproofParam_le_quadratic {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    (hcurv : (1 - d.mu / d.peakRate) + (1 - d.mu / d.peakRate) ^ 2 < c.ddotMin / c.ddotMax) :
    let η := 1 - d.mu / d.peakRate
    let kBar := Nat.ceil ((1 - η) / (c.ddotMin / c.ddotMax - (η + η ^ 2)))
    0 < epsConstant d c kBar ∧
      ∀ g : SlotGrid T, g.epsStrategyproofParam d c.toScheduleCostBase 0 ≤
        epsConstant d c kBar * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos d.T_pos
  set η := 1 - d.mu / d.peakRate
  set m := c.ddotMin / c.ddotMax - (η + η ^ 2)
  set kBar := Nat.ceil ((1 - η) / m)
  have hm_pos : 0 < m := sub_pos.mpr hcurv
  have h1_sub_pos : 0 < 1 - η := by dsimp [η]; linarith [div_pos d.mu_pos d.peakRate_pos]
  have hkBar_ge1 : 1 ≤ kBar := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : (1 - η) / m ≤ 0 := by simpa [kBar, h0] using Nat.le_ceil ((1 - η) / m)
    exact not_lt_of_ge hle (div_pos h1_sub_pos hm_pos))
  have hcomb_ge : (1 / 4 : ℝ) ≤ (kBar : ℝ) * ((kBar : ℝ) + 1) / 2 := by
    have hk1 : (1 : ℝ) ≤ (kBar : ℝ) := by exact_mod_cast hkBar_ge1
    nlinarith
  have hpos_C : 0 < epsConstant d c kBar := by
    rw [epsConstant_def]
    exact mul_pos (mul_pos (by linarith) hdmax_pos) (div_pos d.peakRate_pos d.mu_pos)
  refine ⟨hpos_C, fun g ↦ ?_⟩
  have hsharp := g.epsStrategyproofParam_le_quarter_quadratic d c
  have hfac_nn : 0 ≤ c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hdmax_pos)
      (div_nonneg (le_of_lt d.peakRate_pos) (le_of_lt d.mu_pos))) (sq_nonneg g.delta)
  calc g.epsStrategyproofParam d c.toScheduleCostBase 0
      ≤ (1 / 4) * (c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2) := by linarith
    _ ≤ ((kBar : ℝ) * ((kBar : ℝ) + 1) / 2) * (c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2) :=
        mul_le_mul_of_nonneg_right hcomb_ge hfac_nn
    _ = epsConstant d c kBar * g.delta ^ 2 := by rw [epsConstant_def]; ring

end SlotGrid

end

end Papers.arxiv_2606_17400
