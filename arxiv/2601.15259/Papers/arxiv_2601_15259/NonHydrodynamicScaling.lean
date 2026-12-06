module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.NonHydrodynamicStrip
public import Papers.arxiv_2601_15259.SpectralTheory

/-!
# Non-Hydrodynamic Scaling Laws, Universal-$\tau$ Existence, and Section 5.2 Errata

Theorem 3.1(2) frequency-coupled non-hydrodynamic scaling
$\tau\,\Delta[\hat{\rho}] \to 1 + \beta y_\beta = -(Z^+)'(\hat{\zeta}_\beta)$ on both
$\mathbb{R}$ ($r = \beta / \tau$) and genuine integer torus wave vectors
$k_0(\tau) = (\lceil \beta / \tau \rceil, 0, \dots, 0) \in \mathbb{Z}^d$, fixed-$\tau$ long-time
$\mathcal{O}(\tau^{-1})$ dissipation rates and universal-$\tau$ existence, and formal
refutations of the Section 5.2 / Figure 2 / Theorem 3.1(2) sign, label, and Stokes-sector
asymptotic errata in `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.mainTheorem_nonHydrodynamic_scaled`,
  `Papers.arxiv_2601_15259.nonHydrodynamicWaveVec`,
  `Papers.arxiv_2601_15259.mainTheorem_nonHydrodynamic_torus`,
  `Papers.arxiv_2601_15259.mainTheorem_nonHydrodynamic_planeWaveSynthesis`:
  Theorem 3.1(2) scaling limits and uniform phase-space $L^2$ norm $\sqrt{2}\,|A|$.
* `Papers.arxiv_2601_15259.tendsto_nonHydrodynamic_dissipationRate_atTop`,
  `Papers.arxiv_2601_15259.exists_nonHydrodynamic_bgkSolution_of_tau_pos`:
  long-time $\mathcal{O}(\tau^{-1})$ dissipation rate and universal-$\tau$ existence.
* `Papers.arxiv_2601_15259.deriv_plasmaDispersionBranchPos_div_neg`,
  `Papers.arxiv_2601_15259.tendsto_nonHydrodynamic_ne_paper_sign`,
  `Papers.arxiv_2601_15259.tendsto_I_mul_plasmaDispersion_I_mul_zero`,
  `Papers.arxiv_2601_15259.not_tendsto_I_mul_plasmaDispersion_I_mul_asymp`,
  `Papers.arxiv_2601_15259.tendsto_norm_plasmaDispersionBranchPos_stokes_ray`,
  `Papers.arxiv_2601_15259.tendsto_bgkW2BranchPos_stokes_ray`,
  `Papers.arxiv_2601_15259.tendsto_norm_bgkW1BranchPos_stokes_ray`:
  refutations of Section 5.2 / Figure 2 / Theorem 3.1(2) errata.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 3.3
  (`Theorem \ref{mainthm}`(2), lines 247--254; Remark 3.6, lines 272--283) and Section 5.2
  (Figure 2 `\label{Zimaginary}`, lines 546--692).

## Formalization Notes

* **Theorem 3.1(2) sign error (`arXiv:2601.15259v1`, eqs. 249, 572, 688)**: drops the outer
  minus sign from $\Delta = -\hat{\rho}'/\hat{\rho}$, giving
  $(Z^+)'(\hat{\zeta}_\beta)/\tau = -(1 + \beta y_\beta)/\tau < 0$ instead of
  $-(Z^+)'(\hat{\zeta}_\beta)/\tau = (1 + \beta y_\beta)/\tau > 0$
  (`tendsto_nonHydrodynamic_ne_paper_sign`).
* **Figure 2 label (`arXiv:2601.15259v1`, line 588)**: writes $\mathrm{i} Z(\mathrm{i} y)$
  which vanishes as $y \to +\infty$ (`tendsto_I_mul_plasmaDispersion_I_mul_zero`), whereas the
  plotted asymptotics $-2\sqrt{\pi/2}\,e^{y^2/2}$ belong to $\mathrm{i} Z^+(-\mathrm{i} y)$
  (`not_tendsto_I_mul_plasmaDispersion_I_mul_asymp`).
* **Stokes-sector asymptotics on $C_S$ (`arXiv:2601.15259v1`, lines 661--665)**: along
  $\theta = -3\pi/8 \in [-\pi, 0] \setminus [-\pi/2 - 1/4, -\pi/2 + 1/4]$,
  $|Z^+(S e^{-3\pi\mathrm{i}/8})| \to \infty$, $W_2^+(\beta, S e^{-3\pi\mathrm{i}/8}) \to -1$,
  and $|W_1^+(\beta, S e^{-3\pi\mathrm{i}/8})| \sim S \to \infty$, refuting eq. 451 / eq. 661
  off the vertical ray (`tendsto_norm_bgkW1BranchPos_stokes_ray`,
  `tendsto_bgkW2BranchPos_stokes_ray`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

/-! ### 1. Theorem 3.1(2): Non-Hydrodynamic Scaling Laws and Universal-$\tau$ Existence -/

/-- **Theorem 3.1(2)(A) (Frequency-coupled non-hydrodynamic scaling on $\mathbb{R}$)**: for
$A \neq 0$, $\beta \ge \sqrt{\pi/2}$, $r = \beta / \tau$, and $t > 0$,
$\tau\,\Delta[\hat{\rho}](\beta / \tau, t, \tau) \to 1 + \beta y_\beta =
-(Z^+)'(\hat{\zeta}_\beta)$ as $\tau \to 0^+$ (`arXiv:2601.15259v1`, Theorem 3.1(2) with
repaired sign). -/
theorem mainTheorem_nonHydrodynamic_scaled {A β t : ℝ} (hA : A ≠ 0)
    (hβ : Real.sqrt (Real.pi / 2) ≤ β) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ τ * dissipationRate (bgkDensityMode A τ (β / τ)) t)
      (𝓝[>] 0) (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) := by
  refine tendsto_nonHydrodynamic_dissipationRate_of_tendsto hA hβ ht ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [mul_div_cancel₀ _ hτ.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [mul_div_cancel₀ _ hτ.ne']

/-- Explicit integer torus wave-vector family $k_0(\tau) = (\lceil \beta / \tau \rceil, 0, \dots,
0) \in \mathbb{Z}^d$ used to realize the non-hydrodynamic scaling regime on $\mathbb{T}^d$. -/
def nonHydrodynamicWaveVec (d : ℕ) (β τ : ℝ) : Fin d → ℤ :=
  if hd : 0 < d then Pi.single ⟨0, hd⟩ (Nat.ceil (β / τ) : ℤ) else 0

theorem nonHydrodynamicWaveVec_def (d : ℕ) (β τ : ℝ) :
    nonHydrodynamicWaveVec d β τ =
      if hd : 0 < d then Pi.single ⟨0, hd⟩ (Nat.ceil (β / τ) : ℤ) else 0 := (rfl)

theorem nonHydrodynamicWaveVec_of_pos {d : ℕ} (hd : 0 < d) (β τ : ℝ) :
    nonHydrodynamicWaveVec d β τ = Pi.single ⟨0, hd⟩ (Nat.ceil (β / τ) : ℤ) := by
  simp [nonHydrodynamicWaveVec_def, hd]

theorem nonHydrodynamicWaveVec_ne_zero {d : ℕ} (hd : 1 ≤ d) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    nonHydrodynamicWaveVec d β τ ≠ 0 := by
  have hd0 : 0 < d := hd
  rw [nonHydrodynamicWaveVec_of_pos hd0]
  intro h0
  have h1 := congrFun h0 ⟨0, hd0⟩
  simp only [Pi.single_eq_same, Pi.zero_apply, Int.natCast_eq_zero] at h1
  exact (Nat.ceil_pos.mpr (div_pos hβ hτ)).ne' h1

theorem norm_intModeToEuclid_nonHydrodynamicWaveVec {d : ℕ} (hd : 1 ≤ d) (β τ : ℝ) :
    ‖intModeToEuclid (nonHydrodynamicWaveVec d β τ)‖ = (Nat.ceil (β / τ) : ℝ) := by
  have hd0 : 0 < d := hd
  rw [nonHydrodynamicWaveVec_of_pos hd0]
  have hsq : ‖intModeToEuclid (Pi.single (M := fun _ ↦ ℤ) ⟨0, hd0⟩ (Nat.ceil (β / τ) : ℤ))‖ ^ 2 =
      (Nat.ceil (β / τ) : ℝ) ^ 2 := by
    rw [norm_sq_intModeToEuclid]
    have hsum : ∑ j : Fin d,
        (((Pi.single (M := fun _ ↦ ℤ) ⟨0, hd0⟩ (Nat.ceil (β / τ) : ℤ) j : ℤ) : ℝ) ^ 2) =
        ∑ j : Fin d, if j = ⟨0, hd0⟩ then (Nat.ceil (β / τ) : ℝ) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = ⟨0, hd0⟩ <;> simp [hj]
    rw [hsum]; simp
  nlinarith [norm_nonneg (intModeToEuclid (Pi.single ⟨0, hd0⟩ (Nat.ceil (β / τ) : ℤ))),
    Nat.cast_nonneg (α := ℝ) (Nat.ceil (β / τ))]

theorem criticalWaveNumber_le_norm_nonHydrodynamicWaveVec {d : ℕ} (hd : 1 ≤ d) {β τ : ℝ}
    (hτ : 0 < τ) (hβ : Real.sqrt (Real.pi / 2) ≤ β) :
    criticalWaveNumber τ ≤ ‖intModeToEuclid (nonHydrodynamicWaveVec d β τ)‖ := by
  rw [norm_intModeToEuclid_nonHydrodynamicWaveVec hd, criticalWaveNumber_le_iff hτ]
  exact hβ.trans (((div_le_iff₀ hτ).mp (Nat.le_ceil (β / τ))).trans_eq (mul_comm _ _))

/-- Dimension-free weighted phase-space $L^2$ norm
$\lVert f_0 \rVert_{L^2((2\pi)^{-d}\phi^{-1}\,dx\,dv)} = \sqrt{2}\,|A|$ of the non-hydrodynamic
plane-wave initial datum (`arXiv:2601.15259v1`, Remark 3.6). -/
theorem eLpNorm_planeWaveInitial_nonHydrodynamicWaveVec {d : ℕ} (hd : 1 ≤ d) (A : ℝ) {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) :
    (MeasureTheory.eLpNorm (planeWaveInitial A (nonHydrodynamicWaveVec d β τ)) 2
        (maxwellianWeightedPhaseMeasure d)).toReal = Real.sqrt 2 * |A| := by
  have hk₀ := nonHydrodynamicWaveVec_ne_zero hd hβ hτ
  rcases le_or_gt 0 A with hA | hA
  · rw [abs_of_nonneg hA]; exact eLpNorm_planeWaveInitial_two_weighted hA hk₀
  · rw [abs_of_neg hA]
    have hneg : planeWaveInitial A (nonHydrodynamicWaveVec d β τ) =
        -planeWaveInitial (-A) (nonHydrodynamicWaveVec d β τ) := by
      ext p; simp only [Pi.neg_apply, planeWaveInitial_apply]; ring
    rw [hneg, eLpNorm_neg]
    exact eLpNorm_planeWaveInitial_two_weighted (neg_pos.mpr hA).le hk₀

/-- **Theorem 3.1(2)(B) (Integer torus wave-vector family)**: for $d \ge 1$, $A \neq 0$,
$\beta \ge \sqrt{\pi/2}$, and $t > 0$, the genuine integer torus wave-vector family
`k₀(τ) = nonHydrodynamicWaveVec d β τ` satisfies
$\tau\,\Delta[\hat{\rho}_{k_0(\tau)}](t) \to 1 + \beta y_\beta = -(Z^+)'(\hat{\zeta}_\beta)$ as
$\tau \to 0^+$. -/
theorem mainTheorem_nonHydrodynamic_torus {d : ℕ} (hd : 1 ≤ d) {A β t : ℝ} (hA : A ≠ 0)
    (hβ : Real.sqrt (Real.pi / 2) ≤ β) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦
      τ * dissipationRate
        (bgkDensityMode A τ ‖intModeToEuclid (nonHydrodynamicWaveVec d β τ)‖) t)
      (𝓝[>] 0) (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ
  refine tendsto_nonHydrodynamic_dissipationRate_of_tendsto hA hβ ht ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [norm_intModeToEuclid_nonHydrodynamicWaveVec hd]
    exact ((div_le_iff₀ hτ).mp (Nat.le_ceil (β / τ))).trans_eq (mul_comm _ _)
  · have hhi : Tendsto (fun τ : ℝ ↦ β + τ) (𝓝[>] 0) (𝓝 β) := by
      have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := β)).add hid
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [norm_intModeToEuclid_nonHydrodynamicWaveVec hd]
      exact ((div_le_iff₀ hτ).mp (Nat.le_ceil (β / τ))).trans_eq (mul_comm _ _)
    · filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [norm_intModeToEuclid_nonHydrodynamicWaveVec hd]
      have hceil := Nat.ceil_lt_add_one (div_pos hβ_pos hτ).le
      have hmul := mul_lt_mul_of_pos_left hceil hτ
      rw [mul_add, mul_div_cancel₀ _ hτ.ne', mul_one] at hmul
      exact hmul.le

private lemma velMassDensity_spatialFourier_planeWave_bgkMode {d : ℕ} (A : ℝ) {τ : ℝ}
    (hτ : 0 < τ) {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    velMassDensity (spatialFourierCoeff
        (fun p ↦ (planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀) s p : ℂ)) k₀) =
      bgkDensityMode A τ ‖intModeToEuclid k₀‖ s := by
  rw [spatialFourierCoeff_planeWaveSynthesis_self hk₀,
    velMassDensity_bgkModeSolution d A hτ k₀ hs]

/-- **Theorem 3.1(2) for physical-space BGK solutions**: along the synthesized plane wave
`planeWaveSynthesis (nonHydrodynamicWaveVec d β τ) (bgkModeSolution ...)`, the $k_0(\tau)$-th
mode dissipation rate satisfies $\tau\,\Delta[\rho[\hat{f}_{k_0(\tau)}]](t) \to 1 + \beta y_\beta$
as $\tau \to 0^+$. -/
theorem mainTheorem_nonHydrodynamic_planeWaveSynthesis {d : ℕ} (hd : 1 ≤ d) {A β t : ℝ}
    (hA : A ≠ 0) (hβ : Real.sqrt (Real.pi / 2) ≤ β) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ τ * dissipationRate (fun s ↦ velMassDensity (spatialFourierCoeff
      (fun p ↦ (planeWaveSynthesis (nonHydrodynamicWaveVec d β τ)
        (bgkModeSolution d A τ (nonHydrodynamicWaveVec d β τ)) s p : ℂ))
      (nonHydrodynamicWaveVec d β τ))) t)
      (𝓝[>] 0) (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ
  refine (mainTheorem_nonHydrodynamic_torus hd hA hβ ht).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hk₀ := nonHydrodynamicWaveVec_ne_zero hd hβ_pos hτ
  have hev : (fun s : ℝ ↦ velMassDensity (spatialFourierCoeff
      (fun p ↦ (planeWaveSynthesis (nonHydrodynamicWaveVec d β τ)
        (bgkModeSolution d A τ (nonHydrodynamicWaveVec d β τ)) s p : ℂ))
      (nonHydrodynamicWaveVec d β τ))) =ᶠ[𝓝 t]
      bgkDensityMode A τ ‖intModeToEuclid (nonHydrodynamicWaveVec d β τ)‖ :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      velMassDensity_spatialFourier_planeWave_bgkMode A hτ hk₀ hs.le
  rw [dissipationRate_apply, dissipationRate_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- **Fixed-$\tau$ long-time supercritical dissipation rate**: for every $\tau > 0$ and
$r \ge k_c(\tau)$ ($\sqrt{\pi/2} \le \tau r$), $A \neq 0$,
$\Delta[\hat{\rho}](r, t, \tau) \to \frac{1 + (\tau r) y_{\tau r}}{\tau}$ as $t \to \infty$. -/
theorem tendsto_nonHydrodynamic_dissipationRate_atTop {A r τ : ℝ} (hA : A ≠ 0) (hτ : 0 < τ)
    (hβ_ge : Real.sqrt (Real.pi / 2) ≤ τ * r) :
    Tendsto (fun t : ℝ ↦ dissipationRate (bgkDensityMode A τ r) t) atTop
      (𝓝 (((1 + (τ * r) * zetaImagCoord (τ * r)) / τ : ℝ) : ℂ)) := by
  have hβ : 0 < τ * r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ_ge
  have hr : 0 < r := pos_of_mul_pos_right hβ hτ.le
  obtain ⟨Y, hY_low, hY_pos, Y_gap, hY_lt, huniq, C, _, hbd⟩ :=
    exists_shifted_strip_remainder_bound hr hτ hβ_ge
  have hexp_zero : Tendsto (fun t : ℝ ↦
      C * Real.exp (-((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ)) atTop (𝓝 0) := by
    have hrate : 0 < ((τ * r) * (Y - zetaImagCoord (τ * r))) / τ :=
      div_pos (mul_pos hβ (sub_pos.mpr hY_low)) hτ
    have hlin : Tendsto (fun t : ℝ ↦
        -((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ) atTop atBot := by
      have := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
      simpa [div_eq_mul_inv, neg_mul, mul_comm, mul_left_comm, mul_assoc] using this
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hI1_zero : Tendsto (fun t : ℝ ↦
      (∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) /
        (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hbd1 := (hbd ht).1
    rw [exp_shifted_strip_factor (τ * r) (zetaImagCoord (τ * r)) Y t hτ.ne'] at hbd1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (Real.exp_pos _)]
    calc ‖∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖
        ≤ C * (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) *
            Real.exp (-((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ)) := hbd1
      _ = (C * Real.exp (-((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ)) *
            Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) := by ring
  have hI2_zero : Tendsto (fun t : ℝ ↦
      (∫ x : ℝ, bgkQ2StripRemainder r τ t Y x) /
        (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hbd2 := (hbd ht).2
    rw [exp_shifted_strip_factor (τ * r) (zetaImagCoord (τ * r)) Y t hτ.ne'] at hbd2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (Real.exp_pos _)]
    calc ‖∫ x : ℝ, bgkQ2StripRemainder r τ t Y x‖
        ≤ C * (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) *
            Real.exp (-((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ)) := hbd2
      _ = (C * Real.exp (-((τ * r) * (Y - zetaImagCoord (τ * r))) * t / τ)) *
            Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) := by ring
  have h1_ne : ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'
  have hnum : Tendsto (fun t : ℝ ↦
      1 - (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) /
          (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_const_nhds.mul hI1_zero)
  have hden : Tendsto (fun t : ℝ ↦
      ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)⁻¹ +
        (2 * (Real.pi : ℂ) * ((τ * r : ℝ) : ℂ))⁻¹ *
          ((∫ x : ℝ, bgkQ2StripRemainder r τ t Y x) /
            (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ)))
      atTop (𝓝 (((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)⁻¹)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hI2_zero)
  have hlim := ((hnum.div hden (inv_ne_zero h1_ne)).const_mul (τ : ℂ)⁻¹)
  have heq_lim : (τ : ℂ)⁻¹ * (1 / ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)⁻¹) =
      (((1 + (τ * r) * zetaImagCoord (τ * r)) / τ : ℝ) : ℂ) := by
    push_cast; rw [one_div, inv_inv, mul_comm, div_eq_mul_inv]
  rw [heq_lim] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Pi.div_apply, ← mul_dissipationRate_eq_shifted_strip_ratio hA hr hτ ht hY_pos hY_low hY_lt
    huniq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hτ.ne'), one_mul]

/-- **Universal-$\tau$ non-hydrodynamic existence** (`arXiv:2601.15259v1`, Theorem 3.1(2),
line 253): for every $d \ge 1$, $A \neq 0$, and every Knudsen number $\tau > 0$, there exist
$k_0 \neq 0$ and a genuine physical-space linear BGK solution $f$ with $f(0) = f_0$ and empty
point spectrum $\sigma_{\mathrm{p}}(\mathcal{L}_{k_0}) = \emptyset$ whose mass-density
dissipation rate satisfies $\Delta[\hat{\rho}_{k_0}](t) \to L$ as $t \to \infty$ with
$\mathrm{Re}\,L \ge \tau^{-1}$. -/
theorem exists_nonHydrodynamic_bgkSolution_of_tau_pos {d : ℕ} (hd : 1 ≤ d) {A τ : ℝ} (hA : A ≠ 0)
    (hτ : 0 < τ) :
    ∃ k₀ : Fin d → ℤ, ∃ f : ℝ → PeriodicTorus d × EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ L : ℂ, k₀ ≠ 0 ∧ criticalWaveNumber τ ≤ ‖intModeToEuclid k₀‖ ∧
        IsLinearBGKSolution τ f ∧ f 0 = planeWaveInitial A k₀ ∧
        (bgkOp d τ k₀).pointSpectrum = ∅ ∧
        (∀ t ≥ 0, velMassDensity (spatialFourierCoeff (fun p ↦ (f t p : ℂ)) k₀) =
          bgkDensityMode A τ ‖intModeToEuclid k₀‖ t) ∧
        Tendsto (fun t : ℝ ↦ dissipationRate
          (fun s ↦ velMassDensity (spatialFourierCoeff (fun p ↦ (f s p : ℂ)) k₀)) t)
          atTop (𝓝 L) ∧
        τ⁻¹ ≤ L.re := by
  let β₀ : ℝ := Real.sqrt (Real.pi / 2)
  have hβ₀ : 0 < β₀ := Real.sqrt_pos.mpr (by positivity)
  let k₀ : Fin d → ℤ := nonHydrodynamicWaveVec d β₀ τ
  let f := planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀)
  let r : ℝ := ‖intModeToEuclid k₀‖
  let L : ℂ := (((1 + (τ * r) * zetaImagCoord (τ * r)) / τ : ℝ) : ℂ)
  have hk₀ : k₀ ≠ 0 := nonHydrodynamicWaveVec_ne_zero hd hβ₀ hτ
  have hcrit : criticalWaveNumber τ ≤ r :=
    criticalWaveNumber_le_norm_nonHydrodynamicWaveVec hd hτ le_rfl
  have hβ_ge : Real.sqrt (Real.pi / 2) ≤ τ * r := (criticalWaveNumber_le_iff hτ).mp hcrit
  refine ⟨k₀, f, L, hk₀, hcrit, isLinearBGKSolution_planeWaveSynthesis_bgkModeSolution d A hτ k₀,
    planeWaveSynthesis_bgkModeSolution_zero d A τ k₀, ?_, fun t ht ↦
      velMassDensity_spatialFourier_planeWave_bgkMode A hτ hk₀ ht, ?_, ?_⟩
  · exact (Set.eq_empty_iff_forall_notMem).mpr fun z hz ↦
      not_lt.mpr hcrit ((mem_pointSpectrum_bgkOp_iff hτ hk₀ z).mp hz).1
  · refine (tendsto_nonHydrodynamic_dissipationRate_atTop hA hτ hβ_ge).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hev : (fun s : ℝ ↦ velMassDensity (spatialFourierCoeff (fun p ↦ (f s p : ℂ)) k₀)) =ᶠ[𝓝 t]
        bgkDensityMode A τ r :=
      eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
        velMassDensity_spatialFourier_planeWave_bgkMode A hτ hk₀ hs.le
    rw [dissipationRate_apply, dissipationRate_apply, hev.deriv_eq, hev.eq_of_nhds]
  · rw [Complex.ofReal_re]
    exact (div_le_div_of_nonneg_right (one_le_one_add_mul_zetaImagCoord hβ_ge) hτ.le).trans_eq'
      (one_div τ)

/-! ### 2. Refutations of Section 5.2, Figure 2, and Theorem 3.1(2) Errata -/

/-- **Erratum 1 identity** (`arXiv:2601.15259v1`, lines 249, 572, 688):
$(Z^+)'(\hat{\zeta}_\beta) / \tau = -(1 + \beta y_\beta) / \tau < 0$, whereas the true
non-hydrodynamic dissipation limit is $-(Z^+)'(\hat{\zeta}_\beta) / \tau =
(1 + \beta y_\beta) / \tau > 0$. -/
theorem deriv_plasmaDispersionBranchPos_div_neg {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) / (τ : ℂ) =
      -(((1 + β * zetaImagCoord β) / τ : ℝ) : ℂ) ∧
      (deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) / (τ : ℂ)).re < 0 ∧
      0 < (1 + β * zetaImagCoord β) / τ ∧
      -deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) / (τ : ℂ) =
        (((1 + β * zetaImagCoord β) / τ : ℝ) : ℂ) := by
  have h1 : 0 < (1 + β * zetaImagCoord β) / τ := div_pos (one_add_mul_zetaImagCoord_pos hβ) hτ
  have heq : deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) / (τ : ℂ) =
      -(((1 + β * zetaImagCoord β) / τ : ℝ) : ℂ) := by
    rw [deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ]; push_cast; ring
  refine ⟨heq, ?_, h1, ?_⟩
  · rw [heq]; simp [h1]
  · rw [neg_div, heq, neg_neg]

/-- **Erratum 1 refutation** (`arXiv:2601.15259v1`, Theorem 3.1(2), eq. 249, line 688):
dropping the outer minus sign in $\Delta = -\hat{\rho}'/\hat{\rho}$ gives the wrong sign
$(Z^+)'(\hat{\zeta}_\beta)/\tau < 0$; the scaled limit $\tau\,\Delta$ does not converge to
$(Z^+)'(\hat{\zeta}_\beta)$. -/
theorem tendsto_nonHydrodynamic_ne_paper_sign {A β t : ℝ} (hA : A ≠ 0)
    (hβ : Real.sqrt (Real.pi / 2) ≤ β) (ht : 0 < t) :
    ¬ Tendsto (fun τ : ℝ ↦ τ * dissipationRate (bgkDensityMode A τ (β / τ)) t)
      (𝓝[>] 0) (𝓝 (deriv plasmaDispersionBranchPos (plasmaDispersionRoot β))) := fun h ↦ by
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ
  have heq := tendsto_nhds_unique (mainTheorem_nonHydrodynamic_scaled hA hβ ht) h
  rw [deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ_pos] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [one_add_mul_zetaImagCoord_pos hβ_pos]

/-- **Erratum 2 (Figure 2 upper-half-plane decay)**: $\mathrm{i} Z(\mathrm{i} y) \to 0$ as
$y \to +\infty$. -/
theorem tendsto_I_mul_plasmaDispersion_I_mul_zero :
    Tendsto (fun y : ℝ ↦ Complex.I * plasmaDispersion (Complex.I * (y : ℂ))) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun y : ℝ ↦ 2 * y⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have him : (Complex.I * (y : ℂ)).im ≠ 0 := by simpa using hy.ne'
  rw [norm_mul, Complex.norm_I, one_mul]
  calc ‖plasmaDispersion (Complex.I * (y : ℂ))‖ ≤ 2 * ‖Complex.I * (y : ℂ)‖⁻¹ :=
        norm_plasmaDispersion_le_of_im_ne_zero him
    _ = 2 * y⁻¹ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]

/-- **Erratum 2 (Figure 2 Stokes-line asymptotics)**: the plotted curve
$y \mapsto \mathrm{i} Z^+(-\mathrm{i} y)$ satisfies
$\mathrm{i} Z^+(-\mathrm{i} y) / (-2\sqrt{\pi/2}\,e^{y^2/2}) \to 1$ as $y \to +\infty$. -/
theorem tendsto_I_mul_plasmaDispersionBranchPos_neg_I_mul_div_asymp :
    Tendsto (fun y : ℝ ↦
      (Complex.I * plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)) /
        ((-2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun y : ℝ ↦
      ((plasmaDispersionImagAxis y / (2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2)) :
        ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_plasmaDispersionImagAxis_div_asymp_atTop
  refine hlim.congr fun y ↦ ?_
  rw [plasmaDispersionBranchPos_neg_mul_I, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [Complex.ofReal_div, ← neg_div_neg_eq]
  congr 1; push_cast; ring

/-- **Erratum 2 refutation** (`arXiv:2601.15259v1`, Section 5.2, Figure 2 `\label{Zimaginary}`,
line 588): $\mathrm{i} Z(\mathrm{i} y)$ vanishes as $y \to +\infty$ and does not obey the plotted
asymptotics $-2\sqrt{\pi/2}\,e^{y^2/2}$. -/
theorem not_tendsto_I_mul_plasmaDispersion_I_mul_asymp :
    ¬ Tendsto (fun y : ℝ ↦
      (Complex.I * plasmaDispersion (Complex.I * (y : ℂ))) /
        ((-2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
  intro h1
  have hden : Tendsto (fun y : ℝ ↦
      ((-2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun y : ℝ ↦ (2 * Real.sqrt (Real.pi / 2))⁻¹ *
        Real.exp (-(y ^ 2 / 2))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two))).const_mul _
    refine h0.congr fun y ↦ ?_
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos zero_lt_two, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos _), Real.exp_neg]; ring
  have hzero : Tendsto (fun y : ℝ ↦
      (Complex.I * plasmaDispersion (Complex.I * (y : ℂ))) /
        ((-2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_I_mul_plasmaDispersion_I_mul_zero.mul hden
  have h01 := tendsto_nhds_unique hzero h1
  norm_num at h01

/-- **Erratum 3 angle membership**: $\theta = -3\pi/8$ lies in
$[-\pi, 0] \setminus [-\pi/2 - 1/4, -\pi/2 + 1/4]$. -/
theorem stokesRayAngle_mem_compl :
    -3 * Real.pi / 8 ∈ Set.Icc (-Real.pi) 0 \
      Set.Icc (-Real.pi / 2 - 1 / 4) (-Real.pi / 2 + 1 / 4) := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun h ↦ ?_⟩
  have hpi : 3 < Real.pi := by
    have hlt := Real.sin_lt (by positivity : 0 < Real.pi / 6)
    rw [Real.sin_pi_div_six] at hlt
    linarith
  linarith [h.2, hpi]

private lemma norm_exp_neg_half_sq_stokes_ray (S : ℝ) :
    ‖Complex.exp (-((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)) ^ 2 / 2)‖ =
      Real.exp (Real.sqrt 2 / 4 * S ^ 2) := by
  have hsq : (-((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)) ^ 2 / 2).re =
      Real.sqrt 2 / 4 * S ^ 2 := by
    have hmul : Complex.exp (-3 * Real.pi / 8 * Complex.I) ^ 2 =
        Complex.exp (((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hre_exp : (Complex.exp (((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)).re =
        -(Real.sqrt 2 / 2) := by
      rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      rw [show (-3 * Real.pi / 4 : ℝ) = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    rw [mul_pow, hmul, neg_div, Complex.neg_re, div_eq_mul_inv,
      show (S : ℂ) ^ 2 = ((S ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hre_exp]
    ring
  rw [Complex.norm_exp, hsq]

private lemma stokes_ray_neg_im_pos {S : ℝ} (hS : 0 < S) :
    0 < (-((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))).im := by
  rw [Complex.neg_im, show -3 * Real.pi / 8 * Complex.I =
    ((-3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, Complex.sin_ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero,
    show -3 * Real.pi / 8 = -(3 * Real.pi / 8) by ring, Real.sin_neg, mul_neg, neg_neg]
  exact mul_pos hS (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

private lemma norm_stokes_ray {S : ℝ} (hS : 0 ≤ S) :
    ‖(S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)‖ = S := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS,
    show -3 * Real.pi / 8 * Complex.I = ((-3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Erratum 3 ($Z^+$ super-exponential blowup on $\theta = -3\pi/8$)**:
$\lVert Z^+(S e^{-3\pi\mathrm{i}/8}) \rVert \to \infty$ as $S \to \infty$. -/
theorem tendsto_norm_plasmaDispersionBranchPos_stokes_ray :
    Tendsto (fun S : ℝ ↦
      ‖plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖)
      atTop atTop := by
  have hlow : ∀ᶠ S : ℝ in atTop,
      Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) - 2 * S⁻¹ ≤
        ‖plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    set ζ : ℂ := (S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)
    have hnormζ : ‖ζ‖ = S := norm_stokes_ray hS.le
    have hζ0 : -ζ ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hnormζ]; exact hS.ne'))
    have hneg_bd : ‖plasmaDispersionBranchPos (-ζ)‖ ≤ 2 * S⁻¹ := by
      simpa [norm_neg, hnormζ] using
        norm_plasmaDispersionBranchPos_le_of_im_nonneg hζ0 (stokes_ray_neg_im_pos hS).le
    have hexp_norm : ‖Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2)‖ =
        Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_neg_half_sq_stokes_ray]
    have htri := norm_sub_norm_le
      (Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2))
      (plasmaDispersionBranchPos (-ζ))
    have heq : Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2) -
        plasmaDispersionBranchPos (-ζ) = plasmaDispersionBranchPos ζ := by
      rw [plasmaDispersionBranchPos_eq_neg_comp_neg_add ζ]; ring
    rw [heq, hexp_norm] at htri
    linarith
  have hexp_top : Tendsto (fun S : ℝ ↦
      Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) - 2 * S⁻¹) atTop atTop := by
    have h1 : Tendsto (fun S : ℝ ↦
        Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by positivity : 0 < Real.sqrt 2 / 4)))).const_mul_atTop
        (Real.sqrt_pos.mpr Real.two_pi_pos)
    have h2 : Tendsto (fun S : ℝ ↦ 2 * S⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    simpa [sub_eq_add_neg] using h1.atTop_add h2.neg
  exact tendsto_atTop_mono' atTop hlow hexp_top

/-- **Erratum 3 ($W_2^+$ failure on $C_S$)**: along $\theta = -3\pi/8$,
$W_2^+(\beta, S e^{-3\pi\mathrm{i}/8}) \to -1 \neq 0$, refuting eq. 451 and eq. 665 on
$[-\pi, 0] \setminus I_\varepsilon$. -/
theorem tendsto_bgkW2BranchPos_stokes_ray (β : ℝ) :
    Tendsto (fun S : ℝ ↦
      bgkW2BranchPos β ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)))
      atTop (𝓝 (-1)) := by
  have hden_top : Tendsto (fun S : ℝ ↦
      ‖Complex.I * (β : ℂ) -
        plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖)
      atTop atTop := by
    have hlow : ∀ S : ℝ,
        ‖plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖ - |β| ≤
          ‖Complex.I * (β : ℂ) -
            plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖ :=
      fun S ↦ by
        have h1 := norm_sub_norm_le
          (plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)))
          (Complex.I * (β : ℂ))
        rw [norm_sub_rev, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs] at h1
        exact h1
    exact tendsto_atTop_mono hlow
      (tendsto_norm_plasmaDispersionBranchPos_stokes_ray.atTop_add tendsto_const_nhds)
  have herr : Tendsto (fun S : ℝ ↦
      (Complex.I * (β : ℂ)) / (Complex.I * (β : ℂ) -
        plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hinv := tendsto_inv_atTop_zero.comp hden_top
    simpa [norm_div, Function.comp_def, div_eq_mul_inv] using hinv.const_mul ‖Complex.I * (β : ℂ)‖
  have hlim : Tendsto (fun S : ℝ ↦
      -1 + (Complex.I * (β : ℂ)) / (Complex.I * (β : ℂ) -
        plasmaDispersionBranchPos ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))))
      atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℂ))).add herr
  refine hlim.congr' ?_
  filter_upwards [hden_top.eventually_gt_atTop 0] with S hS
  set ζ : ℂ := (S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)
  have hden_ne : Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 :=
    norm_ne_zero_iff.mp hS.ne'
  rw [bgkW2BranchPos_apply]; field_simp [hden_ne]; ring

/-- **Erratum 3 ($W_1^+$ linear growth on $C_S$)**: along $\theta = -3\pi/8$,
$\lVert W_1^+(\beta, S e^{-3\pi\mathrm{i}/8}) \rVert / S \to 1$ and hence
$\lVert W_1^+(\beta, S e^{-3\pi\mathrm{i}/8}) \rVert \to \infty$, refuting eq. 451 and eq. 665 on
$[-\pi, 0] \setminus I_\varepsilon$. -/
theorem tendsto_div_norm_bgkW1BranchPos_stokes_ray (β : ℝ) :
    Tendsto (fun S : ℝ ↦
      ‖bgkW1BranchPos β ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖ / S)
      atTop (𝓝 1) := by
  let ζ : ℝ → ℂ := fun S ↦ (S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I)
  have hZ_top : Tendsto (fun S : ℝ ↦ ‖plasmaDispersionBranchPos (ζ S)‖ / S) atTop atTop := by
    have hlow : ∀ᶠ S : ℝ in atTop,
        (Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) - 2 * S⁻¹) / S ≤
          ‖plasmaDispersionBranchPos (ζ S)‖ / S := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      have hnormζ : ‖ζ S‖ = S := norm_stokes_ray hS.le
      have hζ0 : -ζ S ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hnormζ]; exact hS.ne'))
      have hneg_bd : ‖plasmaDispersionBranchPos (-ζ S)‖ ≤ 2 * S⁻¹ := by
        simpa [norm_neg, hnormζ] using
          norm_plasmaDispersionBranchPos_le_of_im_nonneg hζ0 (stokes_ray_neg_im_pos hS).le
      have hexp_norm : ‖Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ S ^ 2 / 2)‖ =
          Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_neg_half_sq_stokes_ray]
      have htri := norm_sub_norm_le
        (Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ S ^ 2 / 2))
        (plasmaDispersionBranchPos (-ζ S))
      have heq : Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ S ^ 2 / 2) -
          plasmaDispersionBranchPos (-ζ S) = plasmaDispersionBranchPos (ζ S) := by
        rw [plasmaDispersionBranchPos_eq_neg_comp_neg_add (ζ S)]; ring
      rw [heq, hexp_norm] at htri
      exact div_le_div_of_nonneg_right (by linarith) hS.le
    have hbound : ∀ᶠ S : ℝ in atTop,
        Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4) * S - 2 ≤
          (Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) - 2 * S⁻¹) / S := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS1
      have hS : 0 < S := by linarith
      have hexp : Real.sqrt 2 / 4 * S ^ 2 ≤ Real.exp (Real.sqrt 2 / 4 * S ^ 2) := by
        linarith [Real.add_one_le_exp (Real.sqrt 2 / 4 * S ^ 2)]
      have hinv2 : (2 * S⁻¹) / S ≤ 2 := by
        rw [div_le_iff₀ hS]
        exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hS1) zero_le_two).trans
          (by linarith)
      have h1 : Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4) * S ≤
          (Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2)) / S := by
        rw [le_div_iff₀ hS]
        calc Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4) * S * S
            = Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4 * S ^ 2) := by ring
          _ ≤ Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt 2 / 4 * S ^ 2) := by gcongr
      rw [sub_div]; linarith
    have hlin_top : Tendsto (fun S : ℝ ↦ Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4) * S - 2)
        atTop atTop :=
      (tendsto_id.const_mul_atTop
        (by positivity : 0 < Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 4))).atTop_add
        tendsto_const_nhds
    exact tendsto_atTop_mono' atTop (hbound.mp (hlow.mono fun S h1 h2 ↦ h2.trans h1)) hlin_top
  have hden_div : Tendsto (fun S : ℝ ↦
      ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ / S) atTop atTop := by
    have hlow : ∀ᶠ S : ℝ in atTop, ‖plasmaDispersionBranchPos (ζ S)‖ / S - |β| ≤
        ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ / S := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS1
      have hS : 0 < S := by linarith
      have h1 := norm_sub_norm_le (plasmaDispersionBranchPos (ζ S)) (Complex.I * (β : ℂ))
      rw [norm_sub_rev, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at h1
      have hβS : |β| / S ≤ |β| := div_le_self (abs_nonneg β) hS1
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      rw [sub_div] at h2
      linarith
    exact tendsto_atTop_mono' atTop hlow (hZ_top.atTop_add tendsto_const_nhds)
  have herr_zero : Tendsto (fun S : ℝ ↦
      ‖bgkW1BranchPos β (ζ S) + ζ S‖ / S) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : ∀ᶠ S : ℝ in atTop,
        ‖‖bgkW1BranchPos β (ζ S) + ζ S‖ / S‖ ≤
          (1 + |β|) * (‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ / S)⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hden_div.eventually_gt_atTop 0]
        with S hS1 hden_pos
      have hS : 0 < S := by linarith
      have hden_ne : Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S) ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_div] at hden_pos; exact lt_irrefl 0 hden_pos
      have hid : bgkW1BranchPos β (ζ S) + ζ S =
          (1 + Complex.I * (β : ℂ) * ζ S) /
            (Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)) := by
        rw [bgkW1BranchPos_apply]; field_simp [hden_ne]; ring
      have hnum : ‖1 + Complex.I * (β : ℂ) * ζ S‖ ≤ (1 + |β|) * S := by
        have htri := norm_add_le (1 : ℂ) (Complex.I * (β : ℂ) * ζ S)
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_stokes_ray hS.le] at htri
        nlinarith
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hS.le), hid, norm_div]
      calc (‖1 + Complex.I * (β : ℂ) * ζ S‖ /
              ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖) / S
          ≤ (((1 + |β|) * S) / ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖) / S :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right hnum (norm_nonneg _)) hS.le
        _ = (1 + |β|) / ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ := by
            field_simp [hS.ne', norm_ne_zero_iff.mpr hden_ne]
        _ ≤ ((1 + |β|) * S) / ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ := by
            have hmul : 1 + |β| ≤ (1 + |β|) * S := le_mul_of_one_le_right (by positivity) hS1
            exact div_le_div_of_nonneg_right hmul (norm_nonneg _)
        _ = (1 + |β|) * (‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ / S)⁻¹ := by
            field_simp [hS.ne', norm_ne_zero_iff.mpr hden_ne]
    have h0 : Tendsto (fun S : ℝ ↦
        (1 + |β|) * (‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (ζ S)‖ / S)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hden_div).const_mul (1 + |β|)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr_zero)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add herr_zero) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    have htri := norm_sub_norm_le (ζ S) (bgkW1BranchPos β (ζ S) + ζ S)
    rw [norm_stokes_ray hS.le, sub_add_cancel_right, norm_neg] at htri
    have hdiv := div_le_div_of_nonneg_right htri hS.le
    rw [sub_div, div_self hS.ne'] at hdiv; exact hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    have htri := norm_sub_le (bgkW1BranchPos β (ζ S) + ζ S) (ζ S)
    rw [add_sub_cancel_right, norm_stokes_ray hS.le] at htri
    have hdiv := div_le_div_of_nonneg_right htri hS.le
    rw [add_div, div_self hS.ne'] at hdiv; linarith

/-- **Erratum 3 ($W_1^+$ divergence on $C_S$)**: along $\theta = -3\pi/8$,
$\lVert W_1^+(\beta, S e^{-3\pi\mathrm{i}/8}) \rVert \to \infty$ as $S \to \infty$. -/
theorem tendsto_norm_bgkW1BranchPos_stokes_ray (β : ℝ) :
    Tendsto (fun S : ℝ ↦
      ‖bgkW1BranchPos β ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖)
      atTop atTop := by
  have hhalf : ∀ᶠ S : ℝ in atTop,
      (1 / 2 : ℝ) * S ≤
        ‖bgkW1BranchPos β ((S : ℂ) * Complex.exp (-3 * Real.pi / 8 * Complex.I))‖ := by
    filter_upwards [(tendsto_div_norm_bgkW1BranchPos_stokes_ray β).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_gt_atTop (0 : ℝ)]
      with S hgt hS
    exact (le_div_iff₀ hS).mp hgt.le
  exact tendsto_atTop_mono' atTop hhalf (tendsto_id.const_mul_atTop (by norm_num))

end Papers.arxiv_2601_15259
end
end
