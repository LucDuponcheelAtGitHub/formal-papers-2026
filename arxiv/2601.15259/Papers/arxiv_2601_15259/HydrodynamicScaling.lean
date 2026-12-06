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

public import Papers.arxiv_2601_15259.HydrodynamicBounds

/-!
# Hydrodynamic Chapman--Enskog Scaling (Theorem 3.1(1) and Section 5.1)

The hydrodynamic limit $\hat{\rho}(t) \to A$ and Theorem 3.1(1) Chapman--Enskog scaling
$\Delta[\hat{\rho}](k_0, t, \tau) / (\tau |k_0|^2) \to 1$ as $\tau \to 0^+$, physical-space
`planeWaveSynthesis` mode-recovery scaling for `IsLinearBGKSolution`, and the counterexample
refuting the linear-$|k_0|$ scaling typo in `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.tendsto_bgkDensityMode_nhdsGT_zero`,
  `Papers.arxiv_2601_15259.eventually_bgkDensityMode_ne_zero_of_lt`,
  `Papers.arxiv_2601_15259.mainTheorem_hydrodynamic`:
  Theorem 3.1(1) hydrodynamic limit $\Delta[\hat{\rho}] / (\tau |k_0|^2) \to 1$.
* `Papers.arxiv_2601_15259.mainTheorem_hydrodynamic_planeWaveSynthesis`,
  `velMassDensity_spatialFourierCoeff_planeWaveSynthesis_bgkModeSolution`:
  mode recovery and Chapman--Enskog scaling for the physical BGK solution `planeWaveSynthesis`.
* `Papers.arxiv_2601_15259.tendsto_chapmanEnskog_linear_typo`,
  `Papers.arxiv_2601_15259.chapmanEnskog_linear_typo_ne_one`:
  explicit refutation of the $\tau |k_0|$ exponent typo in `arXiv:2601.15259v1` eqs. 245, 535.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 3.3
  (`Theorem \ref{mainthm}` part 1, lines 231--246) and Section 5.1
  (`\label{Deltarhohydrod}`, lines 520--537).

## Formalization Notes

* **Chapman--Enskog scaling exponent typo (`arXiv:2601.15259v1`, Section 3.3 eq. 245 & Section
  5.1 eq. 535)**: writes $\Delta[\hat{\rho}](k_0, t, \tau) \sim \tau |k_0|$ instead of
  $\tau |k_0|^2$; proved false at $k_0 = (2)$ in `chapmanEnskog_linear_typo_ne_one`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

private lemma quarter_lt_sqrt_pi_div_two_hs : (1 / 4 : ℝ) < Real.sqrt (Real.pi / 2) := by
  have h1 : (1 / 16 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ < Real.sqrt (Real.pi / 2) := Real.sqrt_lt_sqrt (by norm_num) h1

private lemma tendsto_inv_mul_exp_neg_div_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * Real.exp (-t / τ)) (𝓝[>] 0) (𝓝 0) := by
  have hbd : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ⁻¹ * Real.exp (-t / τ) ≤ (2 / t ^ 2) * τ := by
    filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hpow : (t / τ) ^ 2 / 2 ≤ Real.exp (t / τ) := by
      have := Real.pow_div_factorial_le_exp (t / τ) (by positivity) 2
      simpa [Nat.factorial] using this
    have hexp : Real.exp (-t / τ) ≤ 2 * (τ / t) ^ 2 := by
      calc Real.exp (-t / τ) = (Real.exp (t / τ))⁻¹ := by rw [neg_div, Real.exp_neg]
        _ ≤ ((t / τ) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hpow
        _ = 2 * (τ / t) ^ 2 := by field_simp [hτ.ne', ht.ne']
    calc τ⁻¹ * Real.exp (-t / τ) ≤ τ⁻¹ * (2 * (τ / t) ^ 2) := by gcongr
      _ = (2 / t ^ 2) * τ := by field_simp [hτ.ne', ht.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (((continuous_id.tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds).const_mul (2 / t ^ 2)))
    (eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) ↦ by positivity)
    hbd

private lemma tendsto_bgkEigenvalue_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℝ ↦ bgkEigenvalue r τ) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun τ : ℝ ↦ τ * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const (r ^ 2))
  have hmul : Tendsto (fun τ : ℝ ↦ (bgkEigenvalue r τ / (τ * r ^ 2)) * (τ * r ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_bgkEigenvalue_div hr).mul h0
  refine hmul.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
  field_simp [hτ.ne', hr.ne']

private lemma eventually_lt_criticalWaveNumber {r : ℝ} (hr : 0 < r) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioc 0 (r⁻¹ * (1 / 4)) ∧ r < criticalWaveNumber τ := by
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r⁻¹ * (1 / 4))] with τ hτ
  refine ⟨⟨hτ.1, hτ.2.le⟩, (lt_criticalWaveNumber_iff hτ.1).mpr ?_⟩
  have h1 : τ * r < 1 / 4 := by
    calc τ * r < (r⁻¹ * (1 / 4)) * r := mul_lt_mul_of_pos_right hτ.2 hr
      _ = 1 / 4 := by field_simp [hr.ne']
  exact h1.trans quarter_lt_sqrt_pi_div_two_hs

private lemma tendsto_ofReal_comp {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ (f x : ℂ)) l (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp hf

private lemma tendsto_cexp_comp {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun x ↦ Complex.exp (f x)) l (𝓝 (Complex.exp a)) :=
  (Complex.continuous_exp.tendsto a).comp hf

/-- Hydrodynamic limit $\hat{\rho}(t) \to A$ as $\tau \to 0^+$ for $r > 0$, $t > 0$. -/
theorem tendsto_bgkDensityMode_nhdsGT_zero (A : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦ bgkDensityMode A τ r t) (𝓝[>] 0) (𝓝 (A : ℂ)) := by
  obtain ⟨C₂, hC₂, hbd2⟩ := norm_integral_bgkW2BranchPos_cexp_le_of_pos hr ht
  have hmain_coeff : Tendsto (fun τ : ℝ ↦
      -((A : ℂ) * ((bgkEigenvalue r τ / (τ * r ^ 2) : ℝ) : ℂ)⁻¹)) (𝓝[>] 0) (𝓝 (A : ℂ)) := by
    have hdiv := tendsto_ofReal_comp (tendsto_bgkEigenvalue_div hr)
    simpa using ((hdiv.inv₀ (by norm_num)).const_mul (A : ℂ)).neg
  have hexp_lim : Tendsto (fun τ : ℝ ↦ Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 := tendsto_ofReal_comp ((tendsto_bgkEigenvalue_nhdsGT_zero hr).mul_const t)
    rw [zero_mul, Complex.ofReal_zero] at h0
    simpa using tendsto_cexp_comp h0
  have hmain := hmain_coeff.mul hexp_lim
  rw [mul_one] at hmain
  have hrem : Tendsto (fun τ : ℝ ↦
      ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
        ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
          (bgkW2BranchPos (τ * r) (x : ℂ) +
            (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
            Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hupp : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        ‖((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
          ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
            (bgkW2BranchPos (τ * r) (x : ℂ) +
              (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
              Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))‖ ≤
          (|A| * r / (2 * Real.pi) * C₂) * Real.exp (-t / τ) := by
      filter_upwards [eventually_lt_criticalWaveNumber hr] with τ ⟨hτ, _⟩
      have hτ0 : 0 < τ := hτ.1
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
        abs_of_pos hτ0, abs_of_pos hr, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
      have hI := hbd2 τ hτ
      calc (|A| * τ * r / (2 * Real.pi)) * (Real.exp (-t / τ) * ‖∫ x : ℝ, _‖)
          ≤ (|A| * τ * r / (2 * Real.pi)) * (Real.exp (-t / τ) * (C₂ * τ⁻¹)) := by gcongr
        _ = (|A| * r / (2 * Real.pi) * C₂) * Real.exp (-t / τ) := by
            field_simp [hτ0.ne', Real.pi_pos.ne']
    have hexp0 : Tendsto (fun τ : ℝ ↦ (|A| * r / (2 * Real.pi) * C₂) * Real.exp (-t / τ))
        (𝓝[>] 0) (𝓝 0) := by
      have hτ_bot : Tendsto (fun τ : ℝ ↦ -t / τ) (𝓝[>] 0) atBot := by
        have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr ht)
        simpa [div_eq_mul_inv, neg_mul] using this
      simpa using (Real.tendsto_exp_atBot.comp hτ_bot).const_mul (|A| * r / (2 * Real.pi) * C₂)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hupp
  have htot := hmain.add hrem
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_lt_criticalWaveNumber hr] with τ ⟨hτ, hr_crit⟩
  rw [bgkDensityMode_eq_of_lt_critical A hτ.1 hr hr_crit ht]
  congr 1; congr 1
  have hlam0 : (bgkEigenvalue r τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bgkEigenvalue_mem_Ioo hτ.1 hr hr_crit).2.ne
  have hr2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.1.ne'
  push_cast; field_simp [hlam0, hr2, hτc]

/-- Eventual non-vanishing of the subcritical macroscopic density mode $\hat{\rho}_{k_0}(t)$
as $\tau \to 0^+$ when $A \neq 0$, $k_0 \neq 0$, $t > 0$. -/
theorem eventually_bgkDensityMode_ne_zero_of_lt {d : ℕ} {A : ℝ} (hA : A ≠ 0)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, bgkDensityMode A τ ‖intModeToEuclid k₀‖ t ≠ 0 := by
  have hr : 0 < ‖intModeToEuclid k₀‖ :=
    norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)
  exact (tendsto_bgkDensityMode_nhdsGT_zero A hr ht).eventually_ne
    (Complex.ofReal_ne_zero.mpr hA)

/-- **Theorem 3.1(1) (Hydrodynamic Chapman--Enskog Scaling)**: for $A \neq 0$, $k_0 \neq 0$, and
$t > 0$, the dissipation rate of $\hat{\rho}_{k_0}(t)$ satisfies
$\Delta[\hat{\rho}](k_0, t, \tau) / (\tau |k_0|^2) \to 1$ as $\tau \to 0^+$
(`arXiv:2601.15259v1`, Theorem `\ref{mainthm}`(1) and Section 5.1). -/
theorem mainTheorem_hydrodynamic {d : ℕ} {A : ℝ} (hA : A ≠ 0) {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦
      dissipationRate (bgkDensityMode A τ ‖intModeToEuclid k₀‖) t /
        ((τ * ‖intModeToEuclid k₀‖ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  let r : ℝ := ‖intModeToEuclid k₀‖
  have hr : 0 < r := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)
  obtain ⟨C₁, hC₁, hbd1⟩ := norm_integral_bgkW1BranchPos_cexp_le_of_pos hr
  have hexp_lim : Tendsto (fun τ : ℝ ↦ Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 := tendsto_ofReal_comp ((tendsto_bgkEigenvalue_nhdsGT_zero hr).mul_const t)
    rw [zero_mul, Complex.ofReal_zero] at h0
    simpa using tendsto_cexp_comp h0
  have hnum1 : Tendsto (fun τ : ℝ ↦
      (A : ℂ) * Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (A : ℂ)) := by
    simpa using hexp_lim.const_mul (A : ℂ)
  have hnum2 : Tendsto (fun τ : ℝ ↦
      ((A : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
        bgkW1BranchPos (τ * r) (x : ℂ) *
          Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hupp : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        ‖((A : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * ((Real.exp (-t / τ) : ℂ) * ∫ x : ℝ,
          bgkW1BranchPos (τ * r) (x : ℂ) *
            Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))‖ ≤
          (|A| / (2 * Real.pi) * C₁) * (τ⁻¹ * Real.exp (-t / τ)) := by
      filter_upwards [eventually_lt_criticalWaveNumber hr] with τ ⟨hτ, _⟩
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
      have hI := hbd1 τ hτ t
      calc (|A| / (2 * Real.pi)) * (Real.exp (-t / τ) * ‖∫ x : ℝ, _‖)
          ≤ (|A| / (2 * Real.pi)) * (Real.exp (-t / τ) * (C₁ * τ⁻¹)) := by gcongr
        _ = (|A| / (2 * Real.pi) * C₁) * (τ⁻¹ * Real.exp (-t / τ)) := by ring
    have hlim0 : Tendsto (fun τ : ℝ ↦ (|A| / (2 * Real.pi) * C₁) * (τ⁻¹ * Real.exp (-t / τ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_inv_mul_exp_neg_div_nhdsGT_zero ht).const_mul
        (|A| / (2 * Real.pi) * C₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hupp
  have hnum := hnum1.sub hnum2
  rw [sub_zero] at hnum
  have hden := tendsto_bgkDensityMode_nhdsGT_zero A hr ht
  have hdiv := hnum.div hden (Complex.ofReal_ne_zero.mpr hA)
  rw [div_self (Complex.ofReal_ne_zero.mpr hA)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_lt_criticalWaveNumber hr] with τ ⟨hτ, hr_crit⟩
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.1.ne'
  have halg (I₁ : ℂ) :
      (A : ℂ) * Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) -
        ((A : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * ((Real.exp (-t / τ) : ℂ) * I₁) =
      -(-(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 * Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) +
        ((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((Real.exp (-t / τ) : ℂ) * I₁)) / ((τ * r ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.two_pi_I_ne_zero, hr0, hτc]; ring
  dsimp only [Pi.div_apply]
  change _ = dissipationRate (bgkDensityMode A τ r) t / ((τ * r ^ 2 : ℝ) : ℂ)
  rw [dissipationRate_apply, div_right_comm,
    deriv_bgkDensityMode_eq_of_lt_critical A hτ.1 hr hr_crit ht, ← halg]

/-- The $k_0$-th spatial Fourier mode density of the physical BGK plane-wave synthesis
`planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀)` equals `bgkDensityMode A τ ‖intModeToEuclid k₀‖`
identically for all $s \ge 0$. -/
theorem velMassDensity_spatialFourierCoeff_planeWaveSynthesis_bgkModeSolution {d : ℕ} (A : ℝ)
    {τ : ℝ} (hτ : 0 < τ) {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    velMassDensity (spatialFourierCoeff
        (fun p ↦ (planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀) s p : ℂ)) k₀) =
      bgkDensityMode A τ ‖intModeToEuclid k₀‖ s := by
  rw [spatialFourierCoeff_planeWaveSynthesis_self hk₀,
    velMassDensity_bgkModeSolution d A hτ k₀ hs]

/-- **Theorem 3.1(1) for the physical BGK solution**: the $k_0$-th Fourier mode density of the
genuine physical-space `IsLinearBGKSolution` synthesized by `planeWaveSynthesis` satisfies the
exact same Chapman--Enskog scaling limit $\Delta[\rho[\hat{f}_{k_0}]] / (\tau |k_0|^2) \to 1$ as
$\tau \to 0^+$. -/
theorem mainTheorem_hydrodynamic_planeWaveSynthesis {d : ℕ} {A : ℝ} (hA : A ≠ 0)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦
      dissipationRate (fun s ↦ velMassDensity (spatialFourierCoeff
          (fun p ↦ (planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀) s p : ℂ)) k₀)) t /
        ((τ * ‖intModeToEuclid k₀‖ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  refine (mainTheorem_hydrodynamic hA hk₀ ht).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hev : (fun s : ℝ ↦ velMassDensity (spatialFourierCoeff
      (fun p ↦ (planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀) s p : ℂ)) k₀)) =ᶠ[𝓝 t]
      bgkDensityMode A τ ‖intModeToEuclid k₀‖ :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      velMassDensity_spatialFourierCoeff_planeWaveSynthesis_bgkModeSolution A hτ hk₀ hs.le
  rw [dissipationRate_apply, dissipationRate_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- Explicit limit $\Delta[\hat{\rho}](![2], t, \tau) / (\tau \|k_0\|) \to 2$ at $k_0 = (2)$. -/
theorem tendsto_chapmanEnskog_linear_typo {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ : ℝ ↦
      dissipationRate (bgkDensityMode 1 τ ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖) t /
        ((τ * ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 2) := by
  have hk₀ : (![2] : Fin 1 → ℤ) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
  have hnorm : ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ = 2 := by
    have hsq : ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ ^ 2 = 4 := by
      rw [norm_sq_intModeToEuclid]; norm_num
    nlinarith [norm_nonneg (intModeToEuclid (![2] : Fin 1 → ℤ))]
  have h2 := (mainTheorem_hydrodynamic (d := 1) one_ne_zero hk₀ ht).const_mul (2 : ℂ)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [hnorm]; push_cast; field_simp [hτc]

/-- **Erratum witness (Theorem 3.1(1) and eqs. 245, 535 exponent typo)**: for $k_0 = (2)$
($\|k_0\| = 2$), $\Delta[\hat{\rho}](k_0, t, \tau) / (\tau \|k_0\|) \to 2 \neq 1$ as
$\tau \to 0^+$, refuting the linear-in-$|k_0|$ scaling $\tau |k_0|$ written in
`arXiv:2601.15259v1` eqs. 245 and 535. -/
theorem chapmanEnskog_linear_typo_ne_one {t : ℝ} (ht : 0 < t) :
    ¬ Tendsto (fun τ : ℝ ↦
      dissipationRate (bgkDensityMode 1 τ ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖) t /
        ((τ * ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := fun h ↦ by
  have heq := tendsto_nhds_unique (tendsto_chapmanEnskog_linear_typo ht) h
  norm_num at heq

end Papers.arxiv_2601_15259
end
end
