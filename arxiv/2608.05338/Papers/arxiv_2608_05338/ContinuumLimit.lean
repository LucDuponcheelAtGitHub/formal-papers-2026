module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2608_05338.ContinuumSubtracted
import Papers.arxiv_2608_05338.ContinuumTail

/-!
# Continuum Limit of the Discrete Transparent Boundary Condition

Formalizes the fractional-derivative identification and continuum-limit theorems in Section 2.3
(`paper.tex:382-392, 431-471`) of `arXiv:2608.05338v1` (*"Transparent boundary conditions for the
spatially discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices"*),
building on `ContinuumTail` and `ContinuumSubtracted`:

1. **Riemann–Liouville / Caputo integration-by-parts identity**
   (`integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv`): shows that for $t > 0$ and
   $\psi \in C^1([0, t + 1])$,
   $\frac{1}{2}\int_0^t \frac{\psi(t - v) - \psi(t)}{v^{3/2}}\,\mathrm{d}v -
   \frac{\psi(t)}{\sqrt{t}} = -\sqrt{\pi}\,(D_{0^+}^{1/2}\psi)(t)$.
2. **Continuum limits as $h \to 0^+$** (`tendsto_exteriorForwardDtN_nhdsGT_zero`,
   `tendsto_repairedRightTBC_nhdsGT_zero`, `tendsto_repairedLeftTBC_nhdsGT_zero`): proves that the
   discrete exterior DtN operator and the repaired right and left transparent boundary conditions
   converge to `continuousRightTBC 0 ψ t` and `continuousLeftTBC ψ t`.
3. **Caputo reduction** (`continuousRightTBC_zero_eq_caputo_of_init_zero`): when $\psi(0) = 0$,
   the limiting right TBC reduces to the Caputo half-derivative expression.

## Main declarations

- `Papers.arxiv_2608_05338.integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv`
- `Papers.arxiv_2608_05338.tendsto_exteriorForwardDtN_nhdsGT_zero`
- `Papers.arxiv_2608_05338.tendsto_repairedRightTBC_nhdsGT_zero`
- `Papers.arxiv_2608_05338.tendsto_repairedLeftTBC_nhdsGT_zero`
- `Papers.arxiv_2608_05338.continuousRightTBC_zero_eq_caputo_of_init_zero`

## Source correspondence

- Fractional-derivative integration by parts (`paper.tex:431-448`):
  `integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv`,
  `continuousRightTBC_zero_eq_caputo_of_init_zero`
- Continuum limits of exterior DtN and repaired TBCs (`paper.tex:382-392, 464-470`):
  `tendsto_exteriorForwardDtN_nhdsGT_zero`, `tendsto_repairedRightTBC_nhdsGT_zero`,
  `tendsto_repairedLeftTBC_nhdsGT_zero`
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Fractional-derivative identification and main continuum-limit theorems -/

/-- **Riemann–Liouville / Caputo integration-by-parts identity** (`paper.tex:431-448`):
for $t > 0$ and $\psi \in C^1([0, t + 1])$,
$\frac{1}{2} \int_0^t \frac{\psi(t - v) - \psi(t)}{v^{3/2}}\,\mathrm{d}v -
\frac{\psi(t)}{\sqrt{t}} = -\sqrt{\pi}\,(D_{0^+}^{1/2} \psi)(t)$. -/
theorem integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv {ψ : ℝ → ℂ} {t : ℝ}
    (ht : 0 < t) (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    (1 / 2 : ℂ) * (∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ψ t / ((Real.sqrt t : ℝ) : ℂ) =
      -((Real.sqrt Real.pi : ℝ) : ℂ) * MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t := by
  let ψ' : ℝ → ℂ := derivWithin ψ (Icc 0 (t + 1))
  have hψ'_cont : ContinuousOn ψ' (Icc 0 (t + 1)) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ'_cont
  have hmaps0t : MapsTo (fun v : ℝ ↦ t - v) (Ioo 0 t) (Icc 0 (t + 1)) := fun v hv ↦
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hcap_int : IntegrableOn (fun v : ℝ ↦ ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v))
      (Ioo 0 t) := by
    have hpow : IntegrableOn (fun v : ℝ ↦ M₀ * v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))
        ).const_mul M₀
    have hcont : ContinuousOn (fun v : ℝ ↦ ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v))
        (Ioo 0 t) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Ioo 0 t) ↦ Or.inl hv.1.ne')).mul
        (hψ'_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps0t)
    refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hv.1 _), mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (hM₀ (t - v) (hmaps0t hv)) (Real.rpow_nonneg hv.1.le _)
  have hsub_int : IntegrableOn (fun v : ℝ ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      (Ioo 0 t) := integrableOn_sub_div_rpow_three_halves ht hψ
  have hcap_eq : -((Real.sqrt Real.pi : ℝ) : ℂ) * MeasureTheory.caputoDeriv (1 / 2 : ℝ) 0 ψ t =
      -∫ v in Ioo (0 : ℝ) t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v) := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    have hcongr : ∫ τ in Ioo (0 : ℝ) t,
          (((t - τ) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi : ℝ) : ℝ) • deriv ψ τ =
        ((Real.sqrt Real.pi)⁻¹ : ℂ) *
          ∫ τ in Ioo (0 : ℝ) t, (((t - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' τ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hnhds : Icc 0 (t + 1) ∈ 𝓝 τ := Icc_mem_nhds hτ.1 (by linarith [hτ.2])
      dsimp only [ψ']
      rw [derivWithin_of_mem_nhds hnhds, Complex.real_smul]
      push_cast; ring
    have hsub : ∫ τ in Ioo (0 : ℝ) t, (((t - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' τ =
        ∫ v in Ioo (0 : ℝ) t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v)) t (a := (0 : ℝ)) (b := t)
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hcomp
    have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hcongr, hsub, neg_mul, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  obtain ⟨M, hM0, hM⟩ := contDiffOn_lipschitz_bound ht hψ
  have hibp_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℂ) * (∫ v in Ioo ε t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ψ t / ((Real.sqrt t : ℝ) : ℂ) =
      -(∫ v in Ioo ε t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v)) -
        ψ 0 / ((Real.sqrt t : ℝ) : ℂ) + (ψ (t - ε) - ψ t) / ((Real.sqrt ε : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεt : ε < t := hε.2
    let u : ℝ → ℂ := fun v ↦ ψ (t - v) - ψ t
    let u' : ℝ → ℂ := fun v ↦ -ψ' (t - v)
    let w : ℝ → ℂ := fun v ↦ -2 * ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    let w' : ℝ → ℂ := fun v ↦ ((v ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
    have hmaps_εt : MapsTo (fun v : ℝ ↦ t - v) (Icc ε t) (Icc 0 (t + 1)) := fun v hv ↦
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hu_cont : ContinuousOn u [[ε, t]] := by
      rw [uIcc_of_le hεt.le]
      exact (hψ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps_εt).sub
        continuousOn_const
    have hw_cont : ContinuousOn w [[ε, t]] := by
      rw [uIcc_of_le hεt.le]
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Icc ε t) ↦
          Or.inl (hε0.trans_le hv.1).ne'))
    have hu_deriv : ∀ v ∈ Ioo (min ε t) (max ε t), HasDerivAt u (u' v) v := by
      intro v hv
      rw [min_eq_left hεt.le, max_eq_right hεt.le] at hv
      have hnhds : Icc 0 (t + 1) ∈ 𝓝 (t - v) :=
        Icc_mem_nhds (by linarith [hv.2]) (by linarith [hv.1])
      have hdiff : DifferentiableAt ℝ ψ (t - v) :=
        (hψ.differentiableOn one_ne_zero (t - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
          ).differentiableAt hnhds
      have hψ_at : HasDerivAt ψ (ψ' (t - v)) (t - v) := by
        dsimp only [ψ']
        rw [derivWithin_of_mem_nhds hnhds]
        exact hdiff.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ ↦ t - x) (-1 : ℝ) v := by
        simpa using (hasDerivAt_id' v).const_sub t
      simpa [u, u'] using ((hψ_at.scomp v hlin).sub_const (ψ t)).congr_deriv (by simp)
    have hw_deriv : ∀ v ∈ Ioo (min ε t) (max ε t), HasDerivAt w (w' v) v := by
      intro v hv
      rw [min_eq_left hεt.le, max_eq_right hεt.le] at hv
      have hv0 : v ≠ 0 := (hε0.trans hv.1).ne'
      have hr := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hv0)).ofReal_comp
        ).const_mul (-2 : ℂ)
      refine hr.congr_deriv ?_
      dsimp only [w', Function.comp_apply]
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
      push_cast; ring
    have hu'_int : IntervalIntegrable u' volume ε t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεt.le]
      exact (hψ'_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps_εt
        ).neg.integrableOn_Icc
    have hw'_int : IntervalIntegrable w' volume ε t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεt.le]
      exact (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Icc ε t) ↦
          Or.inl (hε0.trans_le hv.1).ne')).integrableOn_Icc
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hw_cont hu_deriv hw_deriv hu'_int hw'_int
    have hlhs_eq : ∫ v in ε..t, u v * w' v =
        ∫ v in Ioo ε t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le hεt.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hv0 : 0 < v := hε0.trans hv.1
      dsimp only [u, w']
      rw [Real.rpow_neg hv0.le, Complex.ofReal_inv]
      ring
    have hrhs_eq : ∫ v in ε..t, u' v * w v =
        2 * ∫ v in Ioo ε t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v) := by
      rw [intervalIntegral.integral_of_le hεt.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp only [u', w]; ring
    have hrt : ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by
      rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, Complex.ofReal_inv]
    have hre : ((ε ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((Real.sqrt ε : ℝ) : ℂ)⁻¹ := by
      rw [Real.rpow_neg hε0.le, Real.sqrt_eq_rpow, Complex.ofReal_inv]
    rw [← hlhs_eq, hibp, hrhs_eq]
    dsimp only [u, w]
    rw [sub_self, hrt, hre]
    ring
  have hlhs_tend : Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℂ) * (∫ v in Ioo ε t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ψ t / ((Real.sqrt t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * (∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ψ t / ((Real.sqrt t : ℝ) : ℂ))) :=
    ((tendsto_setIntegral_Ioo_left ht hsub_int).const_mul (1 / 2 : ℂ)).sub_const _
  have hrem_tend : Tendsto (fun ε : ℝ ↦ (ψ (t - ε) - ψ t) / ((Real.sqrt ε : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖(ψ (t - ε) - ψ t) / ((Real.sqrt ε : ℝ) : ℂ)‖ ≤ M * Real.sqrt ε := by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
      have hε0 : 0 < ε := hε.1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hε0)]
      calc ‖ψ (t - ε) - ψ t‖ / Real.sqrt ε
          ≤ (M * ε) / Real.sqrt ε :=
            div_le_div_of_nonneg_right (hM ε ⟨hε0.le, hε.2.le⟩) (Real.sqrt_nonneg _)
        _ = M * Real.sqrt ε := by
            rw [mul_div_assoc, Real.div_sqrt]
    have hzero : Tendsto (fun ε : ℝ ↦ M * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun ε : ℝ ↦ M * Real.sqrt ε :=
        continuous_const.mul Real.continuous_sqrt
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbd hzero
  have hrhs_tend : Tendsto (fun ε : ℝ ↦
      -(∫ v in Ioo ε t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v)) -
        ψ 0 / ((Real.sqrt t : ℝ) : ℂ) + (ψ (t - ε) - ψ t) / ((Real.sqrt ε : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(∫ v in Ioo (0 : ℝ) t, ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ' (t - v)) -
        ψ 0 / ((Real.sqrt t : ℝ) : ℂ))) := by
    simpa only [add_zero] using
      (((tendsto_setIntegral_Ioo_left ht hcap_int).neg).sub_const _).add hrem_tend
  have hmain := tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (hibp_ev.mono fun _ h ↦ h.symm))
  have hrl := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (α := (1 / 2 : ℝ))
    (a := 0) (b := t + 1) (x := t) (by norm_num) hψ ⟨ht, lt_add_one t⟩
  rw [hmain, hrl, mul_add, hcap_eq, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Complex.real_smul]
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp [hpi]
  ring

/-- **Continuum limit of the right exterior DtN operator** (`paper.tex:382-392, 464-470`):
for $t > 0$ and $\psi \in C^1([0, t + 1])$,
`exteriorForwardDtN h ψ t → continuousRightTBC 0 ψ t` as $h \to 0^+$. -/
theorem tendsto_exteriorForwardDtN_nhdsGT_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    Tendsto (fun h : ℝ ↦ exteriorForwardDtN h ψ t) (𝓝[>] 0) (𝓝 (continuousRightTBC 0 ψ t)) := by
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    hψ.continuousOn.mono (Icc_subset_Icc_right (by linarith))
  have hdecomp : ∀ᶠ h in 𝓝[>] (0 : ℝ), exteriorForwardDtN h ψ t =
      (-(Complex.I / (h : ℂ)) * ψ t * ∫ u in Ioi (t / h ^ 2),
          Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) +
      ((Complex.I / (h : ℂ)) * ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 < h := mem_Ioi.mp hh
    rw [exteriorForwardDtN_def, tbcConv_eq_subtracted_add_tail hh0 ht hψ_cont]
    linear_combination -(ψ t / (h : ℂ)) * Complex.I_sq
  have hsum := (tendsto_bessel_tail_nhdsGT_zero ψ ht).add
    (tendsto_subtracted_tbcConv_nhdsGT_zero ht hψ)
  have hlim_eq : -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        (ψ t / ((Real.sqrt t : ℝ) : ℂ)) +
      ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) / 2 *
        ∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      continuousRightTBC 0 ψ t := by
    have hrl := integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv ht hψ
    have hsqrt : Real.sqrt (2 / Real.pi) * Real.sqrt Real.pi = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [continuousRightTBC_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    calc -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            (ψ t / ((Real.sqrt t : ℝ) : ℂ)) +
          ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) / 2 *
            ∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)
        = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            ((1 / 2 : ℂ) *
              (∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
              ψ t / ((Real.sqrt t : ℝ) : ℂ)) := by ring
      _ = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            (-((Real.sqrt Real.pi : ℝ) : ℂ) *
              MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t) := by rw [hrl]
      _ = -(((Real.sqrt (2 / Real.pi) * Real.sqrt Real.pi : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (Real.pi / 4)) *
            MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t := by push_cast; ring
      _ = -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ t := by rw [hsqrt]
  rw [hlim_eq] at hsum
  exact hsum.congr' (hdecomp.mono fun _ h ↦ h.symm)

/-- **Continuum limit of the repaired right TBC** (`paper.tex:286, 382-392, 464-470`):
`repairedRightTBC h ψ t → continuousRightTBC 0 ψ t` as $h \to 0^+$. -/
theorem tendsto_repairedRightTBC_nhdsGT_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    Tendsto (fun h : ℝ ↦ repairedRightTBC h ψ t) (𝓝[>] 0) (𝓝 (continuousRightTBC 0 ψ t)) := by
  have hlin : Tendsto (fun h : ℝ ↦ 2 * Complex.I * (h : ℂ) * deriv ψ t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ ↦ 2 * Complex.I * (h : ℂ) * deriv ψ t := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hlin.add (tendsto_exteriorForwardDtN_nhdsGT_zero ht hψ)
  rw [zero_add] at hsum
  exact hsum.congr fun h ↦ (repairedRightTBC_def h ψ t).symm

/-- **Continuum limit of the repaired left TBC** (`paper.tex:213, 382-392`):
`repairedLeftTBC h ψ t → continuousLeftTBC ψ t` as $h \to 0^+$. -/
theorem tendsto_repairedLeftTBC_nhdsGT_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    Tendsto (fun h : ℝ ↦ repairedLeftTBC h ψ t) (𝓝[>] 0) (𝓝 (continuousLeftTBC ψ t)) := by
  have hlin : Tendsto (fun h : ℝ ↦ -2 * Complex.I * (h : ℂ) * deriv ψ t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ ↦ -2 * Complex.I * (h : ℂ) * deriv ψ t := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsub := hlin.sub (tendsto_exteriorForwardDtN_nhdsGT_zero ht hψ)
  rw [zero_sub, ← continuousLeftTBC_eq_neg_continuousRightTBC] at hsub
  exact hsub.congr fun h ↦ (repairedLeftTBC_def h ψ t).symm

/-- **Caputo reduction when $\psi(0) = 0$** (`paper.tex:448`): for $t > 0$,
$\psi \in C^1([0, t + 1])$, and $\psi(0) = 0$, the Riemann–Liouville derivative equals the Caputo
derivative, so `continuousRightTBC 0 ψ t` equals the Caputo half-derivative expression. -/
theorem continuousRightTBC_zero_eq_caputo_of_init_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) (h0 : ψ 0 = 0) :
    continuousRightTBC 0 ψ t =
      -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        MeasureTheory.caputoDeriv (1 / 2 : ℝ) 0 ψ t := by
  have hrl := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (α := (1 / 2 : ℝ))
    (a := 0) (b := t + 1) (x := t) (by norm_num) hψ ⟨ht, lt_add_one t⟩
  rw [h0, smul_zero, add_zero] at hrl
  rw [continuousRightTBC_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, hrl]

end Papers.arxiv_2608_05338

end
