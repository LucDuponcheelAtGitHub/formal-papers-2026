module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1, https://arxiv.org/abs/2603.02354.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02354.MildSolutions
public import Papers.arxiv_2603_02354.PeriodicFourier

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Beta Integral Closure, Main Uniqueness Theorem, and Applications (Sections 3–4)

This module completes the formalization of Alexandru F. Radu's paper
*Uniqueness in Lorentz Spaces of the 2d Navier-Stokes Equations* (`arXiv:2603.02354v1`) on the
canonical Lorentz Banach carrier
`Lorentz2q q = MeasureTheory.Lorentz Vec2 2 (ENNReal.ofReal q) μT2`:

1. **Explicit Beta-function computation** (`intervalIntegral_rpow_neg_half_mul_eq_pi`,
   `lines 542–548`, `729–734`):
   `∫_{T₀}^t (t - s)^{-1/2} (s - T₀)^{-1/2} ds = B(1/2, 1/2) = π` for `T₀ < t`.
2. **Corollary 4.4 (`cor:B`, repaired divided form with `κ < 1`, unconditional
   rearranged form, and counterexample)**:
   * `short_time_L2_stability_rearranged_of_kernel_bound`, `short_time_L2_stability_rearranged`:
     unconditional rearranged inequality
     `(1 - κ) * sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} ≤ ‖w(T₀)‖_{L²}`
     holding for all `m ≥ 0` (`line 746`).
   * `short_time_L2_stability_of_kernel_bound`, `short_time_L2_stability`:
     sharp bound `sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} ≤ ‖w(T₀)‖_{L²} / (1 - κ)` under
     `κ := C π m < 1` (`line 748`, `Eq. (32)` / `eq:stability-est`).
   * `short_time_L2_stability_counterexample`: explicit nonzero constant-flow counterexample showing
     that `Eq. (32)` (`eq:stability-est`) fails when `κ > 1`.
3. **Theorem 3.1 (`main`, `uniqueness_lorentz_2q_of_restart_smoothing`)**: main uniqueness
   theorem in `C([0, T), L^{2,q}(𝕋²))` (`1 < q < 2`) under the short-time restart-vanishing
   `L∞` smoothing condition `Eq. (16)` (`eq:S`), proved via maximal-time continuation and local
   `L²` contraction.
4. **Corollary 4.2 (`cor:A`, `uniqueness_in_restartSmoothingClass`)**: uniqueness in the
   Koch–Tataru / Kato-type restart-smoothing path class `𝒳₀([0, T))` (Definition 4.1, `def:X0`).
5. **Nonzero non-vacuity witness (`const_unit_isMildNavierStokesT2_and_in_restartSmoothingClass`)**:
   explicit verification that the nonzero constant mild solution `v ≡ constLorentz2q q e₀` on
   `[0, ∞) × 𝕋²` jointly satisfies every hypothesis of Theorem 3.1, Corollary 4.2, and
   Corollary 4.4.

## Main declarations

* `Papers.arxiv_2603_02354.intervalIntegral_rpow_neg_half_mul_eq_pi`:
  explicit Beta integral `∫_{T₀}^t (t - s)⁻¹/² (s - T₀)⁻¹/² ds = π` (`lines 542–548`, `729–734`).
* `Papers.arxiv_2603_02354.short_time_L2_stability_rearranged_of_kernel_bound`,
  `Papers.arxiv_2603_02354.short_time_L2_stability_rearranged`,
  `Papers.arxiv_2603_02354.short_time_L2_stability_of_kernel_bound`,
  `Papers.arxiv_2603_02354.short_time_L2_stability`,
  `Papers.arxiv_2603_02354.short_time_L2_stability_counterexample`:
  Corollary 4.4 (`cor:B`), its unconditional rearranged form, and counterexample
  for `κ > 1`.
* `Papers.arxiv_2603_02354.const_isMildNavierStokesT2_and_in_restartSmoothingClass`:
  constant periodic velocity fields belong to `𝒳₀([0, T))` for all `T` and `1 ≤ q ≤ 2`.
* `Papers.arxiv_2603_02354.uniqueness_lorentz_2q_of_restart_smoothing`:
  Theorem 3.1 (`main`).
* `Papers.arxiv_2603_02354.uniqueness_in_restartSmoothingClass`:
  Corollary 4.2 (`cor:A`).
* `Papers.arxiv_2603_02354.const_unit_isMildNavierStokesT2_and_in_restartSmoothingClass`:
  nonzero joint intended-domain non-vacuity witness.

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Sections 3 and 4):
  * Beta integral (`lines 542–548`, `729–734`): `intervalIntegral_rpow_neg_half_mul_eq_pi`.
  * Theorem 3.1 (`main`): `uniqueness_lorentz_2q_of_restart_smoothing`.
  * Corollary 4.2 (`cor:A`): `uniqueness_in_restartSmoothingClass`.
  * Corollary 4.4 (`cor:B`): `short_time_L2_stability_rearranged_of_kernel_bound`,
    `short_time_L2_stability_rearranged`, `short_time_L2_stability_of_kernel_bound`,
    `short_time_L2_stability`, `short_time_L2_stability_counterexample`,
    `exists_oseenKernel_const_and_short_time_L2_stability_counterexample`.

## Formalization notes

* In Corollary 4.4 (`cor:B`, `arXiv:2603.02354v1`, lines 644–668), the stated bound
  `Eq. (32)` (`eq:stability-est`), `sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} ≤ ‖w(T₀)‖_{L²} / (1 - κ)`,
  is stated before the condition `κ < 1` is introduced in the final sentence (`line 667`) and
  in the proof (`line 748`). Without `κ < 1`, division by `1 - κ < 0` flips the sign when
  `‖w(T₀)‖ > 0` (`short_time_L2_stability_counterexample`,
  `exists_oseenKernel_const_and_short_time_L2_stability_counterexample`). We formalize both the
  unconditional rearranged inequality `(1 - κ) ‖w‖_{L^2_δ} ≤ ‖w(T₀)‖₂` (`line 746`,
  `short_time_L2_stability_rearranged`) and the repaired sharp bound assuming `κ < 1` (`line 748`,
  `short_time_L2_stability`), with the universal Oseen kernel constant `∃ C > 0` quantified
  outside all `T, q, v₁, v₂, T₀, δ, m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real Papers.arxiv_2603_02354

/-! ### Section 3 & 4: Explicit Beta integral `∫_{T₀}^t (t - s)⁻¹/² (s - T₀)⁻¹/² ds = π` -/

/-- Explicit Beta-function evaluation (`lines 542–548`, `729–734`): for `T₀ < t`,
`∫_{T₀}^t (t - s)⁻¹/² (s - T₀)⁻¹/² ds = B(1/2, 1/2) = π`. -/
theorem intervalIntegral_rpow_neg_half_mul_eq_pi {T₀ t : ℝ} (hT₀t : T₀ < t) :
    ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) = Real.pi := by
  set a : ℝ := t - T₀
  have ha : 0 < a := sub_pos.2 hT₀t
  have hshift :
      ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) =
        ∫ x in (0 : ℝ)..a, x ^ (-1 / 2 : ℝ) * (a - x) ^ (-1 / 2 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_sub_right (a := T₀) (b := t)
      (fun x : ℝ ↦ (a - x) ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) T₀
    have hsub_eq : t - T₀ = a := rfl
    have h0_eq : T₀ - T₀ = (0 : ℝ) := sub_self T₀
    rw [h0_eq, hsub_eq] at hcomp
    have hfn : (fun s : ℝ ↦ (a - (s - T₀)) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ)) =
        fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) := by
      ext s
      have hts : a - (s - T₀) = t - s := by dsimp only [a]; ring
      rw [hts]
    rw [hfn] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hbeta_half : Complex.betaIntegral (1 / 2) (1 / 2) = (Real.pi : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    have hhh : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    have hsub : (1 : ℂ) - (1 / 2 : ℂ) = 1 / 2 := by norm_num
    have hmul : Complex.Gamma (1 / 2) * Complex.Gamma (1 / 2) = (Real.pi : ℂ) := by
      have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 : ℂ)
      rw [hsub] at h
      have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 1 := by
        have harg : (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 := by ring
        rw [harg, Complex.sin_pi_div_two]
      rw [hsin, div_one] at h
      exact h
    rw [hhh, Complex.Gamma_one, div_one, hmul]
  have hscaled :
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((a : ℂ) - x) ^ ((1 / 2 : ℂ) - 1) =
        (Real.pi : ℂ) := by
    rw [Complex.betaIntegral_scaled (1 / 2) (1 / 2) ha, hbeta_half]
    have hexp : (1 / 2 : ℂ) + (1 / 2 : ℂ) - 1 = 0 := by norm_num
    rw [hexp, Complex.cpow_zero, one_mul]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) a →
      ((x ^ (-1 / 2 : ℝ) * (a - x) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((a : ℂ) - x) ^ ((1 / 2 : ℂ) - 1) := by
    have hae_ne : ∀ᵐ x ∂volume, x ≠ a := ae_iff.2 (by simp)
    filter_upwards [hae_ne] with x hxne hx_mem
    rw [uIoc_of_le ha.le] at hx_mem
    have hx_nonneg : 0 ≤ x := hx_mem.1.le
    have hax_nonneg : 0 ≤ a - x := sub_nonneg.2 hx_mem.2
    have hexp_eq : ((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) - 1 := by push_cast; norm_num
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx_nonneg, Complex.ofReal_cpow hax_nonneg,
      Complex.ofReal_sub, hexp_eq]
  have hcongr_c :
      ∫ x in (0 : ℝ)..a, ((x ^ (-1 / 2 : ℝ) * (a - x) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((a : ℂ) - x) ^ ((1 / 2 : ℂ) - 1) :=
    intervalIntegral.integral_congr_ae hae
  have hreal_c :
      ((∫ x in (0 : ℝ)..a, x ^ (-1 / 2 : ℝ) * (a - x) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        (Real.pi : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, hcongr_c, hscaled]
  rw [hshift]
  exact Complex.ofReal_inj.1 hreal_c

/-! ### Section 4.2: Short-time `L²` stability under restart smoothing (Corollary 4.4) -/

/-- **Corollary 4.4 (`cor:B`, unconditional rearranged form, `line 746`)**:
for any constant `C > 0` witnessing `‖K_{per}(r) * F‖₂ ≤ C r⁻¹/² ‖F‖₂` (`Eq. (11)` / `eq:Kper-L1`),
if `v₁, v₂ ∈ C([0, T), L^{2,q}(𝕋²))` (`1 < q < 2`) are periodic mild solutions on `[0, T) × 𝕋²`
satisfying `eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m` (`Eq. (31)` / `eq:Md-small`)
with `m ≥ 0`, then `(1 - κ) sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} ≤ ‖w(T₀)‖_{L²}` for `κ := C π m`,
without assuming `κ < 1`. -/
theorem short_time_L2_stability_rearranged_of_kernel_bound {T : ℝ≥0∞} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2)
    {v₀₁ v₀₂ : Lp Vec2 2 μT2} {v₁ v₂ : ℝ → Lorentz2q q}
    (hv₁ : IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)))
    (hv₂ : IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)))
    (hcont₁ : ContinuousOn v₁ {t : ℝ | InTimeInterval T t})
    (hcont₂ : ContinuousOn v₂ {t : ℝ | InTimeInterval T t})
    {C : ℝ} (hC : 0 < C)
    (hK : ∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
      ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖)
    {T₀ δ m : ℝ} (hT₀ : InTimeInterval T T₀) (hδ : 0 < δ)
    (hT₀δ : InTimeInterval T (T₀ + δ)) (hm_nonneg : 0 ≤ m)
    (hm : eJointRestartLinftyRate
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m) :
    let w : ℝ → Lp Vec2 2 μT2 := fun s ↦
      lorentz2qToL2 q hq1.le hq2.le (v₁ s) - lorentz2qToL2 q hq1.le hq2.le (v₂ s)
    let κ : ℝ := C * Real.pi * m
    (1 - κ) * sSup ((fun t : ℝ ↦ ‖w t‖) '' Icc T₀ (T₀ + δ)) ≤ ‖w T₀‖ ∧
    ∀ t ∈ Icc T₀ (T₀ + δ), (1 - κ) * ‖w t‖ ≤ ‖w T₀‖ := by
  intro w κ
  have hcontL2₁ : ContinuousOn (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
      {t : ℝ | InTimeInterval T t} :=
    continuousOn_lorentz2qToL2_comp q hq1.le hq2.le hcont₁
  have hcontL2₂ : ContinuousOn (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t))
      {t : ℝ | InTimeInterval T t} :=
    continuousOn_lorentz2qToL2_comp q hq1.le hq2.le hcont₂
  have hsub_T : Icc T₀ (T₀ + δ) ⊆ {τ : ℝ | InTimeInterval T τ} := fun τ hτ ↦
    hT₀δ.mono_le (hT₀.1.trans hτ.1) hτ.2
  have hcont_w : ContinuousOn (fun τ : ℝ ↦ ‖w τ‖) (Icc T₀ (T₀ + δ)) :=
    ((hcontL2₁.sub hcontL2₂).mono hsub_T).norm
  have hbdd_W : BddAbove ((fun τ : ℝ ↦ ‖w τ‖) '' Icc T₀ (T₀ + δ)) :=
    isCompact_Icc.bddAbove_image hcont_w
  obtain ⟨hW_nonneg, hvolterra⟩ :=
    norm_diff_le_volterra_of_continuousOn hv₁ hv₂ hcontL2₁ hcontL2₂ hC hK hT₀ hδ hT₀δ hm_nonneg hm
  set Wδ : ℝ := sSup ((fun τ : ℝ ↦ ‖w τ‖) '' Icc T₀ (T₀ + δ))
  have hpt_le : ∀ t ∈ Icc T₀ (T₀ + δ), ‖w t‖ ≤ ‖w T₀‖ + κ * Wδ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hT₀t
    · have hκW : 0 ≤ κ * Wδ := mul_nonneg (by positivity) hW_nonneg
      linarith
    · have hbeta := intervalIntegral_rpow_neg_half_mul_eq_pi hT₀t
      have hvt := hvolterra t ht
      rw [hbeta] at hvt
      calc ‖w t‖ ≤ ‖w T₀‖ + C * m * Wδ * Real.pi := hvt
        _ = ‖w T₀‖ + κ * Wδ := by dsimp only [κ]; ring
  have hsup_le : Wδ ≤ ‖w T₀‖ + κ * Wδ := by
    refine csSup_le ?_ ?_
    · exact ⟨‖w T₀‖, mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hpt_le t ht
  have hrear : (1 - κ) * Wδ ≤ ‖w T₀‖ := by linarith
  refine ⟨hrear, fun t ht ↦ ?_⟩
  by_cases h1κ : 0 ≤ 1 - κ
  · exact (mul_le_mul_of_nonneg_left (le_csSup hbdd_W (mem_image_of_mem _ ht)) h1κ).trans hrear
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h1κ).le (norm_nonneg (w t))).trans
      (norm_nonneg (w T₀))

/-- **Corollary 4.4 (`cor:B`, universal Oseen constant, rearranged form)**:
there exists a universal Oseen kernel constant `C > 0` (from Lemma 2.1, `Eq. (11)` / `eq:Kper-L1`)
such that for all `T ∈ (0, ∞]`, `1 < q < 2`, periodic mild solutions
`v₁, v₂ ∈ C([0, T), L^{2,q}(𝕋²))`, `T₀ ∈ [0, T)`, `δ > 0` with `T₀ + δ ∈ [0, T)`, and `m ≥ 0`
satisfying `eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m`,
`(1 - C π m) sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} ≤ ‖w(T₀)‖_{L²}`. -/
theorem short_time_L2_stability_rearranged :
    ∃ C > 0,
      (∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
        ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖) ∧
      ∀ {T : ℝ≥0∞} (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2)
        {v₀₁ v₀₂ : Lp Vec2 2 μT2} {v₁ v₂ : ℝ → Lorentz2q q},
        IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) →
        IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) →
        ContinuousOn v₁ {t : ℝ | InTimeInterval T t} →
        ContinuousOn v₂ {t : ℝ | InTimeInterval T t} →
        ∀ {T₀ δ m : ℝ}, InTimeInterval T T₀ → 0 < δ →
          InTimeInterval T (T₀ + δ) → 0 ≤ m →
          eJointRestartLinftyRate
            (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
            (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m →
          let w : ℝ → Lp Vec2 2 μT2 := fun s ↦
            lorentz2qToL2 q hq1.le hq2.le (v₁ s) - lorentz2qToL2 q hq1.le hq2.le (v₂ s)
          let κ : ℝ := C * Real.pi * m
          (1 - κ) * sSup ((fun t : ℝ ↦ ‖w t‖) '' Icc T₀ (T₀ + δ)) ≤ ‖w T₀‖ ∧
          ∀ t ∈ Icc T₀ (T₀ + δ), (1 - κ) * ‖w t‖ ≤ ‖w T₀‖ := by
  obtain ⟨C, hC, hK⟩ := exists_norm_oseenConvT2_apply_le
  refine ⟨C, hC, hK, ?_⟩
  intro T q _ hq1 hq2 v₀₁ v₀₂ v₁ v₂ hv₁ hv₂ hcont₁ hcont₂ T₀ δ m hT₀ hδ hT₀δ hm_nonneg hm
  exact short_time_L2_stability_rearranged_of_kernel_bound q hq1 hq2 hv₁ hv₂ hcont₁ hcont₂
    hC hK hT₀ hδ hT₀δ hm_nonneg hm

/-- **Corollary 4.4 (`cor:B`, quantitative form with explicit Oseen constant `C` and `κ < 1`)**:
for any constant `C > 0` witnessing `‖K_{per}(r) * F‖₂ ≤ C r⁻¹/² ‖F‖₂` (`Eq. (11)` / `eq:Kper-L1`),
if `v₁, v₂ ∈ C([0, T), L^{2,q}(𝕋²))` (`1 < q < 2`) are periodic mild solutions on `[0, T) × 𝕋²`
satisfying `eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m` (`Eq. (31)` / `eq:Md-small`)
with `κ := C π m < 1`, then on `[T₀, T₀ + δ]` (`Eq. (32)` / `eq:stability-est`):
`sup_{t ∈ [T₀, T₀ + δ]} ‖v₁(t) - v₂(t)‖_{L²} ≤ ‖v₁(T₀) - v₂(T₀)‖_{L²} / (1 - κ)`,
and in particular `v₁(t) = v₂(t)` in `L^{2,q}(𝕋²)` for all `t ∈ [T₀, T₀ + δ]` whenever
`v₁(T₀) = v₂(T₀)`. -/
theorem short_time_L2_stability_of_kernel_bound {T : ℝ≥0∞} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2)
    {v₀₁ v₀₂ : Lp Vec2 2 μT2} {v₁ v₂ : ℝ → Lorentz2q q}
    (hv₁ : IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)))
    (hv₂ : IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)))
    (hcont₁ : ContinuousOn v₁ {t : ℝ | InTimeInterval T t})
    (hcont₂ : ContinuousOn v₂ {t : ℝ | InTimeInterval T t})
    {C : ℝ} (hC : 0 < C)
    (hK : ∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
      ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖)
    {T₀ δ m : ℝ} (hT₀ : InTimeInterval T T₀) (hδ : 0 < δ)
    (hT₀δ : InTimeInterval T (T₀ + δ)) (hm_nonneg : 0 ≤ m)
    (hm : eJointRestartLinftyRate
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m)
    (hκ : C * Real.pi * m < 1) :
    let w : ℝ → Lp Vec2 2 μT2 := fun s ↦
      lorentz2qToL2 q hq1.le hq2.le (v₁ s) - lorentz2qToL2 q hq1.le hq2.le (v₂ s)
    let κ : ℝ := C * Real.pi * m
    sSup ((fun t : ℝ ↦ ‖w t‖) '' Icc T₀ (T₀ + δ)) ≤ ‖w T₀‖ / (1 - κ) ∧
    (∀ t ∈ Icc T₀ (T₀ + δ), ‖w t‖ ≤ ‖w T₀‖ / (1 - κ)) ∧
    (v₁ T₀ = v₂ T₀ → ∀ t ∈ Icc T₀ (T₀ + δ), v₁ t = v₂ t) := by
  intro w κ
  obtain ⟨hsup_rear, hpt_rear⟩ :=
    short_time_L2_stability_rearranged_of_kernel_bound q hq1 hq2 hv₁ hv₂ hcont₁ hcont₂
      hC hK hT₀ hδ hT₀δ hm_nonneg hm
  have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ
  have hW_bound : sSup ((fun t : ℝ ↦ ‖w t‖) '' Icc T₀ (T₀ + δ)) ≤ ‖w T₀‖ / (1 - κ) :=
    (le_div_iff₀ h1κ_pos).2 (by linarith [hsup_rear])
  have hpt_bound : ∀ t ∈ Icc T₀ (T₀ + δ), ‖w t‖ ≤ ‖w T₀‖ / (1 - κ) := fun t ht ↦
    (le_div_iff₀ h1κ_pos).2 (by linarith [hpt_rear t ht])
  refine ⟨hW_bound, hpt_bound, fun h0 t ht ↦ ?_⟩
  have hw0 : ‖w T₀‖ = 0 := by simp [w, h0]
  have hwt_le : ‖w t‖ ≤ 0 := by
    have h1 := hpt_bound t ht
    rw [hw0, zero_div] at h1
    exact h1
  have hwt_zero : w t = 0 := norm_le_zero_iff.1 hwt_le
  exact lorentz2qToL2_injective q hq1.le hq2.le (sub_eq_zero.1 hwt_zero)

/-- **Corollary 4.4 (`cor:B`, universal Oseen constant form, repaired with `κ < 1`)**:
there exists a universal Oseen kernel constant `C > 0` (from Lemma 2.1, `Eq. (11)` / `eq:Kper-L1`)
such that for all `T ∈ (0, ∞]`, `1 < q < 2`, periodic mild solutions
`v₁, v₂ ∈ C([0, T), L^{2,q}(𝕋²))`, restart time `T₀ ∈ [0, T)`, window `δ > 0` with
`T₀ + δ ∈ [0, T)`, and bound `m ≥ 0` satisfying
`eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m` and `κ := C π m < 1`,
`sup_{t ∈ [T₀, T₀ + δ]} ‖v₁(t) - v₂(t)‖_{L²} ≤ ‖v₁(T₀) - v₂(T₀)‖_{L²} / (1 - κ)`,
and `v₁(T₀) = v₂(T₀)` implies `v₁(t) = v₂(t)` in `L^{2,q}(𝕋²)` on `[T₀, T₀ + δ]`. -/
theorem short_time_L2_stability :
    ∃ C > 0,
      (∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
        ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖) ∧
      ∀ {T : ℝ≥0∞} (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2)
        {v₀₁ v₀₂ : Lp Vec2 2 μT2} {v₁ v₂ : ℝ → Lorentz2q q},
        IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) →
        IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) →
        ContinuousOn v₁ {t : ℝ | InTimeInterval T t} →
        ContinuousOn v₂ {t : ℝ | InTimeInterval T t} →
        ∀ {T₀ δ m : ℝ}, InTimeInterval T T₀ → 0 < δ →
          InTimeInterval T (T₀ + δ) → 0 ≤ m →
          eJointRestartLinftyRate
            (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
            (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m →
          C * Real.pi * m < 1 →
          let w : ℝ → Lp Vec2 2 μT2 := fun s ↦
            lorentz2qToL2 q hq1.le hq2.le (v₁ s) - lorentz2qToL2 q hq1.le hq2.le (v₂ s)
          let κ : ℝ := C * Real.pi * m
          sSup ((fun t : ℝ ↦ ‖w t‖) '' Icc T₀ (T₀ + δ)) ≤ ‖w T₀‖ / (1 - κ) ∧
          (∀ t ∈ Icc T₀ (T₀ + δ), ‖w t‖ ≤ ‖w T₀‖ / (1 - κ)) ∧
          (v₁ T₀ = v₂ T₀ → ∀ t ∈ Icc T₀ (T₀ + δ), v₁ t = v₂ t) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_oseenConvT2_apply_le
  refine ⟨C, hC, hK, ?_⟩
  intro T q _ hq1 hq2 v₀₁ v₀₂ v₁ v₂ hv₁ hv₂ hcont₁ hcont₂ T₀ δ m hT₀ hδ hT₀δ hm_nonneg hm hκ
  exact short_time_L2_stability_of_kernel_bound q hq1 hq2 hv₁ hv₂ hcont₁ hcont₂
    hC hK hT₀ hδ hT₀δ hm_nonneg hm hκ

/-- **Constant periodic velocity fields are mild solutions in `𝒳₀([0, T))`**:
for every `T : ℝ≥0∞`, `1 ≤ q ≤ 2`, and constant vector `c : Vec2`, the constant trajectory
`v ≡ constLorentz2q q c` is a continuous `L^{2,q}`-valued mild Navier–Stokes solution on `[0, T)`
satisfying `HasRestartVanishingSmoothing` and membership in `restartSmoothingClass`. -/
theorem const_isMildNavierStokesT2_and_in_restartSmoothingClass
    (T : ℝ≥0∞) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (c : Vec2) :
    let v : ℝ → Lorentz2q q := fun _ ↦ constLorentz2q q c
    IsMildNavierStokesT2 T (lorentz2qToL2 q hq1 hq2 (constLorentz2q q c))
      (fun t ↦ lorentz2qToL2 q hq1 hq2 (v t)) ∧
    ContinuousOn v {t : ℝ | InTimeInterval T t} ∧
    HasRestartVanishingSmoothing T (fun t ↦ lorentz2qToL2 q hq1 hq2 (v t)) ∧
    (fun t ↦ lorentz2qToL2 q hq1 hq2 (v t)) ∈
      restartSmoothingClass T (lorentz2qToL2 q hq1 hq2 (constLorentz2q q c)) := by
  intro v
  set vL2 : ℝ → Lp Vec2 2 μT2 := fun t ↦ lorentz2qToL2 q hq1 hq2 (v t)
  have hvL2_eq : ∀ t : ℝ, vL2 t = Lp.const 2 μT2 c := fun _ ↦
    lorentz2qToL2_constLorentz2q q hq1 hq2 c
  have houter (s : ℝ) : outerL1 (vL2 s) (vL2 s) = Lp.const 1 μT2 (vecOuter c c) := by
    rw [hvL2_eq s, outerL1_const]
  have hvL2_fun : vL2 = fun _ : ℝ ↦ Lp.const 2 μT2 c := funext hvL2_eq
  have hmild : IsMildNavierStokesT2 T (lorentz2qToL2 q hq1 hq2 (constLorentz2q q c)) vL2 := by
    refine
      { continuousOn := by
          rw [hvL2_fun]
          exact continuousOn_const
        divFree := fun {t} _ ↦ by
          rw [hvL2_eq t]
          exact const_isDistributionalDivFreeT2 c
        duhamel_integrable := fun {t} _ ↦ ?_
        mild_eq := fun {t} ht ↦ ?_ }
    · have hzero : (fun s : ℝ ↦ oseenConvL1T2 (t - s) (outerL1 (vL2 s) (vL2 s))) =
          fun _ : ℝ ↦ (0 : Lp Vec2 2 μT2) := funext fun s ↦ by
        rw [houter s, oseenConvL1T2_const_eq_zero]
      rw [hzero]
      exact intervalIntegrable_const
    · have hzero : (fun s : ℝ ↦ oseenConvL1T2 (t - s) (outerL1 (vL2 s) (vL2 s))) =
          fun _ : ℝ ↦ (0 : Lp Vec2 2 μT2) := funext fun s ↦ by
        rw [houter s, oseenConvL1T2_const_eq_zero]
      rw [hzero, intervalIntegral.integral_zero, sub_zero, lorentz2qToL2_constLorentz2q,
        heatSemigroupT2_const ht.1 c]
      exact hvL2_eq t
  have hess_le (t : ℝ) : eLpNormEssSup (vL2 t : Torus2 → Vec2) μT2 ≤ ENNReal.ofReal ‖c‖ := by
    dsimp only [vL2, v]
    rw [eLpNormEssSup_lorentz2qToL2 q hq1 hq2 (constLorentz2q q c),
      eLpNormEssSup_congr_ae (coeFn_constLorentz2q q c)]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ le_rfl)
  have hsmooth : HasRestartVanishingSmoothing T vL2 := by
    intro T₀ _
    have hupper : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (Real.sqrt δ * ‖c‖)) (𝓝[>] 0) (𝓝 0) := by
      have hsqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt δ * ‖c‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun δ : ℝ ↦ Real.sqrt δ * ‖c‖) (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0 * ‖c‖)) :=
          (Real.continuous_sqrt.mul continuous_const).tendsto 0
        rw [Real.sqrt_zero, zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    rw [eRestartLinftyRate_def]
    refine iSup₂_le fun t ht ↦ ?_
    have hle_sqrt : Real.sqrt (t - T₀) ≤ Real.sqrt δ :=
      Real.sqrt_le_sqrt (by linarith [ht.2])
    calc ENNReal.ofReal (Real.sqrt (t - T₀)) * eLpNormEssSup (vL2 t : Torus2 → Vec2) μT2
        ≤ ENNReal.ofReal (Real.sqrt δ) * ENNReal.ofReal ‖c‖ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hle_sqrt) (hess_le t)
      _ = ENNReal.ofReal (Real.sqrt δ * ‖c‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg δ)).symm
  exact ⟨hmild, continuousOn_const, hsmooth, ⟨hmild, hsmooth⟩⟩

/-- **Counterexample showing Corollary 4.4 (`cor:B`, `Eq. (32)` / `eq:stability-est`) fails
without `κ < 1`**: for any `T > 0`, `1 < q < 2`, and `C > 0`, taking `T₀ = 0`,
`m = 2 / (C π)` (so `κ = C π m = 2 > 1`), `v₁ ≡ constLorentz2q q (m • e₀)`, and `v₂ ≡ 0`
gives mild solutions satisfying every hypothesis of Corollary 4.4 (including `0 < δ < 1`,
`T₀ + δ ∈ [0, T)`, `0 ≤ m`, and `eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m`) for which
`sup_{t ∈ [T₀, T₀ + δ]} ‖w(t)‖_{L²} = m > 0 > -m = ‖w(T₀)‖_{L²} / (1 - κ)`. -/
theorem short_time_L2_stability_counterexample {T : ℝ≥0∞} (hT : 0 < T) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2) {C : ℝ} (hC : 0 < C) :
    ∃ (v₀₁ v₀₂ : Lp Vec2 2 μT2) (v₁ v₂ : ℝ → Lorentz2q q) (T₀ δ m : ℝ),
      IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) ∧
      IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) ∧
      ContinuousOn v₁ {t : ℝ | InTimeInterval T t} ∧
      ContinuousOn v₂ {t : ℝ | InTimeInterval T t} ∧
      InTimeInterval T T₀ ∧
      0 < δ ∧
      δ < 1 ∧
      InTimeInterval T (T₀ + δ) ∧
      0 ≤ m ∧
      eJointRestartLinftyRate
        (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
        (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m ∧
      1 < C * Real.pi * m ∧
      ¬ (sSup ((fun t : ℝ ↦
          ‖lorentz2qToL2 q hq1.le hq2.le (v₁ t) - lorentz2qToL2 q hq1.le hq2.le (v₂ t)‖) ''
            Icc T₀ (T₀ + δ)) ≤
          ‖lorentz2qToL2 q hq1.le hq2.le (v₁ T₀) - lorentz2qToL2 q hq1.le hq2.le (v₂ T₀)‖ /
            (1 - C * Real.pi * m)) := by
  have hT0 : InTimeInterval T 0 := InTimeInterval.zero hT
  obtain ⟨δ₀, hδ₀_pos, hδ₀_int⟩ := hT0.exists_add_pos_mem
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right δ₀ (1 / 2)).trans_lt (by norm_num)
  have hδ_int : InTimeInterval T (0 + δ) :=
    hδ₀_int.mono_le (by linarith) (by linarith [min_le_left δ₀ (1 / 2)])
  set m : ℝ := 2 / (C * Real.pi)
  have hm_pos : 0 < m := by positivity
  set c₁ : Vec2 := m • EuclideanSpace.single 0 (1 : ℝ)
  set v₁ : ℝ → Lorentz2q q := fun _ ↦ constLorentz2q q c₁
  set v₂ : ℝ → Lorentz2q q := fun _ ↦ (0 : Lorentz2q q)
  set v₀₁ : Lp Vec2 2 μT2 := lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q c₁)
  set v₀₂ : Lp Vec2 2 μT2 := lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q 0)
  obtain ⟨hmild₁, hcont₁, _, _⟩ :=
    const_isMildNavierStokesT2_and_in_restartSmoothingClass T hq1.le hq2.le c₁
  obtain ⟨hmild₂_c, _, _, _⟩ :=
    const_isMildNavierStokesT2_and_in_restartSmoothingClass T hq1.le hq2.le 0
  have hconst0 : constLorentz2q q 0 = 0 := by
    apply Lorentz.ext
    filter_upwards [coeFn_constLorentz2q q 0,
      Lorentz.coeFn_zero (E := Vec2) 2 (ENNReal.ofReal q) μT2] with x hx hz
    rw [hx, hz]
    rfl
  have hv₂_eq : (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) =
      fun _ ↦ lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q 0) :=
    funext fun _ ↦ by simp only [v₂, hconst0]
  have hmild₂ : IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) := by
    rw [hv₂_eq]; exact hmild₂_c
  have hc₁_norm : ‖c₁‖ = m := by
    dsimp only [c₁]
    rw [norm_smul, Real.norm_of_nonneg hm_pos.le]
    simp
  have hrate : eJointRestartLinftyRate
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) 0 δ ≤ ENNReal.ofReal m := by
    rw [eJointRestartLinftyRate_def]
    refine iSup₂_le fun s hs ↦ ?_
    have hs_le1 : s - 0 ≤ 1 := by linarith [hs.2, hδ_lt1]
    have hsqrt_le : Real.sqrt (s - 0) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hs_le1
    have hess₁ : eLpNormEssSup ((lorentz2qToL2 q hq1.le hq2.le (v₁ s) : Lp Vec2 2 μT2) :
        Torus2 → Vec2) μT2 ≤ ENNReal.ofReal m := by
      dsimp only [v₁]
      rw [eLpNormEssSup_lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q c₁),
        eLpNormEssSup_congr_ae (coeFn_constLorentz2q q c₁), ← hc₁_norm]
      exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ le_rfl)
    have hess₂ : eLpNormEssSup ((lorentz2qToL2 q hq1.le hq2.le (v₂ s) : Lp Vec2 2 μT2) :
        Torus2 → Vec2) μT2 = 0 := by
      dsimp only [v₂]
      rw [map_zero, eLpNormEssSup_congr_ae (Lp.coeFn_zero Vec2 2 μT2)]
      simp
    calc ENNReal.ofReal (Real.sqrt (s - 0)) *
          (eLpNormEssSup ((lorentz2qToL2 q hq1.le hq2.le (v₁ s) : Lp Vec2 2 μT2) : Torus2 → Vec2)
            μT2 +
          eLpNormEssSup ((lorentz2qToL2 q hq1.le hq2.le (v₂ s) : Lp Vec2 2 μT2) : Torus2 → Vec2)
            μT2)
        ≤ ENNReal.ofReal 1 * (ENNReal.ofReal m + 0) := by
          gcongr
          exact hess₂.le
      _ = ENNReal.ofReal m := by simp
  have hκ_eq : C * Real.pi * m = 2 := by
    dsimp only [m]
    field_simp [hC.ne', Real.pi_ne_zero]
  have hκ_gt1 : 1 < C * Real.pi * m := by linarith
  have hw_norm (t : ℝ) :
      ‖lorentz2qToL2 q hq1.le hq2.le (v₁ t) - lorentz2qToL2 q hq1.le hq2.le (v₂ t)‖ = m := by
    dsimp only [v₁, v₂]
    rw [map_zero, sub_zero, lorentz2qToL2_constLorentz2q,
      Lp.norm_const (2 : ℝ≥0∞) μT2 c₁ (by norm_num), hc₁_norm]
    simp
  have hsup_eq : sSup ((fun t : ℝ ↦
      ‖lorentz2qToL2 q hq1.le hq2.le (v₁ t) - lorentz2qToL2 q hq1.le hq2.le (v₂ t)‖) ''
        Icc 0 (0 + δ)) = m := by
    have hne : (Icc (0 : ℝ) (0 + δ)).Nonempty := ⟨0, le_rfl, by linarith⟩
    have himg : ((fun t : ℝ ↦
        ‖lorentz2qToL2 q hq1.le hq2.le (v₁ t) - lorentz2qToL2 q hq1.le hq2.le (v₂ t)‖) ''
          Icc 0 (0 + δ)) = {m} := by
      simp_rw [hw_norm]
      exact hne.image_const m
    rw [himg, csSup_singleton]
  refine ⟨v₀₁, v₀₂, v₁, v₂, 0, δ, m, hmild₁, hmild₂, hcont₁, continuousOn_const, hT0,
    hδ_pos, hδ_lt1, hδ_int, hm_pos.le, hrate, hκ_gt1, ?_⟩
  rw [hsup_eq, hw_norm 0, hκ_eq]
  have hneg : m / (1 - (2 : ℝ)) = -m := by ring
  linarith [hm_pos, hneg]

/-- **Counterexample to unguarded Corollary 4.4 (`cor:B`, `Eq. (32)` / `eq:stability-est`) for
a genuine Oseen kernel bound constant `C > 0`**: instantiates `C` directly from
`exists_norm_oseenConvT2_apply_le` alongside the explicit constant-flow counterexample showing
`Eq. (32)` (`eq:stability-est`) fails without `κ < 1`. -/
theorem exists_oseenKernel_const_and_short_time_L2_stability_counterexample
    {T : ℝ≥0∞} (hT : 0 < T) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C > 0,
      (∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
        ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖) ∧
      ∃ (v₀₁ v₀₂ : Lp Vec2 2 μT2) (v₁ v₂ : ℝ → Lorentz2q q) (T₀ δ m : ℝ),
        IsMildNavierStokesT2 T v₀₁ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) ∧
        IsMildNavierStokesT2 T v₀₂ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) ∧
        ContinuousOn v₁ {t : ℝ | InTimeInterval T t} ∧
        ContinuousOn v₂ {t : ℝ | InTimeInterval T t} ∧
        InTimeInterval T T₀ ∧
        0 < δ ∧
        δ < 1 ∧
        InTimeInterval T (T₀ + δ) ∧
        0 ≤ m ∧
        eJointRestartLinftyRate
          (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t))
          (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) T₀ δ ≤ ENNReal.ofReal m ∧
        1 < C * Real.pi * m ∧
        ¬ (sSup ((fun t : ℝ ↦
            ‖lorentz2qToL2 q hq1.le hq2.le (v₁ t) - lorentz2qToL2 q hq1.le hq2.le (v₂ t)‖) ''
              Icc T₀ (T₀ + δ)) ≤
            ‖lorentz2qToL2 q hq1.le hq2.le (v₁ T₀) - lorentz2qToL2 q hq1.le hq2.le (v₂ T₀)‖ /
              (1 - C * Real.pi * m)) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_oseenConvT2_apply_le
  exact ⟨C, hC, hK, short_time_L2_stability_counterexample hT hq1 hq2 hC⟩

/-! ### Section 3: Main Uniqueness Theorem in `C([0, T), L^{2,q}(𝕋²))` (Theorem 3.1) -/

/-- **Theorem 3.1 (`main`, Main Result)**:
let `T ∈ (0, ∞]` and `1 < q < 2`. Let `v₁, v₂` be periodic mild solutions of the 2D incompressible
Navier–Stokes equations on `[0, T) × 𝕋²` with the same initial data
`v₁(0) = v₂(0) = v₀ ∈ L^{2,q}(𝕋²)` such that:
1. `v_j ∈ C([0, T), L^{2,q}(𝕋²))` for `j = 1, 2`;
2. for every restart time `T₀ ∈ [0, T)`,
   `lim_{δ ↓ 0} sup_{t ∈ (T₀, T₀ + δ]} √(t - T₀) ‖v_j(t)‖_{L∞(𝕋²)} = 0` (`Eq. (16)` / `eq:S`).

Then `v₁(t) = v₂(t)` in `L^{2,q}(𝕋²)` for all `t ∈ [0, T)`. -/
theorem uniqueness_lorentz_2q_of_restart_smoothing {T : ℝ≥0∞} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (hT : 0 < T) (hq1 : 1 < q) (hq2 : q < 2)
    {v₀ : Lorentz2q q} {v₁ v₂ : ℝ → Lorentz2q q}
    (hv₁ : IsMildNavierStokesT2 T (lorentz2qToL2 q hq1.le hq2.le v₀)
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)))
    (hv₂ : IsMildNavierStokesT2 T (lorentz2qToL2 q hq1.le hq2.le v₀)
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)))
    (hcont₁ : ContinuousOn v₁ {t : ℝ | InTimeInterval T t})
    (hcont₂ : ContinuousOn v₂ {t : ℝ | InTimeInterval T t})
    (hsmooth₁ : HasRestartVanishingSmoothing T (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)))
    (hsmooth₂ : HasRestartVanishingSmoothing T (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t))) :
    ∀ {t : ℝ}, InTimeInterval T t → v₁ t = v₂ t := by
  set v₁L2 : ℝ → Lp Vec2 2 μT2 := fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)
  set v₂L2 : ℝ → Lp Vec2 2 μT2 := fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)
  have h0 : v₁ 0 = v₂ 0 :=
    lorentz2qToL2_injective q hq1.le hq2.le ((hv₁.init_eq hT).trans (hv₂.init_eq hT).symm)
  -- Step 1: L^{2,q}(𝕋²) ↪ L²(𝕋²) continuity (Lemma 2.2) gives v₁, v₂ ∈ C([0, T), L²)
  have hcontL2₁ : ContinuousOn v₁L2 {t : ℝ | InTimeInterval T t} :=
    continuousOn_lorentz2qToL2_comp q hq1.le hq2.le hcont₁
  have hcontL2₂ : ContinuousOn v₂L2 {t : ℝ | InTimeInterval T t} :=
    continuousOn_lorentz2qToL2_comp q hq1.le hq2.le hcont₂
  -- Step 2: Maximal coincidence time T* := sup { r ≤ T : ∀ t ∈ [0, r), v₁(t) = v₂(t) }
  let S : Set ℝ≥0∞ :=
    {r : ℝ≥0∞ | r ≤ T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < r → v₁ t = v₂ t}
  have h0_mem : (0 : ℝ≥0∞) ∈ S :=
    ⟨bot_le, fun _ _ hlt ↦ (_root_.not_lt_zero hlt).elim⟩
  have hS_bdd : ∀ r ∈ S, r ≤ T := fun _ hr ↦ hr.1
  let TStar : ℝ≥0∞ := sSup S
  have hTStar_le : TStar ≤ T := sSup_le hS_bdd
  have hTStar_agree : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < TStar → v₁ t = v₂ t := by
    intro t ht0 hlt
    obtain ⟨r, hrS, htr⟩ := lt_sSup_iff.1 hlt
    exact hrS.2 t ht0 htr
  rcases eq_or_lt_of_le hTStar_le with hTStar_eq | hTStar_lt
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htT : ENNReal.ofReal t < TStar := hTStar_eq ▸ ht.2
    exact hTStar_agree ht0 htT
  · exfalso
    have hTStar_ne_top : TStar ≠ ∞ := ne_top_of_lt hTStar_lt
    set tStar : ℝ := TStar.toReal
    have htStar_nonneg : 0 ≤ tStar := ENNReal.toReal_nonneg
    have htStar_ofReal : ENNReal.ofReal tStar = TStar := ENNReal.ofReal_toReal hTStar_ne_top
    have htStar_int : InTimeInterval T tStar :=
      And.intro htStar_nonneg (by rw [htStar_ofReal]; exact hTStar_lt)
    -- Continuity at T* yields v₁(T*) = v₂(T*) (`Eq. (17)` / `eq:wTstar`)
    have hw_tStar : v₁ tStar = v₂ tStar := by
      rcases eq_or_lt_of_le htStar_nonneg with ht0 | htpos
      · rw [← ht0]; exact h0
      · let seq : ℕ → ℝ := fun n ↦ tStar * (1 - 1 / ((n : ℝ) + 2))
        have hseq_lt : ∀ n : ℕ, seq n < tStar := by
          intro n
          have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          refine mul_lt_of_lt_one_right htpos ?_
          rw [sub_lt_self_iff]
          positivity
        have hseq_nonneg : ∀ n : ℕ, 0 ≤ seq n := by
          intro n
          have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
            rw [sub_pos, div_lt_one hn_pos]
            linarith
          exact mul_nonneg htStar_nonneg hfac_pos.le
        have hseq_mem : ∀ n : ℕ, seq n ∈ {t : ℝ | InTimeInterval T t} := fun n ↦
          htStar_int.mono_le (hseq_nonneg n) (hseq_lt n).le
        have hseq_tendsto : Tendsto seq atTop (𝓝 tStar) := by
          have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have hshift_n := hinv0.comp (tendsto_add_atTop_nat 1)
            have hfn_eq : ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ ↦ a + 1) =
                fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) := by
              ext n; simp [Function.comp_apply]; ring
            rwa [hfn_eq] at hshift_n
          have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hinv
          simpa [seq] using tendsto_const_nhds.mul hsub
        have hseq_within : Tendsto seq atTop (𝓝[{t : ℝ | InTimeInterval T t}] tStar) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
            (Eventually.of_forall hseq_mem)
        have hseq_eq : (v₁L2 ∘ seq) = (v₂L2 ∘ seq) := funext fun n ↦ by
          have hof : ENNReal.ofReal (seq n) < TStar := by
            rw [← htStar_ofReal]
            exact (ENNReal.ofReal_lt_ofReal_iff htpos).2 (hseq_lt n)
          dsimp only [Function.comp_apply, v₁L2, v₂L2]
          rw [hTStar_agree (hseq_nonneg n) hof]
        have hlim₁ := (hcontL2₁ tStar htStar_int).tendsto.comp hseq_within
        have hlim₂ := (hcontL2₂ tStar htStar_int).tendsto.comp hseq_within
        rw [hseq_eq] at hlim₁
        exact lorentz2qToL2_injective q hq1.le hq2.le (tendsto_nhds_unique hlim₁ hlim₂)
    -- Steps 3–6: Short-time contraction past T* via Corollary 4.4
    obtain ⟨C, hC, hK⟩ := exists_norm_oseenConvT2_apply_le
    have hε_pos : 0 < 1 / (4 * C * Real.pi) := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁_int, hδ₁_rate⟩ :=
      hsmooth₁.exists_small_rate htStar_int hε_pos
    obtain ⟨δ₂, hδ₂_pos, _, hδ₂_rate⟩ :=
      hsmooth₂.exists_small_rate htStar_int hε_pos
    set δ : ℝ := min (min δ₁ δ₂) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num)
    have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_int : InTimeInterval T (tStar + δ) :=
      hδ₁_int.mono_le (by linarith) (by linarith)
    set m : ℝ := 1 / (2 * C * Real.pi)
    have hm_nonneg : 0 ≤ m := by positivity
    have hκ : C * Real.pi * m < 1 := by
      have hval : C * Real.pi * m = 1 / 2 := by
        dsimp only [m]
        field_simp [hC.ne', Real.pi_ne_zero]
      linarith
    have hm_rate : eJointRestartLinftyRate v₁L2 v₂L2 tStar δ ≤ ENNReal.ofReal m := by
      refine (eJointRestartLinftyRate_le_add v₁L2 v₂L2 tStar δ).trans ?_
      have hr1 : eRestartLinftyRate v₁L2 tStar δ ≤ ENNReal.ofReal (1 / (4 * C * Real.pi)) := by
        rw [eRestartLinftyRate_def]
        rw [eRestartLinftyRate_def] at hδ₁_rate
        refine (iSup₂_le fun s hs ↦ ?_).trans hδ₁_rate
        exact le_biSup (fun t : ℝ ↦
          ENNReal.ofReal (Real.sqrt (t - tStar)) * eLpNormEssSup (v₁L2 t) μT2)
          (Ioc_subset_Ioc_right (by linarith : tStar + δ ≤ tStar + δ₁) hs)
      have hr2 : eRestartLinftyRate v₂L2 tStar δ ≤ ENNReal.ofReal (1 / (4 * C * Real.pi)) := by
        rw [eRestartLinftyRate_def]
        rw [eRestartLinftyRate_def] at hδ₂_rate
        refine (iSup₂_le fun s hs ↦ ?_).trans hδ₂_rate
        exact le_biSup (fun t : ℝ ↦
          ENNReal.ofReal (Real.sqrt (t - tStar)) * eLpNormEssSup (v₂L2 t) μT2)
          (Ioc_subset_Ioc_right (by linarith : tStar + δ ≤ tStar + δ₂) hs)
      calc eRestartLinftyRate v₁L2 tStar δ + eRestartLinftyRate v₂L2 tStar δ
          ≤ ENNReal.ofReal (1 / (4 * C * Real.pi)) + ENNReal.ofReal (1 / (4 * C * Real.pi)) :=
            add_le_add hr1 hr2
        _ = ENNReal.ofReal (1 / (4 * C * Real.pi) + 1 / (4 * C * Real.pi)) :=
            (ENNReal.ofReal_add hε_pos.le hε_pos.le).symm
        _ = ENNReal.ofReal m := by congr 1; dsimp only [m]; ring
    obtain ⟨_, _, hagree_δ⟩ :=
      short_time_L2_stability_of_kernel_bound q hq1 hq2 hv₁ hv₂ hcont₁ hcont₂
        hC hK htStar_int hδ_pos hδ_int hm_nonneg hm_rate hκ
    have hlocal : ∀ t ∈ Icc tStar (tStar + δ), v₁ t = v₂ t := hagree_δ hw_tStar
    have hδ_le_T : ENNReal.ofReal (tStar + δ) ≤ T := hδ_int.2.le
    have hmem_ext : ENNReal.ofReal (tStar + δ) ∈ S := by
      refine ⟨hδ_le_T, fun t ht0 hlt ↦ ?_⟩
      have ht_lt : t < tStar + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt
      rcases lt_or_ge t tStar with hlt_star | hge_star
      · have hof_star : ENNReal.ofReal t < TStar := by
          rw [← htStar_ofReal]
          exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt hlt_star)).2 hlt_star
        exact hTStar_agree ht0 hof_star
      · exact hlocal t ⟨hge_star, ht_lt.le⟩
    have hle_TStar : ENNReal.ofReal (tStar + δ) ≤ TStar := le_sSup hmem_ext
    rw [← htStar_ofReal, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle_TStar
    linarith

/-! ### Section 4.1: Uniqueness in the restart-smoothing path class `𝒳₀([0, T))` (Corollary 4.2) -/

/-- **Corollary 4.2 (`cor:A`, Uniqueness in `C_t L_x^{2,q}` within `𝒳₀([0, T))`)**:
let `T ∈ (0, ∞]`, `1 < q < 2`, and `v₁, v₂ ∈ C([0, T), L^{2,q}(𝕋²)) ∩ 𝒳₀([0, T))`
(`restartSmoothingClass`). If `v₁(0) = v₂(0)` in `L^{2,q}(𝕋²)`, then `v₁(t) = v₂(t)` in
`L^{2,q}(𝕋²)` for all `t ∈ [0, T)`. -/
theorem uniqueness_in_restartSmoothingClass {T : ℝ≥0∞} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (hT : 0 < T) (hq1 : 1 < q) (hq2 : q < 2)
    {v₀₁ v₀₂ : Lp Vec2 2 μT2} {v₁ v₂ : ℝ → Lorentz2q q}
    (hv₁ : (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) ∈ restartSmoothingClass T v₀₁)
    (hv₂ : (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) ∈ restartSmoothingClass T v₀₂)
    (hcont₁ : ContinuousOn v₁ {t : ℝ | InTimeInterval T t})
    (hcont₂ : ContinuousOn v₂ {t : ℝ | InTimeInterval T t})
    (h0 : v₁ 0 = v₂ 0) :
    ∀ {t : ℝ}, InTimeInterval T t → v₁ t = v₂ t := by
  have hmild₁ : IsMildNavierStokesT2 T (lorentz2qToL2 q hq1.le hq2.le (v₁ 0))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₁ t)) := by
    rw [hv₁.1.init_eq hT]
    exact hv₁.1
  have hmild₂ : IsMildNavierStokesT2 T (lorentz2qToL2 q hq1.le hq2.le (v₁ 0))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v₂ t)) := by
    rw [h0, hv₂.1.init_eq hT]
    exact hv₂.1
  exact fun {t} ht ↦ uniqueness_lorentz_2q_of_restart_smoothing q hT hq1 hq2
    hmild₁ hmild₂ hcont₁ hcont₂ hv₁.2 hv₂.2 ht

/-! ### Nonzero intended-domain non-vacuity witness -/

/-- **Nonzero non-vacuity witness**: for `1 < q < 2`, the nonzero constant velocity field
`v(t) ≡ constLorentz2q q (EuclideanSpace.single 0 1)` on `[0, ∞) × 𝕋²` satisfies `v(0) ≠ 0` and
jointly inhabits every hypothesis of Theorem 3.1 (`main`), Corollary 4.2 (`cor:A`),
and Corollary 4.4 (`cor:B`). -/
theorem const_unit_isMildNavierStokesT2_and_in_restartSmoothingClass
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 < q) (hq2 : q < 2) :
    let c : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let v : ℝ → Lorentz2q q := fun _ ↦ constLorentz2q q c
    v 0 ≠ 0 ∧
    IsMildNavierStokesT2 ⊤ (lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q c))
      (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v t)) ∧
    ContinuousOn v {t : ℝ | InTimeInterval ⊤ t} ∧
    HasRestartVanishingSmoothing ⊤ (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v t)) ∧
    (fun t ↦ lorentz2qToL2 q hq1.le hq2.le (v t)) ∈
      restartSmoothingClass ⊤ (lorentz2qToL2 q hq1.le hq2.le (constLorentz2q q c)) := by
  intro c v
  have hc_ne : c ≠ 0 := by simp [c]
  obtain ⟨hmild, hcont, hsmooth, hmem⟩ :=
    const_isMildNavierStokesT2_and_in_restartSmoothingClass ⊤ hq1.le hq2.le c
  exact ⟨constLorentz2q_ne_zero hc_ne, hmild, hcont, hsmooth, hmem⟩

end Papers.arxiv_2603_02354
