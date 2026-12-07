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

public import Papers.arxiv_2603_02354.PeriodicOseen

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic Mild Navier–Stokes Solutions, Time Restart, and Volterra `L²` Estimate

This module defines periodic mild solutions `IsMildNavierStokesT2` of the 2D incompressible
Navier–Stokes equations on `[0, T) × 𝕋²` (`Eq. (5)` / `eq:NS-torus`, `Eq. (7)` / `eq:mild-0`,
`Eq. (8)` / `eq:kernel-form`) using the unconditional `L² × L² → L¹` outer product `outerL1` and
`L¹ → L²` Oseen operator `oseenConvL1T2`, establishes the time-restart formulation
(`IsMildNavierStokesT2.restart`, `Eq. (9)` / `eq:mild-restart-prelim`,
`Eq. (10)` / `eq:mild-restart-kernel`) and bilinear difference restart identity
(`IsMildNavierStokesT2.diff_restart`, `Eq. (33)` / `eq:w-restart-T0`,
`Eq. (20)` / `eq:w-duhamel2`), defines the `ℝ≥0∞`-valued restart-vanishing
`L∞` smoothing condition `HasRestartVanishingSmoothing` and path class `restartSmoothingClass`
(Definition 4.1, `def:X0`, `Eq. (16)` / `eq:S`), and proves the short-time Volterra `L²`
inequality `norm_diff_le_volterra_of_continuousOn` / `norm_diff_le_volterra`
(`Eq. (35)` / `eq:w-stab-2`, `Eq. (36)` / `eq:w-stab-3`).

## Main declarations

* `Papers.arxiv_2603_02354.InTimeInterval`,
  `Papers.arxiv_2603_02354.InTimeInterval.exists_add_pos_mem`,
  `Papers.arxiv_2603_02354.IsMildNavierStokesT2`,
  `Papers.arxiv_2603_02354.IsMildNavierStokesT2.init_eq`:
  periodic mild solution of `Eq. (5)` (`eq:NS-torus`) on `[0, T) × 𝕋²` (`Eq. (7)` / `eq:mild-0`).
* `Papers.arxiv_2603_02354.IsMildNavierStokesT2.restart`,
  `Papers.arxiv_2603_02354.IsMildNavierStokesT2.diff_restart`:
  time-restart mild formulation (`Eq. (10)` / `eq:mild-restart-kernel`) and difference equation
  (`Eq. (33)` / `eq:w-restart-T0`).
* `Papers.arxiv_2603_02354.eRestartLinftyRate`,
  `Papers.arxiv_2603_02354.eJointRestartLinftyRate`,
  `Papers.arxiv_2603_02354.HasRestartVanishingSmoothing`,
  `Papers.arxiv_2603_02354.HasRestartVanishingSmoothing.exists_small_rate`,
  `Papers.arxiv_2603_02354.eRestartLinftyRate_le_imp`,
  `Papers.arxiv_2603_02354.eJointRestartLinftyRate_le_imp`,
  `Papers.arxiv_2603_02354.restartSmoothingClass`:
  `ℝ≥0∞`-valued short-time restart-vanishing `L∞` smoothing condition (`Eq. (16)` / `eq:S`,
  `Eq. (31)` / `eq:Md-small`) and class `𝒳₀([0, T))` (Definition 4.1, `def:X0`).
* `Papers.arxiv_2603_02354.intervalIntegrable_rpow_neg_half_mul`,
  `Papers.arxiv_2603_02354.norm_diff_le_volterra_of_continuousOn`,
  `Papers.arxiv_2603_02354.norm_diff_le_volterra`:
  integrability of `(t - s)⁻¹/² (s - T₀)⁻¹/²` and the Volterra `L²` inequality
  (`Eq. (36)` / `eq:w-stab-3`).

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Sections 2.2, 3, and 4.1–4.2):
  * `Eq. (5)` (`eq:NS-torus`), `Eq. (7)` (`eq:mild-0`):
    `IsMildNavierStokesT2`, `IsMildNavierStokesT2.init_eq`.
  * `Eq. (9)` (`eq:mild-restart-prelim`), `Eq. (10)` (`eq:mild-restart-kernel`):
    `IsMildNavierStokesT2.restart`.
  * `Eq. (33)` (`eq:w-restart-T0`), `Eq. (20)` (`eq:w-duhamel2`):
    `IsMildNavierStokesT2.diff_restart`.
  * Definition 4.1 (`def:X0`, `Eq. (16)` / `eq:S`, `Eq. (30)` / `eq:X0-def`):
    `eRestartLinftyRate`, `HasRestartVanishingSmoothing`, `restartSmoothingClass`.
  * `Eq. (31)` (`eq:Md-small`), `Eq. (35)` (`eq:w-stab-2`), `Eq. (36)` (`eq:w-stab-3`):
    `eJointRestartLinftyRate`, `norm_diff_le_volterra_of_continuousOn`,
    `norm_diff_le_volterra`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Periodic mild solutions of the 2D Navier–Stokes equations on `[0, T) × 𝕋²` -/

/-- Membership `t ∈ [0, T)` for `T ∈ (0, ∞]` represented as `T : ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore] def InTimeInterval (T : ℝ≥0∞) (t : ℝ) : Prop :=
  0 ≤ t ∧ ENNReal.ofReal t < T

/-- `0 ∈ [0, T)` whenever `0 < T`. -/
theorem InTimeInterval.zero {T : ℝ≥0∞} (hT : 0 < T) : InTimeInterval T 0 :=
  ⟨le_rfl, by simpa using hT⟩

/-- Downward closure of `[0, T)` on `[0, ∞)`. -/
theorem InTimeInterval.mono_le {T : ℝ≥0∞} {s t : ℝ} (ht : InTimeInterval T t)
    (hs : 0 ≤ s) (hst : s ≤ t) : InTimeInterval T s :=
  ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans_lt ht.2⟩

/-- Any `T₀ ∈ [0, T)` admits a positive step `δ > 0` such that `T₀ + δ ∈ [0, T)`. -/
theorem InTimeInterval.exists_add_pos_mem {T : ℝ≥0∞} {T₀ : ℝ}
    (hT₀ : InTimeInterval T T₀) : ∃ δ > 0, InTimeInterval T (T₀ + δ) := by
  by_cases htop : T = ∞
  · refine ⟨1, zero_lt_one, by linarith [hT₀.1], ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top
  · have hT₀_lt : T₀ < T.toReal := by
      have h := ENNReal.toReal_strict_mono htop hT₀.2
      rwa [ENNReal.toReal_ofReal hT₀.1] at h
    refine ⟨(T.toReal - T₀) / 2, by linarith, by linarith [hT₀.1], ?_⟩
    calc ENNReal.ofReal (T₀ + (T.toReal - T₀) / 2)
        < ENNReal.ofReal T.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [hT₀.1])).2 (by linarith)
      _ = T := ENNReal.ofReal_toReal htop

/-- A velocity field `v : ℝ → L²(𝕋²; ℝ²)` is a **mild solution** of the periodic 2D
Navier–Stokes equations (`Eq. (5)` / `eq:NS-torus`) on `[0, T) × 𝕋²` with initial datum
`v₀ ∈ L²(𝕋²; ℝ²)` if `v ∈ C([0, T); L²(𝕋²))`, `v(t)` is distributionally divergence-free for
every `t ∈ [0, T)`, and `v` satisfies the Oseen-kernel Duhamel equation
`v(t) = e^{tΔ} v₀ - ∫₀ᵗ K_{per}(t - s) * (v(s) ⊗ v(s)) ds` (`Eq. (7)` / `eq:mild-0`,
`Eq. (8)` / `eq:kernel-form`), formulated via the unconditional `L² × L² → L¹` product `outerL1` and
`L¹ → L²` operator `oseenConvL1T2`. -/
structure IsMildNavierStokesT2 (T : ℝ≥0∞) (v₀ : Lp Vec2 2 μT2)
    (v : ℝ → Lp Vec2 2 μT2) : Prop where
  continuousOn : ContinuousOn v {t : ℝ | InTimeInterval T t}
  divFree : ∀ {t : ℝ}, InTimeInterval T t → IsDistributionalDivFreeT2 (v t)
  duhamel_integrable : ∀ {t : ℝ}, InTimeInterval T t →
    IntervalIntegrable (fun s ↦ oseenConvL1T2 (t - s) (outerL1 (v s) (v s))) volume 0 t
  mild_eq : ∀ {t : ℝ}, InTimeInterval T t →
    v t = heatSemigroupT2 t v₀ -
      ∫ s in (0 : ℝ)..t, oseenConvL1T2 (t - s) (outerL1 (v s) (v s))

/-- Evaluation at `t = 0` recovers the initial datum `v 0 = v₀` whenever `0 < T`. -/
theorem IsMildNavierStokesT2.init_eq {T : ℝ≥0∞} {v₀ : Lp Vec2 2 μT2}
    {v : ℝ → Lp Vec2 2 μT2} (hv : IsMildNavierStokesT2 T v₀ v) (hT : 0 < T) :
    v 0 = v₀ := by
  simpa using hv.mild_eq (InTimeInterval.zero hT)

/-! ### Section 2: Time-restart mild formulation and difference equation -/

/-- Subinterval Duhamel integrability on `[T₀, t]` for `0 ≤ T₀ ≤ t < T`. -/
theorem IsMildNavierStokesT2.duhamel_integrable_sub {T : ℝ≥0∞} {v₀ : Lp Vec2 2 μT2}
    {v : ℝ → Lp Vec2 2 μT2} (hv : IsMildNavierStokesT2 T v₀ v)
    {T₀ t : ℝ} (hT₀ : InTimeInterval T T₀) (ht : InTimeInterval T t) (hT₀t : T₀ ≤ t) :
    IntervalIntegrable (fun s ↦ oseenConvL1T2 (t - s) (outerL1 (v s) (v s))) volume T₀ t := by
  refine (hv.duhamel_integrable ht).mono_set ?_
  rw [uIcc_of_le hT₀t, uIcc_of_le ht.1]
  exact Icc_subset_Icc hT₀.1 le_rfl

/-- **Time-restart mild formulation** (`Eq. (9)` / `eq:mild-restart-prelim`,
`Eq. (10)` / `eq:mild-restart-kernel`): for any intermediate time `T₀ ∈ [0, T)` and `t ∈ [T₀, T)`,
`v(t) = e^{(t - T₀)Δ} v(T₀) - ∫_{T₀}^t K_{per}(t - s) * (v(s) ⊗ v(s)) ds`. -/
theorem IsMildNavierStokesT2.restart {T : ℝ≥0∞} {v₀ : Lp Vec2 2 μT2}
    {v : ℝ → Lp Vec2 2 μT2} (hv : IsMildNavierStokesT2 T v₀ v)
    {T₀ t : ℝ} (hT₀ : InTimeInterval T T₀) (ht : InTimeInterval T t) (hT₀t : T₀ ≤ t) :
    v t = heatSemigroupT2 (t - T₀) (v T₀) -
      ∫ s in T₀..t, oseenConvL1T2 (t - s) (outerL1 (v s) (v s)) := by
  let f : ℝ → Lp Vec2 2 μT2 := fun s ↦ oseenConvL1T2 (t - s) (outerL1 (v s) (v s))
  let g : ℝ → Lp Vec2 2 μT2 := fun s ↦ oseenConvL1T2 (T₀ - s) (outerL1 (v s) (v s))
  have hf_int : IntervalIntegrable f volume 0 t := hv.duhamel_integrable ht
  have hf_0_T₀ : IntervalIntegrable f volume 0 T₀ := by
    refine hf_int.mono_set ?_
    rw [uIcc_of_le hT₀.1, uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl hT₀t
  have hf_T₀_t : IntervalIntegrable f volume T₀ t := hv.duhamel_integrable_sub hT₀ ht hT₀t
  have hsplit : ∫ s in (0 : ℝ)..t, f s = (∫ s in (0 : ℝ)..T₀, f s) + (∫ s in T₀..t, f s) :=
    (intervalIntegral.integral_add_adjacent_intervals hf_0_T₀ hf_T₀_t).symm
  have hg_int : IntervalIntegrable g volume 0 T₀ := hv.duhamel_integrable hT₀
  have hheat_vT₀ :
      heatSemigroupT2 (t - T₀) (v T₀) =
        heatSemigroupT2 t v₀ - ∫ s in (0 : ℝ)..T₀, f s := by
    rw [hv.mild_eq hT₀, map_sub, ← ContinuousLinearMap.comp_apply,
      ← heatSemigroupT2_add (sub_nonneg.2 hT₀t) hT₀.1, sub_add_cancel,
      ← (heatSemigroupT2 (t - T₀)).intervalIntegral_comp_comm hg_int]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ≠ T₀ := ae_iff.2 (by simp)
    filter_upwards [hae] with s hsne hs_mem
    rw [uIoc_of_le hT₀.1, mem_Ioc] at hs_mem
    have hs_lt : s < T₀ := lt_of_le_of_ne hs_mem.2 hsne
    dsimp only [g, f]
    rw [← ContinuousLinearMap.comp_apply,
      heatSemigroupT2_comp_oseenConvL1T2 (sub_nonneg.2 hT₀t) (sub_pos.2 hs_lt),
      sub_add_sub_cancel]
  rw [hv.mild_eq ht, hsplit, hheat_vT₀]
  abel

private lemma outerLp_comm_norm {a b : Torus2 → Vec2}
    (ha_meas : AEStronglyMeasurable a μT2) (ha_inf : eLpNormEssSup a μT2 < ∞)
    (hb : MemLp b 2 μT2) :
    ‖outerLp b a‖ = ‖outerLp a b‖ := by
  have hmem_ab := memLp_two_vecOuter ha_meas ha_inf hb
  have heq : (fun x : Torus2 ↦ ‖vecOuter (b x) (a x)‖) =
      fun x : Torus2 ↦ ‖vecOuter (a x) (b x)‖ := by
    ext x; rw [norm_vecOuter, norm_vecOuter, mul_comm]
  have hba_lt : eLpNorm (fun x ↦ vecOuter (b x) (a x)) 2 μT2 < ∞ := by
    rw [← eLpNorm_norm _ (aestronglyMeasurable_vecOuter hb.aestronglyMeasurable ha_meas), heq,
      eLpNorm_norm _ hmem_ab.aestronglyMeasurable]
    exact hmem_ab.eLpNorm_lt_top
  have hmem_ba : MemLp (fun x ↦ vecOuter (b x) (a x)) 2 μT2 := hba_lt
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_outerLp hmem_ba), eLpNorm_congr_ae (coeFn_outerLp hmem_ab),
    ← eLpNorm_norm _ hmem_ba.aestronglyMeasurable,
    ← eLpNorm_norm _ hmem_ab.aestronglyMeasurable, heq]

/-- **Difference restart identity** (`Eq. (33)` / `eq:w-restart-T0`, `Eq. (20)` / `eq:w-duhamel2`):
for two mild solutions `v₁, v₂` on `[0, T)` and `w := v₁ - v₂`, on `[T₀, t] ⊂ [0, T)` where
`v₁(s), v₂(s) ∈ L∞(𝕋²)` for `s ∈ (T₀, t]`,
`w(t) = e^{(t - T₀)Δ} w(T₀) - ∫_{T₀}^t K_{per}(t - s) * (w(s) ⊗ v₁(s) + v₂(s) ⊗ w(s)) ds`. -/
theorem IsMildNavierStokesT2.diff_restart {T : ℝ≥0∞} {v₀₁ v₀₂ : Lp Vec2 2 μT2}
    {v₁ v₂ : ℝ → Lp Vec2 2 μT2}
    (hv₁ : IsMildNavierStokesT2 T v₀₁ v₁) (hv₂ : IsMildNavierStokesT2 T v₀₂ v₂)
    {T₀ t : ℝ} (hT₀ : InTimeInterval T T₀) (ht : InTimeInterval T t) (hT₀t : T₀ ≤ t)
    (hLinf : ∀ s ∈ Ioc T₀ t,
      eLpNormEssSup (v₁ s) μT2 < ∞ ∧ eLpNormEssSup (v₂ s) μT2 < ∞) :
    let w : ℝ → Lp Vec2 2 μT2 := fun s ↦ v₁ s - v₂ s
    IntervalIntegrable (fun s ↦
      oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
        oseenConvT2 (t - s) (outerLp (v₂ s) (w s))) volume T₀ t ∧
    w t = heatSemigroupT2 (t - T₀) (w T₀) -
      ∫ s in T₀..t, (oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
        oseenConvT2 (t - s) (outerLp (v₂ s) (w s))) := by
  intro w
  have hint_sub :
      IntervalIntegrable (fun s ↦
        oseenConvL1T2 (t - s) (outerL1 (v₁ s) (v₁ s)) -
          oseenConvL1T2 (t - s) (outerL1 (v₂ s) (v₂ s))) volume T₀ t :=
    (hv₁.duhamel_integrable_sub hT₀ ht hT₀t).sub (hv₂.duhamel_integrable_sub hT₀ ht hT₀t)
  have hcongr : EqOn
      (fun s ↦ oseenConvL1T2 (t - s) (outerL1 (v₁ s) (v₁ s)) -
        oseenConvL1T2 (t - s) (outerL1 (v₂ s) (v₂ s)))
      (fun s ↦ oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
        oseenConvT2 (t - s) (outerLp (v₂ s) (w s)))
      (uIoc T₀ t) := by
    intro s hs
    dsimp only
    rw [uIoc_of_le hT₀t] at hs
    have h1 := (hLinf s hs).1
    have h2 := (hLinf s hs).2
    have hleft :
        oseenConvL1T2 (t - s) (outerL1 (w s) (v₁ s)) =
          oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) := by
      have htoL1 := toL1Mat_outerLp_right_eq_outerL1 (w s) (Lp.aestronglyMeasurable (v₁ s)) h1
      rw [toL2Vec_coeFn_eq (v₁ s)] at htoL1
      rw [← htoL1, oseenConvL1T2_toL1_eq_oseenConvT2]
    have hright :
        oseenConvL1T2 (t - s) (outerL1 (v₂ s) (w s)) =
          oseenConvT2 (t - s) (outerLp (v₂ s) (w s)) := by
      have htoL1 := toL1Mat_outerLp_eq_outerL1 (Lp.aestronglyMeasurable (v₂ s)) h2 (w s)
      rw [toL2Vec_coeFn_eq (v₂ s)] at htoL1
      rw [← htoL1, oseenConvL1T2_toL1_eq_oseenConvT2]
    rw [← map_sub (oseenConvL1T2 (t - s)), outerL1_sub_self (v₁ s) (v₂ s),
      map_add (oseenConvL1T2 (t - s)), hleft, hright]
  refine ⟨hint_sub.congr hcongr, ?_⟩
  have h1 := hv₁.restart hT₀ ht hT₀t
  have h2 := hv₂.restart hT₀ ht hT₀t
  have hdiff : w t = heatSemigroupT2 (t - T₀) (w T₀) -
      ∫ s in T₀..t, (oseenConvL1T2 (t - s) (outerL1 (v₁ s) (v₁ s)) -
        oseenConvL1T2 (t - s) (outerL1 (v₂ s) (v₂ s))) := by
    dsimp only [w]
    rw [h1, h2, map_sub,
      intervalIntegral.integral_sub (hv₁.duhamel_integrable_sub hT₀ ht hT₀t)
        (hv₂.duhamel_integrable_sub hT₀ ht hT₀t)]
    abel
  rw [hdiff, intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]

/-! ### Section 3: Restart-vanishing `L∞` smoothing class `𝒳₀([0, T))` (Definition 4.1) -/

/-- Extended-nonnegative short-time weighted `L∞` rate
`⨆ t ∈ (T₀, T₀ + δ], √(t - T₀) ‖v(t)‖_{L∞(𝕋²)}`
(`Eq. (16)` / `eq:S`, `Eq. (30)` / `eq:X0-def`). -/
@[nolint defsWithUnderscore]
def eRestartLinftyRate (v : ℝ → Lp Vec2 2 μT2) (T₀ δ : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc T₀ (T₀ + δ), ENNReal.ofReal (Real.sqrt (t - T₀)) * eLpNormEssSup (v t) μT2

/-- Definitional unfolding of `eRestartLinftyRate`. -/
theorem eRestartLinftyRate_def (v : ℝ → Lp Vec2 2 μT2) (T₀ δ : ℝ) :
    eRestartLinftyRate v T₀ δ =
      ⨆ t ∈ Ioc T₀ (T₀ + δ),
        ENNReal.ofReal (Real.sqrt (t - T₀)) * eLpNormEssSup (v t) μT2 := by
  rw [eRestartLinftyRate]

/-- Extended-nonnegative joint short-time weighted `L∞` rate
`⨆ t ∈ (T₀, T₀ + δ], √(t - T₀) (‖v₁(t)‖_{L∞(𝕋²)} + ‖v₂(t)‖_{L∞(𝕋²)})`
(`Eq. (31)` / `eq:Md-small`). -/
@[nolint defsWithUnderscore]
def eJointRestartLinftyRate (v₁ v₂ : ℝ → Lp Vec2 2 μT2) (T₀ δ : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc T₀ (T₀ + δ),
    ENNReal.ofReal (Real.sqrt (t - T₀)) * (eLpNormEssSup (v₁ t) μT2 + eLpNormEssSup (v₂ t) μT2)

/-- Definitional unfolding of `eJointRestartLinftyRate`. -/
theorem eJointRestartLinftyRate_def (v₁ v₂ : ℝ → Lp Vec2 2 μT2) (T₀ δ : ℝ) :
    eJointRestartLinftyRate v₁ v₂ T₀ δ =
      ⨆ t ∈ Ioc T₀ (T₀ + δ),
        ENNReal.ofReal (Real.sqrt (t - T₀)) *
          (eLpNormEssSup (v₁ t) μT2 + eLpNormEssSup (v₂ t) μT2) := by
  rw [eJointRestartLinftyRate]

/-- Subadditivity of `eJointRestartLinftyRate`: `M_{T₀}(δ) ≤ M₁(δ) + M₂(δ)`. -/
theorem eJointRestartLinftyRate_le_add (v₁ v₂ : ℝ → Lp Vec2 2 μT2) (T₀ δ : ℝ) :
    eJointRestartLinftyRate v₁ v₂ T₀ δ ≤
      eRestartLinftyRate v₁ T₀ δ + eRestartLinftyRate v₂ T₀ δ := by
  refine iSup₂_le fun t ht ↦ ?_
  rw [mul_add]
  exact add_le_add
    (le_biSup (fun s : ℝ ↦ ENNReal.ofReal (Real.sqrt (s - T₀)) * eLpNormEssSup (v₁ s) μT2) ht)
    (le_biSup (fun s : ℝ ↦ ENNReal.ofReal (Real.sqrt (s - T₀)) * eLpNormEssSup (v₂ s) μT2) ht)

/-- Pointwise `L∞` finiteness and real weighted bound deduced from `eRestartLinftyRate`. -/
theorem eRestartLinftyRate_le_imp {v : ℝ → Lp Vec2 2 μT2} {T₀ δ ε : ℝ}
    (hε : 0 ≤ ε) (h : eRestartLinftyRate v T₀ δ ≤ ENNReal.ofReal ε) :
    ∀ s ∈ Ioc T₀ (T₀ + δ),
      eLpNormEssSup (v s) μT2 < ∞ ∧
      Real.sqrt (s - T₀) * (eLpNormEssSup (v s) μT2).toReal ≤ ε := by
  intro s hs
  have hs_pos : 0 < s - T₀ := sub_pos.2 hs.1
  have hsqrt_pos : 0 < Real.sqrt (s - T₀) := Real.sqrt_pos.2 hs_pos
  have hsqrt_ne_zero : ENNReal.ofReal (Real.sqrt (s - T₀)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hsqrt_pos).ne'
  have hle :
      ENNReal.ofReal (Real.sqrt (s - T₀)) * eLpNormEssSup (v s) μT2 ≤ ENNReal.ofReal ε :=
    (le_biSup (fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt (t - T₀)) * eLpNormEssSup (v t) μT2) hs).trans
      h
  have hlt_top : ENNReal.ofReal (Real.sqrt (s - T₀)) * eLpNormEssSup (v s) μT2 < ∞ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have hfin : eLpNormEssSup (v s) μT2 < ∞ := by
    rcases ENNReal.mul_lt_top_iff.1 hlt_top with ⟨_, h2⟩ | h1 | h2
    · exact h2
    · exact absurd h1 hsqrt_ne_zero
    · rw [h2]; exact ENNReal.zero_lt_top
  refine ⟨hfin, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsqrt_pos.le, ENNReal.toReal_ofReal hε] at hreal

/-- Pointwise `L∞` finiteness and real weighted bound deduced from
`eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m`. -/
theorem eJointRestartLinftyRate_le_imp {v₁ v₂ : ℝ → Lp Vec2 2 μT2} {T₀ δ m : ℝ}
    (hm_nonneg : 0 ≤ m) (hm : eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m) :
    ∀ s ∈ Ioc T₀ (T₀ + δ),
      (eLpNormEssSup (v₁ s) μT2 < ∞ ∧ eLpNormEssSup (v₂ s) μT2 < ∞) ∧
      Real.sqrt (s - T₀) * ((eLpNormEssSup (v₁ s) μT2).toReal +
        (eLpNormEssSup (v₂ s) μT2).toReal) ≤ m := by
  intro s hs
  have hs_pos : 0 < s - T₀ := sub_pos.2 hs.1
  have hsqrt_pos : 0 < Real.sqrt (s - T₀) := Real.sqrt_pos.2 hs_pos
  have hsqrt_ne_zero : ENNReal.ofReal (Real.sqrt (s - T₀)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hsqrt_pos).ne'
  have hle :
      ENNReal.ofReal (Real.sqrt (s - T₀)) *
        (eLpNormEssSup (v₁ s) μT2 + eLpNormEssSup (v₂ s) μT2) ≤ ENNReal.ofReal m :=
    (le_biSup (fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt (t - T₀)) *
      (eLpNormEssSup (v₁ t) μT2 + eLpNormEssSup (v₂ t) μT2)) hs).trans hm
  have hlt_top :
      ENNReal.ofReal (Real.sqrt (s - T₀)) *
        (eLpNormEssSup (v₁ s) μT2 + eLpNormEssSup (v₂ s) μT2) < ∞ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have hsum_fin : eLpNormEssSup (v₁ s) μT2 + eLpNormEssSup (v₂ s) μT2 < ∞ := by
    rcases ENNReal.mul_lt_top_iff.1 hlt_top with ⟨_, h2⟩ | h1 | h2
    · exact h2
    · exact absurd h1 hsqrt_ne_zero
    · rw [h2]; exact ENNReal.zero_lt_top
  have hfin : eLpNormEssSup (v₁ s) μT2 < ∞ ∧ eLpNormEssSup (v₂ s) μT2 < ∞ :=
    ENNReal.add_lt_top.1 hsum_fin
  refine ⟨hfin, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsqrt_pos.le,
    ENNReal.toReal_add hfin.1.ne hfin.2.ne, ENNReal.toReal_ofReal hm_nonneg] at hreal

/-- **Short-time restart-vanishing `L∞` smoothing property**
(`Eq. (16)` / `eq:S`, `Eq. (30)` / `eq:X0-def`):
at every restart time `T₀ ∈ [0, T)`, `lim_{δ ↓ 0} sup_{t ∈ (T₀, T₀ + δ]} √(t - T₀) ‖v(t)‖_{L∞} = 0`
in `ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore]
def HasRestartVanishingSmoothing (T : ℝ≥0∞) (v : ℝ → Lp Vec2 2 μT2) : Prop :=
  ∀ {T₀ : ℝ}, InTimeInterval T T₀ → Tendsto (eRestartLinftyRate v T₀) (𝓝[>] 0) (𝓝 0)

/-- **Definition 4.1 (`def:X0`)**: the restart-smoothing mild solution class `𝒳₀([0, T))`
consisting of periodic mild solutions on `[0, T) × 𝕋²` satisfying
`HasRestartVanishingSmoothing T v`. -/
@[expose, nolint defsWithUnderscore]
def restartSmoothingClass (T : ℝ≥0∞) (v₀ : Lp Vec2 2 μT2) :
    Set (ℝ → Lp Vec2 2 μT2) :=
  {v | IsMildNavierStokesT2 T v₀ v ∧ HasRestartVanishingSmoothing T v}

/-- Extraction of a uniform smallness window `(T₀, T₀ + δ]` from
`HasRestartVanishingSmoothing T v`. -/
theorem HasRestartVanishingSmoothing.exists_small_rate {T : ℝ≥0∞}
    {v : ℝ → Lp Vec2 2 μT2} (hv : HasRestartVanishingSmoothing T v)
    {T₀ : ℝ} (hT₀ : InTimeInterval T T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, InTimeInterval T (T₀ + δ) ∧ eRestartLinftyRate v T₀ δ ≤ ENNReal.ofReal ε := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_int⟩ := hT₀.exists_add_pos_mem
  have hmem : {δ : ℝ | eRestartLinftyRate v T₀ δ < ENNReal.ofReal ε} ∈ 𝓝[>] (0 : ℝ) :=
    (hv hT₀) (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  set δ := min δ₁ (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hδ₂_pos)
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_lt₂ : δ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) δ₂ ∩ Ioi (0 : ℝ) :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt₂, hδ_pos⟩
  exact ⟨δ, hδ_pos, hδ₁_int.mono_le (by linarith [hT₀.1]) (by linarith),
    (hδ₂_sub hδ_ball).le⟩

/-! ### Section 4: Short-time Volterra `L²` inequality (`Eq. (36)` / `eq:w-stab-3`) -/

/-- Interval integrability of the Beta-type singular kernel `(t - s)⁻¹/² (s - T₀)⁻¹/²` on `[T₀, t]`
for `T₀ < t`. -/
theorem intervalIntegrable_rpow_neg_half_mul {T₀ t : ℝ} (hT₀t : T₀ < t) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ))
      volume T₀ t := by
  set mid := (T₀ + t) / 2
  have hT₀_mid : T₀ < mid := by dsimp only [mid]; linarith
  have hmid_t : mid < t := by dsimp only [mid]; linarith
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ))
      volume T₀ mid := by
    have hint_r : IntervalIntegrable (fun s : ℝ ↦ (s - T₀) ^ (-1 / 2 : ℝ)) volume T₀ mid := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := mid - T₀) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right T₀
      simpa using h0
    have hcont_l : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) (uIcc T₀ mid) := by
      rw [uIcc_of_le hT₀_mid.le]
      refine fun s hs ↦ ContinuousAt.continuousWithinAt ?_
      have hne : t - s ≠ 0 := by dsimp only [mid] at hs; linarith [hs.2]
      exact (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl hne)
    exact hint_r.continuousOn_mul hcont_l
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ))
      volume mid t := by
    have hint_l : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) volume mid t := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := t - mid) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_left t
      simpa [sub_sub_self] using h0.symm
    have hcont_r : ContinuousOn (fun s : ℝ ↦ (s - T₀) ^ (-1 / 2 : ℝ)) (uIcc mid t) := by
      rw [uIcc_of_le hmid_t.le]
      refine fun s hs ↦ ContinuousAt.continuousWithinAt ?_
      have hne : s - T₀ ≠ 0 := by dsimp only [mid] at hs; linarith [hs.1]
      exact (continuous_id.sub continuous_const).continuousAt.rpow_const (Or.inl hne)
    exact hint_l.mul_continuousOn hcont_r
  exact h1.trans h2

/-- **Short-time Volterra `L²` inequality**
(`Eq. (35)` / `eq:w-stab-2`, `Eq. (36)` / `eq:w-stab-3`),
parameterized by explicit `ContinuousOn` hypotheses for `v₁` and `v₂` on `[0, T)`. -/
theorem norm_diff_le_volterra_of_continuousOn {T : ℝ≥0∞} {v₀₁ v₀₂ : Lp Vec2 2 μT2}
    {v₁ v₂ : ℝ → Lp Vec2 2 μT2}
    (hv₁ : IsMildNavierStokesT2 T v₀₁ v₁) (hv₂ : IsMildNavierStokesT2 T v₀₂ v₂)
    (hcont₁ : ContinuousOn v₁ {t : ℝ | InTimeInterval T t})
    (hcont₂ : ContinuousOn v₂ {t : ℝ | InTimeInterval T t})
    {C : ℝ} (hC : 0 < C)
    (hK : ∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
      ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖)
    {T₀ δ m : ℝ} (hT₀ : InTimeInterval T T₀) (hδ : 0 < δ)
    (hT₀δ : InTimeInterval T (T₀ + δ)) (hm_nonneg : 0 ≤ m)
    (hm : eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m) :
    let w : ℝ → Lp Vec2 2 μT2 := fun s ↦ v₁ s - v₂ s
    let Wδ : ℝ := sSup ((fun τ : ℝ ↦ ‖w τ‖) '' Icc T₀ (T₀ + δ))
    0 ≤ Wδ ∧
    ∀ t ∈ Icc T₀ (T₀ + δ),
      ‖w t‖ ≤ ‖w T₀‖ + C * m * Wδ *
        ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) := by
  intro w Wδ
  have hrate := eJointRestartLinftyRate_le_imp hm_nonneg hm
  have hsub_T : Icc T₀ (T₀ + δ) ⊆ {τ : ℝ | InTimeInterval T τ} := fun τ hτ ↦
    hT₀δ.mono_le (hT₀.1.trans hτ.1) hτ.2
  have hcont_w : ContinuousOn (fun τ : ℝ ↦ ‖w τ‖) (Icc T₀ (T₀ + δ)) :=
    ((hcont₁.sub hcont₂).mono hsub_T).norm
  have hbdd_W : BddAbove ((fun τ : ℝ ↦ ‖w τ‖) '' Icc T₀ (T₀ + δ)) :=
    isCompact_Icc.bddAbove_image hcont_w
  have hW_ge (τ : ℝ) (hτ : τ ∈ Icc T₀ (T₀ + δ)) : ‖w τ‖ ≤ Wδ :=
    le_csSup hbdd_W (mem_image_of_mem _ hτ)
  have hW_nonneg : 0 ≤ Wδ := (norm_nonneg (w T₀)).trans (hW_ge T₀ ⟨le_rfl, by linarith⟩)
  refine ⟨hW_nonneg, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hT₀t
  · simp
  · have ht_int : InTimeInterval T t := hsub_T ht
    have hsub_Ioc : Ioc T₀ t ⊆ Ioc T₀ (T₀ + δ) := Ioc_subset_Ioc_right ht.2
    obtain ⟨hint_w, heq_w⟩ := hv₁.diff_restart hv₂ hT₀ ht_int hT₀t.le
      (fun s hs ↦ (hrate s (hsub_Ioc hs)).1)
    have hint_rhs :
        IntervalIntegrable (fun s : ℝ ↦
          (C * m * Wδ) * ((t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ))) volume T₀ t :=
      (intervalIntegrable_rpow_neg_half_mul hT₀t).const_mul (C * m * Wδ)
    have hpt_ae : ∀ᵐ s ∂volume, s ∈ Ioc T₀ t →
        ‖oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
          oseenConvT2 (t - s) (outerLp (v₂ s) (w s))‖ ≤
        (C * m * Wδ) * ((t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ)) := by
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.2 (by simp)
      filter_upwards [hae_ne] with s hsne hs_mem
      have hs_lt : s < t := lt_of_le_of_ne hs_mem.2 hsne
      have hs_Ioc : s ∈ Ioc T₀ (T₀ + δ) := hsub_Ioc hs_mem
      have hs_Icc : s ∈ Icc T₀ (T₀ + δ) := ⟨hs_mem.1.le, hs_Ioc.2⟩
      have h1 := (hrate s hs_Ioc).1.1
      have h2 := (hrate s hs_Ioc).1.2
      have hnorm_w1 : ‖outerLp (w s) (v₁ s)‖ ≤
          (eLpNormEssSup (v₁ s) μT2).toReal * ‖w s‖ := by
        rw [outerLp_comm_norm (Lp.aestronglyMeasurable _) h1 (Lp.memLp (w s))]
        simpa only [Lp.norm_def] using
          norm_outerLp_le_essSup_mul (Lp.aestronglyMeasurable _) h1 (Lp.memLp (w s))
      have hnorm_2w : ‖outerLp (v₂ s) (w s)‖ ≤
          (eLpNormEssSup (v₂ s) μT2).toReal * ‖w s‖ := by
        simpa only [Lp.norm_def] using
          norm_outerLp_le_essSup_mul (Lp.aestronglyMeasurable _) h2 (Lp.memLp (w s))
      have hsum_Linf :
          (eLpNormEssSup (v₁ s) μT2).toReal + (eLpNormEssSup (v₂ s) μT2).toReal ≤
            m * (s - T₀) ^ (-1 / 2 : ℝ) := by
        have hs_pos : 0 < s - T₀ := sub_pos.2 hs_mem.1
        have hsqrt_pos : 0 < Real.sqrt (s - T₀) := Real.sqrt_pos.2 hs_pos
        have hinv_eq : (Real.sqrt (s - T₀))⁻¹ = (s - T₀) ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le,
            show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
        have hle := (le_div_iff₀' hsqrt_pos).2 (hrate s hs_Ioc).2
        rw [div_eq_mul_inv, hinv_eq] at hle
        exact hle
      calc ‖oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
            oseenConvT2 (t - s) (outerLp (v₂ s) (w s))‖
          ≤ ‖oseenConvT2 (t - s) (outerLp (w s) (v₁ s))‖ +
            ‖oseenConvT2 (t - s) (outerLp (v₂ s) (w s))‖ := norm_add_le _ _
        _ ≤ C * (t - s) ^ (-1 / 2 : ℝ) * ‖outerLp (w s) (v₁ s)‖ +
            C * (t - s) ^ (-1 / 2 : ℝ) * ‖outerLp (v₂ s) (w s)‖ :=
            add_le_add (hK (sub_pos.2 hs_lt) _) (hK (sub_pos.2 hs_lt) _)
        _ = C * (t - s) ^ (-1 / 2 : ℝ) *
              (‖outerLp (w s) (v₁ s)‖ + ‖outerLp (v₂ s) (w s)‖) := by ring
        _ ≤ C * (t - s) ^ (-1 / 2 : ℝ) *
              (((eLpNormEssSup (v₁ s) μT2).toReal + (eLpNormEssSup (v₂ s) μT2).toReal) * Wδ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖outerLp (w s) (v₁ s)‖ + ‖outerLp (v₂ s) (w s)‖
                ≤ ((eLpNormEssSup (v₁ s) μT2).toReal + (eLpNormEssSup (v₂ s) μT2).toReal) *
                    ‖w s‖ := by linarith
              _ ≤ ((eLpNormEssSup (v₁ s) μT2).toReal + (eLpNormEssSup (v₂ s) μT2).toReal) * Wδ :=
                  mul_le_mul_of_nonneg_left (hW_ge s hs_Icc)
                    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ ≤ C * (t - s) ^ (-1 / 2 : ℝ) * ((m * (s - T₀) ^ (-1 / 2 : ℝ)) * Wδ) := by
            gcongr
        _ = (C * m * Wδ) * ((t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ)) := by ring
    have hint_norm :
        ‖∫ s in T₀..t, (oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
          oseenConvT2 (t - s) (outerLp (v₂ s) (w s)))‖ ≤
        (C * m * Wδ) * ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.norm_integral_le_of_norm_le hT₀t.le hpt_ae hint_rhs
    calc ‖w t‖ = ‖heatSemigroupT2 (t - T₀) (w T₀) -
          ∫ s in T₀..t, (oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
            oseenConvT2 (t - s) (outerLp (v₂ s) (w s)))‖ := congrArg norm heq_w
      _ ≤ ‖heatSemigroupT2 (t - T₀) (w T₀)‖ +
          ‖∫ s in T₀..t, (oseenConvT2 (t - s) (outerLp (w s) (v₁ s)) +
            oseenConvT2 (t - s) (outerLp (v₂ s) (w s)))‖ := norm_sub_le _ _
      _ ≤ ‖w T₀‖ + (C * m * Wδ) *
          ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) :=
          add_le_add (norm_heatSemigroupT2_apply_le (sub_nonneg.2 hT₀t.le) (w T₀)) hint_norm

/-- **Short-time Volterra `L²` inequality**
(`Eq. (35)` / `eq:w-stab-2`, `Eq. (36)` / `eq:w-stab-3`):
on `[T₀, T₀ + δ] ⊂ [0, T)`, if `eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m`,
then for every `t ∈ [T₀, T₀ + δ]`,
`‖w(t)‖₂ ≤ ‖w(T₀)‖₂ + C m (sup_{τ ∈ [T₀, T₀ + δ]} ‖w(τ)‖₂) ∫_{T₀}^t (t - s)⁻¹/² (s - T₀)⁻¹/² ds`. -/
theorem norm_diff_le_volterra {T : ℝ≥0∞} {v₀₁ v₀₂ : Lp Vec2 2 μT2}
    {v₁ v₂ : ℝ → Lp Vec2 2 μT2}
    (hv₁ : IsMildNavierStokesT2 T v₀₁ v₁) (hv₂ : IsMildNavierStokesT2 T v₀₂ v₂)
    {C : ℝ} (hC : 0 < C)
    (hK : ∀ {r : ℝ}, 0 < r → ∀ F : Lp Mat2 2 μT2,
      ‖oseenConvT2 r F‖ ≤ C * r ^ (-1 / 2 : ℝ) * ‖F‖)
    {T₀ δ m : ℝ} (hT₀ : InTimeInterval T T₀) (hδ : 0 < δ)
    (hT₀δ : InTimeInterval T (T₀ + δ)) (hm_nonneg : 0 ≤ m)
    (hm : eJointRestartLinftyRate v₁ v₂ T₀ δ ≤ ENNReal.ofReal m) :
    let w : ℝ → Lp Vec2 2 μT2 := fun s ↦ v₁ s - v₂ s
    let Wδ : ℝ := sSup ((fun τ : ℝ ↦ ‖w τ‖) '' Icc T₀ (T₀ + δ))
    0 ≤ Wδ ∧
    ∀ t ∈ Icc T₀ (T₀ + δ),
      ‖w t‖ ≤ ‖w T₀‖ + C * m * Wδ *
        ∫ s in T₀..t, (t - s) ^ (-1 / 2 : ℝ) * (s - T₀) ^ (-1 / 2 : ℝ) :=
  norm_diff_le_volterra_of_continuousOn hv₁ hv₂ hv₁.continuousOn hv₂.continuousOn
    hC hK hT₀ hδ hT₀δ hm_nonneg hm

end Papers.arxiv_2603_02354
