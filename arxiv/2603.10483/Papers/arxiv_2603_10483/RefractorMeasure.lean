module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2603_10483.FresnelProps

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Order.Filter.ENNReal

/-!
# Refractor Measure Semicontinuity, Finite Borel Measure Realization, and Energy Balance

This module formalizes Theorem 4.1(d) (`(4.15)`, `Theorem 4.1`), its open-set `liminf`
counterpart, and Section 5 (*Definition of the weak solution*: `Definition 5.1`, `Remark 5.1`,
`Definition 5.2`, `Remark 5.2`) of Feida Jiang and Haokun Sui, *Near Field Refraction Problem
With Loss of Energy in Negative Refractive Index Material*, `arXiv:2603.10483v1`, across both
regimes $\kappa < -1$ and $-1 < \kappa < 0$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_10483.limsup_refractorMeasureValLtNegOne_le`,
  `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne_le_liminf`,
  `Papers.arxiv_2603_10483.limsup_refractorMeasureValGtNegOne_le`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne_le_liminf`: compact-set upper
  semicontinuity (`(4.15)`) and relative-open-set lower semicontinuity of $G_{\mathcal{R}_k}$.
* `Papers.arxiv_2603_10483.refractorMeasureLtNegOne`,
  `Papers.arxiv_2603_10483.refractorMeasureGtNegOne`,
  `Papers.arxiv_2603_10483.isFiniteMeasure_refractorMeasureLtNegOne`,
  `Papers.arxiv_2603_10483.isFiniteMeasure_refractorMeasureGtNegOne`,
  `Papers.arxiv_2603_10483.refractorMeasureLtNegOne_toReal_eq`,
  `Papers.arxiv_2603_10483.refractorMeasureGtNegOne_toReal_eq`: finite Borel measure realization
  of $G_{\mathcal{R}}$ (`Remark 5.1`).
* `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne_nonneg`,
  `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne_mono`,
  `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne_congr_ae`,
  `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne_biUnion_finset`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne_nonneg`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne_mono`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne_congr_ae`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne_biUnion_finset`,
  `Papers.arxiv_2603_10483.weakSolution_total_energy_bounds_lt_neg_one`,
  `Papers.arxiv_2603_10483.weakSolution_total_energy_bounds_gt_neg_one`: nonnegativity,
  monotonicity, `=ᵐ`-invariance, finite disjoint additivity, and weak-solution energy balance
  (`Remark 5.2`).

## Source correspondence

* `(4.15)`, `Theorem 4.1`: `limsup_refractorMeasureValLtNegOne_le`,
  `refractorMeasureValLtNegOne_le_liminf`, `limsup_refractorMeasureValGtNegOne_le`,
  `refractorMeasureValGtNegOne_le_liminf`.
* `Definition 5.1`, `Remark 5.1`, `Definition 5.2`, `Remark 5.2`:
  `refractorMeasureLtNegOne`, `refractorMeasureGtNegOne`,
  `isFiniteMeasure_refractorMeasureLtNegOne`, `isFiniteMeasure_refractorMeasureGtNegOne`,
  `refractorMeasureLtNegOne_toReal_eq`, `refractorMeasureGtNegOne_toReal_eq`,
  `refractorMeasureValLtNegOne_biUnion_finset`, `refractorMeasureValGtNegOne_biUnion_finset`,
  `weakSolution_total_energy_bounds_lt_neg_one`, `weakSolution_total_energy_bounds_gt_neg_one`.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Abstract `lintegral` semicontinuity helpers -/

private lemma limsup_lintegral_le_of_aemeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : ℕ → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hφ : ∀ k, AEMeasurable (φ k) μ) (hbdd : ∀ k, φ k ≤ᵐ[μ] g) (hfin : ∫⁻ a, g a ∂μ ≠ ⊤) :
    limsup (fun k ↦ ∫⁻ a, φ k a ∂μ) atTop ≤ ∫⁻ a, limsup (fun k ↦ φ k a) atTop ∂μ := by
  let ψ : ℕ → α → ℝ≥0∞ := fun k ↦ (hφ k).mk (φ k)
  have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦ (hφ k).measurable_mk
  have hψ_ae : ∀ k, φ k =ᵐ[μ] ψ k := fun k ↦ (hφ k).ae_eq_mk
  have hψ_bdd : ∀ k, ψ k ≤ᵐ[μ] g := fun k ↦ (hψ_ae k).symm.trans_le (hbdd k)
  have h_int_eq : (fun k ↦ ∫⁻ a, φ k a ∂μ) = fun k ↦ ∫⁻ a, ψ k a ∂μ :=
    funext fun k ↦ lintegral_congr_ae (hψ_ae k)
  have hall_ae : ∀ᵐ a ∂μ, ∀ k, φ k a = ψ k a := ae_all_iff.mpr hψ_ae
  have hls_ae : (fun a ↦ limsup (fun k ↦ ψ k a) atTop) =ᵐ[μ]
      fun a ↦ limsup (fun k ↦ φ k a) atTop :=
    hall_ae.mono fun a ha ↦ by simp_rw [ha]
  rw [h_int_eq, ← lintegral_congr_ae hls_ae]
  exact limsup_lintegral_le g hψ_meas hψ_bdd hfin

private lemma limsup_real_le_of_ennreal {u : ℕ → ℝ} {u₀ M : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_ub : ∀ k, u k ≤ M) (hu₀_nn : 0 ≤ u₀)
    (hle : limsup (fun k ↦ ENNReal.ofReal (u k)) atTop ≤ ENNReal.ofReal u₀) :
    limsup u atTop ≤ u₀ := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hu_nn⟩).isCoboundedUnder_le
  have hbdd_enn : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ENNReal.ofReal (u k)) :=
    isBoundedUnder_of ⟨ENNReal.ofReal M, fun k ↦ ENNReal.ofReal_le_ofReal (hu_ub k)⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hpos : limsup u atTop ≤ u₀
  · linarith
  · push Not at hpos
    set δ := min (ε / 2) ((limsup u atTop - u₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hlt_ls : limsup u atTop - δ < limsup u atTop := sub_lt_self _ hδ_pos
    have hfreq := frequently_lt_of_lt_limsup hcob hlt_ls
    have hfreq_enn : ∃ᶠ k in atTop, ENNReal.ofReal (limsup u atTop - δ) ≤ ENNReal.ofReal (u k) :=
      hfreq.mono fun k hk ↦ ENNReal.ofReal_le_ofReal hk.le
    have hle_enn : ENNReal.ofReal (limsup u atTop - δ) ≤ ENNReal.ofReal u₀ :=
      (le_limsup_of_frequently_le hfreq_enn hbdd_enn).trans hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff hu₀_nn).mp hle_enn
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith

private lemma le_liminf_real_of_ennreal {u : ℕ → ℝ} {u₀ M : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_ub : ∀ k, u k ≤ M)
    (hle : ENNReal.ofReal u₀ ≤ liminf (fun k ↦ ENNReal.ofReal (u k)) atTop) :
    u₀ ≤ liminf u atTop := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu_nn⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop u :=
    (isBoundedUnder_of (r := (· ≤ ·)) ⟨M, hu_ub⟩).isCoboundedUnder_ge
  have hbdd_enn : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ENNReal.ofReal (u k)) :=
    isBoundedUnder_of ⟨0, fun _ ↦ zero_le⟩
  have hli_nn : 0 ≤ liminf u atTop := le_liminf_of_le hcob (Eventually.of_forall hu_nn)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : liminf u atTop < liminf u atTop + ε / 2 := by linarith
  have hfreq := frequently_lt_of_liminf_lt hcob hlt
  have hfreq_enn : ∃ᶠ k in atTop, ENNReal.ofReal (u k) ≤ ENNReal.ofReal (liminf u atTop + ε / 2) :=
    hfreq.mono fun k hk ↦ ENNReal.ofReal_le_ofReal hk.le
  have hle_enn : ENNReal.ofReal u₀ ≤ ENNReal.ofReal (liminf u atTop + ε / 2) :=
    hle.trans (liminf_le_of_frequently_le hfreq_enn hbdd_enn)
  by_cases hu₀ : u₀ ≤ 0
  · linarith
  · push Not at hu₀
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle_enn
    linarith

private lemma setIntegral_transmission_eq_lintegral {n : ℕ}
    {Ω T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f t : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (ht_asm : AEStronglyMeasurable t
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht_ae : ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)), 0 ≤ t x ∧ t x ≤ 1)
    (hT_sub : T ⊆ closure Ω)
    (hT_nm : NullMeasurableSet T
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let μ_cl := μ_sph.restrict (closure Ω)
    0 ≤ ∫ x in T, f x * t x ∂μ_sph ∧
      ∫ x in T, f x * t x ∂μ_sph ≤ ∫ x in closure Ω, f x ∂μ_sph ∧
      ENNReal.ofReal (∫ x in T, f x * t x ∂μ_sph) =
        ∫⁻ x, T.indicator (fun y ↦ ENNReal.ofReal (f y * t y)) x ∂μ_cl := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  have hf_ae_nn : ∀ᵐ x ∂μ_cl, 0 ≤ f x :=
    (ae_restrict_mem isClosed_closure.measurableSet).mono hf_nn
  have hft_asm_cl : AEStronglyMeasurable (fun x ↦ f x * t x) μ_cl :=
    hf_int.aestronglyMeasurable.mul ht_asm
  have hft_asm_T : AEStronglyMeasurable (fun x ↦ f x * t x) (μ_sph.restrict T) :=
    hft_asm_cl.mono_set hT_sub
  have hft_bounds_cl : ∀ᵐ x ∂μ_cl, 0 ≤ f x * t x ∧ f x * t x ≤ f x :=
    (hf_ae_nn.and ht_ae).mono fun x ⟨hfx, htx0, htx1⟩ ↦
      ⟨mul_nonneg hfx htx0, mul_le_of_le_one_right hfx htx1⟩
  have hft_nn_T : 0 ≤ᵐ[μ_sph.restrict T] fun x ↦ f x * t x :=
    ae_mono (Measure.restrict_mono hT_sub le_rfl) (hft_bounds_cl.mono fun _ h ↦ h.1)
  have hT_nm_cl : NullMeasurableSet T μ_cl :=
    hT_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hl_ind : ∫⁻ x in T, ENNReal.ofReal (f x * t x) ∂μ_sph =
      ∫⁻ x, T.indicator (fun y ↦ ENNReal.ofReal (f y * t y)) x ∂μ_cl := by
    rw [setLIntegral_indicator₀ _ hT_nm_cl, inter_eq_self_of_subset_left hT_sub]
  have hl_le : ∫⁻ x in T, ENNReal.ofReal (f x * t x) ∂μ_sph ≤
      ∫⁻ x in closure Ω, ENNReal.ofReal (f x) ∂μ_sph := by
    rw [hl_ind]
    refine lintegral_mono_ae (hft_bounds_cl.mono fun x ⟨_, hle⟩ ↦ ?_)
    by_cases hxT : x ∈ T
    · simp only [hxT, indicator_of_mem]
      exact ENNReal.ofReal_le_ofReal hle
    · simp [hxT]
  have hf_lint_lt : ∫⁻ x in closure Ω, ENNReal.ofReal (f x) ∂μ_sph < ⊤ :=
    hf_int.lintegral_lt_top
  have hl_ne_top : (∫⁻ x in T, ENNReal.ofReal (f x * t x) ∂μ_sph) ≠ ⊤ :=
    (hl_le.trans_lt hf_lint_lt).ne
  have hint_eq : ∫ x in T, f x * t x ∂μ_sph =
      (∫⁻ x in T, ENNReal.ofReal (f x * t x) ∂μ_sph).toReal :=
    integral_eq_lintegral_of_nonneg_ae hft_nn_T hft_asm_T
  have hf_eq : ∫ x in closure Ω, f x ∂μ_sph =
      (∫⁻ x in closure Ω, ENNReal.ofReal (f x) ∂μ_sph).toReal :=
    integral_eq_lintegral_of_nonneg_ae hf_ae_nn hf_int.aestronglyMeasurable
  refine ⟨by rw [hint_eq]; exact ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [hint_eq, hf_eq]
    exact ENNReal.toReal_mono hf_lint_lt.ne hl_le
  · rw [hint_eq, ENNReal.ofReal_toReal hl_ne_top, hl_ind]

private lemma limsup_setIntegral_transmission_le {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {F : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {F₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {t : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {t₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (ht_asm : ∀ k, AEStronglyMeasurable (t k)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht₀_asm : AEStronglyMeasurable t₀
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht_ae : ∀ k, ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      0 ≤ t k x ∧ t k x ≤ 1)
    (ht₀_ae : ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      0 ≤ t₀ x ∧ t₀ x ≤ 1)
    (hF_sub : ∀ k, F k ⊆ closure Ω) (hF₀_sub : F₀ ⊆ closure Ω)
    (hF_nm : ∀ k, NullMeasurableSet (F k)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hF₀_nm : NullMeasurableSet F₀
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (ht_lim_ae : ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      Tendsto (fun k ↦ t k x) atTop (𝓝 (t₀ x)))
    (hls_sub : limsup F atTop ⊆ F₀) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    limsup (fun k ↦ ∫ x in F k, f x * t k x ∂μ_sph) atTop ≤
      ∫ x in F₀, f x * t₀ x ∂μ_sph := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  have hu_k : ∀ k, _ := fun k ↦ setIntegral_transmission_eq_lintegral hf_int hf_nn (ht_asm k)
    (ht_ae k) (hF_sub k) (hF_nm k)
  obtain ⟨hu₀_nn, -, hu₀_eq⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn ht₀_asm
    ht₀_ae hF₀_sub hF₀_nm
  let φ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun k x ↦ (F k).indicator (fun y ↦ ENNReal.ofReal (f y * t k y)) x
  let φ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun x ↦ F₀.indicator (fun y ↦ ENNReal.ofReal (f y * t₀ y)) x
  have hφ_aem : ∀ k, AEMeasurable (φ k) μ_cl := fun k ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hf_int.aestronglyMeasurable.mul (ht_asm k)).aemeasurable).indicator₀
      ((hF_nm k).mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have hφ_bdd : ∀ k, φ k ≤ᵐ[μ_cl] fun x ↦ ENNReal.ofReal (f x) := fun k ↦ by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, ht_ae k] with x hx ⟨_, htx1⟩
    by_cases hxF : x ∈ F k
    · simp only [φ, hxF, indicator_of_mem]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hf_nn x hx) htx1)
    · simp [φ, hxF]
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ_cl) ≠ ⊤ := hf_int.lintegral_lt_top.ne
  have hpt : ∀ᵐ x ∂μ_cl, limsup (fun k ↦ φ k x) atTop ≤ φ₀ x := by
    filter_upwards [ht_lim_ae] with x hx_lim
    by_cases hxF₀ : x ∈ F₀
    · simp only [φ₀, hxF₀, indicator_of_mem]
      have hval_lim : Tendsto (fun k ↦ ENNReal.ofReal (f x * t k x)) atTop
          (𝓝 (ENNReal.ofReal (f x * t₀ x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hx_lim)
      rw [← hval_lim.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun k ↦ by
        by_cases hxF : x ∈ F k <;> simp [φ, hxF])
    · have hnot_ls : x ∉ limsup F atTop := fun h ↦ hxF₀ (hls_sub h)
      rw [Filter.mem_limsup_iff_frequently_mem] at hnot_ls
      have hev : ∀ᶠ k in atTop, x ∉ F k := Filter.not_frequently.mp hnot_ls
      have hφ0 : (fun k ↦ φ k x) =ᶠ[atTop] fun _ ↦ 0 := hev.mono fun k hk ↦ by simp [φ, hk]
      rw [limsup_congr hφ0, limsup_const]
      exact zero_le
  have h_enn : limsup (fun k ↦ ENNReal.ofReal (∫ x in F k, f x * t k x ∂μ_sph)) atTop ≤
      ENNReal.ofReal (∫ x in F₀, f x * t₀ x ∂μ_sph) := by
    have h_rew : (fun k ↦ ENNReal.ofReal (∫ x in F k, f x * t k x ∂μ_sph)) =
        fun k ↦ ∫⁻ x, φ k x ∂μ_cl := funext fun k ↦ (hu_k k).2.2
    rw [h_rew, hu₀_eq]
    exact (limsup_lintegral_le_of_aemeasurable hφ_aem hφ_bdd hfin).trans (lintegral_mono_ae hpt)
  exact limsup_real_le_of_ennreal (fun k ↦ (hu_k k).1) (fun k ↦ (hu_k k).2.1) hu₀_nn h_enn

private lemma setIntegral_transmission_le_liminf {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {F : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {F₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {t : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {t₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (ht_asm : ∀ k, AEStronglyMeasurable (t k)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht₀_asm : AEStronglyMeasurable t₀
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht_ae : ∀ k, ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      0 ≤ t k x ∧ t k x ≤ 1)
    (ht₀_ae : ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      0 ≤ t₀ x ∧ t₀ x ≤ 1)
    (hF_sub : ∀ k, F k ⊆ closure Ω) (hF₀_sub : F₀ ⊆ closure Ω)
    (hF_nm : ∀ k, NullMeasurableSet (F k)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hF₀_nm : NullMeasurableSet F₀
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (ht_lim_ae : ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      Tendsto (fun k ↦ t k x) atTop (𝓝 (t₀ x)))
    (hli_ae : ∀ᵐ x ∂((MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)),
      x ∈ F₀ → x ∈ liminf F atTop) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ∫ x in F₀, f x * t₀ x ∂μ_sph ≤
      liminf (fun k ↦ ∫ x in F k, f x * t k x ∂μ_sph) atTop := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  have hu_k : ∀ k, _ := fun k ↦ setIntegral_transmission_eq_lintegral hf_int hf_nn (ht_asm k)
    (ht_ae k) (hF_sub k) (hF_nm k)
  obtain ⟨-, -, hu₀_eq⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn ht₀_asm
    ht₀_ae hF₀_sub hF₀_nm
  let φ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun k x ↦ (F k).indicator (fun y ↦ ENNReal.ofReal (f y * t k y)) x
  let φ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun x ↦ F₀.indicator (fun y ↦ ENNReal.ofReal (f y * t₀ y)) x
  have hφ_aem : ∀ k, AEMeasurable (φ k) μ_cl := fun k ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hf_int.aestronglyMeasurable.mul (ht_asm k)).aemeasurable).indicator₀
      ((hF_nm k).mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have hpt : ∀ᵐ x ∂μ_cl, φ₀ x ≤ liminf (fun k ↦ φ k x) atTop := by
    filter_upwards [ht_lim_ae, hli_ae] with x hx_lim hx_li
    by_cases hxF₀ : x ∈ F₀
    · simp only [φ₀, hxF₀, indicator_of_mem]
      have hev : ∀ᶠ k in atTop, x ∈ F k := Filter.mem_liminf_iff_eventually_mem.mp (hx_li hxF₀)
      have hφ_ev : (fun k ↦ φ k x) =ᶠ[atTop] fun k ↦ ENNReal.ofReal (f x * t k x) :=
        hev.mono fun k hk ↦ by simp [φ, hk]
      have hval_lim : Tendsto (fun k ↦ ENNReal.ofReal (f x * t k x)) atTop
          (𝓝 (ENNReal.ofReal (f x * t₀ x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hx_lim)
      rw [liminf_congr hφ_ev, hval_lim.liminf_eq]
    · simp [φ₀, hxF₀]
  have h_enn : ENNReal.ofReal (∫ x in F₀, f x * t₀ x ∂μ_sph) ≤
      liminf (fun k ↦ ENNReal.ofReal (∫ x in F k, f x * t k x ∂μ_sph)) atTop := by
    have h_rew : (fun k ↦ ENNReal.ofReal (∫ x in F k, f x * t k x ∂μ_sph)) =
        fun k ↦ ∫⁻ x, φ k x ∂μ_cl := funext fun k ↦ (hu_k k).2.2
    rw [h_rew, hu₀_eq]
    exact (lintegral_mono_ae hpt).trans (lintegral_liminf_le' hφ_aem)
  exact le_liminf_real_of_ennreal (fun k ↦ (hu_k k).1) (fun k ↦ (hu_k k).2.1) h_enn

/-! ### Section 2: Integral semicontinuity (`(4.15)`, `Theorem 4.1`) -/

private lemma refractorTransmission_ae_bounds_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)),
      0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
        refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  obtain ⟨ε, -, -, -, hC_lt, hb⟩ := exists_refractor_fresnel_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA
  have hnull := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  obtain ⟨hlb, hub⟩ := hb x ⟨hx₁, hx₂⟩
  exact ⟨by linarith, hub⟩

private lemma refractorTransmission_ae_bounds_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)),
      0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
        refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  obtain ⟨ε, -, -, -, hC_lt, hb⟩ := exists_refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
  have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  obtain ⟨hlb, hub⟩ := hb x ⟨hx₁, hx₂⟩
  exact ⟨by linarith, hub⟩

private lemma refractorTransmission_ae_tendsto_lt_neg_one {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hρ₀ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ₀)
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)),
      Tendsto (fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) x) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ x)) := by
  set E_all := refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k)
  have hE_null : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere E_all = 0 :=
    measure_union_null (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ₀)
      (measure_iUnion_null fun k ↦ measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm (hρ k))
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hE_null)] with x hx₁ hx₂
  exact (tendsto_refractorTransmission_of_lt_neg_one hadm hρ hC₁_pos hρ_lb hlim hz₁ hz₂
    ⟨hx₁, hx₂⟩).2.2

private lemma refractorTransmission_ae_tendsto_gt_neg_one {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hρ₀ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ₀)
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)),
      Tendsto (fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) x) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ x)) := by
  set E_all := refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k)
  have hE_null : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere E_all = 0 :=
    measure_union_null (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ₀)
      (measure_iUnion_null fun k ↦ measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm (hρ k))
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hE_null)] with x hx₁ hx₂
  exact (tendsto_refractorTransmission_of_gt_neg_one hadm hρ hC₂_pos hρ_lb hlim hz₁ hz₂
    ⟨hx₁, hx₂⟩).2.2

/-- Theorem 4.1(d) (`(4.15)`, `Theorem 4.1`) for $\kappa < -1$: upper semicontinuity
$\limsup_{k \to \infty} G_{\mathcal{R}_k}(K) \le G_{\mathcal{R}_0}(K)$ on any compact set
$K \subseteq \overline{D}$. -/
theorem limsup_refractorMeasureValLtNegOne_le {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D) :
    limsup (fun k ↦ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) K) atTop ≤
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ K := by
  have hρ₀ := (isNearFieldRefractorLtNegOne_of_tendsto hadm hρ hC₁_pos hρ_lb hlim).1
  simp_rw [refractorMeasureValLtNegOne_def]
  exact limsup_setIntegral_transmission_le hf_int hf_nn
    (fun k ↦ (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm (hρ k) hz₁ hz₂).1)
    (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ₀ hz₁ hz₂).1
    (fun k ↦ refractorTransmission_ae_bounds_lt_neg_one hadm (hρ k) hz₁ hz₂ hA)
    (refractorTransmission_ae_bounds_lt_neg_one hadm hρ₀ hz₁ hz₂ hA)
    (fun _ _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1)
    (fun _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1)
    (fun k ↦ (isClosed_traceMapLtNegOne_of_isCompact hadm (hρ k) hK).nullMeasurableSet)
    (isClosed_traceMapLtNegOne_of_isCompact hadm hρ₀ hK).nullMeasurableSet
    (refractorTransmission_ae_tendsto_lt_neg_one hadm hρ hρ₀ hC₁_pos hρ_lb hlim hz₁ hz₂)
    (limsup_traceMapLtNegOne_subset hadm hρ hC₁_pos hρ_lb hlim hK hK_sub)

/-- Lower semicontinuity $G_{\mathcal{R}_0}(G) \le \liminf_{k \to \infty} G_{\mathcal{R}_k}(G)$ for
$\kappa < -1$ whenever `IsClosed (closure D \ G)`. -/
theorem refractorMeasureValLtNegOne_le_liminf {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hG : IsClosed (closure D \ G)) :
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ G ≤
      liminf (fun k ↦ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) G) atTop := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  have hρ₀ := (isNearFieldRefractorLtNegOne_of_tendsto hadm hρ hC₁_pos hρ_lb hlim).1
  have hG_inter_meas : MeasurableSet (G ∩ closure D) := by
    have heq : G ∩ closure D = closure D \ (closure D \ G) := by ext y; simp; tauto
    rw [heq]
    exact isClosed_closure.measurableSet.diff hG.measurableSet
  have hnm_trace : ∀ ρ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ' →
      NullMeasurableSet (traceMapLtNegOne κ Ω D ρ' G) μ_sph := fun ρ' hρ' ↦ by
    rw [← traceMapLtNegOne_inter_closure_eq]
    exact nullMeasurableSet_traceMapLtNegOne_of_measurableSet hadm hρ' hG_inter_meas
  have hli_ae : ∀ᵐ x ∂μ_cl, x ∈ traceMapLtNegOne κ Ω D ρ₀ G →
      x ∈ liminf (fun k ↦ traceMapLtNegOne κ Ω D (ρ k) G) atTop := by
    have hnull₀ := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ₀
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull₀)] with
      x hx_nsing hxG
    exact (traceMapLtNegOne_subset_liminf_union_singularSet hadm hρ hC₁_pos hρ_lb hlim hG
      hxG).resolve_right hx_nsing
  simp_rw [refractorMeasureValLtNegOne_def]
  exact setIntegral_transmission_le_liminf hf_int hf_nn
    (fun k ↦ (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm (hρ k) hz₁ hz₂).1)
    (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ₀ hz₁ hz₂).1
    (fun k ↦ refractorTransmission_ae_bounds_lt_neg_one hadm (hρ k) hz₁ hz₂ hA)
    (refractorTransmission_ae_bounds_lt_neg_one hadm hρ₀ hz₁ hz₂ hA)
    (fun _ _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1)
    (fun _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1)
    (fun k ↦ hnm_trace (ρ k) (hρ k)) (hnm_trace ρ₀ hρ₀)
    (refractorTransmission_ae_tendsto_lt_neg_one hadm hρ hρ₀ hC₁_pos hρ_lb hlim hz₁ hz₂) hli_ae

/-- Theorem 4.1(d) (`(4.15)`, `Theorem 4.1`) for $-1 < \kappa < 0$: upper semicontinuity
$\limsup_{k \to \infty} G_{\mathcal{R}_k}(K) \le G_{\mathcal{R}_0}(K)$ on any compact set
$K \subseteq \overline{D}$. -/
theorem limsup_refractorMeasureValGtNegOne_le {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D) :
    limsup (fun k ↦ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) K) atTop ≤
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ K := by
  have hρ₀ := (isNearFieldRefractorGtNegOne_of_tendsto hadm hρ hC₂_pos hρ_lb hlim).1
  simp_rw [refractorMeasureValGtNegOne_def]
  exact limsup_setIntegral_transmission_le hf_int hf_nn
    (fun k ↦ (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm (hρ k) hz₁ hz₂).1)
    (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ₀ hz₁ hz₂).1
    (fun k ↦ refractorTransmission_ae_bounds_gt_neg_one hadm (hρ k) hz₁ hz₂ hA)
    (refractorTransmission_ae_bounds_gt_neg_one hadm hρ₀ hz₁ hz₂ hA)
    (fun _ _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1)
    (fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1)
    (fun k ↦ (isClosed_traceMapGtNegOne_of_isCompact hadm (hρ k) hK).nullMeasurableSet)
    (isClosed_traceMapGtNegOne_of_isCompact hadm hρ₀ hK).nullMeasurableSet
    (refractorTransmission_ae_tendsto_gt_neg_one hadm hρ hρ₀ hC₂_pos hρ_lb hlim hz₁ hz₂)
    (limsup_traceMapGtNegOne_subset hadm hρ hC₂_pos hρ_lb hlim hK hK_sub)

/-- Lower semicontinuity $G_{\mathcal{R}_0}(G) \le \liminf_{k \to \infty} G_{\mathcal{R}_k}(G)$ for
$-1 < \kappa < 0$ whenever `IsClosed (closure D \ G)`. -/
theorem refractorMeasureValGtNegOne_le_liminf {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D G : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hG : IsClosed (closure D \ G)) :
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ G ≤
      liminf (fun k ↦ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) G) atTop := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  have hρ₀ := (isNearFieldRefractorGtNegOne_of_tendsto hadm hρ hC₂_pos hρ_lb hlim).1
  have hG_inter_meas : MeasurableSet (G ∩ closure D) := by
    have heq : G ∩ closure D = closure D \ (closure D \ G) := by ext y; simp; tauto
    rw [heq]
    exact isClosed_closure.measurableSet.diff hG.measurableSet
  have hnm_trace : ∀ ρ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ' →
      NullMeasurableSet (traceMapGtNegOne κ Ω D ρ' G) μ_sph := fun ρ' hρ' ↦ by
    rw [← traceMapGtNegOne_inter_closure_eq]
    exact nullMeasurableSet_traceMapGtNegOne_of_measurableSet hadm hρ' hG_inter_meas
  have hli_ae : ∀ᵐ x ∂μ_cl, x ∈ traceMapGtNegOne κ Ω D ρ₀ G →
      x ∈ liminf (fun k ↦ traceMapGtNegOne κ Ω D (ρ k) G) atTop := by
    have hnull₀ := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ₀
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull₀)] with
      x hx_nsing hxG
    exact (traceMapGtNegOne_subset_liminf_union_singularSet hadm hρ hC₂_pos hρ_lb hlim hG
      hxG).resolve_right hx_nsing
  simp_rw [refractorMeasureValGtNegOne_def]
  exact setIntegral_transmission_le_liminf hf_int hf_nn
    (fun k ↦ (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm (hρ k) hz₁ hz₂).1)
    (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ₀ hz₁ hz₂).1
    (fun k ↦ refractorTransmission_ae_bounds_gt_neg_one hadm (hρ k) hz₁ hz₂ hA)
    (refractorTransmission_ae_bounds_gt_neg_one hadm hρ₀ hz₁ hz₂ hA)
    (fun _ _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1)
    (fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1)
    (fun k ↦ hnm_trace (ρ k) (hρ k)) (hnm_trace ρ₀ hρ₀)
    (refractorTransmission_ae_tendsto_gt_neg_one hadm hρ hρ₀ hC₂_pos hρ_lb hlim hz₁ hz₂) hli_ae

/-! ### Section 3: Finite Borel refractor measure (`Remark 5.1`) and weak-solution energy
balance (`Remark 5.2`) -/

private def tracePullbackMeasure {n : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞)
    (T : Set (EuclideanSpace ℝ (Fin n)) → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hT_empty : T ∅ = ∅)
    (hT_iUnion : ∀ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), T (⋃ i, F i) = ⋃ i, T (F i))
    (hT_nm : ∀ F, MeasurableSet F →
      NullMeasurableSet (T F) (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hT_disj : ∀ F₁ F₂, Disjoint F₁ F₂ →
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (T F₁ ∩ T F₂) = 0) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  let ν := ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).withDensity w
  Measure.ofMeasurable (fun F _ ↦ ν (T F))
    (by rw [hT_empty, measure_empty])
    (fun F hF hdisj ↦ by
      have hac := withDensity_absolutelyContinuous
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere w
      rw [hT_iUnion]
      refine measure_iUnion₀ ?_ (fun i ↦ (hT_nm (F i) (hF i)).mono_ac hac)
      intro i j hij
      exact hac (hT_disj (F i) (F j) (hdisj hij)))

/-- Remark 5.1 for $\kappa < -1$: genuine Borel `Measure` on $\mathbb{R}^n$
realizing the refractor measure $G_{\mathcal{R}}$ via `Measure.ofMeasurable`. -/
def refractorMeasureLtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (z₁ z₂ A_par A_perp : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  tracePullbackMeasure
    (fun x ↦ ENNReal.ofReal (f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x))
    (traceMapLtNegOne κ Ω D ρ)
    (traceMapLtNegOne_empty κ Ω D ρ)
    (traceMapLtNegOne_iUnion κ Ω D ρ)
    (fun _ hF ↦ nullMeasurableSet_traceMapLtNegOne_of_measurableSet hadm hρ hF)
    (fun _ _ hd ↦ measure_traceMapLtNegOne_inter_eq_zero_of_disjoint hadm hρ hd)

/-- Remark 5.1 for $-1 < \kappa < 0$: genuine Borel `Measure` on $\mathbb{R}^n$
realizing the refractor measure $G_{\mathcal{R}}$. -/
def refractorMeasureGtNegOne {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (z₁ z₂ A_par A_perp : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  tracePullbackMeasure
    (fun x ↦ ENNReal.ofReal (f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x))
    (traceMapGtNegOne κ Ω D ρ)
    (traceMapGtNegOne_empty κ Ω D ρ)
    (traceMapGtNegOne_iUnion κ Ω D ρ)
    (fun _ hF ↦ nullMeasurableSet_traceMapGtNegOne_of_measurableSet hadm hρ hF)
    (fun _ _ hd ↦ measure_traceMapGtNegOne_inter_eq_zero_of_disjoint hadm hρ hd)

/-- Remark 5.1 for $\kappa < -1$: `refractorMeasureLtNegOne` is a finite Borel
measure concentrated on $\overline{D}$. -/
theorem isFiniteMeasure_refractorMeasureLtNegOne {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    IsFiniteMeasure (refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f) ∧
      refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f (closure D)ᶜ = 0 := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set w := fun x ↦ ENNReal.ofReal (f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x)
  have ht_ae := refractorTransmission_ae_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA
  have h_univ : refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f univ < ⊤ := by
    rw [refractorMeasureLtNegOne, tracePullbackMeasure,
      Measure.ofMeasurable_apply _ MeasurableSet.univ]
    have huniv_nm := nullMeasurableSet_traceMapLtNegOne_of_measurableSet hadm hρ MeasurableSet.univ
    rw [withDensity_apply₀ w huniv_nm]
    have hsub : traceMapLtNegOne κ Ω D ρ univ ⊆ closure Ω :=
      fun _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1
    have hle : ∫⁻ x in traceMapLtNegOne κ Ω D ρ univ, w x ∂μ_sph ≤
        ∫⁻ x in closure Ω, ENNReal.ofReal (f x) ∂μ_sph := by
      refine (lintegral_mono_set hsub).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, ht_ae] with x hx ⟨_, htx1⟩
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hf_nn x hx) htx1)
    exact hle.trans_lt hf_int.lintegral_lt_top
  refine ⟨⟨h_univ⟩, ?_⟩
  rw [refractorMeasureLtNegOne, tracePullbackMeasure,
    Measure.ofMeasurable_apply _ isClosed_closure.measurableSet.compl]
  have hempty : traceMapLtNegOne κ Ω D ρ (closure D)ᶜ = ∅ := by
    rw [← traceMapLtNegOne_inter_closure_eq, compl_inter_self, traceMapLtNegOne_empty]
  rw [hempty, measure_empty]

/-- On every Borel set $F \subseteq \mathbb{R}^n$, `(refractorMeasureLtNegOne ... F).toReal` equals
`refractorMeasureValLtNegOne ... F`. -/
theorem refractorMeasureLtNegOne_toReal_eq {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hF : MeasurableSet F) :
    (refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f F).toReal =
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F := by
  have ht_ae := refractorTransmission_ae_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA
  have hnm := nullMeasurableSet_traceMapLtNegOne_of_measurableSet hadm hρ hF
  have hsub : traceMapLtNegOne κ Ω D ρ F ⊆ closure Ω :=
    fun _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1
  obtain ⟨hu_nn, -, hu_eq⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ hz₁ hz₂).1
    ht_ae hsub hnm
  rw [refractorMeasureLtNegOne, tracePullbackMeasure, Measure.ofMeasurable_apply _ hF,
    withDensity_apply₀ _ hnm,
    setLIntegral_indicator₀ _ (hnm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    inter_eq_self_of_subset_left hsub] at *
  rw [refractorMeasureValLtNegOne_def, ← hu_eq, ENNReal.toReal_ofReal hu_nn]

/-- Nonnegativity of `refractorMeasureValLtNegOne` when $0 \le f$ on $\overline{\Omega}$. -/
theorem refractorMeasureValLtNegOne_nonneg {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F := by
  rw [refractorMeasureValLtNegOne_def]
  have hsub : traceMapLtNegOne κ Ω D ρ F ⊆ closure Ω :=
    fun _ hx ↦ (mem_traceMapLtNegOne_iff.mp hx).1
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_restrict_mem isClosed_closure.measurableSet),
    ae_mono (Measure.restrict_mono hsub le_rfl)
      (refractorTransmission_ae_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA)] with x hx₁ hx₂
  exact mul_nonneg (hf_nn x hx₁) hx₂.1

/-- Monotonicity of `refractorMeasureValLtNegOne` on Borel sets $F_1 \subseteq F_2$. -/
theorem refractorMeasureValLtNegOne_mono {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) (hsub : F₁ ⊆ F₂) :
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₁ ≤
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₂ := by
  have : IsFiniteMeasure (refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f) :=
    (isFiniteMeasure_refractorMeasureLtNegOne hadm hρ hz₁ hz₂ hA hf_int hf_nn).1
  rw [← refractorMeasureLtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hF₁,
    ← refractorMeasureLtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hF₂]
  exact ENNReal.toReal_mono (measure_ne_top _ F₂) (measure_mono hsub)

/-- Congruence of `refractorMeasureValLtNegOne` when the traces of $F_1$ and $F_2$ agree almost
everywhere with respect to spherical measure. -/
theorem refractorMeasureValLtNegOne_congr_ae {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hae : traceMapLtNegOne κ Ω D ρ F₁ =ᵐ[(MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere] traceMapLtNegOne κ Ω D ρ F₂) :
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₁ =
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₂ := by
  rw [refractorMeasureValLtNegOne_def, refractorMeasureValLtNegOne_def, setIntegral_congr_set hae]

/-- Finite disjoint additivity of `refractorMeasureValLtNegOne` over any `Finset` of pairwise
disjoint Borel sets. -/
theorem refractorMeasureValLtNegOne_biUnion_finset {ι : Type*} {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (S : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF : ∀ i ∈ S, MeasurableSet (F i))
    (hdisj : (S : Set ι).PairwiseDisjoint F) :
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (⋃ i ∈ S, F i) =
      ∑ i ∈ S, refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (F i) := by
  have : IsFiniteMeasure (refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f) :=
    (isFiniteMeasure_refractorMeasureLtNegOne hadm hρ hz₁ hz₂ hA hf_int hf_nn).1
  set ν := refractorMeasureLtNegOne hadm hρ z₁ z₂ A_par A_perp f
  have hU_meas : MeasurableSet (⋃ i ∈ S, F i) := S.measurableSet_biUnion hF
  rw [← refractorMeasureLtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hU_meas,
    measure_biUnion_finset hdisj hF,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top ν (F i))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact refractorMeasureLtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn (hF i hi)

/-- Remark 5.1 for $-1 < \kappa < 0$: `refractorMeasureGtNegOne` is a finite
Borel measure concentrated on $\overline{D}$. -/
theorem isFiniteMeasure_refractorMeasureGtNegOne {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    IsFiniteMeasure (refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f) ∧
      refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f (closure D)ᶜ = 0 := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set w := fun x ↦ ENNReal.ofReal (f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x)
  have ht_ae := refractorTransmission_ae_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
  have h_univ : refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f univ < ⊤ := by
    rw [refractorMeasureGtNegOne, tracePullbackMeasure,
      Measure.ofMeasurable_apply _ MeasurableSet.univ]
    have huniv_nm := nullMeasurableSet_traceMapGtNegOne_of_measurableSet hadm hρ MeasurableSet.univ
    rw [withDensity_apply₀ w huniv_nm]
    have hsub : traceMapGtNegOne κ Ω D ρ univ ⊆ closure Ω :=
      fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1
    have hle : ∫⁻ x in traceMapGtNegOne κ Ω D ρ univ, w x ∂μ_sph ≤
        ∫⁻ x in closure Ω, ENNReal.ofReal (f x) ∂μ_sph := by
      refine (lintegral_mono_set hsub).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, ht_ae] with x hx ⟨_, htx1⟩
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hf_nn x hx) htx1)
    exact hle.trans_lt hf_int.lintegral_lt_top
  refine ⟨⟨h_univ⟩, ?_⟩
  rw [refractorMeasureGtNegOne, tracePullbackMeasure,
    Measure.ofMeasurable_apply _ isClosed_closure.measurableSet.compl]
  have hempty : traceMapGtNegOne κ Ω D ρ (closure D)ᶜ = ∅ := by
    rw [← traceMapGtNegOne_inter_closure_eq, compl_inter_self, traceMapGtNegOne_empty]
  rw [hempty, measure_empty]

/-- On every Borel set $F \subseteq \mathbb{R}^n$, `(refractorMeasureGtNegOne ... F).toReal` equals
`refractorMeasureValGtNegOne ... F`. -/
theorem refractorMeasureGtNegOne_toReal_eq {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hF : MeasurableSet F) :
    (refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f F).toReal =
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F := by
  have ht_ae := refractorTransmission_ae_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
  have hnm := nullMeasurableSet_traceMapGtNegOne_of_measurableSet hadm hρ hF
  have hsub : traceMapGtNegOne κ Ω D ρ F ⊆ closure Ω :=
    fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1
  obtain ⟨hu_nn, -, hu_eq⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂).1
    ht_ae hsub hnm
  rw [refractorMeasureGtNegOne, tracePullbackMeasure, Measure.ofMeasurable_apply _ hF,
    withDensity_apply₀ _ hnm,
    setLIntegral_indicator₀ _ (hnm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    inter_eq_self_of_subset_left hsub] at *
  rw [refractorMeasureValGtNegOne_def, ← hu_eq, ENNReal.toReal_ofReal hu_nn]

/-- Nonnegativity of `refractorMeasureValGtNegOne` when $0 \le f$ on $\overline{\Omega}$. -/
theorem refractorMeasureValGtNegOne_nonneg {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F := by
  rw [refractorMeasureValGtNegOne_def]
  have hsub : traceMapGtNegOne κ Ω D ρ F ⊆ closure Ω :=
    fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
    (ae_restrict_mem isClosed_closure.measurableSet),
    ae_mono (Measure.restrict_mono hsub le_rfl)
      (refractorTransmission_ae_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA)] with x hx₁ hx₂
  exact mul_nonneg (hf_nn x hx₁) hx₂.1

/-- Monotonicity of `refractorMeasureValGtNegOne` on Borel sets $F_1 \subseteq F_2$. -/
theorem refractorMeasureValGtNegOne_mono {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) (hsub : F₁ ⊆ F₂) :
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₁ ≤
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₂ := by
  have : IsFiniteMeasure (refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f) :=
    (isFiniteMeasure_refractorMeasureGtNegOne hadm hρ hz₁ hz₂ hA hf_int hf_nn).1
  rw [← refractorMeasureGtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hF₁,
    ← refractorMeasureGtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hF₂]
  exact ENNReal.toReal_mono (measure_ne_top _ F₂) (measure_mono hsub)

/-- Congruence of `refractorMeasureValGtNegOne` when the traces of $F_1$ and $F_2$ agree almost
everywhere with respect to spherical measure. -/
theorem refractorMeasureValGtNegOne_congr_ae {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hae : traceMapGtNegOne κ Ω D ρ F₁ =ᵐ[(MeasureTheory.volume :
      Measure (EuclideanSpace ℝ (Fin n))).toSphere] traceMapGtNegOne κ Ω D ρ F₂) :
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₁ =
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F₂ := by
  rw [refractorMeasureValGtNegOne_def, refractorMeasureValGtNegOne_def, setIntegral_congr_set hae]

/-- Finite disjoint additivity of `refractorMeasureValGtNegOne` over any `Finset` of pairwise
disjoint Borel sets. -/
theorem refractorMeasureValGtNegOne_biUnion_finset {ι : Type*} {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (S : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF : ∀ i ∈ S, MeasurableSet (F i))
    (hdisj : (S : Set ι).PairwiseDisjoint F) :
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (⋃ i ∈ S, F i) =
      ∑ i ∈ S, refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (F i) := by
  have : IsFiniteMeasure (refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f) :=
    (isFiniteMeasure_refractorMeasureGtNegOne hadm hρ hz₁ hz₂ hA hf_int hf_nn).1
  set ν := refractorMeasureGtNegOne hadm hρ z₁ z₂ A_par A_perp f
  have hU_meas : MeasurableSet (⋃ i ∈ S, F i) := S.measurableSet_biUnion hF
  rw [← refractorMeasureGtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn hU_meas,
    measure_biUnion_finset hdisj hF,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top ν (F i))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact refractorMeasureGtNegOne_toReal_eq hadm hρ hz₁ hz₂ hA hf_int hf_nn (hF i hi)

/-- Total mass identity and Remark 5.2 energy-loss bounds for weak solutions in
the regime $\kappa < -1$: $G_{\mathcal{R}}(\overline{D}) = \int_{\overline{\Omega}} f(x)
t_{\mathcal{R}}(x) \, dx$, and any weak solution satisfies
$\mu(\overline{D}) \le G_{\mathcal{R}}(\overline{D}) \le \int_{\overline{\Omega}} f(x) \, dx$. -/
theorem weakSolution_total_energy_bounds_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hsol : IsWeakSolutionLtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) =
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ∧
      (μ (closure D)).toReal ≤
        refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) ∧
      refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) ≤
        ∫ x in closure Ω, f x ∂μ_sph ∧
      μ (closure D) ≠ ⊤ := by
  rcases (isWeakSolutionLtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ).mp hsol with ⟨hρ, hge⟩
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hcl_eq : refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) =
      ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph := by
    rw [refractorMeasureValLtNegOne_def, traceMapLtNegOne_closure_eq hρ]
  have ht_ae := refractorTransmission_ae_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA
  obtain ⟨hnn, hub, -⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ hz₁ hz₂).1
    ht_ae Subset.rfl isClosed_closure.nullMeasurableSet
  have hcl_le := hge (closure D) Subset.rfl isClosed_closure.measurableSet
  exact ⟨hcl_eq, ENNReal.toReal_le_of_le_ofReal (hnn.trans_eq hcl_eq.symm) hcl_le, hcl_eq ▸ hub,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcl_le⟩

/-- Total mass identity and Remark 5.2 energy-loss bounds for weak solutions in
the regime $-1 < \kappa < 0$. -/
theorem weakSolution_total_energy_bounds_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hsol : IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) =
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ∧
      (μ (closure D)).toReal ≤
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) ∧
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) ≤
        ∫ x in closure Ω, f x ∂μ_sph ∧
      μ (closure D) ≠ ⊤ := by
  rcases (isWeakSolutionGtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ).mp hsol with ⟨hρ, hge⟩
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hcl_eq : refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ (closure D) =
      ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph := by
    rw [refractorMeasureValGtNegOne_def, traceMapGtNegOne_closure_eq hρ]
  have ht_ae := refractorTransmission_ae_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
  obtain ⟨hnn, hub, -⟩ := setIntegral_transmission_eq_lintegral hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂).1
    ht_ae Subset.rfl isClosed_closure.nullMeasurableSet
  have hcl_le := hge (closure D) Subset.rfl isClosed_closure.measurableSet
  exact ⟨hcl_eq, ENNReal.toReal_le_of_le_ofReal (hnn.trans_eq hcl_eq.symm) hcl_le, hcl_eq ▸ hub,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcl_le⟩

end

end Papers.arxiv_2603_10483
