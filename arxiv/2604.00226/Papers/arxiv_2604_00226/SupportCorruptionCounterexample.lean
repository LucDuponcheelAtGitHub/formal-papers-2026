module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.SupportCorruption

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.CorruptedPullback
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Section 5.3: Counterexample when `1 < κ` but `κ * ∫_{S_set} ρ dμ ≤ 1`

This module formalizes the hypothesis-sharpness counterexample for Theorem 5.4 in Section 5.3 of
Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`, lines 1844, 1864–1873).
Under the paper's standing hypotheses `ρ ∈ P` (`∫_Ξ ρ dμ = 1`) and `1 < κ`, if `ρ` carries mass
outside `S_set` so that `κ * ∫_{S_set} ρ dμ ≤ 1`, then no minimizer of
`smoothedSupportCorruptedRockafellian` need exist even when `Z_ad` is bounded and `g` is bounded
below.

## Main declarations

* `Papers.«arxiv-2604.00226».not_exists_minimizer_support_missing_kappa_integral`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.3, Theorem 5.4 (lines 1844, 1864–1873).
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Counterexample when `1 < κ` holds globally but `κ * ∫_{S_set} ρ dμ ≤ 1` -/

section SupportKappaIntegralCounterexample

private lemma disjoint_thirdOsc_span_id {μ : Measure ℝ} (hμ : μ = volume.restrict (Icc (0 : ℝ) 2))
    {e₂ : Lp ℝ 2 (μ.restrict (Icc (0 : ℝ) 1))}
    (he₂ : (e₂ : ℝ → ℝ) =ᵐ[μ.restrict (Icc (0 : ℝ) 1)]
      (Icc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ (1 : ℝ)) -
        (2 : ℝ) • (Ioc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ 1) +
        (Ioc (2 / 3 : ℝ) 1).indicator (fun _ ↦ 1))
    {idT : Lp ℝ 2 μ} (hidT : (idT : ℝ → ℝ) =ᵐ[μ] id) :
    Disjoint (LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ e₂).toLinearMap)
      (supportSpanSubmodule μ 2 (Icc (0 : ℝ) 1) idT 0) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro y ⟨⟨c, rfl⟩, hyS⟩
  rw [supportSpanSubmodule_def] at hyS
  obtain ⟨u, v, hy_eq⟩ := Submodule.mem_span_pair.mp hyS
  rw [Submodule.mem_bot, ← hy_eq, map_zero, smul_zero, add_zero]
  let S := Icc (0 : ℝ) 1
  let B₁ := Icc (0 : ℝ) (1 / 3)
  let B₂ := Ioc (1 / 3 : ℝ) (2 / 3)
  let B₃ := Ioc (2 / 3 : ℝ) 1
  have hce : (c • e₂ : Lp ℝ 2 (μ.restrict S)) = u • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT := by
    simpa [S, map_zero, smul_zero, add_zero] using hy_eq.symm
  have hae : (fun ξ ↦ c * (B₁.indicator (fun _ ↦ (1 : ℝ)) ξ -
      2 * B₂.indicator (fun _ ↦ 1) ξ + B₃.indicator (fun _ ↦ 1) ξ)) =ᵐ[μ.restrict S]
      fun ξ ↦ u * ξ := by
    filter_upwards [Lp.coeFn_smul c e₂, he₂,
      Lp.coeFn_smul u (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT),
      LpToLpRestrictCLM_coeFn ℝ S idT, ae_mono Measure.restrict_le_self hidT] with ξ e1 e2 e3 e4 e5
    have hL : (c • e₂ : Lp ℝ 2 (μ.restrict S)) ξ =
        c * (B₁.indicator (fun _ ↦ (1 : ℝ)) ξ - 2 * B₂.indicator (fun _ ↦ 1) ξ +
          B₃.indicator (fun _ ↦ 1) ξ) := by
      rw [e1, Pi.smul_apply, smul_eq_mul, e2]; rfl
    have hR : (u • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT : Lp ℝ 2 (μ.restrict S)) ξ = u * ξ := by
      rw [e3, Pi.smul_apply, smul_eq_mul, e4, e5, id_eq]
    rw [hce] at hL
    exact hL.symm.trans hR
  have h12 : Disjoint B₁ B₂ := Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by linarith [a.2, b.1]
  have h13 : Disjoint B₁ B₃ := Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by linarith [a.2, b.1]
  have h23 : Disjoint B₂ B₃ := Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by linarith [a.2, b.1]
  have hI1 : ∫ ξ in B₁, u * ξ ∂(μ.restrict S) = c * (1 / 3) := by
    rw [← setIntegral_congr_ae measurableSet_Icc (hae.mono fun _ h _ ↦ h)]
    have hconst : ∫ ξ in B₁, c * (B₁.indicator (fun _ ↦ (1 : ℝ)) ξ -
        2 * B₂.indicator (fun _ ↦ 1) ξ + B₃.indicator (fun _ ↦ 1) ξ) ∂(μ.restrict S) =
        ∫ _ in B₁, c ∂(μ.restrict S) :=
      setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ by
        simp [indicator_of_mem hξ, indicator_of_notMem (Set.disjoint_left.mp h12 hξ),
          indicator_of_notMem (Set.disjoint_left.mp h13 hξ)]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, hμ,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num; ring
  have hI3 : ∫ ξ in B₃, u * ξ ∂(μ.restrict S) = c * (1 / 3) := by
    rw [← setIntegral_congr_ae measurableSet_Ioc (hae.mono fun _ h _ ↦ h)]
    have hconst : ∫ ξ in B₃, c * (B₁.indicator (fun _ ↦ (1 : ℝ)) ξ -
        2 * B₂.indicator (fun _ ↦ 1) ξ + B₃.indicator (fun _ ↦ 1) ξ) ∂(μ.restrict S) =
        ∫ _ in B₃, c ∂(μ.restrict S) :=
      setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ by
        simp [indicator_of_notMem (Set.disjoint_right.mp h13 hξ),
          indicator_of_notMem (Set.disjoint_right.mp h23 hξ), indicator_of_mem hξ]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, hμ,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))),
      Real.volume_Ioc]
    norm_num; ring
  have hu0 : u = 0 := by
    have h1 : ∫ ξ in B₁, u * ξ ∂(μ.restrict S) = u * (1 / 18) := by
      rw [hμ, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
        Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
        integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num)]
      simp only [integral_id]; ring
    have h3 : ∫ ξ in B₃, u * ξ ∂(μ.restrict S) = u * (5 / 18) := by
      rw [hμ, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))),
        integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num)]
      simp only [integral_id]; ring
    linarith
  simp [hu0]

/-- Hypothesis-sharpness counterexample for Section 5.3 Theorem 5.4 (`Preprint.tex`, lines 1844,
1864–1873): on `μ = volume.restrict [0, 2]` with `S_set = [0, 1]`, `ρ = 1_{(1, 2]} ∈ P`
satisfies `∫_Ξ ρ dμ = 1` and `κ = 2 > 1`, `Z_ad = {0}` is bounded, `g ≥ 0`, `GrowthAssump g s`
holds, and `H_bT = norm`, yet `κ * ∫_{S_set} ρ dμ = 0 ≤ 1` allows `γ → -∞`, so no minimizer
exists without the localized condition `1 < κ * ∫_{S_set} ρ dμ`. -/
theorem not_exists_minimizer_support_missing_kappa_integral : (
    ∃ (μ : Measure ℝ) (S_set : Set ℝ) (hS : MeasurableSet S_set),
      μ S_set < ⊤ ∧
      ∃ (ρ idT η_ε : Lp ℝ 2 μ)
        (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set)),
        let S_η := supportSpanSubmodule μ 2 S_set idT η_ε
        let Tb_ε := enrichedRange hS ιWb S_η
        let Z_ad : Set ℝ := {0}
        let f₀ : ℝ → EReal := fun _ ↦ 0
        let g : ℝ → ℝ := fun _ ↦ 0
        let s : ℝ → ℝ → ℝ := fun _ _ ↦ 0
        let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖
        let κ : ℝ := 2
        1 < κ ∧ (idT : ℝ → ℝ) =ᵐ[μ] id ∧
        ρ ∈ probDensitySet μ 2 ∧ η_ε ∈ corruptionMapSubSet μ 2 S_set ∧
        IsCompactOperator ιWb ∧ Injective ιWb ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
        IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ IsBounded Z_ad ∧ Z_ad.Nonempty ∧
        SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
        (∃ c : ℝ, ∀ u : ℝ, c ≤ g u) ∧ GrowthAssump g s ∧
        SmoothingKernelAssump chenMangasarianKernel ∧ PenaltyAssump H_bT ∧
        κ * ∫ ξ in S_set, ρ ξ ∂μ ≤ 1 ∧
        ¬ ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
          ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp ℝ 2 μ),
            smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 κ 1
              f₀ g s ρ η_ε H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((zStar, γStar), tbStar) ≤
            smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 κ 1
              f₀ g s ρ η_ε H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((z, γ), tb)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 2)
  let S_set : Set ℝ := Icc (0 : ℝ) 1
  have hS : MeasurableSet S_set := measurableSet_Icc
  have hμ_univ : μ univ = 2 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  have hS_meas : μ S_set = 1 := by
    rw [Measure.restrict_apply hS, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc]; norm_num
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id 2 <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      simpa [Real.norm_eq_abs, abs_of_nonneg hξ.1] using hξ.2
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  let A₂ : Set ℝ := Ioc (1 : ℝ) 2
  have hρ_mem : MemLp (A₂.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  let ρ : Lp ℝ 2 μ := hρ_mem.toLp (A₂.indicator (fun _ ↦ (1 : ℝ)))
  have hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] A₂.indicator (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp hρ_mem
  let B₁ := Icc (0 : ℝ) (1 / 3)
  let B₂ := Ioc (1 / 3 : ℝ) (2 / 3)
  let B₃ := Ioc (2 / 3 : ℝ) 1
  let f_e₂ : ℝ → ℝ := B₁.indicator (fun _ ↦ 1) - (2 : ℝ) • B₂.indicator (fun _ ↦ 1) +
    B₃.indicator (fun _ ↦ 1)
  have hf_e₂_mem : MemLp f_e₂ 2 (μ.restrict S_set) := by
    have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 (by simp [hS_meas])
    refine MemLp.of_bound (((measurable_const.indicator measurableSet_Icc).sub
      ((measurable_const.indicator measurableSet_Ioc).const_smul 2)).add
      (measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable 4
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f_e₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, indicator_apply]
    by_cases h1 : ξ ∈ B₁ <;> by_cases h2 : ξ ∈ B₂ <;> by_cases h3 : ξ ∈ B₃ <;>
      simp [h1, h2, h3] <;> norm_num
  let e₂ : Lp ℝ 2 (μ.restrict S_set) := hf_e₂_mem.toLp f_e₂
  have he₂_ae : (e₂ : ℝ → ℝ) =ᵐ[μ.restrict S_set] f_e₂ := MemLp.coeFn_toLp hf_e₂_mem
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have hzero : f_e₂ =ᵐ[μ.restrict S_set] 0 := he₂_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
    have h12 : Disjoint B₁ B₂ := Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by linarith [a.2, b.1]
    have h13 : Disjoint B₁ B₃ := Set.disjoint_iff.mpr fun x ⟨a, b⟩ ↦ by linarith [a.2, b.1]
    have habs : ∀ᵐ ξ ∂((μ.restrict S_set).restrict B₁), False := by
      filter_upwards [ae_mono Measure.restrict_le_self hzero,
        ae_restrict_mem measurableSet_Icc] with ξ hξ0 hξB₁
      have h1 : f_e₂ ξ = 0 := hξ0
      dsimp only [f_e₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [indicator_of_mem hξB₁, indicator_of_notMem (Set.disjoint_left.mp h12 hξB₁),
        indicator_of_notMem (Set.disjoint_left.mp h13 hξB₁)] at h1
      norm_num at h1
    have h0' : (μ.restrict S_set) B₁ = 0 := by simpa using ae_iff.mp habs
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc] at h0'
    norm_num at h0'
  let ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set) := ContinuousLinearMap.toSpanSingleton ℝ e₂
  have hcomp : IsCompactOperator ιWb :=
    (isCompactOperator_iff_image_closedBall_subset_compact ιWb.toLinearMap zero_lt_one).mpr
      ⟨ιWb '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ιWb.continuous, subset_rfl⟩
  have hinj : Injective ιWb := fun c₁ c₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
    simpa [ιWb, ContinuousLinearMap.toSpanSingleton_apply, sub_smul] using
      sub_eq_zero.mpr h)).resolve_right he₂_ne)
  let S_η := supportSpanSubmodule μ 2 S_set idT 0
  refine ⟨μ, S_set, hS, hS_meas ▸ ENNReal.one_lt_top, ρ, idT, 0, ιWb, ?_⟩
  have hρ_P : ρ ∈ probDensitySet μ 2 := by
    refine mem_probDensitySet_iff.mpr ⟨hρ_ae.mono fun ξ h ↦ h ▸ indicator_nonneg
      (fun _ _ ↦ zero_le_one) ξ,
      (memLp_top_of_bound aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ ↦ by norm_num)).indicator measurableSet_Ioc.nullMeasurableSet
        |>.ae_eq hρ_ae.symm, (Lp.memLp ρ).integrable (by norm_num), ?_⟩
    rw [integral_congr_ae hρ_ae]
    change ∫ ξ in Icc (0 : ℝ) 2, A₂.indicator (fun _ ↦ (1 : ℝ)) ξ = 1
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; norm_num
  have hdisj_S : Disjoint S_set A₂ := Set.disjoint_iff.mpr fun ξ ⟨hx1, hx2⟩ ↦ by
    linarith [hx1.2, hx2.1]
  have hρ_restrict_zero : (ρ : ℝ → ℝ) =ᵐ[μ.restrict S_set] 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hρ_ae, ae_restrict_mem hS] with ξ hξ hxS
    rw [hξ, indicator_of_notMem (Set.disjoint_left.mp hdisj_S hxS), Pi.zero_apply]
  let s : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let g : ℝ → ℝ := fun _ ↦ 0
  refine ⟨by norm_num, MemLp.coeFn_toLp hid_mem, hρ_P,
    mem_corruptionMapSubSet_iff.mpr (ae_mono Measure.restrict_le_self (Lp.coeFn_zero ℝ 2 μ)),
    hcomp, hinj, disjoint_thirdOsc_span_id rfl he₂_ae (MemLp.coeFn_toLp hid_mem),
    isClosed_singleton, convex_singleton 0, isBounded_singleton, singleton_nonempty 0,
    ⟨fun _ ↦ measurable_const, fun _ _ ↦ tendsto_const_nhds⟩,
    ⟨TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩,
      TauCeti.isWeakSeqLowerSemicontinuous_const 0, TauCeti.isWeakSeqLowerSemicontinuous_const 0⟩,
    ⟨0, fun _ ↦ le_rfl⟩, ⟨⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩⟩,
    smoothingKernelAssump_chenMangasarian, penaltyAssump_norm, by
      simp only [integral_congr_ae hρ_restrict_zero, Pi.zero_apply, integral_zero, mul_zero]
      exact zero_le_one, ?_⟩
  rintro ⟨zStar, -, γStar, tbStar, -, hmin⟩
  set D_tb := (enrichedRange hS ιWb S_η : Set (Lp ℝ 2 μ))
  have hval : ∀ γ : ℝ, smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel
      1 2 1 f₀ g s ρ 0 (fun tb ↦ ‖tb‖) D_tb ((0, γ), 0) = (γ : EReal) := fun γ ↦ by
    rw [smoothedSupportCorruptedRockafellian_def,
      TauCeti.erealIndicator_of_mem (enrichedRange hS ιWb S_η).zero_mem, add_zero]
    have hae_zero : (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart chenMangasarianKernel 1 (g (s (((0 : Lp ℝ 2 μ) + 0) ξ) 0) - γ) * ρ ξ)) =ᵐ[
        μ.restrict S_set] fun _ ↦ 0 := hρ_restrict_zero.mono fun ξ hξ ↦ by simp [hξ]
    rw [lintegral_congr_ae hae_zero, lintegral_zero]; simp [f₀]
  let vStar := smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
    f₀ g s ρ 0 (fun tb ↦ ‖tb‖) D_tb ((zStar, γStar), tbStar)
  have hvStar_ne_bot : vStar ≠ ⊥ := by
    rw [show vStar = smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ 0 (fun tb ↦ ‖tb‖) D_tb ((zStar, γStar), tbStar) from rfl,
      smoothedSupportCorruptedRockafellian_def]
    exact EReal.add_ne_bot_iff.mpr ⟨ereal_add_ne_bot_gamma (ereal_ne_bot_add_nonneg
      (ereal_add_ne_bot_gamma (EReal.coe_ne_bot 0) (EReal.coe_ne_bot γStar))
      (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) (EReal.coe_ennreal_nonneg _)))
      (EReal.coe_ne_bot _), TauCeti.erealIndicator_ne_bot D_tb tbStar⟩
  have hle0 : vStar ≤ (0 : EReal) :=
    (hmin 0 (mem_singleton 0) 0 0).trans_eq (hval 0)
  lift vStar to ℝ using ⟨(hle0.trans_lt (EReal.coe_lt_top 0)).ne, hvStar_ne_bot⟩ with r hr
  have hle_neg := hmin 0 (mem_singleton 0) (r - 1) 0
  rw [show smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ 0 (fun tb ↦ ‖tb‖) D_tb ((zStar, γStar), tbStar) = (r : EReal) from hr.symm,
    hval (r - 1), EReal.coe_le_coe_iff] at hle_neg
  linarith

end SupportKappaIntegralCounterexample

end Papers.arxiv_2604_00226
