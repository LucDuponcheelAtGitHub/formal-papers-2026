module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Periodic Measure Extension and Distributional Representation for Lemma 2

This auxiliary module provides `periodic_sum_ibp_eq_of_weak_limit`, which constructs the
`π`-periodic locally finite extension `μ_per = ∑_{k ∈ ℤ} μ(· - k π)` of a finite Borel measure
`μ` on `[0, π)` obtained as a weak limit of `C²` `π`-periodic approximations `hm m + (hm m)''`,
and establishes the Schwartz-distribution identity `μ_per = h + h''` on compactly supported `C²`
test functions as well as the `π`-periodic `C²` test-function identity on `[0, π)`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_07404

private lemma hasDerivAt_deriv_of_contDiff2' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have h'c1 : ContDiff ℝ 1 (deriv f) := by
    rw [show deriv f = fun s ↦ fderiv ℝ f s 1 from
      funext fun s ↦ by rw [fderiv_apply_one_eq_deriv]]
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd := (h'c1.differentiable one_ne_zero t).hasDerivAt
  rwa [← iteratedDeriv_one (f := deriv f), ← iteratedDeriv_succ' (n := 1)] at hd

private lemma continuous_iteratedDeriv_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (iteratedDeriv 2 f) := by
  have : iteratedDeriv 2 f = deriv (deriv f) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [this, show deriv f = fun t ↦ fderiv ℝ f t 1 from
    funext fun t ↦ by rw [fderiv_apply_one_eq_deriv]]
  have h'c1 : ContDiff ℝ 1 (fun t ↦ fderiv ℝ f t 1) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [show deriv (fun t ↦ fderiv ℝ f t 1) = fun t ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t 1) t 1 from
    funext fun t ↦ by rw [fderiv_apply_one_eq_deriv]]
  exact (h'c1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Auxiliary periodic extension and Schwartz-distribution identification `μ_per = h + h''`
for `angular_representation_even_posHom`. -/
theorem periodic_sum_ibp_eq_of_weak_limit
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h Real.pi)
    {hm : ℕ → ℝ → ℝ} (hm_per : ∀ m, Function.Periodic (hm m) Real.pi)
    (hm_c2 : ∀ m, ContDiff ℝ 2 (hm m)) (hhm_tendsto : TendstoUniformly hm h atTop)
    {σ : ℕ → Measure ℝ}
    (hσ_integral : ∀ m (g : ℝ → ℝ), Continuous g →
      ∫ θ, g θ ∂(σ m) = ∫ θ in (0 : ℝ)..Real.pi, g θ * (hm m θ + iteratedDeriv 2 (hm m) θ))
    {μ ν₀ : Measure ℝ} [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ico 0 Real.pi)ᶜ = 0)
    (hμ_eq_ν₀ : ∀ g : BoundedContinuousFunction ℝ ℝ, g Real.pi = g 0 →
      ∫ θ, g θ ∂μ = ∫ θ, g θ ∂ν₀)
    {φs : ℕ → ℕ} (hφs_mono : StrictMono φs)
    (hweak : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k ↦ ∫ θ, g θ ∂(σ (φs k))) atTop (𝓝 (∫ θ, g θ ∂ν₀))) :
    let μ_per : Measure ℝ := Measure.sum fun k : ℤ ↦ μ.map (· + (k : ℝ) * Real.pi)
    IsLocallyFiniteMeasure μ_per ∧
    μ_per.map (· + Real.pi) = μ_per ∧
    μ_per.restrict (Set.Ico 0 Real.pi) = μ ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ θ, ψ θ ∂μ_per = ∫ θ, h θ * (ψ θ + iteratedDeriv 2 ψ θ)) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → Function.Periodic ψ Real.pi →
      ∫ θ, ψ θ ∂μ = ∫ θ in (0 : ℝ)..Real.pi, h θ * (ψ θ + iteratedDeriv 2 ψ θ)) := by
  dsimp only
  let K : Set ℝ := Set.Icc 0 Real.pi
  let μ_per : Measure ℝ := Measure.sum fun k : ℤ ↦ μ.map (· + (k : ℝ) * Real.pi)
  have hmap_null (k : ℤ) {s : Set ℝ} (hsm : MeasurableSet s)
      (hs : ∀ θ ∈ Set.Ico 0 Real.pi, θ + (k : ℝ) * Real.pi ∉ s) :
      (μ.map (· + (k : ℝ) * Real.pi)) s = 0 := by
    rw [Measure.map_apply (measurable_add_const _) hsm]
    refine measure_mono_null (s := (· + (k : ℝ) * Real.pi) ⁻¹' s) (t := (Set.Ico 0 Real.pi)ᶜ)
      (fun θ hθ hmem ↦ hs θ hmem hθ) hμ_supp
  have hμ_per_lf : IsLocallyFiniteMeasure μ_per := ⟨fun x ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|x| + 1) / Real.pi)
    let N : ℕ := max N₀ 1
    have hN_gt : |x| + 1 < (N : ℝ) * Real.pi := by
      have h1 : (|x| + 1) / Real.pi < N := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
      exact (div_lt_iff₀ Real.pi_pos).mp h1
    have hN_abs : |x| < (N : ℝ) * Real.pi - 1 := by linarith
    let S : Finset ℤ := Finset.Ico (-(N : ℤ)) N
    let U : Set ℝ := Set.Ioo (x - 1) (x + 1)
    refine ⟨U, Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    rw [Measure.sum_apply _ measurableSet_Ioo]
    have hvan : ∀ k : ℤ, k ∉ S → (μ.map (· + (k : ℝ) * Real.pi)) U = 0 := by
      intro k hk
      refine hmap_null k measurableSet_Ioo fun θ hθ hmem ↦ ?_
      simp only [S, Finset.mem_Ico, not_and, not_lt] at hk
      rcases lt_or_ge k (-(N : ℤ)) with hlt | hge
      · have hk_le : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N : ℤ) - 1)
        have h1 : θ + (k : ℝ) * Real.pi < -((N : ℝ) * Real.pi) := by nlinarith [hθ.2, Real.pi_pos]
        linarith [hmem.1, abs_lt.mp hN_abs]
      · have hk_ge : (N : ℝ) ≤ k := by exact_mod_cast hk hge
        have h1 : (N : ℝ) * Real.pi ≤ θ + (k : ℝ) * Real.pi := by nlinarith [hθ.1, Real.pi_pos]
        linarith [hmem.2, abs_lt.mp hN_abs]
    rw [tsum_eq_sum hvan]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦
      (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top μ Set.univ)⟩
  have hμ_per_map : μ_per.map (· + Real.pi) = μ_per := by
    ext s hs
    rw [Measure.map_apply (measurable_add_const _) hs,
      Measure.sum_apply _ (hs.preimage (measurable_add_const _)), Measure.sum_apply _ hs]
    have hterm (k : ℤ) :
        (μ.map (· + (k : ℝ) * Real.pi)) ((· + Real.pi) ⁻¹' s) =
          (μ.map (· + ((k + 1 : ℤ) : ℝ) * Real.pi)) s := by
      rw [← Measure.map_apply (measurable_add_const _) hs,
        Measure.map_map (measurable_add_const _) (measurable_add_const _)]
      exact congrArg (fun f ↦ (Measure.map f μ) s)
        (funext fun θ ↦ by dsimp only [Function.comp_def]; push_cast; ring)
    simp_rw [hterm]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ (μ.map (· + (k : ℝ) * Real.pi)) s
  have hμ_per_res : μ_per.restrict (Set.Ico 0 Real.pi) = μ := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_Ico)]
    have hvan : ∀ k : ℤ, k ≠ 0 →
        (μ.map (· + (k : ℝ) * Real.pi)) (s ∩ Set.Ico 0 Real.pi) = 0 := by
      intro k hk
      refine hmap_null k (hs.inter measurableSet_Ico) fun θ hθ hmem ↦ ?_
      rcases Int.lt_trichotomy k 0 with hlt | rfl | hgt
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have h1 : θ + (k : ℝ) * Real.pi < 0 := by nlinarith [hθ.2, Real.pi_pos]
        linarith [hmem.2.1]
      · exact (hk rfl).elim
      · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have h1 : Real.pi ≤ θ + (k : ℝ) * Real.pi := by nlinarith [hθ.1, Real.pi_pos]
        linarith [hmem.2.2]
    rw [tsum_eq_single (0 : ℤ) hvan, Int.cast_zero, zero_mul,
      show (fun θ : ℝ ↦ θ + 0) = id from funext add_zero, Measure.map_id]
    have hdiff : μ (s \ Set.Ico 0 Real.pi) = 0 :=
      measure_mono_null (fun θ hθ ↦ hθ.2) hμ_supp
    calc μ (s ∩ Set.Ico 0 Real.pi) =
          μ (s ∩ Set.Ico 0 Real.pi) + μ (s \ Set.Ico 0 Real.pi) := by rw [hdiff, add_zero]
      _ = μ s := measure_inter_add_sdiff s measurableSet_Ico
  have hμ_ibp : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → g Real.pi = g 0 → deriv g Real.pi = deriv g 0 →
      ∫ θ, g θ ∂μ = ∫ θ in (0 : ℝ)..Real.pi, h θ * (g θ + iteratedDeriv 2 g θ) := by
    intro g hg_c2 hg_per hg'_per
    let clamp : ℝ → ℝ := fun θ ↦ max 0 (min Real.pi θ)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ θ, clamp θ ∈ K := fun θ ↦
      ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩
    have hclamp_eq : ∀ θ ∈ K, clamp θ = θ := fun θ hθ ↦ by
      simp [clamp, min_eq_right hθ.2, max_eq_right hθ.1]
    obtain ⟨θM, _, hθM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩
      hg_c2.continuous.abs.continuousOn
    let g_bcf : BoundedContinuousFunction ℝ ℝ :=
      { toFun := fun θ ↦ g (clamp θ)
        continuous_toFun := hg_c2.continuous.comp hclamp_cont
        map_bounded' := ⟨2 * |g θM|, fun θ₁ θ₂ ↦ by
          rw [Real.dist_eq, abs_le]
          have h1 : |g (clamp θ₁)| ≤ |g θM| := hθM (hclamp_mem θ₁)
          have h2 : |g (clamp θ₂)| ≤ |g θM| := hθM (hclamp_mem θ₂)
          constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]⟩ }
    have hg_bcf_per : g_bcf Real.pi = g_bcf 0 := by
      dsimp [g_bcf]
      rw [hclamp_eq Real.pi ⟨Real.pi_pos.le, le_rfl⟩,
        hclamp_eq 0 ⟨le_rfl, Real.pi_pos.le⟩, hg_per]
    have hμ_eq_g : ∫ θ, g θ ∂μ = ∫ θ, g_bcf θ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμ_supp] with θ hθ
      exact (congrArg g (hclamp_eq θ ⟨hθ.1, hθ.2.le⟩)).symm
    have hν₀_g : ∫ θ, g_bcf θ ∂ν₀ = ∫ θ, g θ ∂μ :=
      (hμ_eq_ν₀ g_bcf hg_bcf_per).symm.trans hμ_eq_g.symm
    have hσ_g (m : ℕ) :
        ∫ θ, g_bcf θ ∂(σ m) = ∫ θ in (0 : ℝ)..Real.pi, hm m θ * (g θ + iteratedDeriv 2 g θ) := by
      rw [hσ_integral m g_bcf g_bcf.continuous]
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, g_bcf θ * (hm m θ + iteratedDeriv 2 (hm m) θ) =
          ∫ θ in (0 : ℝ)..Real.pi, g θ * (hm m θ + iteratedDeriv 2 (hm m) θ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        dsimp [g_bcf]; rw [hclamp_eq θ hθ]
      rw [hcongr]
      have hc2 := hm_c2 m
      have hcm1 : ContDiff ℝ 1 (hm m) := hc2.of_le (by norm_num)
      have hg1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
      have hg_diff : ∀ t, HasDerivAt g (deriv g t) t := fun t ↦
        (hg1.differentiable one_ne_zero t).hasDerivAt
      have hhm_diff : ∀ t, HasDerivAt (hm m) (deriv (hm m) t) t := fun t ↦
        (hcm1.differentiable one_ne_zero t).hasDerivAt
      have hg''_cont : Continuous (iteratedDeriv 2 g) := continuous_iteratedDeriv_two' hg_c2
      have hhm''_cont : Continuous (iteratedDeriv 2 (hm m)) := continuous_iteratedDeriv_two' hc2
      have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := 0) (b := Real.pi) (u := g) (u' := deriv g)
        (v := deriv (hm m)) (v' := iteratedDeriv 2 (hm m))
        hg_c2.continuous.continuousOn (hcm1.continuous_deriv le_rfl).continuousOn
        (fun t _ ↦ hg_diff t) (fun t _ ↦ hasDerivAt_deriv_of_contDiff2' hc2 t)
        ((hg1.continuous_deriv le_rfl).intervalIntegrable 0 Real.pi)
        (hhm''_cont.intervalIntegrable 0 Real.pi)
      have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := 0) (b := Real.pi) (u := deriv g) (u' := iteratedDeriv 2 g)
        (v := hm m) (v' := deriv (hm m))
        (hg1.continuous_deriv le_rfl).continuousOn hc2.continuous.continuousOn
        (fun t _ ↦ hasDerivAt_deriv_of_contDiff2' hg_c2 t) (fun t _ ↦ hhm_diff t)
        (hg''_cont.intervalIntegrable 0 Real.pi)
        ((hcm1.continuous_deriv le_rfl).intervalIntegrable 0 Real.pi)
      have hper_m0 : hm m Real.pi = hm m 0 := by simpa using hm_per m 0
      have hper_m1 : deriv (hm m) Real.pi = deriv (hm m) 0 := by simpa using (hm_per m).deriv 0
      rw [hg_per, hper_m1, sub_self, zero_sub] at hibp1
      rw [hg'_per, hper_m0, sub_self, zero_sub] at hibp2
      have hadd1 : ∫ θ in (0 : ℝ)..Real.pi, g θ * (hm m θ + iteratedDeriv 2 (hm m) θ) =
          (∫ θ in (0 : ℝ)..Real.pi, g θ * hm m θ) +
            (∫ θ in (0 : ℝ)..Real.pi, g θ * iteratedDeriv 2 (hm m) θ) := by
        simp_rw [mul_add]
        exact intervalIntegral.integral_add
          ((hg_c2.continuous.mul hc2.continuous).intervalIntegrable 0 Real.pi)
          ((hg_c2.continuous.mul hhm''_cont).intervalIntegrable 0 Real.pi)
      have hadd2 : ∫ θ in (0 : ℝ)..Real.pi, hm m θ * (g θ + iteratedDeriv 2 g θ) =
          (∫ θ in (0 : ℝ)..Real.pi, g θ * hm m θ) +
            (∫ θ in (0 : ℝ)..Real.pi, iteratedDeriv 2 g θ * hm m θ) := by
        simp_rw [mul_add, mul_comm (hm m _) (g _), mul_comm (hm m _) (iteratedDeriv 2 g _)]
        exact intervalIntegral.integral_add
          ((hg_c2.continuous.mul hc2.continuous).intervalIntegrable 0 Real.pi)
          ((hg''_cont.mul hc2.continuous).intervalIntegrable 0 Real.pi)
      linarith
    have hlim_rhs : Tendsto (fun k ↦ ∫ θ in (0 : ℝ)..Real.pi,
          hm (φs k) θ * (g θ + iteratedDeriv 2 g θ)) atTop
        (𝓝 (∫ θ in (0 : ℝ)..Real.pi, h θ * (g θ + iteratedDeriv 2 g θ))) := by
      let F : ℝ → ℝ := fun θ ↦ g θ + iteratedDeriv 2 g θ
      have hF_cont : Continuous F := hg_c2.continuous.add (continuous_iteratedDeriv_two' hg_c2)
      obtain ⟨θF, _, hθF⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩
        hF_cont.abs.continuousOn
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / ((|F θF| + 1) * Real.pi)
      have hδ_pos : 0 < δ := div_pos hε (mul_pos (by linarith [abs_nonneg (F θF)]) Real.pi_pos)
      obtain ⟨N, hN⟩ :=
        ((Metric.tendstoUniformly_iff.mp hhm_tendsto) δ hδ_pos).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩
      have hkm := hN (φs k) (hk.trans (hφs_mono.id_le k))
      have hint_sub : (∫ θ in (0 : ℝ)..Real.pi, hm (φs k) θ * F θ) -
          (∫ θ in (0 : ℝ)..Real.pi, h θ * F θ) =
          ∫ θ in (0 : ℝ)..Real.pi, (hm (φs k) θ * F θ - h θ * F θ) :=
        (intervalIntegral.integral_sub
          (((hm_c2 (φs k)).continuous.mul hF_cont).intervalIntegrable 0 Real.pi)
          ((hh_cont.mul hF_cont).intervalIntegrable 0 Real.pi)).symm
      rw [Real.dist_eq, ← Real.norm_eq_abs, hint_sub]
      have hnorm_le : ‖∫ θ in (0 : ℝ)..Real.pi, (hm (φs k) θ * F θ - h θ * F θ)‖ ≤
          (δ * |F θF|) * |Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        have hle_δ : |hm (φs k) θ - h θ| ≤ δ := by
          rw [← Real.dist_eq, dist_comm]; exact (hkm θ).le
        have hle_F : |F θ| ≤ |F θF| := hθF ⟨hθ.1.le, hθ.2⟩
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact mul_le_mul hle_δ hle_F (abs_nonneg _) hδ_pos.le
      have hlt_eps : δ * |F θF| * |Real.pi - 0| < ε := by
        rw [sub_zero, abs_of_pos Real.pi_pos]
        calc δ * |F θF| * Real.pi = ε * (|F θF| / (|F θF| + 1)) := by
              dsimp [δ]; field_simp [Real.pi_pos.ne']
          _ < ε * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by linarith [abs_nonneg (F θF)])).mpr (by linarith)) hε
          _ = ε := mul_one ε
      exact hnorm_le.trans_lt hlt_eps
    have hlim_lhs : Tendsto (fun k ↦ ∫ θ, g_bcf θ ∂(σ (φs k))) atTop (𝓝 (∫ θ, g θ ∂μ)) := by
      rw [← hν₀_g]; exact hweak g_bcf
    simp_rw [hσ_g] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  refine ⟨hμ_per_lf, hμ_per_map, hμ_per_res, fun ψ hψ_c2 hψ_supp ↦ ?_,
    fun ψ hψ_c2 hψ_per ↦ hμ_ibp ψ hψ_c2 (by simpa using hψ_per 0)
      (by simpa using hψ_per.deriv 0)⟩
  obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max R 0 / Real.pi)
  let N : ℕ := max N₀ 1
  have hR_lt : max R 0 < (N : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _)))
  let U : Set ℝ := Set.Ioo (-(N : ℝ) * Real.pi) ((N : ℝ) * Real.pi)
  have htsupp_sub : tsupport ψ ⊆ U := fun θ hθ ↦ by
    have hdist : |θ| ≤ max R 0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using (hR hθ).trans (le_max_left R 0)
    simpa [U, neg_mul] using abs_lt.mp (hdist.trans_lt hR_lt)
  have hψ_van : ∀ θ ∉ U, ψ θ = 0 ∧ deriv ψ θ = 0 ∧ iteratedDeriv 2 ψ θ = 0 := by
    intro θ hθ
    have hnt : θ ∈ (tsupport ψ)ᶜ := fun h ↦ hθ (htsupp_sub h)
    have hev : ψ =ᶠ[𝓝 θ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have hev_d : deriv ψ =ᶠ[𝓝 θ] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnt] with y hy
      have hy' : y ∉ tsupport ψ := hy
      exact (notMem_tsupport_iff_eventuallyEq.mp hy').deriv_eq.trans (by simp)
    refine ⟨hev.eq_of_nhds, hev_d.eq_of_nhds, ?_⟩
    rw [show iteratedDeriv 2 ψ θ = deriv (deriv ψ) θ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hev_d.deriv_eq.trans (by simp)
  let S : Finset ℤ := Finset.Ico (-(N : ℤ)) N
  let Ψ : ℝ → ℝ := fun θ ↦ ∑ k ∈ S, ψ (θ + (k : ℝ) * Real.pi)
  have hΨ_c2 : ContDiff ℝ 2 Ψ :=
    ContDiff.sum fun k _ ↦ hψ_c2.comp (contDiff_id.add contDiff_const)
  have hsum_shift (f : ℤ → ℝ) (hf_neg : f (-(N : ℤ)) = 0) (hf_pos : f N = 0) :
      ∑ k ∈ S, f (k + 1) = ∑ k ∈ S, f k := by
    have hbij : ∑ k ∈ S, f (k + 1) = ∑ j ∈ Finset.Ico (-(N : ℤ) + 1) (N + 1), f j :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by simp only [S, Finset.mem_Ico] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by simp only [S, Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
        (fun _ _ ↦ rfl)
    have hle : -(N : ℤ) + 1 ≤ N := by have : 1 ≤ N := le_max_right _ _; omega
    have hIco1 : Finset.Ico (-(N : ℤ) + 1) (N + 1) =
        insert (N : ℤ) (Finset.Ico (-(N : ℤ) + 1) N) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIco2 : S = insert (-(N : ℤ)) (Finset.Ico (-(N : ℤ) + 1) N) := by
      ext j; simp only [S, Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 : ∑ j ∈ Finset.Ico (-(N : ℤ) + 1) (N + 1), f j =
        f N + ∑ j ∈ Finset.Ico (-(N : ℤ) + 1) N, f j := by
      rw [hIco1, Finset.sum_insert (by simp)]
    have h2 : ∑ k ∈ S, f k = f (-(N : ℤ)) + ∑ k ∈ Finset.Ico (-(N : ℤ) + 1) N, f k := by
      rw [hIco2, Finset.sum_insert (by simp)]
    rw [hbij, h1, h2, hf_neg, hf_pos, zero_add]
  have hderiv_ψ_shift (k : ℤ) (θ : ℝ) :
      deriv (fun t ↦ ψ (t + (k : ℝ) * Real.pi)) θ = deriv ψ (θ + (k : ℝ) * Real.pi) := by
    have hd := (((hψ_c2.of_le (by norm_num)).differentiable one_ne_zero _).hasDerivAt).comp θ
      ((hasDerivAt_id θ).add_const ((k : ℝ) * Real.pi))
    simpa only [Function.comp_def, id_eq, mul_one] using hd.deriv
  have hderiv_Ψ (θ : ℝ) : deriv Ψ θ = ∑ k ∈ S, deriv ψ (θ + (k : ℝ) * Real.pi) := by
    have hd_sum : deriv (∑ k ∈ S, fun t ↦ ψ (t + (k : ℝ) * Real.pi)) θ =
        ∑ k ∈ S, deriv (fun t ↦ ψ (t + (k : ℝ) * Real.pi)) θ :=
      deriv_sum fun k _ ↦
        ((hψ_c2.of_le (by norm_num)).differentiable one_ne_zero).comp
          (differentiable_id.add_const _) _
    rw [show Ψ = ∑ k ∈ S, fun t ↦ ψ (t + (k : ℝ) * Real.pi) from funext fun t ↦ by simp [Ψ],
      hd_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hderiv_ψ_shift k θ
  have hΨ_per0 : Ψ Real.pi = Ψ 0 := by
    dsimp only [Ψ]
    have harg (k : ℤ) : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have harg0 (k : ℤ) : (0 : ℝ) + (k : ℝ) * Real.pi = (k : ℝ) * Real.pi := zero_add _
    simp_rw [harg, harg0]
    exact hsum_shift (fun k : ℤ ↦ ψ ((k : ℝ) * Real.pi))
      (hψ_van _ (fun h ↦ by
        simp only [U, Set.mem_Ioo, Int.cast_neg, Int.cast_natCast] at h; linarith)).1
      (hψ_van _ (fun h ↦ by simp only [U, Set.mem_Ioo, Int.cast_natCast] at h; linarith)).1
  have hΨ_per1 : deriv Ψ Real.pi = deriv Ψ 0 := by
    rw [hderiv_Ψ, hderiv_Ψ]
    have harg (k : ℤ) : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have harg0 (k : ℤ) : (0 : ℝ) + (k : ℝ) * Real.pi = (k : ℝ) * Real.pi := zero_add _
    simp_rw [harg, harg0]
    exact hsum_shift (fun k : ℤ ↦ deriv ψ ((k : ℝ) * Real.pi))
      (hψ_van _ (fun h ↦ by
        simp only [U, Set.mem_Ioo, Int.cast_neg, Int.cast_natCast] at h; linarith)).2.1
      (hψ_van _ (fun h ↦ by simp only [U, Set.mem_Ioo, Int.cast_natCast] at h; linarith)).2.1
  have hΨ_ibp := hμ_ibp Ψ hΨ_c2 hΨ_per0 hΨ_per1
  have hlhs_eq : ∫ θ, ψ θ ∂μ_per = ∫ θ, Ψ θ ∂μ := by
    let μ_trunc : Measure ℝ := ∑ k ∈ S, μ.map (· + (k : ℝ) * Real.pi)
    have hsum_meas : ∀ (T : Finset ℤ) (s : Set ℝ),
        (∑ k ∈ T, μ.map (· + (k : ℝ) * Real.pi)) s =
          ∑ k ∈ T, (μ.map (· + (k : ℝ) * Real.pi)) s := by
      intro T s
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => simp [Finset.sum_insert ha, add_apply, ih]
    have hres_eq : μ_per.restrict U = μ_trunc.restrict U := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        Measure.sum_apply _ (hA.inter measurableSet_Ioo)]
      have hvan : ∀ k : ℤ, k ∉ S → (μ.map (· + (k : ℝ) * Real.pi)) (A ∩ U) = 0 := by
        intro k hk
        refine hmap_null k (hA.inter measurableSet_Ioo) fun θ hθ hmem ↦ ?_
        simp only [S, Finset.mem_Ico, not_and, not_lt] at hk
        rcases lt_or_ge k (-(N : ℤ)) with hlt | hge
        · have hk_le : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N : ℤ) - 1)
          have h1 : θ + (k : ℝ) * Real.pi < -(N : ℝ) * Real.pi := by nlinarith [hθ.2, Real.pi_pos]
          linarith [hmem.2.1]
        · have hk_ge : (N : ℝ) ≤ k := by exact_mod_cast hk hge
          have h1 : (N : ℝ) * Real.pi ≤ θ + (k : ℝ) * Real.pi := by nlinarith [hθ.1, Real.pi_pos]
          linarith [hmem.2.2]
      rw [tsum_eq_sum hvan]
      exact (hsum_meas S (A ∩ U)).symm
    obtain ⟨θψ, _, hθψ⟩ :=
      (isCompact_Icc (a := -(N : ℝ) * Real.pi) (b := (N : ℝ) * Real.pi)).exists_isMaxOn
        (⟨0, by constructor <;> nlinarith [Real.pi_pos]⟩)
        hψ_c2.continuous.abs.continuousOn
    have hψ_int (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable ψ ν := by
      refine (integrable_const |ψ θψ|).mono' hψ_c2.continuous.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      by_cases hθU : θ ∈ U
      · exact hθψ ⟨hθU.1.le, hθU.2.le⟩
      · rw [(hψ_van θ hθU).1, norm_zero]; exact abs_nonneg _
    have hint_U_per : ∫ θ, ψ θ ∂μ_per = ∫ θ in U, ψ θ ∂μ_per :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ (hψ_van θ hθ).1).symm
    have hint_U_trunc : ∫ θ, ψ θ ∂μ_trunc = ∫ θ in U, ψ θ ∂μ_trunc :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ (hψ_van θ hθ).1).symm
    have hfin_k (k : ℤ) : IsFiniteMeasure (μ.map (· + (k : ℝ) * Real.pi)) :=
      (Measure.isFiniteMeasure_map_iff (measurable_add_const _).aemeasurable).mpr inferInstance
    have hsum_int : ∀ T : Finset ℤ,
        ∫ θ, ψ θ ∂(∑ k ∈ T, μ.map (· + (k : ℝ) * Real.pi)) =
          ∑ k ∈ T, ∫ θ, ψ θ ∂(μ.map (· + (k : ℝ) * Real.pi)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        have hfinT : IsFiniteMeasure (∑ k ∈ T, μ.map (· + (k : ℝ) * Real.pi)) :=
          ⟨by rw [hsum_meas]; exact ENNReal.sum_lt_top.mpr fun k _ ↦ measure_lt_top _ _⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          integral_add_measure (hψ_int _) (hψ_int _), ih]
    have hsum_k : ∫ θ, ψ θ ∂μ_trunc = ∑ k ∈ S, ∫ θ, ψ θ ∂(μ.map (· + (k : ℝ) * Real.pi)) :=
      hsum_int S
    have hmap_k (k : ℤ) : ∫ θ, ψ θ ∂(μ.map (· + (k : ℝ) * Real.pi)) =
        ∫ θ, ψ (θ + (k : ℝ) * Real.pi) ∂μ :=
      integral_map (measurable_add_const _).aemeasurable hψ_c2.continuous.aestronglyMeasurable
    have hfin_sum : (∑ k ∈ S, ∫ θ, ψ (θ + (k : ℝ) * Real.pi) ∂μ) = ∫ θ, Ψ θ ∂μ := by
      have hlin : ∀ T : Finset ℤ,
          Integrable (fun θ ↦ ∑ k ∈ T, ψ (θ + (k : ℝ) * Real.pi)) μ ∧
            (∑ k ∈ T, ∫ θ, ψ (θ + (k : ℝ) * Real.pi) ∂μ) =
              ∫ θ, ∑ k ∈ T, ψ (θ + (k : ℝ) * Real.pi) ∂μ := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          have hia : Integrable (fun θ ↦ ψ (θ + (a : ℝ) * Real.pi)) μ :=
            (hψ_int (μ.map (· + (a : ℝ) * Real.pi))).comp_measurable (measurable_add_const _)
          simp_rw [Finset.sum_insert ha]
          refine ⟨hia.add ih.1, ?_⟩
          rw [ih.2, integral_add hia ih.1]
      exact (hlin S).2
    calc ∫ θ, ψ θ ∂μ_per = ∫ θ in U, ψ θ ∂μ_per := hint_U_per
      _ = ∫ θ in U, ψ θ ∂μ_trunc := by rw [hres_eq]
      _ = ∫ θ, ψ θ ∂μ_trunc := hint_U_trunc.symm
      _ = ∑ k ∈ S, ∫ θ, ψ θ ∂(μ.map (· + (k : ℝ) * Real.pi)) := hsum_k
      _ = ∑ k ∈ S, ∫ θ, ψ (θ + (k : ℝ) * Real.pi) ∂μ := Finset.sum_congr rfl fun k _ ↦ hmap_k k
      _ = ∫ θ, Ψ θ ∂μ := hfin_sum
  have hderiv2_Ψ (θ : ℝ) :
      iteratedDeriv 2 Ψ θ = ∑ k ∈ S, iteratedDeriv 2 ψ (θ + (k : ℝ) * Real.pi) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Ψ =
      fun t ↦ ∑ k ∈ S, deriv ψ (t + (k : ℝ) * Real.pi) from funext hderiv_Ψ]
    have h'c1 : ContDiff ℝ 1 (deriv ψ) := by
      rw [show deriv ψ = fun s ↦ fderiv ℝ ψ s 1 from
        funext fun s ↦ by rw [fderiv_apply_one_eq_deriv]]
      exact (hψ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd_sum : deriv (∑ k ∈ S, fun t ↦ deriv ψ (t + (k : ℝ) * Real.pi)) θ =
        ∑ k ∈ S, deriv (fun t ↦ deriv ψ (t + (k : ℝ) * Real.pi)) θ :=
      deriv_sum fun k _ ↦
        (h'c1.differentiable one_ne_zero).comp (differentiable_id.add_const _) _
    rw [show (fun t ↦ ∑ k ∈ S, deriv ψ (t + (k : ℝ) * Real.pi)) =
        ∑ k ∈ S, fun t ↦ deriv ψ (t + (k : ℝ) * Real.pi) from funext fun t ↦ by simp, hd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd := ((h'c1.differentiable one_ne_zero _).hasDerivAt).comp θ
      ((hasDerivAt_id θ).add_const ((k : ℝ) * Real.pi))
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [Function.comp_def, id_eq, mul_one] using hd.deriv
  let F : ℝ → ℝ := fun θ ↦ h θ * (ψ θ + iteratedDeriv 2 ψ θ)
  have hF_cont : Continuous F :=
    hh_cont.mul (hψ_c2.continuous.add (continuous_iteratedDeriv_two' hψ_c2))
  have hterm_eq (k : ℤ) (θ : ℝ) :
      h θ * (ψ (θ + (k : ℝ) * Real.pi) + iteratedDeriv 2 ψ (θ + (k : ℝ) * Real.pi)) =
        F (θ + (k : ℝ) * Real.pi) := by
    dsimp [F]; rw [hh_per.int_mul k]
  have hrhs_eq :
      ∫ θ in (0 : ℝ)..Real.pi, h θ * (Ψ θ + iteratedDeriv 2 Ψ θ) = ∫ θ, F θ := by
    have hsum_fn : (fun θ ↦ h θ * (Ψ θ + iteratedDeriv 2 Ψ θ)) =
        fun θ ↦ ∑ k ∈ S, F (θ + (k : ℝ) * Real.pi) := funext fun θ ↦ by
      simp only [Ψ, hderiv2_Ψ, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k θ
    have hint_fin : ∀ T : Finset ℤ,
        Continuous (fun θ ↦ ∑ k ∈ T, F (θ + (k : ℝ) * Real.pi)) ∧
          ∫ θ in (0 : ℝ)..Real.pi, ∑ k ∈ T, F (θ + (k : ℝ) * Real.pi) =
            ∑ k ∈ T, ∫ θ in (0 : ℝ)..Real.pi, F (θ + (k : ℝ) * Real.pi) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a T ha ih =>
        have hca : Continuous (fun θ ↦ F (θ + (a : ℝ) * Real.pi)) :=
          hF_cont.comp (continuous_id.add continuous_const)
        have hia : IntervalIntegrable (fun θ ↦ F (θ + (a : ℝ) * Real.pi)) volume 0 Real.pi :=
          hca.intervalIntegrable 0 Real.pi
        have hiT : IntervalIntegrable
            (fun θ ↦ ∑ k ∈ T, F (θ + (k : ℝ) * Real.pi)) volume 0 Real.pi :=
          ih.1.intervalIntegrable 0 Real.pi
        simp_rw [Finset.sum_insert ha]
        refine ⟨hca.add ih.1, ?_⟩
        rw [intervalIntegral.integral_add hia hiT, ih.2]
    rw [hsum_fn, (hint_fin S).2]
    have hshift (k : ℤ) : ∫ θ in (0 : ℝ)..Real.pi, F (θ + (k : ℝ) * Real.pi) =
        ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℤ) : ℝ) * Real.pi), F u := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> push_cast <;> ring
    simp_rw [hshift]
    have hadj : ∀ (n : ℕ) (a : ℤ),
        (∑ k ∈ Finset.Ico a (a + n),
          ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℤ) : ℝ) * Real.pi), F u) =
          ∫ u in ((a : ℝ) * Real.pi)..(((a + n : ℤ) : ℝ) * Real.pi), F u := by
      intro n
      induction n with
      | zero => intro a; simp
      | succ n ih =>
        intro a
        have hIco : Finset.Ico a (a + ↑(n + 1)) =
            insert (a + ↑n) (Finset.Ico a (a + ↑n)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), add_comm, ih a,
          show ((a + ↑n + 1 : ℤ) : ℝ) * Real.pi = (((a + ↑(n + 1) : ℤ) : ℝ) * Real.pi) by
            push_cast; ring]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)
    have hS_eq : S = Finset.Ico (-(N : ℤ)) (-(N : ℤ) + ↑(2 * N)) := by
      dsimp [S]; congr 1; omega
    rw [hS_eq, hadj (2 * N) (-(N : ℤ))]
    have he1 : ((-(N : ℤ) : ℤ) : ℝ) * Real.pi = -(N : ℝ) * Real.pi := by push_cast; ring
    have he2 : ((-(N : ℤ) + ↑(2 * N) : ℤ) : ℝ) * Real.pi = (N : ℝ) * Real.pi := by
      push_cast; ring
    rw [he1, he2, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      have hnotU : θ ∉ U := fun hU ↦ hθ ⟨hU.1, hU.2.le⟩
      simp [F, (hψ_van θ hnotU).1, (hψ_van θ hnotU).2.2]
  exact hlhs_eq.trans (hΨ_ibp.trans hrhs_eq)

end Papers.arxiv_2610_07404
