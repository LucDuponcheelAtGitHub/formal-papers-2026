module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Analysis.Viscosity.CrandallIshii
public import Papers.arxiv_2604_02518.Viscosity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Closed Semijet Inequalities for Viscosity Sub- and Supersolutions

Smooth monotone approximation of bounded upper semicontinuous functions on $[0, \infty)$ and
passage from viscosity subsolutions and supersolutions to closed second-order semijet inequalities
for the non-local integro-differential operator
$$\mathcal{L}\Phi(u) = \frac{\sigma^2 u^2}{2}\Phi''(u) + (au - c)\Phi'(u)
  - \lambda\Phi(u) + \lambda\int_0^\infty \Phi(u + y)\,\mathrm{d}F(y) = 0$$
on $(0, \infty)$.

## Main declarations

* `Papers.«arxiv-2604.02518».closedUpperSemijet_ide_ineq`: closed upper semijet elements of a
  bounded upper semicontinuous viscosity subsolution satisfy the non-local IDE subsolution
  inequality.
* `Papers.«arxiv-2604.02518».closedLowerSemijet_ide_ineq`: dual closed lower semijet inequality for
  a bounded lower semicontinuous viscosity supersolution.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:comparison}`,
  lines 266–270): closed-semijet viscosity inequalities accompanying `\label{eq:ishii_matrix}`:
  `closedUpperSemijet_ide_ineq`, `closedLowerSemijet_ide_ineq`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2604_02518

/-! ### Section 1: Smooth Upper Approximation, Integrability, and Reverse Fatou -/

private lemma upperSemicontinuous_ext_of_bdd {U : ℝ → ℝ} {M : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M) (husc : UpperSemicontinuousOn U (Ici 0)) :
    UpperSemicontinuous (fun x : ℝ ↦ if 0 ≤ x then U x else -M) := by
  intro x c hc
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [not_le.mpr hx, ↓reduceIte] at hc
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [not_le.mpr hy, hc]
  · simp only [le_rfl, ↓reduceIte] at hc
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (husc 0 le_rfl c hc))
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with y hy
    by_cases hy0 : 0 ≤ y
    · simp only [hy0, ↓reduceIte]
      exact hδU hy hy0
    · simp only [hy0, ↓reduceIte]
      have hU0 : -M ≤ U 0 := (abs_le.mp (hM 0 le_rfl)).1
      linarith
  · simp only [hx.le, ↓reduceIte] at hc
    have hnhds : ∀ᶠ y in 𝓝 x, U y < c := by
      have h := husc x hx.le c hc
      rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hx)] at h
    filter_upwards [Ioi_mem_nhds hx, hnhds] with y hy hyU
    simp [hy.le, hyU]

private lemma exists_smooth_approx_of_upperSemicontinuousOn {U : ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M₀) (husc : UpperSemicontinuousOn U (Ici 0)) :
    ∃ (g : ℕ → ℝ → ℝ) (B : ℝ),
      (∀ k : ℕ, IsTestFunction (g k)) ∧
      (∀ k : ℕ, ∀ x : ℝ, 0 ≤ x → U x ≤ g k x) ∧
      (∀ k : ℕ, ∀ x : ℝ, 0 ≤ x → |g k x| ≤ B) ∧
      (∀ x : ℝ, 0 ≤ x → Tendsto (fun k : ℕ ↦ g k x) atTop (𝓝 (U x))) := by
  set M : ℝ := max M₀ 0
  have hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left M₀ 0)
  set f : ℝ → ℝ := fun x ↦ if 0 ≤ x then U x else -M
  have hf_bdd : ∀ x : ℝ, |f x| ≤ M := fun x ↦ by
    dsimp only [f]
    split_ifs with hx
    · exact hM x hx
    · rw [abs_neg, abs_of_nonneg (le_max_right M₀ 0)]
  have hf_usc : UpperSemicontinuous f := upperSemicontinuous_ext_of_bdd hM husc
  set h : ℕ → ℝ → ℝ := fun k x ↦ sSup (range fun y : ℝ ↦ f y - ((k : ℝ) + 1) * |x - y|)
  have hh_bddAbove : ∀ (k : ℕ) (x : ℝ),
      BddAbove (range fun y : ℝ ↦ f y - ((k : ℝ) + 1) * |x - y|) := by
    intro k x
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : f y ≤ M := (abs_le.mp (hf_bdd y)).2
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 ≤ ((k : ℝ) + 1) * |x - y| := mul_nonneg hk_pos (abs_nonneg _)
    linarith
  have hf_le_hh : ∀ k x, f x ≤ h k x := fun k x ↦
    le_csSup (hh_bddAbove k x) ⟨x, by simp⟩
  have hh_le_M : ∀ k x, h k x ≤ M := fun k x ↦ by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have h1 : f y ≤ M := (abs_le.mp (hf_bdd y)).2
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 ≤ ((k : ℝ) + 1) * |x - y| := mul_nonneg hk_pos (abs_nonneg _)
    linarith
  have hh_lip : ∀ k : ℕ, UniformContinuous (h k) := fun k ↦ by
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine LipschitzWith.uniformContinuous
      (LipschitzWith.of_dist_le_mul (K := (⟨(k : ℝ) + 1, hk_pos⟩ : ℝ≥0)) fun x₁ x₂ ↦ ?_)
    simp only [Real.dist_eq, abs_sub_le_iff]
    have h1 : ∀ a b : ℝ, h k a ≤ h k b + ((k : ℝ) + 1) * |a - b| := fun a b ↦ by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      have hb := le_csSup (hh_bddAbove k b) ⟨y, rfl⟩
      have htri : |b - y| - |a - y| ≤ |a - b| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (y - b) (y - a)
      nlinarith
    change h k x₁ - h k x₂ ≤ ((k : ℝ) + 1) * |x₁ - x₂| ∧
      h k x₂ - h k x₁ ≤ ((k : ℝ) + 1) * |x₁ - x₂|
    exact ⟨by linarith [h1 x₁ x₂], by
      have h2 := h1 x₂ x₁
      rw [abs_sub_comm] at h2
      linarith⟩
  have hh_tendsto : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ h k x) atTop (𝓝 (f x)) := fun x ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.mp (hf_usc x (f x + ε / 2) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk_gt : 2 * M / δ < (k : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    have hup : h k x ≤ f x + ε / 2 := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      by_cases hyx : dist y x < δ
      · have hfy : f y < f x + ε / 2 := hδf hyx
        have hnonneg : 0 ≤ ((k : ℝ) + 1) * |x - y| := mul_nonneg (by positivity) (abs_nonneg _)
        linarith
      · push Not at hyx
        rw [Real.dist_eq, abs_sub_comm] at hyx
        have hmul : 2 * M ≤ ((k : ℝ) + 1) * |x - y| := by
          have h1 : 2 * M ≤ ((k : ℝ) + 1) * δ := by
            have := (div_lt_iff₀ hδ).mp hk_gt
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hyx (by positivity))
        have hfy : f y ≤ M := (abs_le.mp (hf_bdd y)).2
        have hfx : -M ≤ f x := (abs_le.mp (hf_bdd x)).1
        linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_le_hh k x))]
    linarith
  have hex_g : ∀ k : ℕ, ∃ g0 : ℝ → ℝ, ContDiff ℝ ∞ g0 ∧
      ∀ x : ℝ, dist (g0 x) (h k x) < 1 / ((k : ℝ) + 1) := fun k ↦
    (hh_lip k).exists_contDiff_dist_le (by positivity)
  choose g0 hg0_cd hg0_dist using hex_g
  set g : ℕ → ℝ → ℝ := fun k x ↦ g0 k x + 1 / ((k : ℝ) + 1)
  refine ⟨g, M + 2, fun k ↦ ?_, fun k x hx ↦ ?_, fun k x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [isTestFunction_def]
    refine ⟨((hg0_cd k).add contDiff_const).of_le (by norm_num) |>.contDiffOn,
      ((hg0_cd k).add contDiff_const).continuous.continuousOn, ⟨M + 2, fun x _ ↦ ?_⟩⟩
    have hd := (hg0_dist k x).le
    rw [Real.dist_eq, abs_le] at hd
    have hη : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hlo : -M ≤ h k x := (abs_le.mp (hf_bdd x)).1.trans (hf_le_hh k x)
    have hhi : h k x ≤ M := hh_le_M k x
    dsimp only [g]
    rw [abs_le]
    constructor <;> linarith
  · have hd := (hg0_dist k x).le
    rw [Real.dist_eq, abs_le] at hd
    have hfU : f x = U x := by simp [f, hx]
    dsimp only [g]
    linarith [hf_le_hh k x]
  · have hd := (hg0_dist k x).le
    rw [Real.dist_eq, abs_le] at hd
    have hη : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hlo : -M ≤ h k x := (abs_le.mp (hf_bdd x)).1.trans (hf_le_hh k x)
    have hhi : h k x ≤ M := hh_le_M k x
    dsimp only [g]
    rw [abs_le]
    constructor <;> linarith
  · have hfU : f x = U x := by simp [f, hx]
    have hlim_h : Tendsto (fun k : ℕ ↦ h k x) atTop (𝓝 (U x)) := hfU ▸ hh_tendsto x
    have hlim_η : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiff : Tendsto (fun k : ℕ ↦ g0 k x - h k x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) hlim_η
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hg0_dist k x).le
    have heq : (fun k : ℕ ↦ g k x) = fun k ↦ h k x + (g0 k x - h k x) + 1 / ((k : ℝ) + 1) := by
      ext k; dsimp only [g]; ring
    rw [heq]
    simpa using (hlim_h.add hdiff).add hlim_η

private lemma integrableOn_Ioi_of_upperSemicontinuousOn_bdd (p : ModelParams) {U : ℝ → ℝ} {M : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M) (husc : UpperSemicontinuousOn U (Ici 0))
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    IntegrableOn (fun z : ℝ ↦ U (x₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure := by
  obtain ⟨g, B, hg_tf, _, hg_bdd, hg_lim⟩ :=
    exists_smooth_approx_of_upperSemicontinuousOn hM husc
  have hg_int : ∀ k : ℕ, IntegrableOn (fun z : ℝ ↦ g k (x₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure :=
    fun k ↦ integrableOn_Ioi_of_continuousOn_bdd p
      (((isTestFunction_def _).mp (hg_tf k)).2.1.comp
        (continuous_const.add continuous_id).continuousOn fun z hz ↦
          mem_Ici.mpr (add_nonneg hx₀ hz))
      fun z hz ↦ hg_bdd k (x₀ + z) (add_nonneg hx₀ hz)
  have hae_lim : ∀ᵐ z ∂(p.jumpMeasure.restrict (Ioi (0 : ℝ))),
      Tendsto (fun k : ℕ ↦ g k (x₀ + z)) atTop (𝓝 (U (x₀ + z))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hg_lim (x₀ + z) (add_nonneg hx₀ (le_of_lt hz))
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ U (x₀ + z)) (p.jumpMeasure.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hg_int k).aestronglyMeasurable) hae_lim
  refine Integrable.of_bound hmeas (max 0 M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs]
  exact (hM (x₀ + z) (add_nonneg hx₀ (le_of_lt hz))).trans (le_max_right 0 M)

private lemma integrableOn_Ioi_of_lowerSemicontinuousOn_bdd (p : ModelParams) {V : ℝ → ℝ} {M : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → |V u| ≤ M) (hlsc : LowerSemicontinuousOn V (Ici 0))
    {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    IntegrableOn (fun z : ℝ ↦ V (y₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure := by
  have hneg := integrableOn_Ioi_of_upperSemicontinuousOn_bdd p (U := fun u ↦ -V u)
    (fun u hu ↦ by simpa using hM u hu) hlsc.neg hy₀
  simpa using hneg.neg

private lemma limsup_setIntegral_Ioi_le (p : ModelParams) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hf_int : ∀ k : ℕ, IntegrableOn (f k) (Ioi (0 : ℝ)) p.jumpMeasure)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) p.jumpMeasure)
    (hf_bdd : ∀ k : ℕ, ∀ z ∈ Ioi (0 : ℝ), |f k z| ≤ M)
    (hg_bdd : ∀ z ∈ Ioi (0 : ℝ), |g z| ≤ M)
    (hlimsup : ∀ z ∈ Ioi (0 : ℝ), Filter.limsup (fun k : ℕ ↦ f k z) atTop ≤ g z) :
    Filter.limsup (fun k : ℕ ↦ ∫ z in Ioi (0 : ℝ), f k z ∂p.jumpMeasure) atTop ≤
      ∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure := by
  set μ : Measure ℝ := p.jumpMeasure.restrict (Ioi (0 : ℝ))
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top p.jumpMeasure _⟩
  have hμ_real : μ.real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]
    simp
  have hF_nonneg : ∀ k : ℕ, ∀ᵐ z ∂μ, 0 ≤ M - f k z := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h1 := (abs_le.mp (hf_bdd k z hz)).2
    linarith
  have hG_nonneg : ∀ᵐ z ∂μ, 0 ≤ M - g z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h1 := (abs_le.mp (hg_bdd z hz)).2
    linarith
  have hF_int : ∀ k : ℕ, Integrable (fun z ↦ M - f k z) μ := fun k ↦
    (integrable_const M).sub (hf_int k)
  have hG_int : Integrable (fun z ↦ M - g z) μ :=
    (integrable_const M).sub hg_int
  have hF_int_le : ∀ k : ℕ, ∫ z, (M - f k z) ∂μ ≤ 2 * M := fun k ↦ by
    calc ∫ z, (M - f k z) ∂μ ≤ ∫ _ : ℝ, (2 * M) ∂μ := by
          refine integral_mono_ae (hF_int k) (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          have h1 := (abs_le.mp (hf_bdd k z hz)).1
          linarith
      _ = 2 * M := by simp [integral_const, hμ_real]
  have hae_liminf : ∀ᵐ z ∂μ,
      ENNReal.ofReal (M - g z) ≤ Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (M - f k z)) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hf_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ f k z) :=
      ⟨M, eventually_atTop.mpr ⟨0, fun k _ ↦ show f k z ≤ M from
        (abs_le.mp (hf_bdd k z hz)).2⟩⟩
    have hF_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ M - f k z) :=
      ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ show 0 ≤ M - f k z by
        have h1 := (abs_le.mp (hf_bdd k z hz)).2; linarith⟩⟩
    have hF_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ M - f k z) :=
      ⟨2 * M, eventually_atTop.mpr ⟨0, fun k _ ↦ show M - f k z ≤ 2 * M by
        have h1 := (abs_le.mp (hf_bdd k z hz)).1; linarith⟩⟩
    have hsub_liminf : M - Filter.limsup (fun k : ℕ ↦ f k z) atTop ≤
        Filter.liminf (fun k : ℕ ↦ M - f k z) atTop := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ k : ℕ in atTop,
          f k z < Filter.limsup (fun k : ℕ ↦ f k z) atTop + ε :=
        eventually_lt_of_limsup_lt (by linarith) hf_bdd_above
      have hle : M - Filter.limsup (fun k : ℕ ↦ f k z) atTop - ε ≤
          Filter.liminf (fun k : ℕ ↦ M - f k z) atTop :=
        Filter.le_liminf_of_le hF_bdd_above.isCoboundedUnder_ge (hev.mono fun k hk ↦ by linarith)
      linarith
    have h_le : ENNReal.ofReal (M - g z) ≤
        ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦ M - f k z) atTop) :=
      ENNReal.ofReal_le_ofReal (by linarith [hlimsup z hz])
    refine h_le.trans ?_
    exact (Monotone.map_liminf_of_continuousAt
      (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) (fun k : ℕ ↦ M - f k z)
      ENNReal.continuous_ofReal.continuousAt hF_bdd_above.isCoboundedUnder_ge hF_bdd_below).le
  have hfatou : ∫⁻ z, ENNReal.ofReal (M - g z) ∂μ ≤
      Filter.liminf (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (M - f k z) ∂μ) atTop :=
    (lintegral_mono_ae hae_liminf).trans (lintegral_liminf_le' fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hF_int k).aemeasurable)
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int hG_nonneg] at hfatou
  have hInt_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ show 0 ≤ ∫ z, (M - f k z) ∂μ from
      integral_nonneg_of_ae (μ := μ) (hF_nonneg k)⟩⟩
  have hInt_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) :=
    ⟨2 * M, eventually_atTop.mpr ⟨0, fun k _ ↦ show ∫ z, (M - f k z) ∂μ ≤ 2 * M from
      hF_int_le k⟩⟩
  have hfatou' : ENNReal.ofReal (∫ z, (M - g z) ∂μ) ≤
      ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) atTop) := by
    refine hfatou.trans_eq ?_
    have heq_seq : (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (M - f k z) ∂μ) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ z, (M - f k z) ∂μ) :=
      funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int k) (hF_nonneg k)).symm
    rw [heq_seq]
    exact (Monotone.map_liminf_of_continuousAt
      (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ)
      ENNReal.continuous_ofReal.continuousAt hInt_bdd_above.isCoboundedUnder_ge hInt_bdd_below).symm
  have hlim_nonneg : 0 ≤ Filter.liminf (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) atTop :=
    Filter.le_liminf_of_le hInt_bdd_above.isCoboundedUnder_ge
      (eventually_atTop.mpr ⟨0, fun k _ ↦ integral_nonneg_of_ae (μ := μ) (hF_nonneg k)⟩)
  have hreal_ineq : ∫ z, (M - g z) ∂μ ≤
      Filter.liminf (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) atTop :=
    (ENNReal.ofReal_le_ofReal_iff hlim_nonneg).mp hfatou'
  have hsub_G : ∫ z, (M - g z) ∂μ = M - ∫ z, g z ∂μ := by
    rw [integral_sub (integrable_const M) hg_int, integral_const, hμ_real, smul_eq_mul, one_mul]
  have hsub_F : ∀ k : ℕ, ∫ z, (M - f k z) ∂μ = M - ∫ z, f k z ∂μ := fun k ↦ by
    rw [integral_sub (integrable_const M) (hf_int k), integral_const, hμ_real, smul_eq_mul, one_mul]
  have hlim_add : Filter.liminf (fun k : ℕ ↦ M - ∫ z, f k z ∂μ) atTop ≤
      M - Filter.limsup (fun k : ℕ ↦ ∫ z, f k z ∂μ) atTop := by
    have hbdd_fint_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ∫ z, f k z ∂μ) :=
      ⟨-M, eventually_atTop.mpr ⟨0, fun k _ ↦ show -M ≤ ∫ z, f k z ∂μ by
        calc -M = ∫ _ : ℝ, (-M) ∂μ := by simp [integral_const, hμ_real]
          _ ≤ ∫ z, f k z ∂μ := by
              refine integral_mono_ae (integrable_const _) (hf_int k) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
              exact (abs_le.mp (hf_bdd k z hz)).1⟩⟩
    have hbdd_sub_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ M - ∫ z, f k z ∂μ) :=
      ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ show 0 ≤ M - ∫ z, f k z ∂μ by
        rw [← hsub_F k]; exact integral_nonneg_of_ae (μ := μ) (hF_nonneg k)⟩⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop,
        Filter.liminf (fun k : ℕ ↦ M - ∫ z, f k z ∂μ) atTop - ε < M - ∫ z, f k z ∂μ :=
      eventually_lt_of_lt_liminf (by linarith) hbdd_sub_below
    have hle : Filter.limsup (fun k : ℕ ↦ ∫ z, f k z ∂μ) atTop ≤
        M - Filter.liminf (fun k : ℕ ↦ M - ∫ z, f k z ∂μ) atTop + ε :=
      Filter.limsup_le_of_le hbdd_fint_below.isCoboundedUnder_le (hev.mono fun k hk ↦ by linarith)
    linarith
  simp only [hsub_F] at hreal_ineq
  linarith

/-! ### Section 2: Semijet-to-Nonlocal-IDE Bridges -/

private lemma quadratic_derivs_real (c q a y₀ y : ℝ) :
    deriv (fun x : ℝ ↦ c + q * (x - y₀) + (1 / 2 : ℝ) * a * (x - y₀) ^ 2) y =
      q + a * (y - y₀) ∧
    deriv (deriv (fun x : ℝ ↦ c + q * (x - y₀) + (1 / 2 : ℝ) * a * (x - y₀) ^ 2)) y₀ = a := by
  have h1 : ∀ z : ℝ,
      HasDerivAt (fun x : ℝ ↦ c + q * (x - y₀) + (1 / 2 : ℝ) * a * (x - y₀) ^ 2)
        (q + a * (z - y₀)) z := fun z ↦ by
    have hd_sub : HasDerivAt (fun x : ℝ ↦ x - y₀) 1 z := (hasDerivAt_id z).sub_const y₀
    have hd_lin : HasDerivAt (fun x : ℝ ↦ q * (x - y₀)) (q * 1) z := hd_sub.const_mul q
    have hd_sq : HasDerivAt (fun x : ℝ ↦ (x - y₀) ^ 2)
        ((2 : ℕ) * (z - y₀) ^ (2 - 1) * 1) z := hd_sub.pow 2
    have hd_quad : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * a * (x - y₀) ^ 2)
        ((1 / 2 : ℝ) * a * ((2 : ℕ) * (z - y₀) ^ (2 - 1) * 1)) z :=
      hd_sq.const_mul ((1 / 2 : ℝ) * a)
    have htot := ((hasDerivAt_const z c).add hd_lin).add hd_quad
    convert htot using 1
    norm_num
    ring
  have hd1_fn : deriv (fun x : ℝ ↦ c + q * (x - y₀) + (1 / 2 : ℝ) * a * (x - y₀) ^ 2) =
      fun z : ℝ ↦ q + a * (z - y₀) := funext fun z ↦ (h1 z).deriv
  refine ⟨congrFun hd1_fn y, ?_⟩
  rw [hd1_fn]
  have hd2 : HasDerivAt (fun z : ℝ ↦ q + a * (z - y₀)) (0 + a * (1 - 0)) y₀ :=
    (hasDerivAt_const y₀ q).add (((hasDerivAt_id y₀).sub (hasDerivAt_const y₀ y₀)).const_mul a)
  convert hd2.deriv using 1
  ring

private lemma upperSemijet_ide_ineq (p : ModelParams) {U : ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M₀) (husc : UpperSemicontinuousOn U (Ici 0))
    (hsub : IsViscositySubsolution p U) {R y₀ q : ℝ} {X : ℝ →L[ℝ] ℝ}
    (hy₀_pos : 0 < y₀) (hy₀_lt : y₀ < R) (hq : (q, X) ∈ upperSemijet (Ioo 0 R) U y₀) :
    0 ≤ (p.σ ^ 2 / 2) * y₀ ^ 2 * X 1 + (p.a * y₀ - p.c) * q - p.lam * U y₀ +
      p.lam * ∫ z in Ioi (0 : ℝ), U (y₀ + z) ∂p.jumpMeasure := by
  rw [isViscositySubsolution_def] at hsub
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left M₀ 0)
  obtain ⟨g, B, hg_tf, hg_ge, hg_bdd, hg_lim⟩ :=
    exists_smooth_approx_of_upperSemicontinuousOn hM husc
  set B' : ℝ := max B M
  have hB'0 : 0 ≤ B' := hM0.trans (le_max_right B M)
  have hU_int : IntegrableOn (fun z : ℝ ↦ U (y₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure :=
    integrableOn_Ioi_of_upperSemicontinuousOn_bdd p hM husc hy₀_pos.le
  have hμ_fin : IsFiniteMeasure (p.jumpMeasure.restrict (Ioi (0 : ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top p.jumpMeasure _⟩
  have h_delta : ∀ δ : ℝ, 0 < δ →
      0 ≤ (p.σ ^ 2 / 2) * y₀ ^ 2 * (X 1 + δ) + (p.a * y₀ - p.c) * q - p.lam * U y₀ +
        p.lam * ∫ z in Ioi (0 : ℝ), U (y₀ + z) ∂p.jumpMeasure := fun δ hδ ↦ by
    obtain ⟨hQ_cd, hQ_st, _, _⟩ := strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq hδ
    set Q : ℝ → ℝ := fun x ↦ U y₀ + ⟪q, x - y₀⟫_ℝ +
      (1 / 2 : ℝ) * ⟪(X + δ • ContinuousLinearMap.id ℝ ℝ) (x - y₀), x - y₀⟫_ℝ
    have hQ_poly : Q = fun x : ℝ ↦
        U y₀ + q * (x - y₀) + (1 / 2 : ℝ) * (X 1 + δ) * (x - y₀) ^ 2 := by
      ext x
      have hX_apply : X (x - y₀) = (x - y₀) * X 1 := by
        simpa [smul_eq_mul] using X.map_smul (x - y₀) (1 : ℝ)
      simp only [Q, RCLike.inner_apply, conj_trivial, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hX_apply]
      ring
    rw [strictTouchesFromAboveOn_iff, isOpen_Ioo.nhdsWithin_eq ⟨hy₀_pos, hy₀_lt⟩] at hQ_st
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and (isOpen_Ioo.mem_nhds ⟨hy₀_pos, hy₀_lt⟩) hQ_st.2.2)
    set r : ℝ := min (r₁ / 2) (y₀ / 2)
    have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hy₀_pos)
    have hU_le_Q : ∀ x ∈ closedBall y₀ r, U x ≤ Q x := fun x hx ↦ by
      by_cases hxy : x = y₀
      · subst hxy; exact hQ_st.2.1.le
      · have hdist : dist x y₀ < r₁ := (mem_closedBall.mp hx).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hr₁))
        exact ((hr₁_sub hdist).2 hxy).le
    obtain ⟨CQ, hCQ⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
      hQ_cd.continuous.continuousOn
    set CQ' : ℝ := max CQ 0
    have hCQ'0 : 0 ≤ CQ' := le_max_right CQ 0
    set rn : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 1)
    have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n ↦ by dsimp only [rn]; positivity
    have hrn_le : ∀ n : ℕ, rn n ≤ r := fun n ↦ by
      have hdiv : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 :=
        div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [rn]; linarith
    set χ : ℕ → ContDiffBump y₀ := fun n ↦
      ⟨rn n / 2, rn n, half_pos (hrn_pos n), half_lt_self (hrn_pos n)⟩
    have hcomb_bdd : ∀ (n : ℕ) (x : ℝ) {w : ℝ}, |w| ≤ B' →
        |χ n x * Q x + (1 - χ n x) * w| ≤ CQ' + B' := fun n x {w} hw ↦ by
      have hχ0 : 0 ≤ χ n x := (χ n).nonneg
      have hχ1 : χ n x ≤ 1 := (χ n).le_one
      by_cases hdist : dist x y₀ < rn n
      · have hx_cb : x ∈ closedBall y₀ r := mem_closedBall.mpr (hdist.le.trans (hrn_le n))
        have hQx : |Q x| ≤ CQ' := (hCQ x hx_cb).trans (le_max_left CQ 0)
        calc |χ n x * Q x + (1 - χ n x) * w|
            ≤ |χ n x * Q x| + |(1 - χ n x) * w| := abs_add_le _ _
          _ = χ n x * |Q x| + (1 - χ n x) * |w| := by
              rw [abs_mul, abs_of_nonneg hχ0, abs_mul, abs_of_nonneg (sub_nonneg.mpr hχ1)]
          _ ≤ 1 * CQ' + 1 * B' := by nlinarith
          _ = CQ' + B' := by ring
      · push Not at hdist
        rw [(χ n).zero_of_le_dist hdist, zero_mul, zero_add, sub_zero, one_mul]
        exact hw.trans (le_add_of_nonneg_left hCQ'0)
    set φ : ℕ → ℕ → ℝ → ℝ := fun n k x ↦ χ n x * Q x + (1 - χ n x) * g k x
    have hφ_tf : ∀ n k : ℕ, IsTestFunction (φ n k) := fun n k ↦ by
      have hχ_cd : ContDiff ℝ 2 (χ n : ℝ → ℝ) := (χ n).contDiff
      have hQ_cd2 : ContDiff ℝ 2 Q := hQ_cd.of_le (by norm_num)
      obtain ⟨hg2, hgc, _⟩ := (isTestFunction_def _).mp (hg_tf k)
      rw [isTestFunction_def]
      refine ⟨(hχ_cd.mul hQ_cd2).contDiffOn.add
        ((contDiffOn_const.sub hχ_cd.contDiffOn).mul hg2),
        ((χ n).continuous.mul hQ_cd.continuous).continuousOn.add
          ((continuousOn_const.sub (χ n).continuous.continuousOn).mul hgc),
        ⟨CQ' + B', fun x hx ↦ hcomb_bdd n x ((hg_bdd k x hx).trans (le_max_left B M))⟩⟩
    have hφ_ev_Q : ∀ n k : ℕ, φ n k =ᶠ[𝓝 y₀] Q := fun n k ↦ by
      filter_upwards [(χ n).eventuallyEq_one] with x hx
      simp [φ, hx]
    have hφ_ineq : ∀ n k : ℕ,
        0 ≤ (p.σ ^ 2 * y₀ ^ 2 / 2) * (X 1 + δ) + (p.a * y₀ - p.c) * q - p.lam * U y₀ +
          p.lam * ∫ z in Ioi (0 : ℝ), φ n k (y₀ + z) ∂p.jumpMeasure := fun n k ↦ by
      have husc_eq : ∀ x : ℝ, 0 ≤ x → uscEnv U x = U x := fun x hx ↦
        uscEnv_eq_of_upperSemicontinuousWithinAt hM hx (husc x hx)
      have hpt_le : ∀ x : ℝ, 0 ≤ x → U x ≤ φ n k x := fun x hx ↦ by
        have hχ0 : 0 ≤ χ n x := (χ n).nonneg
        have hχ1 : χ n x ≤ 1 := (χ n).le_one
        by_cases hdist : dist x y₀ < rn n
        · have hx_cb : x ∈ closedBall y₀ r := mem_closedBall.mpr (hdist.le.trans (hrn_le n))
          have h1 := hU_le_Q x hx_cb
          have h2 := hg_ge k x hx
          dsimp only [φ]
          nlinarith
        · push Not at hdist
          dsimp only [φ]
          rw [(χ n).zero_of_le_dist hdist, zero_mul, zero_add, sub_zero, one_mul]
          exact hg_ge k x hx
      have htouch : ∃ ε : ℝ, 0 < ε ∧
          (∀ x ∈ Ioo (y₀ - ε) (y₀ + ε), 0 ≤ x → uscEnv U x ≤ φ n k x) ∧
          (∀ x : ℝ, y₀ ≤ x → uscEnv U x ≤ φ n k x) :=
        ⟨1, one_pos, fun x _ hx ↦ (husc_eq x hx).trans_le (hpt_le x hx),
          fun x hx ↦ (husc_eq x (hy₀_pos.le.trans hx)).trans_le (hpt_le x (hy₀_pos.le.trans hx))⟩
      have hφy₀ : uscEnv U y₀ = φ n k y₀ := by
        rw [husc_eq y₀ hy₀_pos.le, (hφ_ev_Q n k).eq_of_nhds, hQ_st.2.1]
      have hvisc := hsub y₀ hy₀_pos (φ n k) (hφ_tf n k) hφy₀ htouch
      rw [ideOperator_eq_sub_lam p (hφ_tf n k) hy₀_pos.le] at hvisc
      have hd1_eq : deriv (φ n k) y₀ = q := by
        rw [(hφ_ev_Q n k).deriv_eq, hQ_poly]
        exact (quadratic_derivs_real (U y₀) q (X 1 + δ) y₀ y₀).1.trans (by ring)
      have hd2_eq : deriv (deriv (φ n k)) y₀ = X 1 + δ := by
        have hderiv_ev : deriv (φ n k) =ᶠ[𝓝 y₀] deriv Q :=
          (eventually_eventually_nhds.mpr (hφ_ev_Q n k)).mono fun _ hx ↦
            Filter.EventuallyEq.deriv_eq hx
        rw [hderiv_ev.deriv_eq, hQ_poly]
        exact (quadratic_derivs_real (U y₀) q (X 1 + δ) y₀ y₀).2
      rw [hd1_eq, hd2_eq, (hφ_ev_Q n k).eq_of_nhds, ← hQ_st.2.1] at hvisc
      exact hvisc
    -- Step 1: Pass `k → ∞` for each `n : ℕ` via Dominated Convergence.
    set ψ : ℕ → ℝ → ℝ := fun n z ↦ χ n (y₀ + z) * Q (y₀ + z) + (1 - χ n (y₀ + z)) * U (y₀ + z)
    have hψ_ineq : ∀ n : ℕ,
        0 ≤ (p.σ ^ 2 * y₀ ^ 2 / 2) * (X 1 + δ) + (p.a * y₀ - p.c) * q - p.lam * U y₀ +
          p.lam * ∫ z in Ioi (0 : ℝ), ψ n z ∂p.jumpMeasure := fun n ↦ by
      have hφ_int : ∀ k : ℕ,
          IntegrableOn (fun z : ℝ ↦ φ n k (y₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure := fun k ↦
        integrableOn_Ioi_of_continuousOn_bdd p
          (((isTestFunction_def _).mp (hφ_tf n k)).2.1.comp
            (continuous_const.add continuous_id).continuousOn fun z hz ↦
              mem_Ici.mpr (add_nonneg hy₀_pos.le hz))
          fun z hz ↦ (isTestFunction_def _).mp (hφ_tf n k) |>.2.2.choose_spec (y₀ + z)
            (add_nonneg hy₀_pos.le hz)
      have hdct : Tendsto (fun k : ℕ ↦ ∫ z in Ioi (0 : ℝ), φ n k (y₀ + z) ∂p.jumpMeasure) atTop
          (𝓝 (∫ z in Ioi (0 : ℝ), ψ n z ∂p.jumpMeasure)) :=
        tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ CQ' + B')
          (fun k ↦ (hφ_int k).aestronglyMeasurable)
          (integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top))
          (fun k ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            rw [Real.norm_eq_abs]
            exact hcomb_bdd n (y₀ + z)
              ((hg_bdd k (y₀ + z) (add_nonneg hy₀_pos.le (le_of_lt hz))).trans (le_max_left B M)))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            have hg_z := hg_lim (y₀ + z) (add_nonneg hy₀_pos.le (le_of_lt hz))
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul hg_z))
      exact ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hdct))
        (eventually_atTop.mpr ⟨0, fun k _ ↦ hφ_ineq n k⟩)
    -- Step 2: Pass `n → ∞` (shrinking bump radius `rn n → 0`) via Dominated Convergence.
    have hψ_meas : ∀ n : ℕ,
        AEStronglyMeasurable (ψ n) (p.jumpMeasure.restrict (Ioi (0 : ℝ))) := fun n ↦
      (((χ n).continuous.mul hQ_cd.continuous).comp
        (continuous_const.add continuous_id)).aestronglyMeasurable.add
        ((Continuous.sub continuous_const ((χ n).continuous.comp
          (continuous_const.add continuous_id))).aestronglyMeasurable.mul
          hU_int.aestronglyMeasurable)
    have hdct_n : Tendsto (fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ), ψ n z ∂p.jumpMeasure) atTop
        (𝓝 (∫ z in Ioi (0 : ℝ), U (y₀ + z) ∂p.jumpMeasure)) :=
      tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ CQ' + B')
        hψ_meas
        (integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top))
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          rw [Real.norm_eq_abs]
          exact hcomb_bdd n (y₀ + z)
            ((hM (y₀ + z) (add_nonneg hy₀_pos.le (le_of_lt hz))).trans (le_max_right B M)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          have hz_pos : 0 < z := hz
          obtain ⟨N, hN⟩ := exists_nat_gt ((r / 2) / z)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hn_gt : (r / 2) / z < (n : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have hrn_le_z : rn n ≤ dist (y₀ + z) y₀ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hz_pos]
            dsimp only [rn]
            rw [div_le_iff₀ (by positivity)]
            have := (div_lt_iff₀ hz_pos).mp hn_gt
            linarith
          dsimp only [ψ]
          rw [(χ n).zero_of_le_dist hrn_le_z]
          ring)
    have hres_δ := ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hdct_n))
      (eventually_atTop.mpr ⟨0, fun n _ ↦ hψ_ineq n⟩)
    linarith [show (p.σ ^ 2 * y₀ ^ 2 / 2) * (X 1 + δ) = (p.σ ^ 2 / 2) * y₀ ^ 2 * (X 1 + δ) by ring]
  -- Step 3: Pass `δ = 1 / (j + 1) → 0⁺`.
  have h1 : Tendsto (fun j : ℕ ↦ (p.σ ^ 2 / 2) * y₀ ^ 2 * (X 1 + 1 / ((j : ℝ) + 1))) atTop
      (𝓝 ((p.σ ^ 2 / 2) * y₀ ^ 2 * X 1)) := by
    simpa using (tendsto_const_nhds (x := (p.σ ^ 2 / 2) * y₀ ^ 2)).mul
      ((tendsto_const_nhds (x := X 1)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact ge_of_tendsto (((h1.add tendsto_const_nhds).sub tendsto_const_nhds).add tendsto_const_nhds)
    (eventually_atTop.mpr ⟨0, fun j _ ↦ h_delta (1 / ((j : ℝ) + 1)) (by positivity)⟩)

/-- **Closed upper semijet to non-local IDE inequality**: if `U` is bounded on `[0, ∞)`, upper
semicontinuous on `[0, ∞)`, and a viscosity subsolution of `L U = 0` on `(0, ∞)`, then every
`(q, X) ∈ closedUpperSemijet (Ioo 0 R) U x₀` (`0 < x₀`) satisfies
`0 ≤ (σ^2 / 2) x₀^2 X(1) + (a x₀ - c) q - λ U(x₀) + λ ∫_{(0, ∞)} U(x₀ + z) dF(z)`. -/
theorem closedUpperSemijet_ide_ineq (p : ModelParams) {U : ℝ → ℝ}
    (hU_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |U u| ≤ M)
    (hU_usc : UpperSemicontinuousOn U (Ici 0)) (hU_sub : IsViscositySubsolution p U)
    {R x₀ q : ℝ} {X : ℝ →L[ℝ] ℝ} (hx₀_pos : 0 < x₀)
    (hq : (q, X) ∈ closedUpperSemijet (Ioo 0 R) U x₀) :
    0 ≤ (p.σ ^ 2 / 2) * x₀ ^ 2 * X 1 + (p.a * x₀ - p.c) * q - p.lam * U x₀ +
      p.lam * ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure := by
  obtain ⟨M₀, hM₀⟩ := hU_bdd
  set M : ℝ := max M₀ 0
  have hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left M₀ 0)
  rw [mem_closedUpperSemijet_iff] at hq
  rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, huTs, hps, hXs⟩
  have hxs_in : ∀ k : ℕ, 0 < xs k ∧ xs k < R := fun k ↦ (mem_upperSemijet_iff.mp (hmem k)).1
  have hseq : ∀ k : ℕ,
      0 ≤ (p.σ ^ 2 / 2) * (xs k) ^ 2 * Xs k 1 + (p.a * xs k - p.c) * ps k - p.lam * U (xs k) +
        p.lam * ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure := fun k ↦
    upperSemijet_ide_ineq p hM hU_usc hU_sub (hxs_in k).1 (hxs_in k).2 (hmem k)
  have hXs1 : Tendsto (fun k : ℕ ↦ Xs k 1) atTop (𝓝 (X 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto X).comp hXs
  have hloc_lim : Tendsto
      (fun k : ℕ ↦ (p.σ ^ 2 / 2) * (xs k) ^ 2 * Xs k 1 + (p.a * xs k - p.c) * ps k -
        p.lam * U (xs k))
      atTop
      (𝓝 ((p.σ ^ 2 / 2) * x₀ ^ 2 * X 1 + (p.a * x₀ - p.c) * q - p.lam * U x₀)) :=
    (((tendsto_const_nhds.mul (hxs.pow 2)).mul hXs1).add
      (((tendsto_const_nhds.mul hxs).sub tendsto_const_nhds).mul hps)).sub
      (tendsto_const_nhds.mul huTs)
  have hint_limsup :
      Filter.limsup (fun k : ℕ ↦ ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure) atTop ≤
        ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure := by
    refine limsup_setIntegral_Ioi_le p
      (fun k ↦ integrableOn_Ioi_of_upperSemicontinuousOn_bdd p hM hU_usc (hxs_in k).1.le)
      (integrableOn_Ioi_of_upperSemicontinuousOn_bdd p hM hU_usc hx₀_pos.le)
      (fun k z hz ↦ hM (xs k + z) (add_nonneg (hxs_in k).1.le (le_of_lt hz)))
      (fun z hz ↦ hM (x₀ + z) (add_nonneg hx₀_pos.le (le_of_lt hz)))
      (fun z hz ↦ ?_)
    have hz_pos : 0 < x₀ + z := add_pos hx₀_pos hz
    have husc_at : UpperSemicontinuousAt U (x₀ + z) := fun c hc ↦ by
      have h := hU_usc (x₀ + z) hz_pos.le c hc
      rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hz_pos)] at h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_u : ∀ᶠ k : ℕ in atTop, U (xs k + z) < U (x₀ + z) + ε :=
      (hxs.add tendsto_const_nhds).eventually (husc_at (U (x₀ + z) + ε) (by linarith))
    have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ U (xs k + z)) :=
      ⟨-M, eventually_atTop.mpr ⟨0, fun k _ ↦ show -M ≤ U (xs k + z) from
        (abs_le.mp (hM (xs k + z) (add_nonneg (hxs_in k).1.le (le_of_lt hz)))).1⟩⟩
    exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le (hev_u.mono fun k hk ↦ hk.le)
  have hμ_real : (p.jumpMeasure.restrict (Ioi (0 : ℝ))).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]; simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L : ℝ := (p.σ ^ 2 / 2) * x₀ ^ 2 * X 1 + (p.a * x₀ - p.c) * q - p.lam * U x₀
  have hε2 : 0 < ε / (2 * p.lam) := div_pos hε (by positivity [p.lam_pos])
  have hev_loc : ∀ᶠ k : ℕ in atTop,
      (p.σ ^ 2 / 2) * (xs k) ^ 2 * Xs k 1 + (p.a * xs k - p.c) * ps k - p.lam * U (xs k) <
        L + ε / 2 :=
    (Metric.tendsto_nhds.mp hloc_lim (ε / 2) (half_pos hε)).mono fun k hk ↦ by
      rw [Real.dist_eq, abs_lt] at hk; linarith
  have hbdd_int_above : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure) :=
    ⟨M, eventually_atTop.mpr ⟨0, fun k _ ↦ show
      ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure ≤ M by
      calc ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure
            ≤ ∫ _ : ℝ, M ∂(p.jumpMeasure.restrict (Ioi 0)) := by
              refine integral_mono_ae
                (integrableOn_Ioi_of_upperSemicontinuousOn_bdd p hM hU_usc (hxs_in k).1.le)
                (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
              exact (abs_le.mp (hM (xs k + z) (add_nonneg (hxs_in k).1.le (le_of_lt hz)))).2
          _ = M := by simp [integral_const, hμ_real]⟩⟩
  have hev_int : ∀ᶠ k : ℕ in atTop,
      ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure <
        ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure + ε / (2 * p.lam) :=
    eventually_lt_of_limsup_lt (by linarith) hbdd_int_above
  obtain ⟨k, hk1, hk2⟩ := (hev_loc.and hev_int).exists
  have hmul_lam : p.lam * (∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure + ε / (2 * p.lam)) =
      p.lam * ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure + ε / 2 := by
    field_simp [p.lam_pos.ne']
  have hk_step := hseq k
  have hk_mul : p.lam * ∫ z in Ioi (0 : ℝ), U (xs k + z) ∂p.jumpMeasure <
      p.lam * ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure + ε / 2 := by
    linarith [mul_lt_mul_of_pos_left hk2 p.lam_pos]
  linarith [show 0 < L + p.lam * ∫ z in Ioi (0 : ℝ), U (x₀ + z) ∂p.jumpMeasure + ε by linarith]

private lemma isViscositySubsolution_neg_of_supersolution {p : ModelParams} {V : ℝ → ℝ}
    (hV_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |V u| ≤ M)
    (hlsc : LowerSemicontinuousOn V (Ici 0)) (hsup : IsViscositySupersolution p V) :
    IsViscositySubsolution p (fun x : ℝ ↦ -V x) := by
  obtain ⟨M, hM⟩ := hV_bdd
  rw [isViscositySubsolution_def]
  intro x₀ hx₀ φ hφ heq ⟨ε, hε, hloc, hglob⟩
  have husc : UpperSemicontinuousOn (fun x : ℝ ↦ -V x) (Ici 0) := hlsc.neg
  have hφ_neg : IsTestFunction (fun x : ℝ ↦ -φ x) := by
    simpa using hφ.const_mul (-1)
  have heq' : lscEnv V x₀ = (-φ) x₀ := by
    have h1 := uscEnv_eq_of_upperSemicontinuousWithinAt (fun u hu ↦ by simpa using hM u hu)
      hx₀.le (husc x₀ hx₀.le)
    have h2 := lscEnv_eq_of_lowerSemicontinuousWithinAt hM hx₀.le (hlsc x₀ hx₀.le)
    simp only [Pi.neg_apply] at h1 ⊢
    linarith
  have htouch' : ∃ ε' : ℝ, 0 < ε' ∧
      (∀ x ∈ Ioo (x₀ - ε') (x₀ + ε'), 0 ≤ x → (-φ) x ≤ lscEnv V x) ∧
      (∀ x : ℝ, x₀ ≤ x → (-φ) x ≤ lscEnv V x) := by
    refine ⟨ε, hε, fun x hx hx0 ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hloc x hx hx0
      rw [uscEnv_eq_of_upperSemicontinuousWithinAt (fun u hu ↦ by simpa using hM u hu)
        hx0 (husc x hx0)] at h1
      rw [lscEnv_eq_of_lowerSemicontinuousWithinAt hM hx0 (hlsc x hx0)]
      simp only [Pi.neg_apply] at h1 ⊢
      linarith
    · have hx0 : 0 ≤ x := hx₀.le.trans hx
      have h1 := hglob x hx
      rw [uscEnv_eq_of_upperSemicontinuousWithinAt (fun u hu ↦ by simpa using hM u hu)
        hx0 (husc x hx0)] at h1
      rw [lscEnv_eq_of_lowerSemicontinuousWithinAt hM hx0 (hlsc x hx0)]
      simp only [Pi.neg_apply] at h1 ⊢
      linarith
  rw [isViscositySupersolution_def] at hsup
  have hvisc := hsup x₀ hx₀ (fun x : ℝ ↦ -φ x) hφ_neg heq' htouch'
  rw [ideOperator_eq_sub_lam p hφ_neg hx₀.le] at hvisc
  rw [ideOperator_eq_sub_lam p hφ hx₀.le]
  have hd1 : deriv (fun x : ℝ ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
  have hd2 : deriv (deriv (fun x : ℝ ↦ -φ x)) x₀ = -deriv (deriv φ) x₀ := by
    have hfn : (deriv fun x : ℝ ↦ -φ x) = fun x : ℝ ↦ -deriv φ x :=
      funext fun x ↦ deriv.neg
    rw [hfn]
    exact deriv.neg
  have hint : ∫ y in Ioi (0 : ℝ), (-φ (x₀ + y)) ∂p.jumpMeasure =
      -∫ y in Ioi (0 : ℝ), φ (x₀ + y) ∂p.jumpMeasure := integral_neg _
  rw [hd1, hd2, hint] at hvisc
  linarith

/-- **Closed lower semijet to non-local IDE inequality**: dual of `closedUpperSemijet_ide_ineq`
for a bounded lower semicontinuous viscosity supersolution `V` on `[0, ∞)`. -/
theorem closedLowerSemijet_ide_ineq (p : ModelParams) {V : ℝ → ℝ}
    (hV_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |V u| ≤ M)
    (hlsc : LowerSemicontinuousOn V (Ici 0)) (hV_sup : IsViscositySupersolution p V)
    {R y₀ q : ℝ} {Y : ℝ →L[ℝ] ℝ} (hy₀_pos : 0 < y₀)
    (hq : (q, Y) ∈ closedLowerSemijet (Ioo 0 R) V y₀) :
    (p.σ ^ 2 / 2) * y₀ ^ 2 * Y 1 + (p.a * y₀ - p.c) * q - p.lam * V y₀ +
      p.lam * ∫ z in Ioi (0 : ℝ), V (y₀ + z) ∂p.jumpMeasure ≤ 0 := by
  obtain ⟨M, hM⟩ := hV_bdd
  have hsub := isViscositySubsolution_neg_of_supersolution ⟨M, hM⟩ hlsc hV_sup
  have hq_neg : (-q, -Y) ∈ closedUpperSemijet (Ioo 0 R) (-V) y₀ :=
    mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq
  have hres := closedUpperSemijet_ide_ineq p (U := fun x : ℝ ↦ -V x)
    ⟨M, fun u hu ↦ by simpa using hM u hu⟩ hlsc.neg hsub hy₀_pos hq_neg
  have hint : ∫ z in Ioi (0 : ℝ), (-V (y₀ + z)) ∂p.jumpMeasure =
      -∫ z in Ioi (0 : ℝ), V (y₀ + z) ∂p.jumpMeasure := integral_neg _
  simp only [neg_apply, hint] at hres
  linarith

end Papers.arxiv_2604_02518
