module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.DenominatorMinusBounds
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.LinearizedOperator
import Papers.arxiv_2606_01358.LinearizedOperatorL2
import Papers.arxiv_2606_01358.ResonantSets

/-!
# Dispersive, Trilinear Collision, and Space-Time Duhamel Estimates for Inhomogeneous Kinetic FPUT

Formalizes the analytic dispersive, fixed-$x$ trilinear collision, and space-time Duhamel estimates
used to establish unconditional $\varepsilon^{-4}$-lifespan local well-posedness for the spatially
inhomogeneous kinetic FPUT equation (Section 8.2 / Theorem 9 of Pierre Germain, Joonhyun La, and
Angeliki Menegaki, *A review on the kinetic theory of oscillator chains*, `arXiv:2606.01358v1`)
under standard Lean axioms:

* Fixed-$\xi_0$ resonant involution (`fputResonantMap_fputFourthFreq`,
  `fputFourthFreq_fputFourthFreq`, `lintegral_fputWeight_fixed_fst_swap`) and quasi-measure
  preservation (`quasiMeasurePreserving_fputFourthFreq_fst`).
* Fixed-$x$ weighted trilinear collision bounds in $L^\infty_\xi$, $L^1_\xi$, and $L^2_\xi$
  (`dispHalfL1`, `lintegral_fputCollisionTrilinearIntegrand_le`,
  `integrable_fputCollisionTrilinearIntegrand`, `abs_fputCollisionTrilinear_le`,
  `lintegral_fputCollisionTrilinear_le`, `eLpNorm_two_fputCollisionTrilinear_le`).
* One-dimensional acoustic dispersive transport identities and time-convolution bounds
  (`lintegral_disp_mul_transport_eq`, `lintegral_disp_mul_transport_le`,
  `lintegral_disp_rpow_half_mul_transport_le`, `lintegral_inv_sqrt_sub_mul_sqrt_one_add_le`,
  `lintegral_inv_sqrt_one_add_le`, `lintegral_inv_one_add_le`, `eLpNorm_two_lintegral_le`).
See `InhomogeneousDuhamelBounds` for the space-time dispersive norm `InhomDispBound`,
trilinear Duhamel operator `duhamelTril`, closed estimate `inhomDispBound_duhamelTril`, and clean
initial-data representative `exists_clean_initial_rep`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosInhomDisp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoInhomDisp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Fixed-$\xi_0$ Resonant Involution and Quasi-Measure Preservation -/

section FixedFstInvolution

private lemma measurable_fputResonantMap_uncurry_id :
    Measurable (Function.uncurry fputResonantMap) :=
  measurable_uncurry_fputResonantMap

/-- Joint measurability of `PhononBoltzmann.fputFourthFreq` on $\mathbb{T} \times \mathbb{T}$. -/
theorem measurable_uncurry_fputFourthFreq :
    Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_uncurry_id.comp measurable_swap

private lemma measurable_fputFourthFreq_fst (ξ₀ : T) : Measurable (fputFourthFreq ξ₀) :=
  (show fputFourthFreq ξ₀ = fun ξ₂ ↦ ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ from
    funext (fputFourthFreq_def ξ₀)) ▸
    ((measurable_const.add (measurable_fputResonantMap_fst ξ₀)).sub measurable_id)

private lemma measurable_fputDenominatorPlus_uncurry_id :
    Measurable (Function.uncurry fputDenominatorPlus) := by
  have hm0 : Measurable (fun p : T × T ↦ toIcoTwoPi p.1 / 2) :=
    (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
  have hm2 : Measurable (fun p : T × T ↦ toIcoTwoPi p.2 / 2) :=
    (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
  rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
      (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
        4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
    funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
  fun_prop

/-- Joint measurability of `fputResonantWeight` on $\mathbb{T} \times \mathbb{T}$. -/
theorem measurable_uncurry_fputResonantWeight :
    Measurable (Function.uncurry fputResonantWeight) := by
  have h1 := measurable_fputResonantMap_uncurry_id
  have h3 := measurable_uncurry_fputFourthFreq
  have h0 : Measurable (fun p : T × T ↦ fputDispersion p.1) :=
    measurable_fputDispersion.comp measurable_fst
  have h2 : Measurable (fun p : T × T ↦ fputDispersion p.2) :=
    measurable_fputDispersion.comp measurable_snd
  have hd1 := measurable_fputDispersion.comp h1
  have hd3 := measurable_fputDispersion.comp h3
  have hF := Real.continuous_sqrt.measurable.comp measurable_fputDenominatorPlus_uncurry_id
  change Measurable fun p : T × T ↦ fputResonantWeight p.1 p.2
  rw [show (fun p : T × T ↦ fputResonantWeight p.1 p.2) = fun p : T × T ↦
      fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
        fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2) from
    funext fun p ↦ fputResonantWeight_def p.1 p.2]
  fun_prop

private lemma fputResonant_swap_pair {ξ₀ ξ₂ : T} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    fputResonantMap ξ₀ (fputFourthFreq ξ₀ ξ₂) = fputResonantMap ξ₀ ξ₂ ∧
      fputFourthFreq ξ₀ (fputFourthFreq ξ₀ ξ₂) = ξ₂ := by
  have heff : (ξ₀, fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂) ∈
      effectiveCubicResonantSet fputDispersion := by
    rw [effectiveCubicResonantSet_fputDispersion_eq]
    exact ⟨(ξ₀, ξ₂), ⟨h₀, h₂, hne⟩, rfl⟩
  have hswap : (ξ₀, fputResonantMap ξ₀ ξ₂, fputFourthFreq ξ₀ ξ₂, ξ₂) ∈
      effectiveCubicResonantSet fputDispersion := by
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff ⊢
    rcases heff with ⟨⟨hmom, hmod⟩, hnt⟩
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul] at hmom hmod ⊢
    refine ⟨⟨hmom.trans (by abel), by linarith⟩, ?_⟩
    rintro (⟨h30, h21⟩ | ⟨h31, h20⟩)
    · exact hnt (Or.inr ⟨h21, h30⟩)
    · exact hnt (Or.inl ⟨h20, h31⟩)
  rw [effectiveCubicResonantSet_fputDispersion_eq] at hswap
  rcases hswap with ⟨⟨p₀, p₂⟩, _, hEq⟩
  obtain ⟨rfl, h1, rfl, h3⟩ := by simpa [Prod.ext_iff] using hEq
  exact ⟨h1, h3⟩

/-- Fixed-$\xi_0$ invariance of `fputResonantMap` under the fourth-frequency involution. -/
theorem fputResonantMap_fputFourthFreq {ξ₀ ξ₂ : AddCircle (2 * Real.pi)}
    (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    fputResonantMap ξ₀ (fputFourthFreq ξ₀ ξ₂) = fputResonantMap ξ₀ ξ₂ :=
  (fputResonant_swap_pair h₀ h₂ hne).1

/-- Fixed-$\xi_0$ involutivity of `fputFourthFreq`. -/
theorem fputFourthFreq_fputFourthFreq {ξ₀ ξ₂ : AddCircle (2 * Real.pi)}
    (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    fputFourthFreq ξ₀ (fputFourthFreq ξ₀ ξ₂) = ξ₂ :=
  (fputResonant_swap_pair h₀ h₂ hne).2

/-- Fixed-$\xi_0$ resonant swap symmetry for Lebesgue integrals against the collision weight. -/
theorem lintegral_fputWeight_fixed_fst_swap (ξ₀ : AddCircle (2 * Real.pi))
    {H : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ξ₂, H (fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂) *
        ENNReal.ofReal (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
          fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) ∂brillouinMeasure =
      ∫⁻ ξ₂, H (fputResonantMap ξ₀ ξ₂, fputFourthFreq ξ₀ ξ₂, ξ₂) *
        ENNReal.ofReal (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
          fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) ∂brillouinMeasure := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputDispersion_zero]
  set w : T → ℝ≥0∞ := fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂)
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp (measurable_fputResonantWeight_fst ξ₀)
  have hm4 : Measurable (fputFourthFreq ξ₀) := measurable_fputFourthFreq_fst ξ₀
  set ν : Measure T := brillouinMeasure.withDensity w
  have hpos01 : ∀ ξ : T, 0 < (0 : ℝ) * fputDispersion ξ + 1 := fun _ ↦ by norm_num
  have hmp : MeasurePreserving (fputFourthFreq ξ₀) ν ν := by
    refine ⟨hm4, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hm4 hs]
    dsimp only [ν]
    rw [withDensity_apply _ (hm4 hs), withDensity_apply _ hs]
    set g : T → ℝ := s.indicator (1 : T → ℝ)
    have hg_int : Integrable g μB := (integrable_const (1 : ℝ)).indicator hs
    have hsw := fputK2_swap_symm hpos01 hg_int h₀
    have hrj : ∀ ξ : T, rayleighJeans fputDispersion 0 1 ξ = 1 := fun ξ ↦ by
      rw [rayleighJeans_def]; norm_num
    have hL_eq : (fun ξ₂ ↦ (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
          fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (rayleighJeans fputDispersion 0 1 (fputResonantMap ξ₀ ξ₂) *
            rayleighJeans fputDispersion 0 1 ξ₂) * g (fputFourthFreq ξ₀ ξ₂)) =
        fun ξ₂ ↦ ((fputFourthFreq ξ₀) ⁻¹' s).indicator (fputResonantWeight ξ₀) ξ₂ := by
      ext ξ₂; simp only [hrj, mul_one, ← fputResonantWeight_def]
      by_cases hmem : fputFourthFreq ξ₀ ξ₂ ∈ s
      · simp [g, hmem]
      · simp [g, hmem]
    have hR_eq : (fun ξ₂ ↦ fputK2Kernel 0 1 ξ₀ ξ₂ * g ξ₂) =
        fun ξ₂ ↦ s.indicator (fputResonantWeight ξ₀) ξ₂ := by
      ext ξ₂; rw [fputK2Kernel_def]; simp only [hrj, mul_one, ← fputResonantWeight_def]
      by_cases hmem : ξ₂ ∈ s <;> simp [g, hmem]
    have hL_int : Integrable (fun ξ₂ ↦ ((fputFourthFreq ξ₀) ⁻¹' s).indicator
        (fputResonantWeight ξ₀) ξ₂) μB := hL_eq ▸ hsw.1
    have hR_int : Integrable (fun ξ₂ ↦ s.indicator (fputResonantWeight ξ₀) ξ₂) μB := by
      have hK2 : Integrable (fun ξ₂ ↦ fputK2Kernel 0 1 ξ₀ ξ₂ * g ξ₂) μB := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ξ₂ ↦ ?_)
        · rw [hR_eq]
          exact (measurable_fputResonantWeight_fst ξ₀).indicator hs |>.aestronglyMeasurable
        · rw [congr_fun hR_eq ξ₂, Real.norm_eq_abs]
          by_cases hmem : ξ₂ ∈ s
          · rw [indicator_of_mem hmem, abs_of_nonneg (fputResonantWeight_nonneg _ _),
              fputResonantWeight_def]
            have h0 := fputDispersion_nonneg ξ₀; have h01 := fputDispersion_le_one ξ₀
            have h1 := fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂)
            have h11 := fputDispersion_le_one (fputResonantMap ξ₀ ξ₂)
            have h2 := fputDispersion_nonneg ξ₂; have h21 := fputDispersion_le_one ξ₂
            have h3 := fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)
            have h31 := fputDispersion_le_one (fputFourthFreq ξ₀ ξ₂)
            rcases eq_or_lt_of_le (mul_nonneg h0 h2) with hz | hpos
            · have hnum : fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
                  fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) = 0 := by
                calc fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
                      fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂)
                    = (fputDispersion ξ₀ * fputDispersion ξ₂) *
                        (fputDispersion (fputResonantMap ξ₀ ξ₂) *
                          fputDispersion (fputFourthFreq ξ₀ ξ₂)) := by ring
                  _ = 0 := by rw [← hz, zero_mul]
              rw [hnum, zero_div]; exact zero_le_one
            · have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
              have hsq : Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) ≤ 1 :=
                Real.sqrt_le_one.mpr (by nlinarith)
              have hposd : 0 < 2 * Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) := by
                positivity
              have hnum : fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
                  fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤
                  fputDispersion ξ₀ * fputDispersion ξ₂ := by
                have h13 : fputDispersion (fputResonantMap ξ₀ ξ₂) *
                    fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 := by nlinarith
                nlinarith
              calc _ ≤ fputDispersion ξ₀ * fputDispersion ξ₂ /
                    (2 * Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂)) :=
                  div_le_div₀ (by positivity) hnum hposd hden
                _ = Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) / 2 := by
                  have hne : Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) ≠ 0 :=
                    (Real.sqrt_pos.mpr hpos).ne'
                  field_simp [hne]; rw [Real.sq_sqrt hpos.le]
                _ ≤ 1 := by linarith
          · rw [indicator_of_notMem hmem, abs_zero]; exact zero_le_one
      exact hR_eq ▸ hK2
    have hboch : ∫ ξ₂, ((fputFourthFreq ξ₀) ⁻¹' s).indicator (fputResonantWeight ξ₀) ξ₂ ∂μB =
        ∫ ξ₂, s.indicator (fputResonantWeight ξ₀) ξ₂ ∂μB := by
      have h := hsw.2
      rw [fputLinearizedK2_def, hL_eq, hR_eq] at h; exact h
    have hnnL : 0 ≤ᵐ[μB] fun ξ₂ ↦ ((fputFourthFreq ξ₀) ⁻¹' s).indicator
        (fputResonantWeight ξ₀) ξ₂ := Eventually.of_forall fun ξ₂ ↦ by
      by_cases hmem : fputFourthFreq ξ₀ ξ₂ ∈ s
      · simp [hmem, fputResonantWeight_nonneg]
      · simp [hmem]
    have hnnR : 0 ≤ᵐ[μB] fun ξ₂ ↦ s.indicator (fputResonantWeight ξ₀) ξ₂ :=
      Eventually.of_forall fun ξ₂ ↦ by
        by_cases hmem : ξ₂ ∈ s
        · simp [hmem, fputResonantWeight_nonneg]
        · simp [hmem]
    have h1 := ofReal_integral_eq_lintegral_ofReal hL_int hnnL
    have h2 := ofReal_integral_eq_lintegral_ofReal hR_int hnnR
    rw [hboch, h2] at h1
    rw [← lintegral_indicator (hm4 hs), ← lintegral_indicator hs]
    refine (lintegral_congr fun ξ₂ ↦ ?_).trans (h1.symm.trans (lintegral_congr fun ξ₂ ↦ ?_))
    · by_cases hmem : fputFourthFreq ξ₀ ξ₂ ∈ s <;> simp [w, hmem]
    · by_cases hmem : ξ₂ ∈ s <;> simp [w, hmem]
  set f : T → ℝ≥0∞ := fun ξ₂ ↦ H (fputResonantMap ξ₀ ξ₂, fputFourthFreq ξ₀ ξ₂, ξ₂)
  have hfm : Measurable f :=
    hH.comp ((measurable_fputResonantMap_fst ξ₀).prodMk (hm4.prodMk measurable_id))
  have hcomp : ∫⁻ ξ₂, f (fputFourthFreq ξ₀ ξ₂) ∂ν = ∫⁻ ξ₂, f ξ₂ ∂ν :=
    hmp.lintegral_comp hfm
  have hae_μB : ∀ᵐ ξ₂ ∂μB, f (fputFourthFreq ξ₀ ξ₂) =
      H (fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂) := by
    have hne : ∀ᵐ ξ₂ ∂μB, ξ₀ ≠ ξ₂ :=
      ae_iff.mpr (by simpa [ne_comm] using brillouinMeasure_singleton ξ₀)
    filter_upwards [ae_ne_zero_brillouinMeasure, hne] with ξ₂ h₂ hne'
    dsimp only [f]
    rw [fputResonantMap_fputFourthFreq h₀ h₂ hne', fputFourthFreq_fputFourthFreq h₀ h₂ hne']
  have hae_ν : ∀ᵐ ξ₂ ∂ν, f (fputFourthFreq ξ₀ ξ₂) =
      H (fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂) :=
    (withDensity_absolutelyContinuous μB w).ae_eq hae_μB
  rw [lintegral_congr_ae hae_ν] at hcomp
  have hmL : Measurable (fun ξ₂ ↦ H (fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂)) :=
    hH.comp ((measurable_fputResonantMap_fst ξ₀).prodMk (measurable_id.prodMk hm4))
  dsimp only [ν] at hcomp
  rw [lintegral_withDensity_eq_lintegral_mul _ hwm hmL,
    lintegral_withDensity_eq_lintegral_mul _ hwm hfm] at hcomp
  simpa only [Pi.mul_apply, f, w, fputResonantWeight_def, mul_comm] using hcomp

/-- For every nonzero $\xi_0 \in \mathbb{T}$, the fourth-frequency section
$\xi_2 \mapsto \xi_0 + h(\xi_0, \xi_2) - \xi_2$ is quasi-measure-preserving for
`brillouinMeasure`. -/
theorem quasiMeasurePreserving_fputFourthFreq_fst {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) :
    QuasiMeasurePreserving (fputFourthFreq ξ₀) brillouinMeasure brillouinMeasure := by
  have hm4 : Measurable (fputFourthFreq ξ₀) := measurable_fputFourthFreq_fst ξ₀
  refine ⟨hm4.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ ?_⟩
  rw [Measure.map_apply hm4 hNm, ← lintegral_indicator_one (hm4 hNm)]
  have hH : Measurable (fun q : T × T × T ↦ N.indicator (1 : T → ℝ≥0∞) q.2.2) :=
    (measurable_const.indicator hNm).comp (measurable_snd.comp measurable_snd)
  have hsw := lintegral_fputWeight_fixed_fst_swap ξ₀ hH
  have hN_ae : ∀ᵐ ξ₂ ∂μB, N.indicator (1 : T → ℝ≥0∞) ξ₂ = 0 :=
    (ae_iff.mpr (by simpa using hN0)).mono fun ξ₂ hξ₂ ↦ indicator_of_notMem hξ₂ 1
  have hrhs0 : ∫⁻ ξ₂, N.indicator (1 : T → ℝ≥0∞) ξ₂ *
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) ∂μB = 0 :=
    (lintegral_congr_ae (hN_ae.mono fun ξ₂ hξ₂ ↦ by rw [hξ₂, zero_mul])).trans lintegral_zero
  simp only [← fputResonantWeight_def] at hsw
  rw [hrhs0] at hsw
  have hm_prod : Measurable (fun ξ₂ ↦ N.indicator (1 : T → ℝ≥0∞) (fputFourthFreq ξ₀ ξ₂) *
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂)) :=
    ((measurable_const.indicator hNm).comp hm4).mul
      (ENNReal.measurable_ofReal.comp (measurable_fputResonantWeight_fst ξ₀))
  have hae_prod0 : ∀ᵐ ξ₂ ∂μB, N.indicator (1 : T → ℝ≥0∞) (fputFourthFreq ξ₀ ξ₂) *
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) = 0 := (lintegral_eq_zero_iff hm_prod).mp hsw
  have hae_ne : ∀ᵐ ξ₂ ∂μB, ξ₂ ≠ 0 ∧ ξ₀ ≠ ξ₂ :=
    ae_ne_zero_brillouinMeasure.and
      (ae_iff.mpr (by simpa [ne_comm] using brillouinMeasure_singleton ξ₀))
  have hae_ind0 : ∀ᵐ ξ₂ ∂μB, ((fputFourthFreq ξ₀) ⁻¹' N).indicator (1 : T → ℝ≥0∞) ξ₂ = 0 := by
    filter_upwards [hae_prod0, hae_ne] with ξ₂ hprod ⟨h₂, hne⟩
    have hwt : ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (fputResonantWeight_pos h₀ h₂ hne)).ne'
    have h0 := (mul_eq_zero.mp hprod).resolve_right hwt
    by_cases hmem : fputFourthFreq ξ₀ ξ₂ ∈ N
    · simp [hmem] at h0
    · simp [hmem]
  exact (lintegral_congr_ae hae_ind0).trans lintegral_zero

end FixedFstInvolution

/-! ### 2. Fixed-$x$ Trilinear Collision Bounds -/

section FixedXTrilinearBounds

/-- Weighted $L^1(\mathbb{T})$ extended norm $\int_{\mathbb{T}} \omega(\xi)^{1/2} |u(\xi)|\,d\xi$.
-/
def dispHalfL1 (u : AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u ξ‖ₑ ∂brillouinMeasure

theorem dispHalfL1_def (u : AddCircle (2 * Real.pi) → ℝ) :
    dispHalfL1 u = ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      ‖u ξ‖ₑ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem dispHalfL1_zero : dispHalfL1 0 = 0 := by
  simp [dispHalfL1_def]

@[simp, grind =] theorem dispHalfL1_neg (u : AddCircle (2 * Real.pi) → ℝ) :
    dispHalfL1 (-u) = dispHalfL1 u := by
  simp [dispHalfL1_def]

theorem dispHalfL1_add_le {u v : AddCircle (2 * Real.pi) → ℝ} (hu : Measurable u) :
    dispHalfL1 (u + v) ≤ dispHalfL1 u + dispHalfL1 v := by
  rw [dispHalfL1_def, dispHalfL1_def, dispHalfL1_def]
  have hmu : Measurable (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u ξ‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)).mul hu.eNorm
  calc ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖(u + v) ξ‖ₑ ∂μB
      ≤ ∫⁻ ξ, (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u ξ‖ₑ +
          ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖v ξ‖ₑ) ∂μB :=
        lintegral_mono fun ξ ↦ by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (eNorm_add_le (u ξ) (v ξ)) zero_le
    _ = _ := lintegral_add_left hmu _

theorem dispHalfL1_sub_le {u v : AddCircle (2 * Real.pi) → ℝ} (hu : Measurable u) :
    dispHalfL1 (u - v) ≤ dispHalfL1 u + dispHalfL1 v := by
  simpa [sub_eq_add_neg, dispHalfL1_neg] using dispHalfL1_add_le (v := -v) hu

theorem dispHalfL1_eq_eLpNorm_one {u : AddCircle (2 * Real.pi) → ℝ}
    (hu : AEStronglyMeasurable u brillouinMeasure) :
    dispHalfL1 u = eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * u ξ) 1 brillouinMeasure := by
  have hm : AEStronglyMeasurable (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * u ξ) μB :=
    (measurable_fputDispersion.pow_const (1 / 2 : ℝ)).aestronglyMeasurable.mul hu
  rw [dispHalfL1_def, eLpNorm_one_eq_lintegral_eNorm hm]
  exact lintegral_congr fun ξ ↦ by
    rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (fputDispersion_nonneg ξ) _)]

private lemma disp_le_disp_rpow_half (ξ : T) : fputDispersion ξ ≤
    fputDispersion ξ ^ (1 / 2 : ℝ) := by
  have h0 := fputDispersion_nonneg ξ; have h1 := fputDispersion_le_one ξ
  rcases eq_or_lt_of_le h0 with hz | hp
  · rw [← hz]; simp
  · simpa using Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)

private lemma fputResonantWeight_le_half_rpow (ξ₀ ξ₂ : T) :
    fputResonantWeight ξ₀ ξ₂ ≤
      (1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion (fputResonantMap ξ₀ ξ₂) *
        fputDispersion ξ₂ ^ (1 / 2 : ℝ) * fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
  rw [fputResonantWeight_def]
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion (fputResonantMap ξ₀ ξ₂)
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion (fputFourthFreq ξ₀ ξ₂)
  have h0 : 0 ≤ ω₀ := fputDispersion_nonneg ξ₀
  have h1 : 0 ≤ ω₁ := fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂)
  have h2 : 0 ≤ ω₂ := fputDispersion_nonneg ξ₂
  have h3 : 0 ≤ ω₃ := fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)
  rcases eq_or_lt_of_le h0 with hz0 | hp0
  · rw [← hz0]; simp
  rcases eq_or_lt_of_le h2 with hz2 | hp2
  · rw [← hz2]; simp
  have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
  have hsq : Real.sqrt (ω₀ * ω₂) = ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h0 h2]
  have hpos_d : 0 < 2 * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ)) := by positivity
  have hdiv : ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤
      ω₀ * ω₁ * ω₂ * ω₃ / (2 * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ))) :=
    div_le_div_of_nonneg_left (by positivity) hpos_d (hsq ▸ hden)
  refine hdiv.trans_eq ?_
  have hw0 : (ω₀ ^ (1 / 2 : ℝ)) ^ 2 = ω₀ := by
    rw [sq, ← Real.rpow_add hp0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hw2 : (ω₂ ^ (1 / 2 : ℝ)) ^ 2 = ω₂ := by
    rw [sq, ← Real.rpow_add hp2, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hp0' : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
  have hp2' : ω₂ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp2 _).ne'
  field_simp [hp0', hp2']
  rw [hw0, hw2]
  ring

private lemma fputWeight_enorm_bound_v {A_u A_w : ℝ} (hAu : 0 ≤ A_u) (_hAw : 0 ≤ A_w)
    {u v w : T → ℝ} (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) (ξ₀ ξ₂ : T) :
    ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ *
        ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u *
        (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖v ξ₂‖ₑ) * ENNReal.ofReal A_w) ∧
    ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ *
        ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u *
        (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖v ξ₂‖ₑ) * ENNReal.ofReal A_w) := by
  have hW := fputResonantWeight_le_half_rpow ξ₀ ξ₂
  have hw0_1 : fputDispersion ξ₀ ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
  have hw1_1 : fputDispersion (fputResonantMap ξ₀ ξ₂) ≤ 1 := fputDispersion_le_one _
  have hw1_h := disp_le_disp_rpow_half (fputResonantMap ξ₀ ξ₂)
  have hw3_h := disp_le_disp_rpow_half (fputFourthFreq ξ₀ ξ₂)
  have hnn : ∀ ξ, 0 ≤ fputDispersion ξ ^ (1 / 2 : ℝ) := fun ξ ↦
    Real.rpow_nonneg (fputDispersion_nonneg ξ) _
  have hd0 := fputDispersion_nonneg ξ₀
  have hd1 := fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂)
  have hd2 := fputDispersion_nonneg ξ₂
  have hd3 := fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)
  have hnn0 := hnn ξ₀
  have hnn1 := hnn (fputResonantMap ξ₀ ξ₂)
  have hnn2 := hnn ξ₂
  have hnn3 := hnn (fputFourthFreq ξ₀ ξ₂)
  constructor
  · simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (fputResonantWeight_nonneg _ _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul hAu, ← ENNReal.ofReal_mul (hnn _),
      ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg hAu (mul_nonneg (hnn _) (abs_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    calc fputResonantWeight ξ₀ ξ₂ * (|u (fputResonantMap ξ₀ ξ₂)| * |v ξ₂| *
            |w (fputFourthFreq ξ₀ ξ₂)|)
        ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion (fputResonantMap ξ₀ ξ₂) *
            fputDispersion ξ₂ ^ (1 / 2 : ℝ) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) *
            (|u (fputResonantMap ξ₀ ξ₂)| * |v ξ₂| * |w (fputFourthFreq ξ₀ ξ₂)|) :=
          mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ ((1 / 2 : ℝ) * 1 * fputDispersion (fputResonantMap ξ₀ ξ₂) ^ (1 / 2 : ℝ) *
            fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
            fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ (1 / 2 : ℝ)) *
            (|u (fputResonantMap ξ₀ ξ₂)| * |v ξ₂| * |w (fputFourthFreq ξ₀ ξ₂)|) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((fputDispersion (fputResonantMap ξ₀ ξ₂) ^ (1 / 2 : ℝ) *
            |u (fputResonantMap ξ₀ ξ₂)|) * (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |v ξ₂|) *
            (fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ (1 / 2 : ℝ) * |w (fputFourthFreq ξ₀ ξ₂)|)) :=
          by ring
      _ ≤ (1 / 2 : ℝ) * (A_u * (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |v ξ₂|) * A_w) := by
          gcongr
          · exact hu _
          · exact hw _
  · simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (fputResonantWeight_nonneg _ _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul hAu, ← ENNReal.ofReal_mul (hnn _),
      ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg hAu (mul_nonneg (hnn _) (abs_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    calc fputResonantWeight ξ₀ ξ₂ * (|u ξ₀| * |v ξ₂| * |w (fputFourthFreq ξ₀ ξ₂)|)
        ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion (fputResonantMap ξ₀ ξ₂) *
            fputDispersion ξ₂ ^ (1 / 2 : ℝ) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) *
            (|u ξ₀| * |v ξ₂| * |w (fputFourthFreq ξ₀ ξ₂)|) :=
          mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * 1 *
            fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
            fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ (1 / 2 : ℝ)) *
            (|u ξ₀| * |v ξ₂| * |w (fputFourthFreq ξ₀ ξ₂)|) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((fputDispersion ξ₀ ^ (1 / 2 : ℝ) * |u ξ₀|) *
            (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |v ξ₂|) *
            (fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ (1 / 2 : ℝ) * |w (fputFourthFreq ξ₀ ξ₂)|)) :=
          by ring
      _ ≤ (1 / 2 : ℝ) * (A_u * (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |v ξ₂|) * A_w) := by
          gcongr
          · exact hu _
          · exact hw _

private lemma fputWeight_enorm_bound_w {A_u A_v : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v)
    {u v w : T → ℝ} (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v) (ξ₀ ξ₂ : T) :
    ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ *
        ‖w ξ₂‖ₑ) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) *
        (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖w ξ₂‖ₑ)) := by
  have hW := fputResonantWeight_le_half_rpow ξ₀ ξ₂
  have hw1_h := disp_le_disp_rpow_half (fputResonantMap ξ₀ ξ₂)
  have hw3_1 : fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 := fputDispersion_le_one _
  have hnn : ∀ ξ, 0 ≤ fputDispersion ξ ^ (1 / 2 : ℝ) := fun ξ ↦
    Real.rpow_nonneg (fputDispersion_nonneg ξ) _
  have hd1 := fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂)
  have hd3 := fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)
  have hnn0 := hnn ξ₀
  have hnn1 := hnn (fputResonantMap ξ₀ ξ₂)
  have hnn2 := hnn ξ₂
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (fputResonantWeight_nonneg _ _),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (mul_nonneg hAu hAv), ← ENNReal.ofReal_mul (hnn _),
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc fputResonantWeight ξ₀ ξ₂ * (|u ξ₀| * |v (fputResonantMap ξ₀ ξ₂)| * |w ξ₂|)
      ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion (fputResonantMap ξ₀ ξ₂) *
          fputDispersion ξ₂ ^ (1 / 2 : ℝ) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) *
          (|u ξ₀| * |v (fputResonantMap ξ₀ ξ₂)| * |w ξ₂|) :=
        mul_le_mul_of_nonneg_right hW (by positivity)
    _ ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) *
          fputDispersion (fputResonantMap ξ₀ ξ₂) ^ (1 / 2 : ℝ) *
          fputDispersion ξ₂ ^ (1 / 2 : ℝ) * 1) *
          (|u ξ₀| * |v (fputResonantMap ξ₀ ξ₂)| * |w ξ₂|) := by
        gcongr
    _ = (1 / 2 : ℝ) * (((fputDispersion ξ₀ ^ (1 / 2 : ℝ) * |u ξ₀|) *
          (fputDispersion (fputResonantMap ξ₀ ξ₂) ^ (1 / 2 : ℝ) * |v (fputResonantMap ξ₀ ξ₂)|)) *
          (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |w ξ₂|)) := by ring
    _ ≤ (1 / 2 : ℝ) * (A_u * A_v * (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |w ξ₂|)) := by
        gcongr
        · exact hu _
        · exact hv _

private lemma enorm_fputCollisionTrilinearIntegrand_le (u v w : T → ℝ) (ξ₀ ξ₂ : T) :
    ‖fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂‖ₑ ≤
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
          (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) +
        ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
          (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) +
        ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
          (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w ξ₂‖ₑ) +
        ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
          (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) := by
  rw [fputCollisionTrilinearIntegrand_def]; dsimp only
  rw [← fputResonantWeight_def, eNorm_mul, Real.eNorm_eq_ofReal (fputResonantWeight_nonneg _ _)]
  have h1 : ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
      u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) - u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂ -
      u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w (fputFourthFreq ξ₀ ξ₂)‖ₑ ≤
      ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
        u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) - u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂‖ₑ +
      ‖u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w (fputFourthFreq ξ₀ ξ₂)‖ₑ := eNorm_sub_le
  have h2 : ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
      u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) - u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂‖ₑ ≤
      ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
        u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂)‖ₑ +
      ‖u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂‖ₑ := eNorm_sub_le
  have h3 : ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
      u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂)‖ₑ ≤
      ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂)‖ₑ +
      ‖u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂)‖ₑ := eNorm_add_le _ _
  have hsum : ‖u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
      u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) - u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂ -
      u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w (fputFourthFreq ξ₀ ξ₂)‖ₑ ≤
      ‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ +
        ‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ +
        ‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w ξ₂‖ₑ +
        ‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ := by
    have := h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    simpa only [eNorm_mul] using this
  refine (mul_le_mul_of_nonneg_left hsum zero_le).trans_eq ?_; ring

/-- Pointwise-in-$\xi_0$ $L^1(\mathbb{T})$ bound for `fputCollisionTrilinearIntegrand`. -/
theorem lintegral_fputCollisionTrilinearIntegrand_le
    {u v w : AddCircle (2 * Real.pi) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hw_m : Measurable w) {A_u A_v A_w : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v) (hAw : 0 ≤ A_w)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) (ξ₀ : AddCircle (2 * Real.pi)) :
    ∫⁻ ξ₂, ‖fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂‖ₑ ∂brillouinMeasure ≤
      ENNReal.ofReal 2 * (dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
        ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
        ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
  have ht1 : ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) ∂μB ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) := by
    refine (lintegral_mono fun ξ₂ ↦ (fputWeight_enorm_bound_v hAu hAw hu hw ξ₀ ξ₂).1).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dispHalfL1_def]
  have ht2 : ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) ∂μB ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) := by
    refine (lintegral_mono fun ξ₂ ↦ (fputWeight_enorm_bound_v hAu hAw hu hw ξ₀ ξ₂).2).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dispHalfL1_def]
  have ht3 : ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w ξ₂‖ₑ) ∂μB ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
    refine (lintegral_mono fun ξ₂ ↦ fputWeight_enorm_bound_w hAu hAv hu hv ξ₀ ξ₂).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dispHalfL1_def]
  have ht4 : ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) ∂μB ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
    have hH : Measurable (fun q : T × T × T ↦ ‖u ξ₀‖ₑ * ‖v q.1‖ₑ * ‖w q.2.2‖ₑ) :=
      (measurable_const.mul (hv_m.eNorm.comp measurable_fst)).mul
        (hw_m.eNorm.comp (measurable_snd.comp measurable_snd))
    have hsw := lintegral_fputWeight_fixed_fst_swap ξ₀ hH
    simp only [← fputResonantWeight_def,
      mul_comm _ (ENNReal.ofReal (fputResonantWeight ξ₀ _))] at hsw
    exact hsw.le.trans ht3
  have hmW : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂)) :=
    ENNReal.measurable_ofReal.comp (measurable_fputResonantWeight_fst ξ₀)
  have hm1 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ)) :=
    hmW.mul (((hu_m.eNorm.comp (measurable_fputResonantMap_fst ξ₀)).mul hv_m.eNorm).mul
      (hw_m.eNorm.comp (measurable_fputFourthFreq_fst ξ₀)))
  have hm2 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ)) :=
    hmW.mul ((measurable_const.mul hv_m.eNorm).mul
      (hw_m.eNorm.comp (measurable_fputFourthFreq_fst ξ₀)))
  have hm3 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w ξ₂‖ₑ)) :=
    hmW.mul ((measurable_const.mul (hv_m.eNorm.comp (measurable_fputResonantMap_fst ξ₀))).mul
      hw_m.eNorm)
  have hm12 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) +
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ)) := hm1.add hm2
  have hm123 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) +
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v ξ₂‖ₑ * ‖w (fputFourthFreq ξ₀ ξ₂)‖ₑ) +
      ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      (‖u ξ₀‖ₑ * ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ * ‖w ξ₂‖ₑ)) := hm12.add hm3
  have hsum : ∫⁻ ξ₂, ‖fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂‖ₑ ∂μB ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) +
        ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) +
        ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) +
        ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
    refine (lintegral_mono (enorm_fputCollisionTrilinearIntegrand_le u v w ξ₀)).trans ?_
    rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
    exact add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) +
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w) =
      ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h34 : ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) +
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) =
      ENNReal.ofReal (A_u * A_v) * dispHalfL1 w := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h1_le_2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc ∫⁻ ξ₂, ‖fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂‖ₑ ∂μB
      ≤ ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
          ENNReal.ofReal (A_u * A_v) * dispHalfL1 w := by
        simpa only [add_assoc, h12, h34] using hsum
    _ ≤ dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
          ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
          ENNReal.ofReal (A_u * A_v) * dispHalfL1 w := by
        rw [add_assoc]; exact le_add_self
    _ ≤ ENNReal.ofReal 2 * (dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
          ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
          ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
        simpa using mul_le_mul_of_nonneg_right h1_le_2 zero_le

/-- Integrability of `fputCollisionTrilinearIntegrand u v w ξ₀` at every $\xi_0 \in \mathbb{T}$
from $\omega^{1/2}$-weighted $L^\infty$ and $L^1$ bounds. -/
theorem integrable_fputCollisionTrilinearIntegrand
    {u v w : AddCircle (2 * Real.pi) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hw_m : Measurable w) {A_u A_v A_w : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v) (hAw : 0 ≤ A_w)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w)
    (hLu : dispHalfL1 u < ⊤) (hLv : dispHalfL1 v < ⊤) (hLw : dispHalfL1 w < ⊤)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    Integrable (fputCollisionTrilinearIntegrand u v w ξ₀) brillouinMeasure := by
  have hm : Measurable (fputCollisionTrilinearIntegrand u v w ξ₀) := by
    have h1 := measurable_fputResonantMap_fst ξ₀
    have h3 := measurable_fputFourthFreq_fst ξ₀
    have hW := measurable_fputResonantWeight_fst ξ₀
    have hu1 := hu_m.comp h1; have hv1 := hv_m.comp h1; have hw3 := hw_m.comp h3
    rw [show fputCollisionTrilinearIntegrand u v w ξ₀ = fun ξ₂ ↦
        fputResonantWeight ξ₀ ξ₂ * (u (fputResonantMap ξ₀ ξ₂) * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) +
          u ξ₀ * v ξ₂ * w (fputFourthFreq ξ₀ ξ₂) - u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w ξ₂ -
          u ξ₀ * v (fputResonantMap ξ₀ ξ₂) * w (fputFourthFreq ξ₀ ξ₂)) from
      funext fun ξ₂ ↦ by rw [fputCollisionTrilinearIntegrand_def, fputResonantWeight_def]]
    fun_prop
  refine ⟨hm.aestronglyMeasurable,
    (lintegral_fputCollisionTrilinearIntegrand_le hu_m hv_m hw_m hAu hAv hAw hu hv hw ξ₀).trans_lt
      ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top hLu ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLv) ENNReal.ofReal_lt_top⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLw⟩)

/-- Pointwise extended-norm bound for `fputCollisionTrilinear u v w ξ₀`. -/
theorem abs_fputCollisionTrilinear_le
    {u v w : AddCircle (2 * Real.pi) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hw_m : Measurable w) {A_u A_v A_w : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v) (hAw : 0 ≤ A_w)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) (ξ₀ : AddCircle (2 * Real.pi)) :
    ‖fputCollisionTrilinear u v w ξ₀‖ₑ ≤
      ENNReal.ofReal 2 * (dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
        ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
        ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) := by
  rw [fputCollisionTrilinear_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_fputCollisionTrilinearIntegrand_le hu_m hv_m hw_m hAu hAv hAw hu hv hw ξ₀)

private lemma fputWeight_enorm_bound_prod {A_c : ℝ} (_hAc : 0 ≤ A_c) {a b c : T → ℝ}
    (hc : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |c ξ| ≤ A_c) (ξ₀ ξ₂ ξ_c : T)
    (hξc : ξ_c = fputResonantMap ξ₀ ξ₂ ∨ ξ_c = fputFourthFreq ξ₀ ξ₂) :
    ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * (‖a ξ₀‖ₑ * ‖b ξ₂‖ₑ * ‖c ξ_c‖ₑ) ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ((ENNReal.ofReal (fputDispersion ξ₀ ^ (1 / 2 : ℝ)) * ‖a ξ₀‖ₑ) *
          (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖b ξ₂‖ₑ) * ENNReal.ofReal A_c) := by
  have hW := fputResonantWeight_le_half_rpow ξ₀ ξ₂
  have hnn : ∀ ξ, 0 ≤ fputDispersion ξ ^ (1 / 2 : ℝ) := fun ξ ↦
    Real.rpow_nonneg (fputDispersion_nonneg ξ) _
  have hnn0 := hnn ξ₀
  have hnn2 := hnn ξ₂
  have hfac : fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤
      fputDispersion ξ_c ^ (1 / 2 : ℝ) := by
    rcases hξc with rfl | rfl
    · exact (mul_le_of_le_one_right (fputDispersion_nonneg _) (fputDispersion_le_one _)).trans
        (disp_le_disp_rpow_half _)
    · exact (mul_le_of_le_one_left (fputDispersion_nonneg _) (fputDispersion_le_one _)).trans
        (disp_le_disp_rpow_half _)
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (fputResonantWeight_nonneg _ _),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (hnn _),
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (hnn _) (abs_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hnn _) (abs_nonneg _))
      (mul_nonneg (hnn _) (abs_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  have hW' : fputResonantWeight ξ₀ ξ₂ ≤ (1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) *
      fputDispersion ξ₂ ^ (1 / 2 : ℝ) * fputDispersion ξ_c ^ (1 / 2 : ℝ) := by
    calc fputResonantWeight ξ₀ ξ₂
        ≤ (1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
            (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) := by
          linarith [hW]
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  calc fputResonantWeight ξ₀ ξ₂ * (|a ξ₀| * |b ξ₂| * |c ξ_c|)
      ≤ ((1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
          fputDispersion ξ_c ^ (1 / 2 : ℝ)) * (|a ξ₀| * |b ξ₂| * |c ξ_c|) :=
        mul_le_mul_of_nonneg_right hW' (by positivity)
    _ = (1 / 2 : ℝ) * ((fputDispersion ξ₀ ^ (1 / 2 : ℝ) * |a ξ₀|) *
          (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |b ξ₂|) *
          (fputDispersion ξ_c ^ (1 / 2 : ℝ) * |c ξ_c|)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((fputDispersion ξ₀ ^ (1 / 2 : ℝ) * |a ξ₀|) *
          (fputDispersion ξ₂ ^ (1 / 2 : ℝ) * |b ξ₂|) * A_c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc _) (by positivity)) (by norm_num)

private lemma lintegral_prod_dispHalf_bound {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b)
    (C : ℝ≥0∞) :
    ∫⁻ p : T × T, ENNReal.ofReal (1 / 2 : ℝ) *
        ((ENNReal.ofReal (fputDispersion p.1 ^ (1 / 2 : ℝ)) * ‖a p.1‖ₑ) *
          (ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) * ‖b p.2‖ₑ) * C)
        ∂(brillouinMeasure.prod brillouinMeasure) =
      ENNReal.ofReal (1 / 2 : ℝ) * (dispHalfL1 a * dispHalfL1 b * C) := by
  have hma : Measurable (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖a ξ‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)).mul ha.eNorm
  have hmb : Measurable (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖b ξ‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)).mul hb.eNorm
  have hmp : Measurable (fun p : T × T ↦
      (ENNReal.ofReal (fputDispersion p.1 ^ (1 / 2 : ℝ)) * ‖a p.1‖ₑ) *
        (ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) * ‖b p.2‖ₑ) * C) :=
    ((hma.comp measurable_fst).mul (hmb.comp measurable_snd)).mul measurable_const
  rw [lintegral_const_mul _ hmp, lintegral_prod _ hmp.aemeasurable]
  congr 1
  have hinner : ∀ ξ₁ : T,
      ∫⁻ ξ₂, (ENNReal.ofReal (fputDispersion ξ₁ ^ (1 / 2 : ℝ)) * ‖a ξ₁‖ₑ) *
        (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖b ξ₂‖ₑ) * C ∂μB =
      (ENNReal.ofReal (fputDispersion ξ₁ ^ (1 / 2 : ℝ)) * ‖a ξ₁‖ₑ) * (dispHalfL1 b * C) :=
        fun ξ₁ ↦ by
    have hmb1 : Measurable (fun ξ₂ ↦
        (ENNReal.ofReal (fputDispersion ξ₁ ^ (1 / 2 : ℝ)) * ‖a ξ₁‖ₑ) *
          (ENNReal.ofReal (fputDispersion ξ₂ ^ (1 / 2 : ℝ)) * ‖b ξ₂‖ₑ)) :=
      measurable_const.mul hmb
    rw [lintegral_mul_const _ hmb1, lintegral_const_mul _ hmb, dispHalfL1_def, mul_assoc]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hma, ← dispHalfL1_def a, mul_assoc]

private lemma measurable_fputCollisionTrilinearIntegrand_uncurry {u v w : T → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v) (hw_m : Measurable w) :
    Measurable (fun p : T × T ↦ fputCollisionTrilinearIntegrand u v w p.1 p.2) := by
  have h1 : Measurable (fun p : T × T ↦ fputResonantMap p.1 p.2) :=
    measurable_fputResonantMap_uncurry_id
  have h3 : Measurable (fun p : T × T ↦ fputFourthFreq p.1 p.2) :=
    measurable_uncurry_fputFourthFreq
  have hW : Measurable (fun p : T × T ↦ fputResonantWeight p.1 p.2) :=
    measurable_uncurry_fputResonantWeight
  have hu0 : Measurable (fun p : T × T ↦ u p.1) := hu_m.comp measurable_fst
  have hu1 : Measurable (fun p : T × T ↦ u (fputResonantMap p.1 p.2)) := hu_m.comp h1
  have hv1 : Measurable (fun p : T × T ↦ v (fputResonantMap p.1 p.2)) := hv_m.comp h1
  have hv2 : Measurable (fun p : T × T ↦ v p.2) := hv_m.comp measurable_snd
  have hw2 : Measurable (fun p : T × T ↦ w p.2) := hw_m.comp measurable_snd
  have hw3 : Measurable (fun p : T × T ↦ w (fputFourthFreq p.1 p.2)) := hw_m.comp h3
  rw [show (fun p : T × T ↦ fputCollisionTrilinearIntegrand u v w p.1 p.2) = fun p ↦
      fputResonantWeight p.1 p.2 * (u (fputResonantMap p.1 p.2) * v p.2 *
        w (fputFourthFreq p.1 p.2) + u p.1 * v p.2 * w (fputFourthFreq p.1 p.2) -
        u p.1 * v (fputResonantMap p.1 p.2) * w p.2 -
        u p.1 * v (fputResonantMap p.1 p.2) * w (fputFourthFreq p.1 p.2)) from
    funext fun p ↦ by rw [fputCollisionTrilinearIntegrand_def, fputResonantWeight_def]]
  exact hW.mul (((((hu1.mul hv2).mul hw3).add ((hu0.mul hv2).mul hw3)).sub
    ((hu0.mul hv1).mul hw2)).sub ((hu0.mul hv1).mul hw3))

private lemma lintegral_fputCollisionTrilinear_term1_le {u v w : T → ℝ} (hu_m : Measurable u)
    (hv_m : Measurable v) (hw_m : Measurable w) {A_v : ℝ} (hAv : 0 ≤ A_v)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v) :
    ∫⁻ p : T × T, ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u (fputResonantMap p.1 p.2)‖ₑ * ‖v p.2‖ₑ * ‖w (fputFourthFreq p.1 p.2)‖ₑ)
        ∂(brillouinMeasure.prod brillouinMeasure) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w) := by
  have hF : Measurable (fun q : T × T × T × T ↦ ‖u q.2.1‖ₑ * ‖v q.2.2.1‖ₑ * ‖w q.2.2.2‖ₑ) :=
    ((hu_m.eNorm.comp (measurable_fst.comp measurable_snd)).mul
      (hv_m.eNorm.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
      (hw_m.eNorm.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hinv := lintegral_fputWeight_involution hF
  simp only [← fputResonantWeight_def, mul_comm _ (ENNReal.ofReal (fputResonantWeight _ _))] at hinv
  rw [hinv]
  refine (lintegral_mono fun p ↦ ?_).trans_eq
    ((lintegral_prod_dispHalf_bound hu_m hw_m (ENNReal.ofReal A_v)).trans
      (by rw [mul_right_comm (dispHalfL1 u)]))
  have h := fputWeight_enorm_bound_prod hAv hv (a := u) (b := w) p.1 p.2 _ (Or.inr rfl)
  simpa only [mul_assoc, mul_comm ‖w p.2‖ₑ] using h

private lemma lintegral_fputCollisionTrilinear_term4_le {u v w : T → ℝ} (hu_m : Measurable u)
    (hv_m : Measurable v) (hw_m : Measurable w) {A_u : ℝ} (hAu : 0 ≤ A_u)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u) :
    ∫⁻ p : T × T, ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u p.1‖ₑ * ‖v (fputResonantMap p.1 p.2)‖ₑ * ‖w (fputFourthFreq p.1 p.2)‖ₑ)
        ∂(brillouinMeasure.prod brillouinMeasure) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal A_u * dispHalfL1 v * dispHalfL1 w) := by
  have hF : Measurable (fun q : T × T × T × T ↦ ‖u q.1‖ₑ * ‖v q.2.1‖ₑ * ‖w q.2.2.2‖ₑ) :=
    ((hu_m.eNorm.comp measurable_fst).mul
      (hv_m.eNorm.comp (measurable_fst.comp measurable_snd))).mul
      (hw_m.eNorm.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hinv := lintegral_fputWeight_involution hF
  simp only [← fputResonantWeight_def, mul_comm _ (ENNReal.ofReal (fputResonantWeight _ _))] at hinv
  rw [hinv]
  refine (lintegral_mono fun p ↦ ?_).trans_eq
    ((lintegral_prod_dispHalf_bound hv_m hw_m (ENNReal.ofReal A_u)).trans
      (by rw [mul_comm (dispHalfL1 v * dispHalfL1 w), mul_assoc]))
  have h := fputWeight_enorm_bound_prod hAu hu (a := v) (b := w) p.1 p.2 _ (Or.inl rfl)
  simpa only [mul_assoc, mul_left_comm ‖u (fputResonantMap p.1 p.2)‖ₑ,
    mul_comm ‖u (fputResonantMap p.1 p.2)‖ₑ] using h

private lemma lintegral_add4_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ≥0∞} (h1 : Measurable f₁) (h2 : Measurable f₂) (h3 : Measurable f₃)
    {a₁ a₂ a₃ a₄ : ℝ≥0∞}
    (ht1 : ∫⁻ x, f₁ x ∂μ ≤ a₁) (ht2 : ∫⁻ x, f₂ x ∂μ ≤ a₂)
    (ht3 : ∫⁻ x, f₃ x ∂μ ≤ a₃) (ht4 : ∫⁻ x, f₄ x ∂μ ≤ a₄) :
    ∫⁻ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ ≤ a₁ + a₂ + a₃ + a₄ := by
  have h12 : Measurable (fun x ↦ f₁ x + f₂ x) := h1.add h2
  have h123 : Measurable (fun x ↦ f₁ x + f₂ x + f₃ x) := h12.add h3
  rw [lintegral_add_left h123, lintegral_add_left h12, lintegral_add_left h1]
  exact add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4

private lemma ennreal_half_sum_le (X Y Z : ℝ≥0∞) :
    ENNReal.ofReal (1 / 2 : ℝ) * Y + ENNReal.ofReal (1 / 2 : ℝ) * Z +
      ENNReal.ofReal (1 / 2 : ℝ) * Y + ENNReal.ofReal (1 / 2 : ℝ) * X ≤
      ENNReal.ofReal 2 * (X + Y + Z) := by
  have hhalf_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ (1 : ℝ≥0∞) :=
    ENNReal.ofReal_le_one.mpr (by norm_num)
  have h1_le_2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h2half : ENNReal.ofReal (1 / 2 : ℝ) * Y + ENNReal.ofReal (1 / 2 : ℝ) * Y = Y := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hre : ENNReal.ofReal (1 / 2 : ℝ) * Y + ENNReal.ofReal (1 / 2 : ℝ) * Z +
      ENNReal.ofReal (1 / 2 : ℝ) * Y + ENNReal.ofReal (1 / 2 : ℝ) * X =
      ENNReal.ofReal (1 / 2 : ℝ) * X + (ENNReal.ofReal (1 / 2 : ℝ) * Y +
        ENNReal.ofReal (1 / 2 : ℝ) * Y) + ENNReal.ofReal (1 / 2 : ℝ) * Z := by ring
  rw [hre, h2half]
  calc ENNReal.ofReal (1 / 2 : ℝ) * X + Y + ENNReal.ofReal (1 / 2 : ℝ) * Z
      ≤ 1 * X + Y + 1 * Z :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hhalf_le zero_le) le_rfl)
          (mul_le_mul_of_nonneg_right hhalf_le zero_le)
    _ = 1 * (X + Y + Z) := by simp only [one_mul]
    _ ≤ ENNReal.ofReal 2 * (X + Y + Z) := mul_le_mul_of_nonneg_right h1_le_2 zero_le

private lemma lintegral_fputCollisionTrilinear_term2_le {u v w : T → ℝ} (hu_m : Measurable u)
    (hv_m : Measurable v) {A_w : ℝ} (hAw : 0 ≤ A_w)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) :
    ∫⁻ p : T × T, ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u p.1‖ₑ * ‖v p.2‖ₑ * ‖w (fputFourthFreq p.1 p.2)‖ₑ)
        ∂(brillouinMeasure.prod brillouinMeasure) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (dispHalfL1 u * dispHalfL1 v * ENNReal.ofReal A_w) := by
  refine (lintegral_mono fun p ↦ ?_).trans_eq
    (lintegral_prod_dispHalf_bound hu_m hv_m (ENNReal.ofReal A_w))
  exact fputWeight_enorm_bound_prod hAw hw (a := u) (b := v) p.1 p.2
    (fputFourthFreq p.1 p.2) (Or.inr rfl)

private lemma lintegral_fputCollisionTrilinear_term3_le {u v w : T → ℝ} (hu_m : Measurable u)
    (hw_m : Measurable w) {A_v : ℝ} (hAv : 0 ≤ A_v)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v) :
    ∫⁻ p : T × T, ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u p.1‖ₑ * ‖v (fputResonantMap p.1 p.2)‖ₑ * ‖w p.2‖ₑ)
        ∂(brillouinMeasure.prod brillouinMeasure) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w) := by
  refine (lintegral_mono fun p ↦ ?_).trans_eq
    ((lintegral_prod_dispHalf_bound hu_m hw_m (ENNReal.ofReal A_v)).trans
      (by rw [mul_right_comm (dispHalfL1 u)]))
  have h := fputWeight_enorm_bound_prod hAv hv (a := u) (b := w) p.1 p.2 _ (Or.inl rfl)
  rw [mul_right_comm ‖u p.1‖ₑ ‖v (fputResonantMap p.1 p.2)‖ₑ ‖w p.2‖ₑ]
  exact h

/-- $L^1(\mathbb{T})$ bound for `fputCollisionTrilinear u v w`. -/
theorem lintegral_fputCollisionTrilinear_le
    {u v w : AddCircle (2 * Real.pi) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hw_m : Measurable w) {A_u A_v A_w : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v) (hAw : 0 ≤ A_w)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) :
    ∫⁻ ξ₀, ‖fputCollisionTrilinear u v w ξ₀‖ₑ ∂brillouinMeasure ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal A_u * dispHalfL1 v * dispHalfL1 w +
        dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w +
        dispHalfL1 u * dispHalfL1 v * ENNReal.ofReal A_w) := by
  have hm_int : Measurable (fun p : T × T ↦ ‖fputCollisionTrilinearIntegrand u v w p.1 p.2‖ₑ) :=
    (measurable_fputCollisionTrilinearIntegrand_uncurry hu_m hv_m hw_m).eNorm
  have hton : ∫⁻ ξ₀, ‖fputCollisionTrilinear u v w ξ₀‖ₑ ∂μB ≤
      ∫⁻ p : T × T, ‖fputCollisionTrilinearIntegrand u v w p.1 p.2‖ₑ
        ∂(brillouinMeasure.prod brillouinMeasure) := by
    rw [lintegral_prod _ hm_int.aemeasurable]
    exact lintegral_mono fun ξ₀ ↦ by
      rw [fputCollisionTrilinear_def]; exact eNorm_integral_le_lintegral_eNorm _
  have ht1 := lintegral_fputCollisionTrilinear_term1_le hu_m hv_m hw_m hAv hv
  have ht2 := lintegral_fputCollisionTrilinear_term2_le hu_m hv_m hAw hw
  have ht3 := lintegral_fputCollisionTrilinear_term3_le hu_m hw_m hAv hv
  have ht4 := lintegral_fputCollisionTrilinear_term4_le hu_m hv_m hw_m hAu hu
  have hmW : Measurable (fun p : T × T ↦ ENNReal.ofReal (fputResonantWeight p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp measurable_uncurry_fputResonantWeight
  have hm1 : Measurable (fun p : T × T ↦ ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u (fputResonantMap p.1 p.2)‖ₑ * ‖v p.2‖ₑ * ‖w (fputFourthFreq p.1 p.2)‖ₑ)) :=
    hmW.mul (((hu_m.eNorm.comp measurable_fputResonantMap_uncurry_id).mul
      (hv_m.eNorm.comp measurable_snd)).mul (hw_m.eNorm.comp measurable_uncurry_fputFourthFreq))
  have hm2 : Measurable (fun p : T × T ↦ ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u p.1‖ₑ * ‖v p.2‖ₑ * ‖w (fputFourthFreq p.1 p.2)‖ₑ)) :=
    hmW.mul (((hu_m.eNorm.comp measurable_fst).mul (hv_m.eNorm.comp measurable_snd)).mul
      (hw_m.eNorm.comp measurable_uncurry_fputFourthFreq))
  have hm3 : Measurable (fun p : T × T ↦ ENNReal.ofReal (fputResonantWeight p.1 p.2) *
      (‖u p.1‖ₑ * ‖v (fputResonantMap p.1 p.2)‖ₑ * ‖w p.2‖ₑ)) :=
    hmW.mul (((hu_m.eNorm.comp measurable_fst).mul
      (hv_m.eNorm.comp measurable_fputResonantMap_uncurry_id)).mul (hw_m.eNorm.comp measurable_snd))
  exact (hton.trans ((lintegral_mono fun p : T × T ↦
    enorm_fputCollisionTrilinearIntegrand_le u v w p.1 p.2).trans
      (lintegral_add4_le hm1 hm2 hm3 ht1 ht2 ht3 ht4))).trans
    (ennreal_half_sum_le (ENNReal.ofReal A_u * dispHalfL1 v * dispHalfL1 w)
      (dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w)
      (dispHalfL1 u * dispHalfL1 v * ENNReal.ofReal A_w))

/-- $L^2(\mathbb{T})$ interpolation bound for `fputCollisionTrilinear u v w`. -/
theorem eLpNorm_two_fputCollisionTrilinear_le
    {u v w : AddCircle (2 * Real.pi) → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hw_m : Measurable w) {A_u A_v A_w : ℝ} (hAu : 0 ≤ A_u) (hAv : 0 ≤ A_v) (hAw : 0 ≤ A_w)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A_u)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ A_v)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ A_w) :
    eLpNorm (fputCollisionTrilinear u v w) 2 brillouinMeasure ≤
      ENNReal.ofReal 2 *
        (dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
          ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
          ENNReal.ofReal (A_u * A_v) * dispHalfL1 w) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal A_u * dispHalfL1 v * dispHalfL1 w +
          dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w +
          dispHalfL1 u * dispHalfL1 v * ENNReal.ofReal A_w) ^ (1 / 2 : ℝ) := by
  have hm_prod := measurable_fputCollisionTrilinearIntegrand_uncurry hu_m hv_m hw_m
  have hm_tril : Measurable (fputCollisionTrilinear u v w) :=
    (show fputCollisionTrilinear u v w = fun ξ₀ ↦ ∫ ξ₂, fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂
      ∂μB from funext (fputCollisionTrilinear_def u v w)) ▸
      hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  set S_inf := dispHalfL1 u * ENNReal.ofReal (A_v * A_w) +
    ENNReal.ofReal A_u * dispHalfL1 v * ENNReal.ofReal A_w +
    ENNReal.ofReal (A_u * A_v) * dispHalfL1 w
  set S_one := ENNReal.ofReal A_u * dispHalfL1 v * dispHalfL1 w +
    dispHalfL1 u * ENNReal.ofReal A_v * dispHalfL1 w +
    dispHalfL1 u * dispHalfL1 v * ENNReal.ofReal A_w
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm_tril.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hsq : ∫⁻ ξ₀, ‖fputCollisionTrilinear u v w ξ₀‖ₑ ^ (2 : ℝ) ∂μB ≤
      (ENNReal.ofReal 2 * S_inf) * (ENNReal.ofReal 2 * S_one) := by
    calc ∫⁻ ξ₀, ‖fputCollisionTrilinear u v w ξ₀‖ₑ ^ (2 : ℝ) ∂μB
        ≤ ∫⁻ ξ₀, (ENNReal.ofReal 2 * S_inf) * ‖fputCollisionTrilinear u v w ξ₀‖ₑ ∂μB :=
          lintegral_mono fun ξ₀ ↦ by
            have hpow : ‖fputCollisionTrilinear u v w ξ₀‖ₑ ^ (2 : ℝ) =
                ‖fputCollisionTrilinear u v w ξ₀‖ₑ * ‖fputCollisionTrilinear u v w ξ₀‖ₑ := by
              rw [ENNReal.rpow_ofNat, sq]
            rw [hpow]
            exact mul_le_mul_of_nonneg_right
              (abs_fputCollisionTrilinear_le hu_m hv_m hw_m hAu hAv hAw hu hv hw ξ₀) zero_le
      _ = (ENNReal.ofReal 2 * S_inf) * ∫⁻ ξ₀, ‖fputCollisionTrilinear u v w ξ₀‖ₑ ∂μB :=
          lintegral_const_mul _ hm_tril.eNorm
      _ ≤ (ENNReal.ofReal 2 * S_inf) * (ENNReal.ofReal 2 * S_one) :=
          mul_le_mul_of_nonneg_left
            (lintegral_fputCollisionTrilinear_le hu_m hv_m hw_m hAu hAv hAw hu hv hw) zero_le
  refine (ENNReal.rpow_le_rpow hsq (by positivity)).trans_eq ?_
  rw [show (ENNReal.ofReal 2 * S_inf) * (ENNReal.ofReal 2 * S_one) =
      (ENNReal.ofReal 2 ^ (2 : ℝ)) * (S_inf * S_one) by
        rw [ENNReal.rpow_ofNat, sq]; ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one, mul_assoc]

end FixedXTrilinearBounds

/-! ### 3. 1D Acoustic Dispersive Estimates and Time-Convolution Bounds -/

section AcousticDispersiveEstimates

/-- Exact 1D acoustic dispersive change-of-variables identity on the Brillouin torus. -/
theorem lintegral_disp_mul_transport_eq {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {G : ℝ → ℝ≥0∞} (_hG : Measurable G) :
    ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ) * G (x - τ * fputGroupVelocity ξ) ∂brillouinMeasure =
      ENNReal.ofReal (4 / τ) * ∫⁻ y in Ioo (x - τ / 2) (x + τ / 2), G y ∂volume := by
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  set φ : ℝ → ℝ := fun θ ↦ x - (τ / 2) * Real.cos (θ / 2)
  have hcongr : ∫⁻ θ in Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (fputDispersion (θ : T)) * G (x - τ * fputGroupVelocity (θ : T)) ∂volume =
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (Real.sin (θ / 2)) * G (φ θ) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ_ne : (θ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hθ.1.le, hθ.2⟩]; exact hθ.1
    rw [fputDispersion_coe_Ioo hθ, fputGroupVelocity_of_ne_zero hθ_ne,
      toIcoTwoPi_coe_of_mem ⟨hθ.1.le, hθ.2⟩]
    dsimp only [φ]; congr 2; ring
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt φ ((τ / 4) * Real.sin (θ / 2)) (Ioo 0 (2 * Real.pi)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.cos (t / 2)) (-(1 / 2) * Real.sin (θ / 2)) θ :=
      ((hasDerivAt_id' θ).div_const 2).cos.congr_deriv (by ring)
    exact ((h1.const_mul (τ / 2)).const_sub x).congr_deriv (by ring) |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioo 0 (2 * Real.pi)) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hc : Real.cos (θ₁ / 2) = Real.cos (θ₂ / 2) := by
      dsimp only [φ] at heq; nlinarith [hτ]
    have hdiv := Real.strictAntiOn_cos.injOn ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hc
    linarith
  have himg : φ '' Ioo 0 (2 * Real.pi) = Ioo (x - τ / 2) (x + τ / 2) := by
    ext y; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : -1 < Real.cos (θ / 2) := by
        have := Real.strictAntiOn_cos ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [hθ.2] : θ / 2 < Real.pi)
        simpa using this
      have h2 : Real.cos (θ / 2) < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1] : 0 < θ / 2)
        simpa using this
      exact ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      set c := (x - y) / (τ / 2)
      have hc1 : -1 < c := by dsimp [c]; rw [lt_div_iff₀ (by linarith)]; linarith
      have hc2 : c < 1 := by dsimp [c]; rw [div_lt_iff₀ (by linarith)]; linarith
      refine ⟨2 * Real.arccos c, ⟨by linarith [Real.arccos_pos.mpr hc2],
        by linarith [Real.arccos_lt_pi.mpr hc1]⟩, ?_⟩
      dsimp only [φ]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos hc1.le hc2.le]
      dsimp only [c]; field_simp [hτ.ne']; ring
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj G
  rw [himg] at hcov
  have hcov' : ∫⁻ y in Ioo (x - τ / 2) (x + τ / 2), G y ∂volume =
      ENNReal.ofReal (τ / 4) * ∫⁻ θ in Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (Real.sin (θ / 2)) * G (φ θ) ∂volume := by
    rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [abs_of_nonneg (mul_nonneg (by positivity) hs), ENNReal.ofReal_mul (by positivity),
      mul_assoc]
  rw [hcongr, hcov', ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (4 / τ) * (τ / 4) = 1 by field_simp [hτ.ne'], ENNReal.ofReal_one, one_mul]

/-- Pointwise-in-$x$ dispersive $L^2_x \to L^1_\xi(\omega\,d\xi)$ bound for free transport. -/
theorem lintegral_disp_mul_transport_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {M : ℝ → ℝ≥0∞} (hM : Measurable M) :
    ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ) * M (x - τ * fputGroupVelocity ξ) ∂brillouinMeasure ≤
      ENNReal.ofReal (4 / Real.sqrt τ) * eLpNorm M 2 volume := by
  rw [lintegral_disp_mul_transport_eq hτ x hM]
  set I := Ioo (x - τ / 2) (x + τ / 2)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume.restrict I)
    (f := fun _ ↦ (1 : ℝ≥0∞)) Real.HolderConjugate.two_two aemeasurable_const hM.aemeasurable
  have h1 : (∫⁻ _ in I, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt τ) := by
    simp only [ENNReal.one_rpow, setLIntegral_one, I, Real.volume_Ioo]
    rw [show x + τ / 2 - (x - τ / 2) = τ by ring,
      ENNReal.ofReal_rpow_of_nonneg hτ.le (by norm_num), Real.sqrt_eq_rpow]
  have h2 : (∫⁻ y in I, M y ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤ eLpNorm M 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hM.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral I _) (by positivity)
  have hInt : ∫⁻ y in I, M y ∂volume ≤ ENNReal.ofReal (Real.sqrt τ) * eLpNorm M 2 volume := by
    simpa only [Pi.mul_apply, one_mul, h1] using hcs.trans (mul_le_mul_of_nonneg_left h2 zero_le)
  refine (mul_le_mul_of_nonneg_left hInt zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hsq : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hτ.ne' hsq, mul_assoc, Real.mul_self_sqrt hτ.le]

/-- Pointwise-in-$x$ dispersive $L^2_x \to L^1_\xi(\omega^{1/2}\,d\xi)$ bound for free transport. -/
theorem lintegral_disp_rpow_half_mul_transport_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
        H (x - τ * fputGroupVelocity ξ) ∂brillouinMeasure ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) / Real.sqrt τ) * eLpNorm H 2 volume := by
  have hgm : Measurable (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      H (x - τ * fputGroupVelocity ξ)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)).mul
      (hH.comp (measurable_const.sub (measurable_const.mul measurable_fputGroupVelocity)))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μB) (f := fun _ ↦ (1 : ℝ≥0∞))
    Real.HolderConjugate.two_two aemeasurable_const hgm.aemeasurable
  have h1 : (∫⁻ _ : T, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, brillouinMeasure_univ]
    rw [ENNReal.ofReal_rpow_of_nonneg Real.two_pi_pos.le (by norm_num), Real.sqrt_eq_rpow]
  have hsq_int : ∫⁻ ξ, (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      H (x - τ * fputGroupVelocity ξ)) ^ (2 : ℝ) ∂μB =
      ENNReal.ofReal (4 / τ) * ∫⁻ y in Ioo (x - τ / 2) (x + τ / 2), H y ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_disp_mul_transport_eq hτ x (hH.pow_const (2 : ℝ))]
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) _) (by norm_num),
      ← Real.rpow_mul (fputDispersion_nonneg ξ), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one]
  have h2 : (∫⁻ ξ, (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      H (x - τ * fputGroupVelocity ξ)) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 / Real.sqrt τ) * eLpNorm H 2 volume := by
    rw [hsq_int, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hH.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  have hle : ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      H (x - τ * fputGroupVelocity ξ) ∂μB ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
        (ENNReal.ofReal (2 / Real.sqrt τ) * eLpNorm H 2 volume) := by
    simpa only [Pi.mul_apply, one_mul, h1] using hcs.trans (mul_le_mul_of_nonneg_left h2 zero_le)
  refine hle.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 2; ring

private lemma setLIntegral_inv_sqrt_Ioc {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ u in Ioc (0 : ℝ) a, ENNReal.ofReal (1 / Real.sqrt u) ∂volume =
      ENNReal.ofReal (2 * Real.sqrt a) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_on : IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt u) (Ioc 0 a) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint_iv
    refine h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hu.1.le, one_div]
  have hval : ∫ u in Ioc (0 : ℝ) a, 1 / Real.sqrt u ∂volume = 2 * Real.sqrt a := by
    rw [← intervalIntegral.integral_of_le ha]
    have hcongr : ∫ u in (0 : ℝ)..a, 1 / Real.sqrt u =
        ∫ u in (0 : ℝ)..a, u ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le ha] at hu
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hu.1.le]
    rw [hcongr, integral_rpow (Or.inl (by norm_num))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      Real.sqrt_eq_rpow]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun u : ℝ ↦ 1 / Real.sqrt u :=
    Eventually.of_forall fun u ↦ by positivity
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_on hnn]

/-- Time-convolution estimate $\int_0^t \frac{ds}{\sqrt{t - s}\sqrt{1 + s}} \le 4$ for $t \ge 0$.
-/
theorem lintegral_inv_sqrt_sub_mul_sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume ≤
      ENNReal.ofReal 4 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hsplit : Ioc (0 : ℝ) t = Ioc 0 (t / 2) ∪ Ioc (t / 2) t :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (t / 2)) (Ioc (t / 2) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
  have hst2_pos : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.mpr (by linarith)
  have hleft : ∫⁻ s in Ioc (0 : ℝ) (t / 2),
      ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ s in Ioc (0 : ℝ) (t / 2),
            ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume
        ≤ ∫⁻ s in Ioc (0 : ℝ) (t / 2),
            ENNReal.ofReal (1 / Real.sqrt (t / 2)) * ENNReal.ofReal (1 / Real.sqrt s) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos hst2_pos (Real.sqrt_pos.mpr hs.1))
            (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hs.2]))
              (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = ENNReal.ofReal (1 / Real.sqrt (t / 2)) *
            ∫⁻ s in Ioc (0 : ℝ) (t / 2), ENNReal.ofReal (1 / Real.sqrt s) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal 2 := by
          rw [setLIntegral_inv_sqrt_Ioc (by linarith), ← ENNReal.ofReal_mul (by positivity),
            show 1 / Real.sqrt (t / 2) * (2 * Real.sqrt (t / 2)) = 2 by field_simp [hst2_pos.ne']]
  have hright : ∫⁻ s in Ioc (t / 2) t,
      ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume ≤ ENNReal.ofReal 2 := by
    have hsub : ∫⁻ s in Ioc (t / 2) t, ENNReal.ofReal (1 / Real.sqrt (t - s)) ∂volume =
        ∫⁻ u in Ioc (0 : ℝ) (t / 2), ENNReal.ofReal (1 / Real.sqrt u) ∂volume := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        setLIntegral_const_sub_Ioo (f := fun u ↦ ENNReal.ofReal (1 / Real.sqrt u)),
        sub_self, show t - t / 2 = t / 2 by ring]
    calc ∫⁻ s in Ioc (t / 2) t,
            ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume
        ≤ ∫⁻ s in Ioc (t / 2) t,
            ENNReal.ofReal (1 / Real.sqrt (t / 2)) *
              ENNReal.ofReal (1 / Real.sqrt (t - s)) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          rcases eq_or_lt_of_le hs.2 with rfl | hslt
          · simp
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [one_div_mul_one_div, mul_comm (Real.sqrt (t / 2))]
          exact one_div_le_one_div_of_le
            (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hslt)) hst2_pos)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hs.1]))
              (Real.sqrt_nonneg _))
      _ = ENNReal.ofReal (1 / Real.sqrt (t / 2)) *
            ∫⁻ s in Ioc (t / 2) t, ENNReal.ofReal (1 / Real.sqrt (t - s)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal 2 := by
          rw [hsub, setLIntegral_inv_sqrt_Ioc (by linarith), ← ENNReal.ofReal_mul (by positivity),
            show 1 / Real.sqrt (t / 2) * (2 * Real.sqrt (t / 2)) = 2 by field_simp [hst2_pos.ne']]
  calc _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add hleft hright
    _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add zero_le_two zero_le_two]; norm_num

/-- Time-integral estimate $\int_0^t \frac{ds}{\sqrt{1 + s}} \le 2\sqrt{1 + t}$ for $t \ge 0$. -/
theorem lintegral_inv_sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / Real.sqrt (1 + s)) ∂volume ≤
      ENNReal.ofReal (2 * Real.sqrt (1 + t)) := by
  have hshift : ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / Real.sqrt (1 + s)) ∂volume =
      ∫⁻ u in Ioc (1 : ℝ) (1 + t), ENNReal.ofReal (1 / Real.sqrt u) ∂volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      setLIntegral_add_left_Ioo (f := fun u ↦ ENNReal.ofReal (1 / Real.sqrt u)), add_zero]
  rw [hshift]
  exact (lintegral_mono_set (Ioc_subset_Ioc_left zero_le_one)).trans_eq
    (setLIntegral_inv_sqrt_Ioc (by linarith))

/-- Time-integral estimate $\int_0^t \frac{ds}{1 + s} \le 2\sqrt{1 + t}$ for $t \ge 0$. -/
theorem lintegral_inv_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / (1 + s)) ∂volume ≤
      ENNReal.ofReal (2 * Real.sqrt (1 + t)) := by
  refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
    (lintegral_inv_sqrt_one_add_le ht)
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ 1 + s := by linarith [hs.1]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)

/-- $L^2$ Minkowski integral inequality for nonnegative measurable kernels on $\sigma$-finite
measure spaces. -/
theorem eLpNorm_two_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    eLpNorm (fun x ↦ ∫⁻ s, F s x ∂μ) 2 ν ≤ ∫⁻ s, eLpNorm (F s) 2 ν ∂μ := by
  have hmH : Measurable (fun x ↦ ∫⁻ s, F s x ∂μ) :=
    (hF.comp measurable_swap).lintegral_prod_right'
  have heq_lhs : eLpNorm (fun x ↦ ∫⁻ s, F s x ∂μ) 2 ν =
      (∫⁻ x, (∫⁻ s, F s x ∂μ) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmH.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  have heq_rhs : ∀ s, eLpNorm (F s) 2 ν = (∫⁻ x, F s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := fun s ↦ by
    have hms : Measurable (F s) := hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hms.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  rw [heq_lhs]; simp_rw [heq_rhs]
  set A := spanningSets μ; set B := spanningSets ν
  set Fn : ℕ → α → β → ℝ≥0∞ := fun n s x ↦
    (A n ×ˢ B n).indicator (fun p ↦ min (F p.1 p.2) n) (s, x)
  have hFn_m : ∀ n, Measurable (Function.uncurry (Fn n)) := fun n ↦
    (hF.min measurable_const).indicator
      ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hFn_mono : ∀ ⦃m n⦄, m ≤ n → ∀ s x, Fn m s x ≤ Fn n s x := fun m n hmn s x ↦ by
    dsimp only [Fn]
    by_cases hm : (s, x) ∈ A m ×ˢ B m
    · have hn : (s, x) ∈ A n ×ˢ B n :=
        ⟨monotone_spanningSets μ hmn hm.1, monotone_spanningSets ν hmn hm.2⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
      exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · rw [indicator_of_notMem hm]; exact zero_le
  have hFn_le : ∀ n s x, Fn n s x ≤ F s x := fun n s x ↦ by
    dsimp only [Fn]
    by_cases hm : (s, x) ∈ A n ×ˢ B n
    · rw [indicator_of_mem hm]; exact min_le_left _ _
    · rw [indicator_of_notMem hm]; exact zero_le
  have hFn_sup : ∀ s x, ⨆ n, Fn n s x = F s x := fun s x ↦ by
    refine le_antisymm (iSup_le fun n ↦ hFn_le n s x) ?_
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ s)
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
    set N := max n₁ n₂
    have hmemN : ∀ n ≥ N, (s, x) ∈ A n ×ˢ B n := fun n hn ↦
      ⟨monotone_spanningSets μ ((le_max_left _ _).trans hn) hn₁,
       monotone_spanningSets ν ((le_max_right _ _).trans hn) hn₂⟩
    by_cases htop : F s x = ⊤
    · rw [htop, ← ENNReal.iSup_natCast]
      refine iSup_le fun k ↦ le_iSup_of_le (max N k) ?_
      dsimp only [Fn]; rw [indicator_of_mem (hmemN _ (le_max_left _ _)), htop, min_top_left]
      exact Nat.cast_le.mpr (le_max_right _ _)
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt htop
      refine le_iSup_of_le (max N k) ?_
      dsimp only [Fn]; rw [indicator_of_mem (hmemN _ (le_max_left _ _))]
      exact le_min le_rfl (hk.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  set Hn : ℕ → β → ℝ≥0∞ := fun n x ↦ ∫⁻ s, Fn n s x ∂μ
  have hHn_m : ∀ n, Measurable (Hn n) := fun n ↦
    ((hFn_m n).comp measurable_swap).lintegral_prod_right'
  have hstep : ∀ n, (∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      ∫⁻ s, (∫⁻ x, F s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ∂μ := fun n ↦ by
    set In := (∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
    have hbd : ∀ x, Hn n x ≤ (B n).indicator (fun _ ↦ (n : ℝ≥0∞) * μ (A n)) x := fun x ↦ by
      dsimp only [Hn]
      by_cases hx : x ∈ B n
      · rw [indicator_of_mem hx]
        calc ∫⁻ s, Fn n s x ∂μ
            ≤ ∫⁻ s, (A n).indicator (fun _ ↦ (n : ℝ≥0∞)) s ∂μ := lintegral_mono fun s ↦ by
              dsimp only [Fn]
              by_cases hs : s ∈ A n
              · have hmem : (s, x) ∈ A n ×ˢ B n := ⟨hs, hx⟩
                rw [indicator_of_mem hmem, indicator_of_mem hs]; exact min_le_right _ _
              · have hnot : (s, x) ∉ A n ×ˢ B n := fun h ↦ hs h.1
                rw [indicator_of_notMem hnot, indicator_of_notMem hs]
          _ = (n : ℝ≥0∞) * μ (A n) := lintegral_indicator_const (measurableSet_spanningSets μ n) _
      · rw [indicator_of_notMem hx]
        exact (lintegral_mono fun s ↦ by
          dsimp only [Fn]
          have hnot : (s, x) ∉ A n ×ˢ B n := fun h ↦ hx h.2
          rw [indicator_of_notMem hnot]).trans_eq lintegral_zero
    have hsq_lt : ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν < ⊤ := by
      calc ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν
          ≤ ∫⁻ x, (B n).indicator (fun _ ↦ ((n : ℝ≥0∞) * μ (A n)) ^ (2 : ℝ)) x ∂ν :=
            lintegral_mono fun x ↦ by
              refine (ENNReal.rpow_le_rpow (hbd x) (by norm_num)).trans_eq ?_
              by_cases hx : x ∈ B n <;> simp [hx]
        _ = ((n : ℝ≥0∞) * μ (A n)) ^ (2 : ℝ) * ν (B n) :=
            lintegral_indicator_const (measurableSet_spanningSets ν n) _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_spanningSets_lt_top μ n)).ne)
            (measure_spanningSets_lt_top ν n)
    have hIn_lt : In < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsq_lt.ne
    rcases eq_or_ne In 0 with h0 | hne0
    · rw [h0]; exact zero_le
    have hsq_ne0 : ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν ≠ 0 := by
      intro hz; apply hne0; dsimp only [In]; rw [hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    have hsq_eq : In * In = ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν := by
      dsimp only [In]
      rw [← ENNReal.rpow_add _ _ hsq_ne0 hsq_lt.ne,
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hton : In * In ≤ (∫⁻ s, (∫⁻ x, F s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ∂μ) * In := by
      rw [hsq_eq]
      calc ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν
          = ∫⁻ x, (∫⁻ s, Fn n s x ∂μ) * Hn n x ∂ν := lintegral_congr fun x ↦ by
              rw [ENNReal.rpow_ofNat, sq]
        _ = ∫⁻ x, ∫⁻ s, Fn n s x * Hn n x ∂μ ∂ν := lintegral_congr fun x ↦
              (lintegral_mul_const _ ((hFn_m n).comp (measurable_id.prodMk measurable_const))).symm
        _ = ∫⁻ s, ∫⁻ x, Fn n s x * Hn n x ∂ν ∂μ :=
              lintegral_lintegral_swap (((hFn_m n).comp measurable_swap).mul
                ((hHn_m n).comp measurable_fst)).aemeasurable
        _ ≤ ∫⁻ s, (∫⁻ x, Fn n s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * In ∂μ :=
              lintegral_mono fun s ↦
                ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
                  ((hFn_m n).comp (measurable_const.prodMk measurable_id)).aemeasurable
                  (hHn_m n).aemeasurable
        _ ≤ ∫⁻ s, (∫⁻ x, F s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * In ∂μ :=
              lintegral_mono fun s ↦ mul_le_mul_of_nonneg_right
                (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦
                  ENNReal.rpow_le_rpow (hFn_le n s x) (by norm_num)) (by positivity)) zero_le
        _ = (∫⁻ s, (∫⁻ x, F s x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ∂μ) * In :=
              lintegral_mul_const _ (((hF.pow_const (2 : ℝ)).lintegral_prod_right').pow_const _)
    exact (ENNReal.mul_le_mul_iff_left hne0 hIn_lt.ne).mp hton
  have hHn_sup : ∀ x, ⨆ n, Hn n x = ∫⁻ s, F s x ∂μ := fun x ↦ by
    dsimp only [Hn]
    rw [← lintegral_iSup (f := fun n s ↦ Fn n s x)
      (fun n ↦ (hFn_m n).comp (measurable_id.prodMk measurable_const))
      (fun m n hmn s ↦ hFn_mono hmn s x)]
    exact lintegral_congr fun s ↦ hFn_sup s x
  have hl : ∫⁻ x, (∫⁻ s, F s x ∂μ) ^ (2 : ℝ) ∂ν = ⨆ n, ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν := by
    simp_rw [← hHn_sup]
    have h1 : ∀ x, (⨆ n, Hn n x) ^ (2 : ℝ) = ⨆ n, Hn n x ^ (2 : ℝ) := fun x ↦
      (ENNReal.orderIsoRpow 2 (by norm_num)).map_iSup (fun n ↦ Hn n x)
    simp_rw [h1]
    exact lintegral_iSup (fun n ↦ (hHn_m n).pow_const (2 : ℝ))
      (fun m n hmn x ↦ ENNReal.rpow_le_rpow (lintegral_mono fun s ↦ hFn_mono hmn s x) (by norm_num))
  rw [hl]
  have hsup_rpow : (⨆ n, ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) =
      ⨆ n, (∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    (ENNReal.orderIsoRpow (1 / 2) (by positivity)).map_iSup (fun n ↦ ∫⁻ x, Hn n x ^ (2 : ℝ) ∂ν)
  rw [hsup_rpow]
  exact iSup_le hstep

end AcousticDispersiveEstimates


end Papers.arxiv_2606_01358

end
end
