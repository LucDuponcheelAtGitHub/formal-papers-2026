module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Fading Logarithmic Integrability and Noise-Alignment KL Bounds for Section V Converse

Analytic and Gaussian Kullback–Leibler primitives supporting the non-cooperative sub-IVA
converse (Lemma 2, `isit2026_ver7.tex:779–947`) in Section V of Bi and Wigger
(`arXiv:2601.11844v1`):

1. **Bounded-support complex fading geometry, bad-slot counting, and log-integrability**:
   `IsBoundedFadingLaw.pos_H_max`, `ae_abs_le`, `ae_norm_sq_le`, `ae_ne_zero`,
   `integral_card_bad_fading_eq` giving the exact expected count of deep-fade slots
   $\{s : \|H_{j,t}(s)\| \le \delta\}$ under any atomless bounded fading law, plus
   `integrable_log_one_add_div_norm_sq`, `fadingNoiseConst`, and
   `integrable_and_integral_log_sum_norm_sq_div_le` under an explicit bounded-density
   hypothesis `∃ c : ℝ≥0, μ ≤ (c : ℝ≥0∞) • volume`.
2. **Complex AWGN tensorization and single-receiver Gaussian KL identity**: identification of
   `properComplexGaussianMeasure 0 1` with the product of `stdComplexGaussian`, block-diagonal
   product decoupling, and the exact closed-form KL divergence against an i.i.d. complex Gaussian
   reference of variance `1 + V`.
3. **Shear-cancellation mutual-information inequality**: exact evaluation of the post-shear noise
   mutual information $I(Z_j; \mathbf{Z}'_{\mathcal{F}}) = \sum_{s=1}^{\mathsf{n}}
   \log(1 + \sum_{p \in \mathcal{F}} |H_{p,t}(s) / H_{j,t}(s)|^2)$ and the full-shear bound
   `channelMutualInfo_prod_noise_shear_le` (while the $\delta$-truncated shear bound
   `channelMutualInfo_prod_noise_shear_trunc_le` lives in `ConverseNoiseTrunc.lean`).
4. **Product-input channel mutual-information chain rule**: decomposition of
   $I((V^{\mathrm{Rx}}, V^{\mathrm{Tx}}); \mathbf{Y}_j)$ into
   $I(V^{\mathrm{Rx}}; \mathbf{Y}_j) + \mathbb{E}[I(V^{\mathrm{Tx}}; \mathbf{Y}_j \mid
   V^{\mathrm{Rx}})]$ via Kemperman–Golden, plus the finite-alphabet entropy upper bound.

## Main declarations

- `IsBoundedFadingLaw.pos_H_max`, `IsBoundedFadingLaw.ae_norm_sq_le`,
  `IsBoundedFadingLaw.ae_ne_zero`, `integrable_log_one_add_div_norm_sq`,
  `fadingNoiseConst`, `integrable_and_integral_log_sum_norm_sq_div_le`,
  `integral_card_bad_fading_eq`.
- `properComplexGaussianMeasure_one_eq_pi`, `properComplexGaussianMeasure_fromBlocks_zero_eq_prod`,
  `klDiv_properComplexGaussian_one_diag`.
- `mutualInfo_shear_noise_slot_eq`, `mutualInfo_shear_noise_eq`,
  `channelMutualInfo_prod_noise_shear_le`,
  `mutualInfo_compProd_add_klDiv_comp`, `mutualInfo_compProd_eq_lintegral_klDiv`,
  `mutualInfo_compProd_le_lintegral_klDiv`, `mutualInfoRV_prod_chain_rule`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2, post-shear noise-cancellation step (`isit2026_ver7.tex:865–912`):
  `integrable_log_one_add_div_norm_sq`, `fadingNoiseConst`,
  `integrable_and_integral_log_sum_norm_sq_div_le`,
  `integral_card_bad_fading_eq`, `mutualInfo_shear_noise_eq`,
  `channelMutualInfo_prod_noise_shear_le`.
- Section V, Lemma 2, entropy chain decomposition (`isit2026_ver7.tex:832–848`):
  `klDiv_properComplexGaussian_one_diag`, `mutualInfoRV_prod_chain_rule`.

## Formalization Notes

- `integrable_log_one_add_div_norm_sq` and `integrable_and_integral_log_sum_norm_sq_div_le`
  take an explicit bounded Lebesgue density hypothesis `∃ c : ℝ≥0, μ ≤ (c : ℝ≥0∞) • volume`,
  while `integral_card_bad_fading_eq` and `ConverseNoiseTrunc.lean` allow Section V to hold
  assuming only `NullSingletonClass μ` (atomlessness) on `IsBoundedFadingLaw`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder RealInnerProductSpace

/-! ### 1. Bounded Fading Logarithmic Integrability -/

lemma IsBoundedFadingLaw.pos_H_max {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) : 0 < H_max := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : NullSingletonClass μ := hμ.nullSingletonClass_real
  by_contra h0
  have hH : H_max = 0 := by omega
  subst hH
  have hsub := hμ.support_subset
  have hIcc : Set.Icc (-((0 : ℕ) : ℝ)) ((0 : ℕ) : ℝ) = {0} := by
    ext x
    simp [le_antisymm_iff]
  rw [hIcc] at hsub
  have huniv : μ Set.univ ≤ 0 := by
    calc μ Set.univ
        ≤ μ {0} + μ ({0}ᶜ) := by
          rw [← Set.union_compl_self ({0} : Set ℝ)]
          exact measure_union_le _ _
      _ = 0 := by simp [hsub]
  have h1 : μ Set.univ = 1 := measure_univ
  rw [h1] at huniv
  exact one_ne_zero (le_antisymm huniv zero_le)

lemma IsBoundedFadingLaw.ae_abs_le {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) : ∀ᵐ x ∂μ, |x| ≤ (H_max : ℝ) := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ |x| ≤ (H_max : ℝ)} ⊆ (Set.Icc (-(H_max : ℝ)) (H_max : ℝ))ᶜ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, abs_le] at hx ⊢
    exact hx
  exact measure_mono_null hsub hμ.support_subset

lemma IsBoundedFadingLaw.ae_norm_sq_le {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ z ∂complexFadingMeasure μ, ‖z‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let e := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), |p.1| ≤ (H_max : ℝ) :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hμ.ae_abs_le
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), |p.2| ≤ (H_max : ℝ) :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hμ.ae_abs_le
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), ‖e p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
    filter_upwards [hae1, hae2] with p hp1 hp2
    have hre : (e p).re = p.1 := by
      change (Complex.equivRealProdCLM.symm p).re = p.1
      rw [Complex.equivRealProdCLM_symm_apply]
      simp
    have him : (e p).im = p.2 := by
      change (Complex.equivRealProdCLM.symm p).im = p.2
      rw [Complex.equivRealProdCLM_symm_apply]
      simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have h1 : p.1 * p.1 ≤ (H_max : ℝ) ^ 2 := by nlinarith [abs_le.mp hp1]
    have h2 : p.2 * p.2 ≤ (H_max : ℝ) ^ 2 := by nlinarith [abs_le.mp hp2]
    linarith
  rw [complexFadingMeasure_def, ae_map_iff e.measurable.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  exact hae_prod

lemma IsBoundedFadingLaw.ae_ne_zero {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ z ∂complexFadingMeasure μ, z ≠ 0 := by
  let _ : NullSingletonClass (complexFadingMeasure μ) := hμ.nullSingletonClass_complex
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact measure_singleton (0 : ℂ)

/-- Logarithmic integrability $\mathbb{E}[\log(1 + C / |Z|^2)] < \infty$ under any bounded-density
complex fading law `complexFadingMeasure μ` for every `C ≥ 0`. -/
theorem integrable_log_one_add_div_norm_sq {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (hμ_dens : ∃ c : ℝ≥0, μ ≤ (c : ℝ≥0∞) • volume)
    {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun z : ℂ ↦ Real.log (1 + C / ‖z‖ ^ 2)) (complexFadingMeasure μ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let e := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
  have hmeas_f : Measurable (fun z : ℂ ↦ Real.log (1 + C / ‖z‖ ^ 2)) := by fun_prop
  rw [complexFadingMeasure_def, integrable_map_measure hmeas_f.aestronglyMeasurable
    e.measurable.aemeasurable]
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.log (1 + C / (p.1 ^ 2 + p.2 ^ 2))
  have hg_eq : (fun p : ℝ × ℝ ↦ Real.log (1 + C / ‖e p‖ ^ 2)) = g := by
    ext p
    have hre : (e p).re = p.1 := by
      change (Complex.equivRealProdCLM.symm p).re = p.1
      rw [Complex.equivRealProdCLM_symm_apply]
      simp
    have him : (e p).im = p.2 := by
      change (Complex.equivRealProdCLM.symm p).im = p.2
      rw [Complex.equivRealProdCLM_symm_apply]
      simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    simp [g, sq]
  change Integrable (fun p : ℝ × ℝ ↦ Real.log (1 + C / ‖e p‖ ^ 2)) (μ.prod μ)
  rw [hg_eq]
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hC (by positivity)))
  refine ⟨(by fun_prop : Measurable g).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm_eq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖g p‖) = fun p ↦ ENNReal.ofReal (g p) := by
    ext p
    rw [Real.norm_of_nonneg (hg_nn p)]
  rw [hnorm_eq]
  let B : ℝ := (H_max : ℝ)
  have hB : 0 < B := Nat.cast_pos.mpr hμ.pos_H_max
  let S : Set (ℝ × ℝ) := Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hSc : (μ.prod μ) Sᶜ = 0 := by
    have hsub : Sᶜ ⊆ ((Set.Icc (-B) B)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (-B) B)ᶜ) := by
      intro p hp
      simp only [S, Set.mem_compl_iff, Set.mem_prod, not_and_or, Set.mem_union,
        Set.mem_univ, true_and, and_true] at hp ⊢
      exact hp
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ.support_subset, zero_mul]
    · rw [Measure.prod_prod, hμ.support_subset, mul_zero]
  obtain ⟨c, hc⟩ := hμ_dens
  have hprod_le : μ.prod μ ≤ ((c : ℝ≥0∞) ^ 2) • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    calc μ.prod μ
        ≤ ((c : ℝ≥0∞) • volume).prod ((c : ℝ≥0∞) • volume) := Measure.prod_mono hc hc
      _ = (c : ℝ≥0∞) • (volume.prod ((c : ℝ≥0∞) • volume)) := Measure.prod_smul_left _
      _ = ((c : ℝ≥0∞) * (c : ℝ≥0∞)) • (volume.prod volume) := by
            rw [Measure.prod_smul_right, smul_smul]
      _ = ((c : ℝ≥0∞) ^ 2) • (volume.prod volume) := by rw [sq]
  let Q : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Icc (-(B * (2⁻¹ : ℝ) ^ k)) (B * (2⁻¹ : ℝ) ^ k) ×ˢ
      Set.Icc (-(B * (2⁻¹ : ℝ) ^ k)) (B * (2⁻¹ : ℝ) ^ k)
  let D : ℕ → Set (ℝ × ℝ) := fun k ↦ Q k \ Q (k + 1)
  have hD_meas : ∀ k : ℕ, MeasurableSet (D k) := fun k ↦
    (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod measurableSet_Icc)
  have hS_cover : S \ {(0, 0)} ⊆ ⋃ k : ℕ, D k := by
    intro p hp
    rcases hp with ⟨hpS, hp0⟩
    have hm_pos : 0 < max |p.1| |p.2| := by
      by_contra hnot
      have hm0 : max |p.1| |p.2| ≤ 0 := not_lt.mp hnot
      have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hm0) (abs_nonneg _))
      have h2 : p.2 = 0 :=
        abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hm0) (abs_nonneg _))
      exact hp0 (Prod.ext h1 h2)
    have hm_le : max |p.1| |p.2| ≤ B := by
      simp only [S, Set.mem_prod, Set.mem_Icc] at hpS
      exact max_le (abs_le.mpr hpS.1) (abs_le.mpr hpS.2)
    have htend : Filter.Tendsto (fun n : ℕ ↦ B * (2⁻¹ : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
      have h2 := (h1.comp (Filter.tendsto_add_atTop_nat 1)).const_mul B
      simpa using h2
    have hex : ∃ n : ℕ, B * (2⁻¹ : ℝ) ^ (n + 1) < max |p.1| |p.2| :=
      (htend.eventually (gt_mem_nhds hm_pos)).exists
    classical
    let k := Nat.find hex
    have hk_lt : B * (2⁻¹ : ℝ) ^ (k + 1) < max |p.1| |p.2| := Nat.find_spec hex
    have hk_le : max |p.1| |p.2| ≤ B * (2⁻¹ : ℝ) ^ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, pow_zero, mul_one]
        exact hm_le
      · have hprev : ¬ B * (2⁻¹ : ℝ) ^ (k - 1 + 1) < max |p.1| |p.2| :=
          Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)
        rw [Nat.sub_add_cancel hkpos] at hprev
        exact not_lt.mp hprev
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · simp only [Q, Set.mem_prod, Set.mem_Icc]
      exact ⟨abs_le.mp ((le_max_left _ _).trans hk_le),
        abs_le.mp ((le_max_right _ _).trans hk_le)⟩
    · simp only [Q, Set.mem_prod, Set.mem_Icc]
      intro hmem
      have hmax : max |p.1| |p.2| ≤ B * (2⁻¹ : ℝ) ^ (k + 1) :=
        max_le (abs_le.mpr hmem.1) (abs_le.mpr hmem.2)
      linarith
  have hzero_vol : (volume : Measure (ℝ × ℝ)) {(0, 0)} = 0 := by
    rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  let A₀ : ℝ := Real.log (1 + 4 * C / B ^ 2)
  have hA₀_nn : 0 ≤ A₀ := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hD_bound : ∀ k : ℕ,
      ∫⁻ p in D k, ENNReal.ofReal (g p) ∂volume ≤
        ENNReal.ofReal ((A₀ + (k : ℝ) * Real.log 4) * (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k)) := by
    intro k
    have hpt : ∀ p ∈ D k, ENNReal.ofReal (g p) ≤ ENNReal.ofReal (A₀ + (k : ℝ) * Real.log 4) := by
      intro p hp
      refine ENNReal.ofReal_le_ofReal ?_
      have hp_not : p ∉ Q (k + 1) := hp.2
      simp only [Q, Set.mem_prod, Set.mem_Icc] at hp_not
      have hlt_max : B * (2⁻¹ : ℝ) ^ (k + 1) < max |p.1| |p.2| := by
        by_contra hle
        have hle' := not_lt.mp hle
        exact hp_not ⟨abs_le.mp ((le_max_left _ _).trans hle'),
          abs_le.mp ((le_max_right _ _).trans hle')⟩
      have hsq_pos : 0 < (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 :=
        pow_pos (mul_pos hB (pow_pos (by norm_num) _)) 2
      have hsq_lt : (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
        have hm2 : (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
          rcases le_total |p.1| |p.2| with h | h
          · rw [max_eq_right h, sq_abs]
            linarith [sq_nonneg p.1]
          · rw [max_eq_left h, sq_abs]
            linarith [sq_nonneg p.2]
        have hm1 : (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 < (max |p.1| |p.2|) ^ 2 :=
          pow_lt_pow_left₀ hlt_max (by positivity) (by norm_num)
        linarith
      have hdiv_le : 1 + C / (p.1 ^ 2 + p.2 ^ 2) ≤ (1 + 4 * C / B ^ 2) * (4 : ℝ) ^ k := by
        have hpow : (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 = (B ^ 2 / 4) * (4⁻¹ : ℝ) ^ k := by
          rw [mul_pow, pow_succ (2⁻¹ : ℝ) k, mul_pow]
          have h24 : ((2⁻¹ : ℝ) ^ k) ^ 2 = (4⁻¹ : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul]
            norm_num
          rw [h24]
          ring
        have hstep1 : 1 + C / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 + C / (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by
          gcongr
        have hstep2 :
            1 + C / (B * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 = 1 + (4 * C / B ^ 2) * (4 : ℝ) ^ k := by
          have h4inv : ((4⁻¹ : ℝ) ^ k)⁻¹ = (4 : ℝ) ^ k := by
            rw [inv_pow, inv_inv]
          rw [hpow, div_eq_mul_inv, mul_inv, inv_div, h4inv]
          ring
        have h4k_ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h4C_nn : 0 ≤ 4 * C / B ^ 2 := by positivity
        nlinarith [hstep1, hstep2, h4k_ge]
      have hpos_arg : 0 < 1 + C / (p.1 ^ 2 + p.2 ^ 2) := by positivity
      calc g p
          = Real.log (1 + C / (p.1 ^ 2 + p.2 ^ 2)) := rfl
        _ ≤ Real.log ((1 + 4 * C / B ^ 2) * (4 : ℝ) ^ k) := Real.log_le_log hpos_arg hdiv_le
        _ = A₀ + (k : ℝ) * Real.log 4 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hvol_D :
        (volume : Measure (ℝ × ℝ)) (D k) ≤ ENNReal.ofReal (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k) := by
      refine (measure_mono Set.sdiff_subset).trans ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      have hlen : (B * (2⁻¹ : ℝ) ^ k) - (-(B * (2⁻¹ : ℝ) ^ k)) = 2 * B * (2⁻¹ : ℝ) ^ k := by ring
      rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow4 : (2 * B * (2⁻¹ : ℝ) ^ k) * (2 * B * (2⁻¹ : ℝ) ^ k) =
          4 * B ^ 2 * (4⁻¹ : ℝ) ^ k := by
        have h24 : (2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k = (4⁻¹ : ℝ) ^ k := by
          rw [← mul_pow]
          norm_num
        calc (2 * B * (2⁻¹ : ℝ) ^ k) * (2 * B * (2⁻¹ : ℝ) ^ k)
            = 4 * B ^ 2 * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by ring
          _ = 4 * B ^ 2 * (4⁻¹ : ℝ) ^ k := by rw [h24]
      exact hpow4.le
    calc ∫⁻ p in D k, ENNReal.ofReal (g p) ∂volume
        ≤ ∫⁻ _p in D k, ENNReal.ofReal (A₀ + (k : ℝ) * Real.log 4) ∂volume :=
          setLIntegral_mono' (hD_meas k) hpt
      _ = ENNReal.ofReal (A₀ + (k : ℝ) * Real.log 4) * volume (D k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (A₀ + (k : ℝ) * Real.log 4) *
            ENNReal.ofReal (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k) := by
          gcongr
      _ = ENNReal.ofReal ((A₀ + (k : ℝ) * Real.log 4) * (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hsum : Summable (fun k : ℕ ↦ (A₀ + (k : ℝ) * Real.log 4) * (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k)) := by
    have h0 : Summable (fun k : ℕ ↦ (A₀ * (4 * B ^ 2)) * (4⁻¹ : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h1 : Summable (fun k : ℕ ↦ (Real.log 4 * (4 * B ^ 2)) * ((k : ℝ) ^ 1 * (4⁻¹ : ℝ) ^ k)) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(4⁻¹ : ℝ)‖ < 1)).mul_left _
    convert h0.add h1 using 1
    ext k
    simp only [pow_one]
    ring
  have hvol_lint_lt : ∫⁻ p in S, ENNReal.ofReal (g p) ∂volume < ⊤ := by
    calc ∫⁻ p in S, ENNReal.ofReal (g p) ∂volume
        ≤ ∫⁻ p in (S \ {(0, 0)}) ∪ {(0, 0)}, ENNReal.ofReal (g p) ∂volume :=
          lintegral_mono_set fun p hp ↦ by
            by_cases h0 : p = (0, 0)
            · exact Or.inr h0
            · exact Or.inl ⟨hp, h0⟩
      _ ≤ ∫⁻ p in (S \ {(0, 0)}), ENNReal.ofReal (g p) ∂volume +
            ∫⁻ p in {(0, 0)}, ENNReal.ofReal (g p) ∂volume :=
          lintegral_union_le _ _ _
      _ = ∫⁻ p in (S \ {(0, 0)}), ENNReal.ofReal (g p) ∂volume := by
          rw [setLIntegral_measure_zero _ _ hzero_vol, add_zero]
      _ ≤ ∫⁻ p in ⋃ k : ℕ, D k, ENNReal.ofReal (g p) ∂volume := lintegral_mono_set hS_cover
      _ ≤ ∑' k : ℕ, ∫⁻ p in D k, ENNReal.ofReal (g p) ∂volume := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((A₀ + (k : ℝ) * Real.log 4) * (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k)) :=
          tsum_le_tsum hD_bound
      _ = ENNReal.ofReal (∑' k : ℕ, (A₀ + (k : ℝ) * Real.log 4) * (4 * B ^ 2 * (4⁻¹ : ℝ) ^ k)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
      _ < ⊤ := ENNReal.ofReal_lt_top
  calc ∫⁻ p, ENNReal.ofReal (g p) ∂(μ.prod μ)
      = ∫⁻ p in S, ENNReal.ofReal (g p) ∂(μ.prod μ) +
          ∫⁻ p in Sᶜ, ENNReal.ofReal (g p) ∂(μ.prod μ) :=
        (lintegral_add_compl _ (measurableSet_Icc.prod measurableSet_Icc)).symm
    _ = ∫⁻ p in S, ENNReal.ofReal (g p) ∂(μ.prod μ) := by
        rw [setLIntegral_measure_zero _ _ hSc, add_zero]
    _ ≤ ∫⁻ p in S, ENNReal.ofReal (g p) ∂(((c : ℝ≥0∞) ^ 2) • (volume : Measure (ℝ × ℝ))) :=
        lintegral_mono' (Measure.restrict_mono Set.Subset.rfl hprod_le) le_rfl
    _ = (c : ℝ≥0∞) ^ 2 * ∫⁻ p in S, ENNReal.ofReal (g p) ∂volume := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol_lint_lt

/-- Uniform per-slot noise-alignment expectation constant $C_{\mu, \mathsf{K}}$ independent of
blocklength `n` and transmit power `P`. -/
def fadingNoiseConst (H_max K : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ z : ℂ, Real.log (1 + (2 * (K : ℝ) * (H_max : ℝ) ^ 2) / ‖z‖ ^ 2) ∂complexFadingMeasure μ

lemma fadingNoiseConst_def (H_max K : ℕ) (μ : Measure ℝ) :
    fadingNoiseConst H_max K μ =
      ∫ z : ℂ, Real.log (1 + (2 * (K : ℝ) * (H_max : ℝ) ^ 2) / ‖z‖ ^ 2)
        ∂complexFadingMeasure μ := by
  rfl

lemma fadingNoiseConst_nonneg (H_max K : ℕ) (μ : Measure ℝ) :
    0 ≤ fadingNoiseConst H_max K μ := by
  rw [fadingNoiseConst_def]
  exact integral_nonneg fun z ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private lemma measurePreserving_channelFading_eval {K n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (s : Fin n) (p : OffDiagPair K) :
    MeasurePreserving (fun H : ChannelRealization K n ↦ H s p)
      (channelFadingMeasure K n μ) (complexFadingMeasure μ) := by
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) := isProbabilityMeasure_complexFadingMeasure
  rw [channelFadingMeasure_def]
  exact (measurePreserving_eval (fun _ : OffDiagPair K ↦ complexFadingMeasure μ) p).comp
    (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : OffDiagPair K ↦
      complexFadingMeasure μ) s)

lemma ae_channelFading_good {H_max K n : ℕ} {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ H ∂channelFadingMeasure K n μ,
      ∀ (s : Fin n) (p : OffDiagPair K), ‖H s p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 ∧ H s p ≠ 0 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro p
  have hmp := measurePreserving_channelFading_eval (K := K) (n := n) (μ := μ) s p
  have hae : ∀ᵐ z ∂complexFadingMeasure μ, ‖z‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 ∧ z ≠ 0 :=
    hμ.ae_norm_sq_le.and hμ.ae_ne_zero
  exact hmp.quasiMeasurePreserving.ae hae

theorem integrable_and_integral_log_sum_norm_sq_div_le {H_max K n : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (hμ_dens : ∃ c : ℝ≥0, μ ≤ (c : ℝ≥0∞) • volume)
    (j t : Fin K) (hjt : j ≠ t) (F : Finset {p : Fin K // p ≠ t}) :
    Integrable (fun H : ChannelRealization K n ↦
      ∑ s : Fin n, Real.log (1 + ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 /
        ‖H s ⟨(j, t), hjt⟩‖ ^ 2)) (channelFadingMeasure K n μ) ∧
    ∫ H, (∑ s : Fin n, Real.log (1 + ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 /
        ‖H s ⟨(j, t), hjt⟩‖ ^ 2)) ∂channelFadingMeasure K n μ ≤
      (n : ℝ) * fadingNoiseConst H_max K μ := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let C : ℝ := 2 * (K : ℝ) * (H_max : ℝ) ^ 2
  have hC : 0 ≤ C := by positivity
  have hint_z := integrable_log_one_add_div_norm_sq hμ hμ_dens hC
  let g_s : Fin n → ChannelRealization K n → ℝ := fun s H ↦
    Real.log (1 + ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 / ‖H s ⟨(j, t), hjt⟩‖ ^ 2)
  let dom_s : Fin n → ChannelRealization K n → ℝ := fun s H ↦
    Real.log (1 + C / ‖H s ⟨(j, t), hjt⟩‖ ^ 2)
  have hF_card : (F.card : ℝ) ≤ K := by
    have h1 : F.card ≤ Fintype.card {p : Fin K // p ≠ t} := F.card_le_univ
    have h2 : Fintype.card {p : Fin K // p ≠ t} ≤ Fintype.card (Fin K) :=
      Fintype.card_subtype_le _
    rw [Fintype.card_fin] at h2
    exact_mod_cast h1.trans h2
  have hint_dom : ∀ s : Fin n, Integrable (dom_s s) (channelFadingMeasure K n μ) := fun s ↦ by
    have hmp := measurePreserving_channelFading_eval (K := K) (n := n) (μ := μ) s ⟨(j, t), hjt⟩
    exact hmp.integrable_comp_of_integrable hint_z
  have hint_g : ∀ s : Fin n, Integrable (g_s s) (channelFadingMeasure K n μ) := fun s ↦ by
    refine Integrable.mono' (hint_dom s) (by fun_prop : Measurable (g_s s)).aestronglyMeasurable ?_
    filter_upwards [ae_channelFading_good hμ] with H hH
    have hnn : 0 ≤ g_s s H := Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [Real.norm_of_nonneg hnn]
    have hsum_le : ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 ≤ C := by
      calc ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2
          ≤ ∑ _p ∈ F, 2 * (H_max : ℝ) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ (hH s ⟨(p.1, t), p.2⟩).1
        _ = (F.card : ℝ) * (2 * (H_max : ℝ) ^ 2) := by simp
        _ ≤ (K : ℝ) * (2 * (H_max : ℝ) ^ 2) := by gcongr
        _ = C := by ring
    have hdiv_le : ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 / ‖H s ⟨(j, t), hjt⟩‖ ^ 2 ≤
        C / ‖H s ⟨(j, t), hjt⟩‖ ^ 2 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    exact Real.log_le_log (by positivity) (by linarith)
  refine ⟨integrable_finsetSum Finset.univ fun s _ ↦ hint_g s, ?_⟩
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint_g s]
  calc ∑ s : Fin n, ∫ H, g_s s H ∂channelFadingMeasure K n μ
      ≤ ∑ s : Fin n, ∫ H, dom_s s H ∂channelFadingMeasure K n μ := by
        refine Finset.sum_le_sum fun s _ ↦ integral_mono_ae (hint_g s) (hint_dom s) ?_
        filter_upwards [ae_channelFading_good hμ] with H hH
        have hsum_le : ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 ≤ C := by
          calc ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2
              ≤ ∑ _p ∈ F, 2 * (H_max : ℝ) ^ 2 :=
                Finset.sum_le_sum fun p _ ↦ (hH s ⟨(p.1, t), p.2⟩).1
            _ = (F.card : ℝ) * (2 * (H_max : ℝ) ^ 2) := by simp
            _ ≤ (K : ℝ) * (2 * (H_max : ℝ) ^ 2) := by gcongr
            _ = C := by ring
        have hdiv_le : ∑ p ∈ F, ‖H s ⟨(p.1, t), p.2⟩‖ ^ 2 / ‖H s ⟨(j, t), hjt⟩‖ ^ 2 ≤
            C / ‖H s ⟨(j, t), hjt⟩‖ ^ 2 := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
        exact Real.log_le_log (by positivity) (by linarith)
    _ = ∑ _s : Fin n, fadingNoiseConst H_max K μ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hmp := measurePreserving_channelFading_eval (K := K) (n := n) (μ := μ) s ⟨(j, t), hjt⟩
        have hint_dom_z : Measurable (fun z : ℂ ↦ Real.log (1 + C / ‖z‖ ^ 2)) := by fun_prop
        rw [fadingNoiseConst_def, ← hmp.map_eq,
          integral_map hmp.measurable.aemeasurable hint_dom_z.aestronglyMeasurable]
    _ = (n : ℝ) * fadingNoiseConst H_max K μ := by simp

lemma integral_card_bad_fading_eq {H_max K n : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (j t : Fin K) (hjt : j ≠ t) (δ : ℝ) :
    ∫ H : ChannelRealization K n,
        (∑ s : Fin n, if ‖H s ⟨(j, t), hjt⟩‖ ≤ δ then (1 : ℝ) else 0)
        ∂channelFadingMeasure K n μ =
      (n : ℝ) * (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ} := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) := isProbabilityMeasure_complexFadingMeasure
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let S : Set ℂ := {z : ℂ | ‖z‖ ≤ δ}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hterm_int : ∀ s : Fin n,
      Integrable (fun H : ChannelRealization K n ↦ if ‖H s ⟨(j, t), hjt⟩‖ ≤ δ then (1 : ℝ) else 0)
        (channelFadingMeasure K n μ) := fun s ↦ by
    have hm : Measurable fun H : ChannelRealization K n ↦
        if ‖H s ⟨(j, t), hjt⟩‖ ≤ δ then (1 : ℝ) else (0 : ℝ) :=
      Measurable.ite
        (hS_meas.preimage ((measurable_pi_apply (⟨(j, t), hjt⟩ : OffDiagPair K)).comp
          (measurable_pi_apply s)))
        measurable_const measurable_const
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable
      (Filter.Eventually.of_forall fun H ↦ by split_ifs <;> norm_num)
  rw [integral_finsetSum Finset.univ fun s _ ↦ hterm_int s]
  calc ∑ s : Fin n, ∫ H : ChannelRealization K n,
          (if ‖H s ⟨(j, t), hjt⟩‖ ≤ δ then (1 : ℝ) else 0) ∂channelFadingMeasure K n μ
      = ∑ _s : Fin n, (complexFadingMeasure μ).real S := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hmp := measurePreserving_channelFading_eval (K := K) (n := n) (μ := μ) s ⟨(j, t), hjt⟩
        have h1 : (fun H : ChannelRealization K n ↦
              if ‖H s ⟨(j, t), hjt⟩‖ ≤ δ then (1 : ℝ) else (0 : ℝ)) =
            ((fun H : ChannelRealization K n ↦ H s ⟨(j, t), hjt⟩) ⁻¹' S).indicator
              (1 : ChannelRealization K n → ℝ) := by
          ext H; simp [Set.indicator, S]
        rw [h1, integral_indicator_one (hS_meas.preimage hmp.measurable), Measure.real,
          hmp.measure_preimage hS_meas.nullMeasurableSet]
        rfl
    _ = (n : ℝ) * (complexFadingMeasure μ).real S := by simp

/-! ### 2. Complex AWGN Tensorization, Block Decoupling, and Capacity KL -/

private def complexToFin2Real : ℂ ≃L[ℝ] (Fin 2 → ℝ) where
  toFun z k := if k = 0 then z.re else z.im
  invFun f := (f 0 : ℂ) + (f 1 : ℂ) * Complex.I
  left_inv z := by apply Complex.ext <;> simp
  right_inv f := by
    ext k
    fin_cases k <;> simp
  map_add' z w := by
    ext k
    fin_cases k <;> simp
  map_smul' r z := by
    ext k
    fin_cases k <;> simp
  continuous_toFun := continuous_pi fun k ↦ by
    split_ifs <;> fun_prop
  continuous_invFun := by fun_prop

lemma properComplexGaussianMeasure_one_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) 1 = Measure.pi fun _ : ι ↦ stdComplexGaussian := by
  let P : Measure (ι → ℂ) := properComplexGaussianMeasure (0 : ι → ℂ) 1
  let ePi : (ι → ℂ) ≃L[ℝ] (ι → Fin 2 → ℝ) :=
    ContinuousLinearEquiv.piCongrRight fun _ ↦ complexToFin2Real
  have hGauss :
      HasGaussianLaw (fun (z : ι → ℂ) (i : ι) (k : Fin 2) ↦ complexToFin2Real (z i) k) P := by
    refine ⟨(by fun_prop : Continuous ePi).measurable.aemeasurable, ?_⟩
    change IsGaussian (P.map ePi)
    infer_instance
  have hcov_zero : ∀ (i j : ι), i ≠ j → ∀ (k l : Fin 2),
      cov[fun z ↦ complexToFin2Real (z i) k, fun z ↦ complexToFin2Real (z j) l; P] = 0 := by
    intro i j hij k l
    have hmap : P.map (complexToRealEuclidean ι) =
        multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) := by
      have h :=
        map_complexToRealEuclidean_properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
      rwa [map_zero] at h
    let c₁ : ι ⊕ ι := if k = 0 then Sum.inl i else Sum.inr i
    let c₂ : ι ⊕ ι := if l = 0 then Sum.inl j else Sum.inr j
    have he₁ : (fun z : ι → ℂ ↦ complexToFin2Real (z i) k) =
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x c₁) ∘ (complexToRealEuclidean ι) := by
      ext z
      fin_cases k <;> simp [complexToFin2Real, c₁]
    have he₂ : (fun z : ι → ℂ ↦ complexToFin2Real (z j) l) =
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x c₂) ∘ (complexToRealEuclidean ι) := by
      ext z
      fin_cases l <;> simp [complexToFin2Real, c₂]
    rw [he₁, he₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop), hmap,
      covariance_eval_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).mpr
        Matrix.PosDef.one.posSemidef)]
    fin_cases k <;> fin_cases l <;> simp [c₁, c₂, hij]
  have hind_fin : iIndepFun (fun i (z : ι → ℂ) ↦ complexToFin2Real (z i)) P :=
    hGauss.iIndepFun_of_covariance_eval hcov_zero
  have hind : iIndepFun (fun i (z : ι → ℂ) ↦ z i) P := by
    have heq : (fun i (z : ι → ℂ) ↦ z i) =
        fun i z ↦ complexToFin2Real.symm (complexToFin2Real (z i)) := by
      ext i z
      simp
    rw [heq]
    exact hind_fin.comp (fun _ ↦ complexToFin2Real.symm)
      fun _ ↦ complexToFin2Real.symm.continuous.measurable
  have hpi : P = Measure.pi fun i : ι ↦ P.map (fun z ↦ z i) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply i).aemeasurable).mp
      hind
    change P.map id = _ at h1
    rw [Measure.map_id] at h1
    exact h1
  change P = _
  rw [hpi]
  refine congr_arg Measure.pi (funext fun i ↦ ?_)
  have hcomp : (fun z : ι → ℂ ↦ z i) =
      (MeasurableEquiv.funUnique Unit ℂ) ∘ (fun z : ι → ℂ ↦ z ∘ fun _ : Unit ↦ i) := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.funUnique Unit ℂ).measurable (by fun_prop),
    map_comp_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosDef.one.posSemidef (fun _ ↦ i)]
  have hsub : (1 : Matrix ι ι ℂ).submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ i) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [hsub, stdComplexGaussian_def]
  rfl

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {B : Matrix κ κ ℂ} (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hB.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have heq : star z ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ z =
      star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) +
        star (z ∘ Sum.inr) ⬝ᵥ B *ᵥ (z ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, mul_add,
      Finset.sum_add_distrib, Function.comp_apply, Pi.star_apply, add_zero, zero_add]
  rw [heq]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

lemma properComplexGaussianMeasure_fromBlocks_zero_eq_prod
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {B : Matrix κ κ ℂ} (hB : B.PosSemidef) :
    (properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) (Matrix.fromBlocks A 0 0 B)).map
        (fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) =
      (properComplexGaussianMeasure (0 : ι → ℂ) A).prod
        (properComplexGaussianMeasure (0 : κ → ℂ) B) := by
  let C := Matrix.fromBlocks A 0 0 B
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hA hB
  let P : Measure (ι ⊕ κ → ℂ) := properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) C
  let eBlock : (ι ⊕ κ → ℂ) ≃L[ℝ] ((ι × Fin 2 → ℝ) × (κ × Fin 2 → ℝ)) :=
    { toFun := fun z ↦ (fun p ↦ complexToFin2Real (z (Sum.inl p.1)) p.2,
        fun q ↦ complexToFin2Real (z (Sum.inr q.1)) q.2)
      invFun := fun fg ↦ Sum.elim (fun i ↦ complexToFin2Real.symm (fun k ↦ fg.1 (i, k)))
        (fun j ↦ complexToFin2Real.symm (fun k ↦ fg.2 (j, k)))
      left_inv := fun z ↦ by
        ext x
        cases x <;> simp
      right_inv := fun fg ↦ by ext p <;> simp
      map_add' := fun z w ↦ by ext p <;> simp
      map_smul' := fun r z ↦ by
        ext p <;> (simp only [Pi.smul_apply, map_smul]; rfl)
      continuous_toFun := (continuous_pi fun _ ↦ by fun_prop).prodMk
        (continuous_pi fun _ ↦ by fun_prop)
      continuous_invFun := continuous_pi fun x ↦ by
        cases x <;>
          exact complexToFin2Real.symm.continuous.comp (continuous_pi fun _ ↦ by fun_prop) }
  have hGauss : HasGaussianLaw (fun z ↦ eBlock z) P := by
    refine ⟨eBlock.continuous.measurable.aemeasurable, ?_⟩
    change IsGaussian (P.map eBlock)
    infer_instance
  have hcov : ∀ (ik : ι × Fin 2) (jl : κ × Fin 2),
      cov[fun z ↦ (eBlock z).1 ik, fun z ↦ (eBlock z).2 jl; P] = 0 := by
    intro ⟨i, k⟩ ⟨j, l⟩
    have hmap : P.map (complexToRealEuclidean (ι ⊕ κ)) =
        multivariateGaussian (0 : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ (ι ⊕ κ)))
          (complexGaussianRealCovariance C) := by
      have h := map_complexToRealEuclidean_properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) C
      rwa [map_zero] at h
    let c₁ : (ι ⊕ κ) ⊕ (ι ⊕ κ) := if k = 0 then Sum.inl (Sum.inl i) else Sum.inr (Sum.inl i)
    let c₂ : (ι ⊕ κ) ⊕ (ι ⊕ κ) := if l = 0 then Sum.inl (Sum.inr j) else Sum.inr (Sum.inr j)
    have he₁ : (fun z : ι ⊕ κ → ℂ ↦ (eBlock z).1 (i, k)) =
        (fun x : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ↦ x c₁) ∘
          (complexToRealEuclidean (ι ⊕ κ)) := by
      ext z
      fin_cases k <;> simp [eBlock, complexToFin2Real, c₁]
    have he₂ : (fun z : ι ⊕ κ → ℂ ↦ (eBlock z).2 (j, l)) =
        (fun x : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ↦ x c₂) ∘
          (complexToRealEuclidean (ι ⊕ κ)) := by
      ext z
      fin_cases l <;> simp [eBlock, complexToFin2Real, c₂]
    rw [he₁, he₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop), hmap,
      covariance_eval_multivariateGaussian
        ((posSemidef_complexGaussianRealCovariance_iff C).mpr hC)]
    fin_cases k <;> fin_cases l <;> simp [c₁, c₂, C]
  have hind_eval : IndepFun (fun z ↦ (eBlock z).1) (fun z ↦ (eBlock z).2) P :=
    hGauss.indepFun_of_covariance_eval hcov
  let decL : (ι × Fin 2 → ℝ) → (ι → ℂ) := fun f i ↦ complexToFin2Real.symm (fun k ↦ f (i, k))
  let decR : (κ × Fin 2 → ℝ) → (κ → ℂ) := fun g j ↦ complexToFin2Real.symm (fun k ↦ g (j, k))
  have hind : IndepFun (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) (fun z ↦ z ∘ Sum.inr) P := by
    have h1 : (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) = decL ∘ fun z ↦ (eBlock z).1 := by
      ext z i
      simp [decL, eBlock]
    have h2 : (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr) = decR ∘ fun z ↦ (eBlock z).2 := by
      ext z j
      simp [decR, eBlock]
    rw [h1, h2]
    exact hind_eval.comp (by fun_prop : Measurable decL) (by fun_prop : Measurable decR)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop : Measurable fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl).aemeasurable
    (by fun_prop : Measurable fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr).aemeasurable).mp hind
  have hL : P.map (fun z ↦ z ∘ Sum.inl) = properComplexGaussianMeasure (0 : ι → ℂ) A := by
    have hsub : C.submatrix Sum.inl Sum.inl = A := by
      ext i j
      simp [C]
    simpa [P, hsub] using map_comp_properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) hC Sum.inl
  have hR' : P.map (fun z ↦ z ∘ Sum.inr) = properComplexGaussianMeasure (0 : κ → ℂ) B := by
    have hsub : C.submatrix Sum.inr Sum.inr = B := by
      ext i j
      simp [C]
    simpa [P, hsub] using map_comp_properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) hC Sum.inr
  change P.map (fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) = _
  rw [hprod, hL, hR']

theorem klDiv_properComplexGaussian_one_diag (n : ℕ) (m : Fin n → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    klDiv (properComplexGaussianMeasure m (1 : Matrix (Fin n) (Fin n) ℂ))
        (properComplexGaussianMeasure 0 (((1 + V : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) =
      ENNReal.ofReal ((n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ‖m s‖ ^ 2) / (1 + V)) := by
  let c : ℝ := 1 + V
  have hc_pos : 0 < c := by linarith
  let S₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (2⁻¹ : ℝ) • 1
  let S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (2⁻¹ * c) • 1
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hS₂ : S₂.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hcov₁ : complexGaussianRealCovariance (1 : Matrix (Fin n) (Fin n) ℂ) = S₁ := by
    rw [complexGaussianRealCovariance_def, Matrix.realify_one]
  have hcov₂ : complexGaussianRealCovariance
      (((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = S₂ := by
    have hsmul : (((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [complexGaussianRealCovariance_def, hsmul, Matrix.realify_smul,
      Matrix.realify_one, smul_smul]
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ᵐ (Fin n → ℂ) :=
    (complexToRealEuclidean (Fin n)).symm.toHomeomorph.toMeasurableEquiv
  have hkl_eq : klDiv (properComplexGaussianMeasure m (1 : Matrix (Fin n) (Fin n) ℂ))
        (properComplexGaussianMeasure 0 (((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) =
      klDiv (multivariateGaussian (complexToRealEuclidean (Fin n) m) S₁)
        (multivariateGaussian 0 S₂) := by
    rw [properComplexGaussianMeasure_def, properComplexGaussianMeasure_def, hcov₁, hcov₂,
      map_zero]
    exact le_antisymm (klDiv_map_le _ _ e.measurable) (by
      have h := klDiv_map_le ((multivariateGaussian (complexToRealEuclidean (Fin n) m) S₁).map e)
        ((multivariateGaussian 0 S₂).map e) e.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h)
  have hne : klDiv (multivariateGaussian (complexToRealEuclidean (Fin n) m) S₁)
      (multivariateGaussian 0 S₂) ≠ ∞ := klDiv_multivariateGaussian_ne_top hS₁ hS₂
  have htoReal : (klDiv (multivariateGaussian (complexToRealEuclidean (Fin n) m) S₁)
      (multivariateGaussian 0 S₂)).toReal =
      (n : ℝ) * Real.log (1 + V) - (n : ℝ) + ((n : ℝ) + ∑ s : Fin n, ‖m s‖ ^ 2) / (1 + V) := by
    rw [toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂]
    have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
      simp [Fintype.card_sum, Fintype.card_fin, two_mul]
    have hdet₁ : S₁.det = (2⁻¹ : ℝ) ^ (2 * n) := by
      simp [S₁, hcard]
    have hdet₂ : S₂.det = (2⁻¹ * c) ^ (2 * n) := by
      simp [S₂, hcard]
    have hdet_div : S₂.det / S₁.det = c ^ (2 * n) := by
      rw [hdet₁, hdet₂, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
    have hlog : Real.log (S₂.det / S₁.det) = ((2 * n : ℕ) : ℝ) * Real.log c := by
      rw [hdet_div, Real.log_pow]
    have hinv₂ : S₂⁻¹ = (2 / c) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show S₂ = (2⁻¹ * c) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) from rfl,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      rw [show (2⁻¹ * c) * (2 / c) = 1 from by field_simp [hc_pos.ne'], one_smul]
    have htrace : (S₂⁻¹ * S₁).trace = ((2 * n : ℕ) : ℝ) / c := by
      have hmul : S₂⁻¹ * S₁ = c⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
        rw [hinv₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        congr 1
        field_simp [hc_pos.ne']
      rw [hmul, Matrix.trace_smul, Matrix.trace_one, hcard, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hquad : ⟪(0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) - complexToRealEuclidean (Fin n) m,
        S₂⁻¹.toEuclideanLin (0 - complexToRealEuclidean (Fin n) m)⟫ =
        (2 / c) * ∑ s : Fin n, ‖m s‖ ^ 2 := by
      have hlin : S₂⁻¹.toEuclideanLin (-complexToRealEuclidean (Fin n) m) =
          (2 / c) • (-complexToRealEuclidean (Fin n) m) := by
        rw [hinv₂]
        ext k
        simp
      rw [zero_sub, hlin, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg,
        inner_complexToRealEuclidean]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hlog, hcard, htrace, hquad]
    push_cast
    change 2⁻¹ * (2 * (n : ℝ) * Real.log c - 2 * (n : ℝ) + 2 * (n : ℝ) / c +
      2 / c * ∑ s : Fin n, ‖m s‖ ^ 2) =
      (n : ℝ) * Real.log c - (n : ℝ) + ((n : ℝ) + ∑ s : Fin n, ‖m s‖ ^ 2) / c
    field_simp [hc_pos.ne']
    ring
  rw [hkl_eq, ← ENNReal.ofReal_toReal hne, htoReal]

/-! ### 3. Shear-Cancellation Mutual-Information Inequality and Product Chain Rule -/

lemma klDiv_map_measurableEquiv_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

lemma mutualInfo_map_prodCongr {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') :
    mutualInfo (ρ.map (eX.prodCongr eY)) = mutualInfo ρ := by
  have hle₁ := mutualInfo_map_prodMap_le ρ eX.measurable eY.measurable
  have hcomp : ρ = (ρ.map (eX.prodCongr eY)).map (Prod.map eX.symm eY.symm) := by
    rw [Measure.map_map
      (eX.symm.measurable.prodMap eY.symm.measurable) (eX.prodCongr eY).measurable]
    have hid : (Prod.map (⇑eX.symm) (⇑eY.symm) ∘ ⇑(eX.prodCongr eY)) = id :=
      funext fun ⟨x, y⟩ ↦ Prod.ext (eX.symm_apply_apply x) (eY.symm_apply_apply y)
    rw [hid, Measure.map_id]
  have hle₂ : mutualInfo ρ ≤ mutualInfo (ρ.map (eX.prodCongr eY)) := by
    conv_lhs => rw [hcomp]
    exact mutualInfo_map_prodMap_le (ρ.map (eX.prodCongr eY))
      eX.symm.measurable eY.symm.measurable
  exact le_antisymm hle₁ hle₂

lemma mutualInfoRV_comp_equiv_right {Ω X Y Y' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (e : Y ≃ᵐ Y') :
    mutualInfoRV U (e ∘ V) P = mutualInfoRV U V P := by
  have hmap : P.map (fun ω ↦ (U ω, (e ∘ V) ω)) =
      (P.map fun ω ↦ (U ω, V ω)).map ((MeasurableEquiv.refl X).prodCongr e) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      ((MeasurableEquiv.refl X).prodCongr e).measurable.aemeasurable (hU.prodMk hV)]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def, hmap, mutualInfo_map_prodCongr]

private lemma det_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A 0 0 B).det = A.det * B.det :=
  Matrix.det_fromBlocks_zero₂₁ A 0 B

theorem mutualInfo_shear_noise_slot_eq {ι : Type*} [Fintype ι] (α : ι → ℂ) :
    mutualInfo ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map
      fun p : ℂ × (ι → ℂ) ↦ (p.1, fun i ↦ p.2 i - α i * p.1)) =
      ENNReal.ofReal (Real.log (1 + ∑ i : ι, ‖α i‖ ^ 2)) := by
  classical
  let L : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 (-Matrix.replicateCol Unit α) 1
  let B : Matrix ι ι ℂ :=
    (1 : Matrix ι ι ℂ) + Matrix.replicateCol Unit α * (Matrix.replicateCol Unit α)ᴴ
  let C_joint : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ := L * (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) * Lᴴ
  let C_prod : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ := Matrix.fromBlocks 1 0 0 B
  have hrep_conj : (Matrix.replicateCol Unit α)ᴴ = Matrix.replicateRow Unit (star ∘ α) := by
    ext ⟨⟩ i
    simp [Matrix.conjTranspose_apply]
  have hC_joint_eq : C_joint = Matrix.fromBlocks
      1 (-Matrix.replicateRow Unit (star ∘ α)) (-Matrix.replicateCol Unit α) B := by
    rw [show C_joint = L * Lᴴ by simp [C_joint]]
    dsimp only [L]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_neg, hrep_conj, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hrep_conj, B]
    rw [add_comm (Matrix.replicateCol Unit α * Matrix.replicateRow Unit (star ∘ α)) 1]
  have hL_det : L.det = 1 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hC_joint_psd : C_joint.PosSemidef := by
    rw [show C_joint = (Lᴴ)ᴴ * Lᴴ by simp [C_joint]]
    exact Matrix.posSemidef_conjTranspose_mul_self Lᴴ
  have hC_joint_det : C_joint.det = 1 := by
    rw [show C_joint = L * Lᴴ by simp [C_joint], Matrix.det_mul, Matrix.det_conjTranspose,
      hL_det, star_one, mul_one]
  have hC_joint_posDef : C_joint.PosDef :=
    hC_joint_psd.posDef_iff_det_ne_zero.mpr (by rw [hC_joint_det]; exact one_ne_zero)
  have hB_posDef : B.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose _)
  have hC_prod_posDef : C_prod.PosDef := by
    have hH : C_prod.IsHermitian := by
      simp only [C_prod, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero, hB_posDef.isHermitian.eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    have heq : star z ⬝ᵥ C_prod *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ B *ᵥ (z ∘ Sum.inr) := by
      simp only [C_prod, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, mul_add,
        Finset.sum_add_distrib, Function.comp_apply, Pi.star_apply, add_zero, zero_add]
    rw [heq]
    have hcase : (z ∘ Sum.inl ≠ 0) ∨ (z ∘ Sum.inr ≠ 0) := by
      by_contra hnot
      push Not at hnot
      apply hz
      ext x
      cases x with
      | inl u => exact congr_fun hnot.1 u
      | inr i => exact congr_fun hnot.2 i
    rcases hcase with hL_ne | hR_ne
    · exact add_pos_of_pos_of_nonneg (Matrix.PosDef.one.dotProduct_mulVec_pos hL_ne)
        (hB_posDef.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Matrix.PosDef.one.posSemidef.dotProduct_mulVec_nonneg _)
        (hB_posDef.dotProduct_mulVec_pos hR_ne)
  have hB_det : B.det = ((1 + ∑ i : ι, ‖α i‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [B]
    rw [hrep_conj, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, Function.comp_apply, Complex.star_def, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.conj_mul']
  have hC_prod_det : C_prod.det = ((1 + ∑ i : ι, ‖α i‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [C_prod]
    rw [det_fromBlocks_diag, Matrix.det_one, one_mul, hB_det]
  let e_split : (Unit ⊕ ι → ℂ) ≃ᵐ (ℂ × (ι → ℂ)) :=
    { toFun := fun z ↦ (z (Sum.inl ()), z ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim (fun _ ↦ p.1) p.2
      left_inv := fun z ↦ by
        ext x
        cases x with
        | inl u => cases u; rfl
        | inr i => rfl
      right_inv := fun p ↦ by ext <;> rfl
      measurable_toFun :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval fun x ↦ by
        cases x with
        | inl _ => exact measurable_fst
        | inr i => exact (measurable_pi_apply i).comp measurable_snd }
  have hblk_to_split : ∀ {A₀ : Matrix Unit Unit ℂ} {B₀ : Matrix ι ι ℂ},
      A₀.PosSemidef → B₀.PosSemidef →
      ((properComplexGaussianMeasure (0 : Unit → ℂ) A₀).map
          (MeasurableEquiv.funUnique Unit ℂ)).prod
          (properComplexGaussianMeasure (0 : ι → ℂ) B₀) =
        (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) (Matrix.fromBlocks A₀ 0 0 B₀)).map
          e_split := fun {A₀ B₀} hA₀ hB₀ ↦ by
    rw [← Measure.map_id (μ := properComplexGaussianMeasure (0 : ι → ℂ) B₀)]
    change ((properComplexGaussianMeasure (0 : Unit → ℂ) A₀).map
        (MeasurableEquiv.funUnique Unit ℂ)).prod
        ((properComplexGaussianMeasure (0 : ι → ℂ) B₀).map (MeasurableEquiv.refl (ι → ℂ))) = _
    rw [Measure.map_prod_map _ _ (MeasurableEquiv.funUnique Unit ℂ).measurable
        (MeasurableEquiv.refl (ι → ℂ)).measurable,
      ← properComplexGaussianMeasure_fromBlocks_zero_eq_prod hA₀ hB₀,
      Measure.map_map ((MeasurableEquiv.funUnique Unit ℂ).measurable.prodMap
        (MeasurableEquiv.refl (ι → ℂ)).measurable) (by fun_prop)]
    rfl
  have hbase : stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian) =
      (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) 1).map e_split := by
    have h1 : (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) = Matrix.fromBlocks 1 0 0 1 := by
      rw [Matrix.fromBlocks_one]
    rw [← properComplexGaussianMeasure_one_eq_pi, stdComplexGaussian_def, h1]
    exact hblk_to_split Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
  let shear : ℂ × (ι → ℂ) → ℂ × (ι → ℂ) := fun p ↦ (p.1, fun i ↦ p.2 i - α i * p.1)
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).sub (measurable_const.mul measurable_fst))
  have hshear_conj : shear ∘ e_split = e_split ∘ (fun z : Unit ⊕ ι → ℂ ↦ L *ᵥ z) := by
    ext z
    · simp only [Function.comp_apply, shear, e_split, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.one_apply_eq, one_mul, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    · rename_i i
      simp only [Function.comp_apply, shear, e_split, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.replicateCol_apply, Matrix.one_apply, neg_mul]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [show (default : Unit) = () from rfl]
      ring
  have hjoint : (stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear =
      (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_joint).map e_split := by
    rw [hbase, Measure.map_map hshear_meas e_split.measurable, hshear_conj,
      ← Measure.map_map e_split.measurable (by fun_prop)]
    have haff := map_affine_properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ)
      (Matrix.PosDef.one.posSemidef : (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ).PosSemidef) L 0
    simp only [Matrix.mulVec_zero, add_zero] at haff
    rw [haff]
  have hfst :
      ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear).fst =
        stdComplexGaussian := by
    rw [Measure.fst, Measure.map_map measurable_fst hshear_meas]
    change (stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd :
      ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear).snd =
        properComplexGaussianMeasure (0 : ι → ℂ) B := by
    rw [hjoint, Measure.snd, Measure.map_map measurable_snd e_split.measurable]
    have hsnd_eq : (Prod.snd ∘ ⇑e_split : (Unit ⊕ ι → ℂ) → (ι → ℂ)) = fun z ↦ z ∘ Sum.inr := rfl
    rw [hsnd_eq, map_comp_properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) hC_joint_posDef.posSemidef
      Sum.inr]
    have hsub : C_joint.submatrix Sum.inr Sum.inr = B := by
      rw [hC_joint_eq]; ext i j; simp
    rw [hsub]; rfl
  have hprod_law :
      ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear).fst.prod
          ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear).snd =
        (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_prod).map e_split := by
    rw [hfst, hsnd, stdComplexGaussian_def]
    exact hblk_to_split Matrix.PosDef.one.posSemidef hB_posDef.posSemidef
  have hkl_complex :
      mutualInfo ((stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear) =
        klDiv (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_joint)
          (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_prod) := by
    rw [mutualInfo_def, hprod_law, hjoint, klDiv_map_measurableEquiv_self]
  let R₁ := complexGaussianRealCovariance C_joint
  let R₂ := complexGaussianRealCovariance C_prod
  have hR₁_eq : R₁ = (2⁻¹ : ℝ) • C_joint.realify := complexGaussianRealCovariance_def C_joint
  have hR₂_eq : R₂ = (2⁻¹ : ℝ) • C_prod.realify := complexGaussianRealCovariance_def C_prod
  have hR₁ : R₁.PosDef := (posDef_complexGaussianRealCovariance_iff C_joint).mpr hC_joint_posDef
  have hR₂ : R₂.PosDef := (posDef_complexGaussianRealCovariance_iff C_prod).mpr hC_prod_posDef
  let e_real : EuclideanSpace ℝ ((Unit ⊕ ι) ⊕ (Unit ⊕ ι)) ≃ᵐ (Unit ⊕ ι → ℂ) :=
    (complexToRealEuclidean (Unit ⊕ ι)).symm.toHomeomorph.toMeasurableEquiv
  have hkl_real :
      klDiv (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_joint)
          (properComplexGaussianMeasure (0 : Unit ⊕ ι → ℂ) C_prod) =
        klDiv (multivariateGaussian 0 R₁) (multivariateGaussian 0 R₂) := by
    rw [properComplexGaussianMeasure_def, properComplexGaussianMeasure_def, map_zero]
    exact klDiv_map_measurableEquiv_self _ _ e_real
  have hne_top : klDiv (multivariateGaussian 0 R₁) (multivariateGaussian 0 R₂) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top hR₁ hR₂
  let s : ℝ := 1 + ∑ i : ι, ‖α i‖ ^ 2
  have hs_pos : 0 < s := by positivity
  have hB_det_ne : B.det ≠ 0 := by rw [hB_det]; exact Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det_ne)
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det_ne)
  have hC_prod_inv : C_prod⁻¹ = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 B⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [C_prod]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hB_mul_inv,
      Matrix.fromBlocks_one]
  have hR₂_inv : R₂⁻¹ = (2 : ℝ) • (C_prod⁻¹).realify := by
    refine Matrix.inv_eq_right_inv ?_
    have hmul : C_prod * C_prod⁻¹ = 1 := by
      rw [hC_prod_inv]
      dsimp only [C_prod]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hB_mul_inv,
        Matrix.fromBlocks_one]
    rw [hR₂_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (2⁻¹ : ℝ) * 2 = 1 from by norm_num, one_smul, ← Matrix.realify_mul, hmul,
      Matrix.realify_one]
  have hR_prod_diag : ∀ p : (Unit ⊕ ι) ⊕ (Unit ⊕ ι), (R₂⁻¹ * R₁) p p = 1 := by
    have hRmul : R₂⁻¹ * R₁ = (C_prod⁻¹ * C_joint).realify := by
      rw [hR₂_inv, hR₁_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show (2 : ℝ) * 2⁻¹ = 1 from by norm_num, one_smul, ← Matrix.realify_mul]
    have hC_diag : ∀ x : Unit ⊕ ι, (C_prod⁻¹ * C_joint) x x = 1 := by
      rw [hC_prod_inv, hC_joint_eq, Matrix.fromBlocks_multiply]
      intro x
      cases x with
      | inl u => simp
      | inr i =>
        simp only [Matrix.mul_neg, Matrix.zero_mul, add_zero, zero_add, hB_inv_mul,
          Matrix.fromBlocks_apply₂₂, neg_zero]
        simp
    intro p; rw [hRmul]; cases p <;> simp [hC_diag _]
  have htrace : (R₂⁻¹ * R₁).trace = (Fintype.card ((Unit ⊕ ι) ⊕ (Unit ⊕ ι)) : ℝ) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hR_prod_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have hdet_div : R₂.det / R₁.det = s ^ 2 := by
    let N := Fintype.card ((Unit ⊕ ι) ⊕ (Unit ⊕ ι))
    have hdet₁ : R₁.det = (2⁻¹ : ℝ) ^ N * 1 := by
      rw [hR₁_eq, Matrix.det_smul, Matrix.det_realify, hC_joint_det, RCLike.normSq_one]
    have hdet₂ : R₂.det = (2⁻¹ : ℝ) ^ N * s ^ 2 := by
      rw [hR₂_eq, Matrix.det_smul, Matrix.det_realify, hC_prod_det]
      change (2⁻¹ : ℝ) ^ N * Complex.normSq (s : ℂ) = (2⁻¹ : ℝ) ^ N * s ^ 2
      rw [Complex.normSq_ofReal, sq]
    rw [hdet₁, hdet₂, mul_one]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))
  have htoReal : (klDiv (multivariateGaussian 0 R₁) (multivariateGaussian 0 R₂)).toReal =
      Real.log s := by
    rw [toReal_klDiv_multivariateGaussian_same_mean 0 hR₁ hR₂, hdet_div, htrace, Real.log_pow]
    ring
  rw [hkl_complex, hkl_real, ← ENNReal.ofReal_toReal hne_top, htoReal]

theorem mutualInfo_shear_noise_eq {n : ℕ} {ι : Type*} [Fintype ι] (α : Fin n → ι → ℂ) :
    mutualInfo
        (((Measure.pi fun _ : Fin n ↦ stdComplexGaussian).prod
            (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian)).map
          fun p : (Fin n → ℂ) × (Fin n → ι → ℂ) ↦
            (p.1, fun s i ↦ p.2 s i - α s i * p.1 s)) =
      ENNReal.ofReal (∑ s : Fin n, Real.log (1 + ∑ i : ι, ‖α s i‖ ^ 2)) := by
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure (Measure.pi fun _ : ι ↦ stdComplexGaussian) := inferInstance
  let P₀ : Measure (Fin n → ℂ × (ι → ℂ)) :=
    Measure.pi fun _ : Fin n ↦ stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
  have hmp := measurePreserving_arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
    (fun _ ↦ stdComplexGaussian) (fun _ ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian)
  let shear_s : ∀ _ : Fin n, ℂ × (ι → ℂ) → ℂ × (ι → ℂ) :=
    fun s p ↦ (p.1, fun i ↦ p.2 i - α s i * p.1)
  have hshear_s_meas : ∀ s : Fin n, Measurable (shear_s s) := fun s ↦
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).sub (measurable_const.mul measurable_fst))
  let shear : (Fin n → ℂ) × (Fin n → ι → ℂ) → (Fin n → ℂ) × (Fin n → ι → ℂ) :=
    fun p ↦ (p.1, fun s i ↦ p.2 s i - α s i * p.1 s)
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦ by
      fun_prop)
  let ρ : Fin n → Measure (ℂ × (ι → ℂ)) := fun s ↦
    (stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)).map (shear_s s)
  have hρ_prob : ∀ s : Fin n, IsProbabilityMeasure (ρ s) := fun _ ↦ inferInstance
  have hcomp : shear ∘ e = e ∘ (fun g s ↦ shear_s s (g s)) := rfl
  have hpi_meas : Measurable (fun (g : Fin n → ℂ × (ι → ℂ)) s ↦ shear_s s (g s)) :=
    measurable_pi_iff.mpr fun s ↦ (hshear_s_meas s).comp (measurable_pi_apply s)
  have hpi_map : P₀.map (fun g s ↦ shear_s s (g s)) = Measure.pi ρ := by
    let _ : ∀ s, IsProbabilityMeasure (ρ s) := hρ_prob
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hpi_meas (MeasurableSet.univ_pi hs)]
    have hpre : (fun g s ↦ shear_s s (g s)) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun k ↦ shear_s k ⁻¹' s k := by
      ext g
      simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (Measure.map_apply (hshear_s_meas k) (hs k)).symm
  have hQ_eq : ((Measure.pi fun _ : Fin n ↦ stdComplexGaussian).prod
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian)).map shear =
      (Measure.pi ρ).map e := by
    rw [← hmp.map_eq, Measure.map_map hshear_meas e.measurable, hcomp,
      ← Measure.map_map e.measurable hpi_meas, hpi_map]
  have hfst : ((Measure.pi ρ).map e).fst = Measure.pi fun s ↦ (ρ s).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    change (Measure.pi ρ).map (fun g s ↦ Prod.fst (g s)) = _
    rw [Measure.pi_map_pi fun s ↦ measurable_fst.aemeasurable]
    rfl
  have hsnd : ((Measure.pi ρ).map e).snd = Measure.pi fun s ↦ (ρ s).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    change (Measure.pi ρ).map (fun g s ↦ Prod.snd (g s)) = _
    rw [Measure.pi_map_pi fun s ↦ measurable_snd.aemeasurable]
    rfl
  have hprod_eq : ((Measure.pi ρ).map e).fst.prod ((Measure.pi ρ).map e).snd =
      (Measure.pi fun s ↦ (ρ s).fst.prod (ρ s).snd).map e := by
    rw [hfst, hsnd]
    exact (measurePreserving_arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
      (fun s ↦ (ρ s).fst) (fun s ↦ (ρ s).snd)).map_eq.symm
  rw [hQ_eq, mutualInfo_def, hprod_eq, klDiv_map_measurableEquiv_self,
    klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
  have hterm : ∀ s : Fin n,
      klDiv ((Measure.pi ρ).map (Function.eval s)) ((ρ s).fst.prod (ρ s).snd) =
        ENNReal.ofReal (Real.log (1 + ∑ i : ι, ‖α s i‖ ^ 2)) := fun s ↦ by
    rw [(measurePreserving_eval ρ s).map_eq, ← mutualInfo_def, mutualInfo_shear_noise_slot_eq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
    Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]

lemma mutualInfo_compProd_add_klDiv_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) (κ : Kernel α β) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    mutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) ν = ∫⁻ x, klDiv (κ x) ν ∂μ := by
  have hgolden := klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) ν
  rw [Measure.fst_compProd, Measure.snd_compProd,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right] at hgolden
  simpa only [Kernel.const_apply] using hgolden.symm

lemma mutualInfo_compProd_eq_lintegral_klDiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := by
  simpa only [klDiv_self, add_zero] using mutualInfo_compProd_add_klDiv_comp μ κ (κ ∘ₘ μ)

lemma mutualInfo_compProd_le_lintegral_klDiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) (κ : Kernel α β) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    mutualInfo (μ ⊗ₘ κ) ≤ ∫⁻ x, klDiv (κ x) ν ∂μ := by
  rw [← mutualInfo_compProd_add_klDiv_comp]
  exact le_self_add

lemma kernel_deterministic_comp_id_prod_const_apply {α γ β : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    (P_Z : Measure γ) [IsProbabilityMeasure P_Z]
    {g : α → γ → β} (hg : Measurable (Function.uncurry g)) (x : α) :
    ((Kernel.deterministic (Function.uncurry g) hg) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)) x =
      P_Z.map (fun z ↦ g x z) := by
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs]
  simp_rw [Kernel.deterministic_apply' hg _ hs]
  change ∫⁻ y : α × γ, (Function.uncurry g ⁻¹' s).indicator 1 y
      ∂(Kernel.id ×ₖ Kernel.const α P_Z) x = _
  rw [lintegral_indicator_one (hg hs), Kernel.id_prod_apply' _ _ (hg hs), Kernel.const_apply]
  exact (Measure.map_apply (hg.comp measurable_prodMk_left) hs).symm

lemma mutualInfoRV_prod_eq_mutualInfo_compProd {α γ β : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    (P_X : Measure α) (P_Z : Measure γ)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    {g : α → γ → β} (hg : Measurable (Function.uncurry g)) :
    mutualInfoRV Prod.fst (fun ω : α × γ ↦ g ω.1 ω.2) (P_X.prod P_Z) =
      mutualInfo (P_X ⊗ₘ ((Kernel.deterministic (Function.uncurry g) hg) ∘ₖ
        (Kernel.id ×ₖ Kernel.const α P_Z))) := by
  let κ : Kernel α β :=
    (Kernel.deterministic (Function.uncurry g) hg) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  have hlaw : (P_X.prod P_Z).map (fun ω ↦ (ω.1, g ω.1 ω.2)) = P_X ⊗ₘ κ := by
    ext s hs
    have hmap_meas : Measurable (fun ω : α × γ ↦ (ω.1, g ω.1 ω.2)) :=
      measurable_fst.prodMk hg
    rw [Measure.map_apply hmap_meas hs, Measure.compProd_apply hs,
      Measure.prod_apply (hmap_meas hs)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hgx : Measurable (fun z ↦ g x z) := hg.comp measurable_prodMk_left
    dsimp only [κ]
    rw [kernel_deterministic_comp_id_prod_const_apply P_Z hg x,
      Measure.map_apply hgx (measurable_prodMk_left hs)]
    rfl
  rw [mutualInfoRV_def]
  exact congrArg mutualInfo hlaw

theorem channelMutualInfo_prod_noise_shear_le {α ι : Type*} [Fintype ι]
    [MeasurableSpace α] (P_X : Measure α) [IsProbabilityMeasure P_X]
    {n : ℕ} (f : α → Fin n → ℂ) (hf : Measurable f)
    (h : Fin n → ℂ) (hh : ∀ s, h s ≠ 0) (g : Fin n → ι → ℂ) :
    let P_Z₁ : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ stdComplexGaussian
    let P_Z₂ : Measure (Fin n → ι → ℂ) :=
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian
    let Y₁ : α → (Fin n → ℂ) × (Fin n → ι → ℂ) → Fin n → ℂ :=
      fun x z s ↦ h s * f x s + z.1 s
    let Y₂ : α → (Fin n → ℂ) × (Fin n → ι → ℂ) → Fin n → ι → ℂ :=
      fun x z s i ↦ g s i * f x s + z.2 s i
    mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) (P_X.prod (P_Z₁.prod P_Z₂)) ≤
      mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        Y₁ ω.1 ω.2) (P_X.prod (P_Z₁.prod P_Z₂)) +
        ENNReal.ofReal (∑ s : Fin n, Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2)) := by
  intro P_Z₁ P_Z₂ Y₁ Y₂
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure P_Z₁ := inferInstance
  let _ : IsProbabilityMeasure P_Z₂ := inferInstance
  let P_Z : Measure ((Fin n → ℂ) × (Fin n → ι → ℂ)) := P_Z₁.prod P_Z₂
  let c : Fin n → ι → ℂ := fun s i ↦ g s i / h s
  let shear_eqv : ((Fin n → ℂ) × (Fin n → ι → ℂ)) ≃ᵐ ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    { toFun := fun p ↦ (p.1, fun s i ↦ p.2 s i - c s i * p.1 s)
      invFun := fun q ↦ (q.1, fun s i ↦ q.2 s i + c s i * q.1 s)
      left_inv := fun p ↦ by
        ext s i <;> simp
      right_inv := fun q ↦ by
        ext s i <;> simp
      measurable_toFun :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦ by
          fun_prop)
      measurable_invFun :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦ by
          fun_prop) }
  let φ : α → ((Fin n → ℂ) × (Fin n → ι → ℂ)) → ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    fun x z ↦ (Y₁ x z, (shear_eqv z).2)
  have hY₁_meas : Measurable (Function.uncurry Y₁) := by
    refine Measurable.of_eval fun s ↦ ?_
    exact (measurable_const.mul ((measurable_pi_apply s).comp (hf.comp measurable_fst))).add
      ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
  have hY₂_meas : Measurable (Function.uncurry Y₂) := by
    refine Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ ?_
    exact (measurable_const.mul ((measurable_pi_apply s).comp (hf.comp measurable_fst))).add
      ((measurable_pi_apply i).comp
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)))
  have hφ_meas : Measurable (Function.uncurry φ) :=
    hY₁_meas.prodMk (measurable_snd.comp (shear_eqv.measurable.comp measurable_snd))
  have hshear_eq : (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        shear_eqv (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) = fun ω ↦ φ ω.1 ω.2 := by
    ext ω
    · rfl
    · rename_i s i
      simp only [shear_eqv, φ, Y₁, Y₂, c, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hdiv : (g s i / h s) * (h s * f ω.1 s) = g s i * f ω.1 s := by
        rw [← mul_assoc, div_mul_cancel₀ _ (hh s)]
      rw [mul_add, hdiv]; ring
  have hmi_eq :
      mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
          (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) (P_X.prod P_Z) =
        mutualInfoRV Prod.fst (fun ω ↦ φ ω.1 ω.2) (P_X.prod P_Z) := by
    rw [← mutualInfoRV_comp_equiv_right (V := fun ω ↦ (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2))
      measurable_fst.aemeasurable (hY₁_meas.prodMk hY₂_meas).aemeasurable shear_eqv]
    simp only [Function.comp_def, hshear_eq]
  let κ : Kernel α ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    (Kernel.deterministic (Function.uncurry φ) hφ_meas) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  let κ₁ : Kernel α (Fin n → ℂ) :=
    (Kernel.deterministic (Function.uncurry Y₁) hY₁_meas) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  let Q_W : Measure (Fin n → ι → ℂ) := (P_Z.map shear_eqv).snd
  have hκ_apply : ∀ x : α, κ x = P_Z.map (fun z ↦ φ x z) := fun x ↦
    kernel_deterministic_comp_id_prod_const_apply P_Z hφ_meas x
  have hκ₁_apply : ∀ x : α, κ₁ x = P_Z.map (fun z ↦ Y₁ x z) := fun x ↦
    kernel_deterministic_comp_id_prod_const_apply P_Z hY₁_meas x
  have hκ_fst : ∀ x : α, (κ x).fst = κ₁ x := fun x ↦ by
    have hφx : Measurable (fun z ↦ φ x z) := hφ_meas.comp measurable_prodMk_left
    rw [hκ_apply x, hκ₁_apply x, Measure.fst, Measure.map_map measurable_fst hφx]; rfl
  have hκ_snd : ∀ x : α, (κ x).snd = Q_W := fun x ↦ by
    have hφx : Measurable (fun z ↦ φ x z) := hφ_meas.comp measurable_prodMk_left
    dsimp only [Q_W]
    rw [hκ_apply x, Measure.snd, Measure.map_map measurable_snd hφx,
      Measure.snd, Measure.map_map measurable_snd shear_eqv.measurable]; rfl
  have hκ_mi : ∀ x : α, mutualInfo (κ x) = mutualInfo (P_Z.map shear_eqv) := fun x ↦ by
    let trans : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
      { toFun := fun u s ↦ h s * f x s + u s
        invFun := fun u s ↦ u s - h s * f x s
        left_inv := fun u ↦ by ext s; ring
        right_inv := fun u ↦ by ext s; ring
        measurable_toFun := Measurable.of_eval fun s ↦ measurable_const.add (measurable_pi_apply s)
        measurable_invFun :=
          Measurable.of_eval fun s ↦ (measurable_pi_apply s).sub measurable_const }
    have hmap : κ x = (P_Z.map shear_eqv).map (trans.prodCongr (MeasurableEquiv.refl _)) := by
      rw [hκ_apply x, Measure.map_map (trans.prodCongr (MeasurableEquiv.refl _)).measurable
        shear_eqv.measurable]; rfl
    rw [hmap, mutualInfo_map_prodCongr]
  have hQ_W_prob : IsProbabilityMeasure Q_W := by dsimp only [Q_W]; infer_instance
  let P_U : Measure (Fin n → ℂ) := κ₁ ∘ₘ P_X
  have hP_U_prob : IsProbabilityMeasure P_U := inferInstance
  have hbound := mutualInfo_compProd_le_lintegral_klDiv P_X κ (P_U.prod Q_W)
  have hkl_x : ∀ x : α,
      klDiv (κ x) (P_U.prod Q_W) =
        mutualInfo (P_Z.map shear_eqv) + klDiv (κ₁ x) (κ₁ ∘ₘ P_X) := fun x ↦ by
    rw [klDiv_prod_eq_mutualInfo_add (κ x) P_U Q_W, hκ_mi x, hκ_fst x, hκ_snd x, klDiv_self,
      add_zero]
  have hlint :
      ∫⁻ x : α, klDiv (κ x) (P_U.prod Q_W) ∂P_X =
        mutualInfo (P_Z.map shear_eqv) + mutualInfo (P_X ⊗ₘ κ₁) := by
    simp_rw [hkl_x]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ← mutualInfo_compProd_eq_lintegral_klDiv]
  rw [hmi_eq, mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hφ_meas,
    mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hY₁_meas, add_comm (mutualInfo (P_X ⊗ₘ κ₁)),
    ← mutualInfo_shear_noise_eq c]
  exact hbound.trans_eq hlint

private theorem mutualInfo_compProd_chain_rule {α₁ α₂ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α₁ β]
    [MeasurableSpace.CountableOrCountablyGenerated α₂ β]
    [MeasurableSpace.CountableOrCountablyGenerated (α₁ × α₂) β]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ : Kernel (α₁ × α₂) β) [IsMarkovKernel κ] :
    mutualInfo ((μ₁.prod μ₂) ⊗ₘ κ) =
      mutualInfo (μ₁ ⊗ₘ (κ ∘ₖ (Kernel.id ×ₖ Kernel.const α₁ μ₂))) +
        ∫⁻ x₁ : α₁,
          mutualInfo (μ₂ ⊗ₘ (κ.comap (fun x₂ ↦ (x₁, x₂)) measurable_prodMk_left)) ∂μ₁ := by
  let ν : Measure β := κ ∘ₘ (μ₁.prod μ₂)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let κ₁ : Kernel α₁ β := κ ∘ₖ (Kernel.id ×ₖ Kernel.const α₁ μ₂)
  let κ₂ : α₁ → Kernel α₂ β := fun x₁ ↦ κ.comap (fun x₂ ↦ (x₁, x₂)) measurable_prodMk_left
  have hκ₁_comp : κ₁ ∘ₘ μ₁ = ν := by
    ext s hs
    rw [Measure.bind_apply hs κ₁.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      lintegral_prod _ (κ.measurable_coe hs).aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
    dsimp only [κ₁]
    rw [Kernel.comp_apply' _ _ _ hs,
      Kernel.lintegral_id_prod (κ.measurable_coe hs) (Kernel.const α₁ μ₂) x₁, Kernel.const_apply]
  have hκ₂_comp : ∀ x₁ : α₁, κ₂ x₁ ∘ₘ μ₂ = κ₁ x₁ := fun x₁ ↦ by
    ext s hs
    rw [Measure.bind_apply hs (κ₂ x₁).aemeasurable]
    dsimp only [κ₁, κ₂]
    rw [Kernel.comp_apply' _ _ _ hs,
      Kernel.lintegral_id_prod (κ.measurable_coe hs) (Kernel.const α₁ μ₂) x₁, Kernel.const_apply]
    simp only [Kernel.comap_apply]
  have hmeas_kl : Measurable fun x₁ : α₁ ↦ klDiv (κ₁ x₁) ν := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ₁ (Kernel.const α₁ ν)
  rw [mutualInfo_compProd_eq_lintegral_klDiv (μ₁.prod μ₂) κ,
    lintegral_prod _ (by
      simpa only [Kernel.const_apply] using
        (Kernel.measurable_klDiv κ (Kernel.const (α₁ × α₂) ν)).aemeasurable)]
  have hstep : ∀ x₁ : α₁,
      ∫⁻ x₂ : α₂, klDiv (κ (x₁, x₂)) ν ∂μ₂ =
        mutualInfo (μ₂ ⊗ₘ κ₂ x₁) + klDiv (κ₁ x₁) ν := fun x₁ ↦ by
    have h := (mutualInfo_compProd_add_klDiv_comp μ₂ (κ₂ x₁) ν).symm
    rwa [hκ₂_comp x₁] at h
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hstep), lintegral_add_right _ hmeas_kl,
    add_comm, ← hκ₁_comp, ← mutualInfo_compProd_eq_lintegral_klDiv]

theorem mutualInfoRV_prod_chain_rule {α₁ α₂ γ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α₁ β]
    [MeasurableSpace.CountableOrCountablyGenerated α₂ β]
    [MeasurableSpace.CountableOrCountablyGenerated (α₁ × α₂) β]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (P_Z : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure P_Z]
    {g : α₁ → α₂ → γ → β}
    (hg : Measurable fun p : (α₁ × α₂) × γ ↦ g p.1.1 p.1.2 p.2) :
    mutualInfoRV Prod.fst (fun ω : (α₁ × α₂) × γ ↦ g ω.1.1 ω.1.2 ω.2) ((μ₁.prod μ₂).prod P_Z) =
      mutualInfoRV Prod.fst (fun ω : α₁ × (α₂ × γ) ↦ g ω.1 ω.2.1 ω.2.2) (μ₁.prod (μ₂.prod P_Z)) +
        ∫⁻ x₁ : α₁,
          mutualInfoRV Prod.fst (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) (μ₂.prod P_Z) ∂μ₁ := by
  let g' : (α₁ × α₂) → γ → β := fun p z ↦ g p.1 p.2 z
  have hg' : Measurable (Function.uncurry g') := hg
  have hg_x₁ : ∀ x₁ : α₁, Measurable (Function.uncurry (g x₁)) := fun x₁ ↦
    hg.comp (measurable_prodMk_left.prodMap measurable_id)
  let κ : Kernel (α₁ × α₂) β :=
    (Kernel.deterministic (Function.uncurry g') hg') ∘ₖ
      (Kernel.id ×ₖ Kernel.const (α₁ × α₂) P_Z)
  have h1 :
      mutualInfoRV Prod.fst (fun ω : (α₁ × α₂) × γ ↦ g ω.1.1 ω.1.2 ω.2) ((μ₁.prod μ₂).prod P_Z) =
        mutualInfo ((μ₁.prod μ₂) ⊗ₘ κ) :=
    mutualInfoRV_prod_eq_mutualInfo_compProd (μ₁.prod μ₂) P_Z hg'
  have hκ_comap : ∀ x₁ : α₁,
      κ.comap (fun x₂ ↦ (x₁, x₂)) measurable_prodMk_left =
        (Kernel.deterministic (Function.uncurry (g x₁)) (hg_x₁ x₁)) ∘ₖ
          (Kernel.id ×ₖ Kernel.const α₂ P_Z) := fun x₁ ↦ by
    ext x₂ s hs; dsimp only [κ]
    rw [Kernel.comap_apply, kernel_deterministic_comp_id_prod_const_apply P_Z hg' (x₁, x₂),
      kernel_deterministic_comp_id_prod_const_apply P_Z (hg_x₁ x₁) x₂]
  have h2 : ∀ x₁ : α₁,
      mutualInfo (μ₂ ⊗ₘ (κ.comap (fun x₂ ↦ (x₁, x₂)) measurable_prodMk_left)) =
        mutualInfoRV Prod.fst (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) (μ₂.prod P_Z) := fun x₁ ↦ by
    rw [hκ_comap x₁, ← mutualInfoRV_prod_eq_mutualInfo_compProd μ₂ P_Z (hg_x₁ x₁)]
  let g₁ : α₁ → (α₂ × γ) → β := fun x₁ p ↦ g x₁ p.1 p.2
  have hg₁ : Measurable (Function.uncurry g₁) := hg.comp MeasurableEquiv.prodAssoc.symm.measurable
  let κ₁ : Kernel α₁ β := κ ∘ₖ (Kernel.id ×ₖ Kernel.const α₁ μ₂)
  have hκ₁_eq :
      κ₁ = (Kernel.deterministic (Function.uncurry g₁) hg₁) ∘ₖ
          (Kernel.id ×ₖ Kernel.const α₁ (μ₂.prod P_Z)) := by
    ext x₁ s hs
    have hcomp_meas : Measurable (fun p : α₂ × γ ↦ g x₁ p.1 p.2) :=
      hg.comp (measurable_prodMk_left.prodMap measurable_id)
    dsimp only [κ₁, κ]
    rw [Kernel.comp_apply' _ _ _ hs,
      Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs) (Kernel.const α₁ μ₂) x₁,
      Kernel.const_apply, kernel_deterministic_comp_id_prod_const_apply (μ₂.prod P_Z) hg₁ x₁,
      Measure.map_apply hcomp_meas hs, Measure.prod_apply (hcomp_meas hs)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    have hg'x : Measurable (fun z ↦ g' (x₁, x₂) z) := hg'.comp measurable_prodMk_left
    dsimp only
    rw [kernel_deterministic_comp_id_prod_const_apply P_Z hg' (x₁, x₂), Measure.map_apply hg'x hs]
    rfl
  have h3 :
      mutualInfo (μ₁ ⊗ₘ κ₁) =
        mutualInfoRV Prod.fst (fun ω : α₁ × (α₂ × γ) ↦ g ω.1 ω.2.1 ω.2.2)
          (μ₁.prod (μ₂.prod P_Z)) := by
    rw [hκ₁_eq, ← mutualInfoRV_prod_eq_mutualInfo_compProd μ₁ (μ₂.prod P_Z) hg₁]
  rw [h1, mutualInfo_compProd_chain_rule μ₁ μ₂ κ, h3]
  simp_rw [h2]

end Papers.arxiv_2601_11844
