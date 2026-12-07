module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.LTIApplication
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Spectral Block Factorization and Filtered Wide-Sense Stationary Processes
Formalizes the wide-sense stationary frequency-domain and filtered-kernel part of Example 3.3
(`ex:LTI`, `SIMA__11_.tex` lines 1233–1285) of `arXiv:2602.03330v2` under standard Lean
axioms:
1. **Automatic continuity, Cramér PSD, and spectral integrability of `WSSProcess`**
   (`WSSProcess.continuous_K`, `WSSProcess.isPosDefKernel`,
   `WSSProcess.posSemidef_matrixFourierTransform`, `WSSProcess.integrable_matrixFourierTransform`,
   `WSSProcess.matrixSpectralInversion`, `WSSProcess.integral_exp_mul_matrixFourierTransform`).
2. **Filtered WSS processes and LTI spectral block identities** (`scalarFourier`, `ltiKernelYY`,
   `ltiKernelYX`, `ltiKernelXX`, `scalarFourier_ltiKernelYY`, `scalarFourier_ltiKernelYX`,
   `scalarFourier_ltiKernelXX`, `lti_baseline_spectral_cancellation`, `filteredWSSProcess`,
   `filteredWSSProcess_matrixFourierTransform`, `filtered_spectral_nonneg_and_im_zero`,
   `filtered_spectral_cauchy_schwarz`, `filtered_spectral_compat`, `integrable_filtered_spectralYX`,
   `memLp_two_filtered_spectralYX`).

Plancherel symbol minimization and the source conjugation witness live in
`Papers.arxiv_2602_03330.LTISymbolMinimizer`; full-line non-Hilbert–Schmidt results and the
connected end-to-end LTI/WSS witness live in `Papers.arxiv_2602_03330.LTINonHilbertSchmidt`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_03330
open ComplexConjugate Filter FourierTransform MeasureTheory Set Topology TopologicalSpace
open scoped Convolution ComplexOrder ENNReal InnerProduct InnerProductSpace Matrix lp

/-! ### Part 1: Automatic continuity, positive-definiteness, and Cramér PSD for `WSSProcess` -/
section WSSSpectralTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

private lemma variance_eq_K_zero (Z : WSSProcess Ω μ d) (t : ℝ) (i : Fin d) :
    ∫ ω, (Z.proc ω t i) ^ 2 ∂μ = Z.K 0 i i := by
  simpa only [sub_self, sq] using Z.cov_eq t t i i

private lemma continuousAt_K_entry [SigmaFinite μ] (Z : WSSProcess Ω μ d)
    (i j : Fin d) (τ₀ : ℝ) : ContinuousAt (fun τ ↦ Z.K τ i j) τ₀ := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hslice_mem (r : ℝ) (k : Fin d) :
      MemLp (fun p : Ω × ℝ ↦ Z.proc p.1 (p.2 + r) k) 2 (μ.prod ν) := by
    have hm : Measurable (fun p : Ω × ℝ ↦ Z.proc p.1 (p.2 + r) k) :=
      (Z.jointly_measurable k).comp (measurable_fst.prodMk (measurable_snd.add_const r))
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hpt (s : ℝ) : ∫⁻ ω, ‖Z.proc ω (s + r) k‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (Z.K 0 k k) := by
      rw [show (∫⁻ ω, ‖Z.proc ω (s + r) k‖ₑ ^ (2 : ℝ) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal ((Z.proc ω (s + r) k) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              (by norm_num), Real.rpow_two, sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two (s + r) k).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_K_zero]
    rw [lintegral_prod_symm _ (hm.eNorm.pow_const 2).aemeasurable]
    simp_rw [hpt]; rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_lt_top.ne
  let U : ℝ → Ω × ℝ → ℝ := fun h p ↦ Z.proc p.1 (p.2 + τ₀ + h) i - Z.proc p.1 (p.2 + τ₀) i
  let V : Ω × ℝ → ℝ := fun p ↦ Z.proc p.1 p.2 j
  have hU_mem (h : ℝ) : MemLp (U h) 2 (μ.prod ν) :=
    ((hslice_mem (τ₀ + h) i).ae_eq (Eventually.of_forall fun p ↦
      show Z.proc p.1 (p.2 + (τ₀ + h)) i = Z.proc p.1 (p.2 + τ₀ + h) i by rw [add_assoc])).sub
      (hslice_mem τ₀ i)
  have hV_mem : MemLp V 2 (μ.prod ν) := by
    simpa only [V, add_zero] using hslice_mem 0 j
  have hK_diff_eq (h : ℝ) : Z.K (τ₀ + h) i j - Z.K τ₀ i j = ∫ p, U h p * V p ∂(μ.prod ν) := by
    have hint : Integrable (fun p : Ω × ℝ ↦ U h p * V p) (μ.prod ν) :=
      (hU_mem h).integrable_mul hV_mem
    rw [integral_prod_symm _ hint]
    have hinner (s : ℝ) :
        (∫ ω, U h (ω, s) * V (ω, s) ∂μ) = Z.K (τ₀ + h) i j - Z.K τ₀ i j := by
      simp_rw [U, V, sub_mul]
      have hi1 : Integrable (fun ω ↦ Z.proc ω (s + τ₀ + h) i * Z.proc ω s j) μ :=
        (Z.memLp_two (s + τ₀ + h) i).integrable_mul (Z.memLp_two s j)
      have hi2 : Integrable (fun ω ↦ Z.proc ω (s + τ₀) i * Z.proc ω s j) μ :=
        (Z.memLp_two (s + τ₀) i).integrable_mul (Z.memLp_two s j)
      rw [integral_sub hi1 hi2, Z.cov_eq, Z.cov_eq]
      congr 2 <;> ring
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hCS (h : ℝ) : (Z.K (τ₀ + h) i j - Z.K τ₀ i j) ^ 2 ≤
      ‖hV_mem.toLp V‖ ^ 2 * ∫ ω, (∫ s, (U h (ω, s)) ^ 2 ∂ν) ∂μ := by
    let uLp := (hU_mem h).toLp (U h); let vLp := hV_mem.toLp V
    have h_inner : ⟪uLp, vLp⟫_ℝ = Z.K (τ₀ + h) i j - Z.K τ₀ i j := by
      rw [hK_diff_eq, L2.inner_def]
      refine integral_congr_ae (((hU_mem h).coeFn_toLp.and hV_mem.coeFn_toLp).mono fun p
        ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])
    have h_norm : ‖uLp‖ ^ 2 = ∫ ω, (∫ s, (U h (ω, s)) ^ 2 ∂ν) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ (hU_mem h).integrable_sq]
      refine integral_congr_ae ((hU_mem h).coeFn_toLp.mono fun p hp ↦ by
        dsimp only; rw [hp, RCLike.inner_apply, conj_trivial, sq])
    have h_abs := abs_real_inner_le_norm uLp vLp
    have h_sq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    rw [h_inner, sq_abs, mul_pow, h_norm, mul_comm] at h_sq
    exact h_sq
  let W : Set ℝ := Icc (τ₀ - 1) (τ₀ + 2)
  have hslice_win :
      (∫⁻ ω, (∫⁻ t, ‖Z.proc ω t i‖ₑ ^ 2 ∂(volume.restrict W)) ∂μ) < ⊤ := by
    have hmeas := Z.jointly_measurable i
    have hpt (t : ℝ) : ∫⁻ ω, ‖Z.proc ω t i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (Z.K 0 i i) := by
      rw [show (∫⁻ ω, ‖Z.proc ω t i‖ₑ ^ 2 ∂μ) =
          ∫⁻ ω, ENNReal.ofReal ((Z.proc ω t i) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two t i).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_K_zero]
    rw [← lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable,
      lintegral_prod_symm _ (hmeas.eNorm.pow_const 2).aemeasurable]
    simp_rw [hpt]; rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [W])
  let gFun (ω : Ω) (t : ℝ) : ℝ := W.indicator (fun t ↦ Z.proc ω t i) t
  have hg_mem_ae : ∀ᵐ ω ∂μ, MemLp (gFun ω) 2 volume := by
    have hmeas := Z.jointly_measurable i
    filter_upwards [ae_lt_top (hmeas.eNorm.pow_const 2).lintegral_prod_right'
      hslice_win.ne] with ω hω
    have hmω : AEStronglyMeasurable (gFun ω) volume :=
      ((hmeas.comp measurable_prodMk_left).indicator measurableSet_Icc).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmω,
      ENNReal.toReal_ofNat]
    have hlin : (∫⁻ t, ‖gFun ω t‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ t, ‖Z.proc ω t i‖ₑ ^ 2 ∂(volume.restrict W) := by
      have hind : (fun t ↦ ‖gFun ω t‖ₑ ^ (2 : ℝ)) =
          W.indicator (fun t ↦ ‖Z.proc ω t i‖ₑ ^ 2) := funext fun t ↦ by
        by_cases ht : t ∈ W <;> simp [gFun, ht]
      rw [hind, lintegral_indicator measurableSet_Icc]
    rw [hlin]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hω.ne
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let gLp (ω : Ω) : Lp ℝ 2 volume := by
    classical
    exact if hω : MemLp (gFun ω) 2 volume then hω.toLp (gFun ω) else 0
  let F (h : ℝ) (ω : Ω) : ℝ := ∫ s, (U h (ω, s)) ^ 2 ∂ν
  have hF_meas (h : ℝ) : AEStronglyMeasurable (F h) μ :=
    (hU_mem h).integrable_sq.integral_prod_left.aestronglyMeasurable
  have hF_le (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) (ω : Ω) (hω : MemLp (gFun ω) 2 volume) :
      F h ω ≤ ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2 := by
    have hgLp_eq : gLp ω = hω.toLp (gFun ω) := by simp [gLp, hω]
    have htr_ae : (fun t : ℝ ↦ (Measure.translateLp volume 2 h (gLp ω) - gLp ω) t) =ᵐ[volume]
        fun t : ℝ ↦ gFun ω (t + h) - gFun ω t := by
      filter_upwards [Lp.coeFn_sub (Measure.translateLp volume 2 h (gLp ω)) (gLp ω),
        (Measure.coeFn_translateLp (mu := volume) h (gLp ω)).trans
          ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
            (hgLp_eq ▸ hω.coeFn_toLp)),
        hgLp_eq ▸ hω.coeFn_toLp] with t hsub htr hg
      rw [hsub, Pi.sub_apply, htr, hg]; rfl
    have hnorm_eq : ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2 =
        ∫ t : ℝ, (gFun ω (t + h) - gFun ω t) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (htr_ae.mono fun t ht ↦ by
        dsimp only at ht
        change ⟪(Measure.translateLp volume 2 h (gLp ω) - gLp ω) t,
          (Measure.translateLp volume 2 h (gLp ω) - gLp ω) t⟫_ℝ = (gFun ω (t + h) - gFun ω t) ^ 2
        rw [ht, RCLike.inner_apply, conj_trivial, sq])
    have hU_eq : F h ω =
        ∫ s : ℝ, (Icc (0 : ℝ) 1).indicator
          (fun s ↦ (gFun ω (s + τ₀ + h) - gFun ω (s + τ₀)) ^ 2) s ∂volume := by
      dsimp only [F]
      rw [integral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hs1 : s + τ₀ ∈ W := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs2 : s + τ₀ + h ∈ W :=
        ⟨by linarith [hs.1, hh.1], by linarith [hs.2, hh.2]⟩
      simp [U, gFun, hs1, hs2]
    have hshift : (∫ s : ℝ, (Icc (0 : ℝ) 1).indicator
          (fun s ↦ (gFun ω (s + τ₀ + h) - gFun ω (s + τ₀)) ^ 2) s ∂volume) =
        ∫ t : ℝ, (Icc τ₀ (τ₀ + 1)).indicator (fun t ↦ (gFun ω (t + h) - gFun ω t) ^ 2) t
          ∂volume := by
      symm
      rw [← integral_add_right_eq_self (μ := volume) _ τ₀]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · have ht : s + τ₀ ∈ Icc τ₀ (τ₀ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp [hs, ht, add_assoc]
      · have ht : s + τ₀ ∉ Icc τ₀ (τ₀ + 1) := fun hmem ↦ hs ⟨by linarith [hmem.1],
          by linarith [hmem.2]⟩
        simp [hs, ht]
    have hint_diff : Integrable (fun t : ℝ ↦ (gFun ω (t + h) - gFun ω t) ^ 2) volume :=
      ((hω.comp_measurePreserving (measurePreserving_add_right volume h)).sub hω).integrable_sq
    rw [hnorm_eq, hU_eq, hshift]
    exact integral_mono (hint_diff.indicator measurableSet_Icc) hint_diff
      fun t ↦ by by_cases ht : t ∈ Icc τ₀ (τ₀ + 1) <;> simp [ht, sq_nonneg]
  let bound (ω : Ω) : ℝ := 4 * ∫ t in W, (Z.proc ω t i) ^ 2 ∂volume
  have hbound_int : Integrable bound μ := by
    have hmeas := Z.jointly_measurable i
    have hmemW : MemLp (fun p : Ω × ℝ ↦ Z.proc p.1 p.2 i) 2 (μ.prod (volume.restrict W)) := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmeas.aestronglyMeasurable, ENNReal.toReal_ofNat,
        lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable]
      have heq : (∫⁻ ω, ∫⁻ t, ‖Z.proc ω t i‖ₑ ^ (2 : ℝ) ∂(volume.restrict W) ∂μ) =
          ∫⁻ ω, ∫⁻ t, ‖Z.proc ω t i‖ₑ ^ 2 ∂(volume.restrict W) ∂μ := by
        refine lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ ?_; norm_cast
      rw [heq]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hslice_win.ne
    exact hmemW.integrable_sq.integral_prod_left.const_mul 4
  have hF_bound : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ᵐ ω ∂μ, ‖F h ω‖ ≤ bound ω := by
    refine Filter.Eventually.mono (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      fun h hh ↦ hg_mem_ae.mono fun ω hω ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hgLp_eq : gLp ω = hω.toLp (gFun ω) := by simp [gLp, hω]
    have hnorm_g : ‖gLp ω‖ ^ 2 = ∫ t in W, (Z.proc ω t i) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : (∫ t : ℝ, ⟪gLp ω t, gLp ω t⟫_ℝ ∂volume) = ∫ t : ℝ, (gFun ω t) ^ 2 ∂volume :=
        integral_congr_ae ((hgLp_eq ▸ hω.coeFn_toLp).mono fun t ht ↦ by
          dsimp only; rw [ht, RCLike.inner_apply, conj_trivial, sq])
      rw [h1, show (fun t : ℝ ↦ (gFun ω t) ^ 2) = W.indicator (fun t ↦ (Z.proc ω t i) ^ 2) from
        funext fun t ↦ by by_cases ht : t ∈ W <;> simp [gFun, ht],
        integral_indicator measurableSet_Icc]
    have htri : ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ≤ 2 * ‖gLp ω‖ := by
      calc ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖
          ≤ ‖Measure.translateLp volume 2 h (gLp ω)‖ + ‖gLp ω‖ := norm_sub_le _ _
        _ = 2 * ‖gLp ω‖ := by rw [(Measure.translateLp volume 2 h).norm_map]; ring
    have hsq : ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2 ≤ 4 * ‖gLp ω‖ ^ 2 := by
      calc ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2
          ≤ (2 * ‖gLp ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = 4 * ‖gLp ω‖ ^ 2 := by ring
    exact (hF_le h hh ω hω).trans (hsq.trans_eq (by dsimp only [bound]; rw [hnorm_g]))
  have hF_ae_tend : ∀ᵐ ω ∂μ, Tendsto (fun h ↦ F h ω) (𝓝 0) (𝓝 0) :=
    hg_mem_ae.mono fun ω hω ↦ by
      have htr_tend : Tendsto (fun h : ℝ ↦ ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2)
          (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun h : ℝ ↦ ‖Measure.translateLp volume 2 h (gLp ω) - gLp ω‖ ^ 2 :=
          ((Measure.continuous_translateLp ENNReal.ofNat_ne_top (gLp ω)).sub
            continuous_const).norm.pow 2
        simpa using hc.tendsto 0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htr_tend
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      exact Filter.Eventually.mono (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
        fun h hh ↦ hF_le h hh ω hω
  have hInt_tend : Tendsto (fun h ↦ ∫ ω, F h ω ∂μ) (𝓝 0) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hF_meas) hF_bound hbound_int hF_ae_tend
  have hDiff_sq_tend : Tendsto (fun h : ℝ ↦ (Z.K (τ₀ + h) i j - Z.K τ₀ i j) ^ 2) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hInt_tend.const_mul (‖hV_mem.toLp V‖ ^ 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hCS)
  have hDiff_tend : Tendsto (fun h : ℝ ↦ Z.K (τ₀ + h) i j - Z.K τ₀ i j) (𝓝 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hDiff_sq_tend
    rw [Real.sqrt_zero] at hsqrt
    have hnorm := hsqrt.congr fun h ↦ Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsub : Tendsto (fun τ : ℝ ↦ τ - τ₀) (𝓝 τ₀) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right τ₀).tendsto τ₀
  have hadd := (hDiff_tend.comp hsub).add_const (Z.K τ₀ i j)
  rw [zero_add] at hadd
  exact hadd.congr fun τ ↦ by dsimp only [Function.comp_def]; rw [add_sub_cancel, sub_add_cancel]

/-- Automatic continuity of the covariance kernel `Z.K` of any jointly measurable `WSSProcess`. -/
theorem WSSProcess.continuous_K [SigmaFinite μ] (Z : WSSProcess Ω μ d) : Continuous Z.K :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_iff_continuousAt.mpr (continuousAt_K_entry Z i j)

/-- Positive-definite matrix kernel `Matrix.IsPosDefKernel` for `realKernelToComplex Z.K`. -/
theorem WSSProcess.isPosDefKernel (Z : WSSProcess Ω μ d) :
    Matrix.IsPosDefKernel (realKernelToComplex Z.K) := by
  rw [Matrix.isPosDefKernel_iff]
  intro n a s
  let W : Ω → ℂ := fun ω ↦ ∑ i : Fin d, ∑ k : Fin n, a i k * (Z.proc ω (s k) i : ℂ)
  let term : Fin d → Fin d → Fin n → Fin n → Ω → ℂ := fun i j k l ω ↦
    a i k * conj (a j l) * ((Z.proc ω (s k) i * Z.proc ω (s l) j : ℝ) : ℂ)
  have hterm (i j : Fin d) (k l : Fin n) : Integrable (term i j k l) μ :=
    (Complex.ofRealCLM.integrable_comp
      ((Z.memLp_two (s k) i).integrable_mul (Z.memLp_two (s l) j))).const_mul _
  have hcov (i j : Fin d) (k l : Fin n) :
      a i k * conj (a j l) * realKernelToComplex Z.K (s k - s l) i j =
        ∫ ω, term i j k l ω ∂μ := by
    rw [integral_const_mul, integral_complex_ofReal, Z.cov_eq (s k) (s l) i j,
      realKernelToComplex_apply]
  have h1 (i j : Fin d) (k : Fin n) :
      (∑ l : Fin n, ∫ ω, term i j k l ω ∂μ) = ∫ ω, (∑ l : Fin n, term i j k l ω) ∂μ :=
    (integral_finsetSum Finset.univ fun l _ ↦ hterm i j k l).symm
  have h2 (i j : Fin d) :
      (∑ k : Fin n, ∑ l : Fin n, ∫ ω, term i j k l ω ∂μ) =
        ∫ ω, (∑ k : Fin n, ∑ l : Fin n, term i j k l ω) ∂μ := by
    simp_rw [h1]
    exact (integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hterm i j k l).symm
  have h3 (i : Fin d) :
      (∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n, ∫ ω, term i j k l ω ∂μ) =
        ∫ ω, (∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n, term i j k l ω) ∂μ := by
    simp_rw [h2]
    exact (integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hterm i j k l).symm
  have h4 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n, ∫ ω, term i j k l ω ∂μ) =
        ∫ ω, (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n, term i j k l ω) ∂μ := by
    simp_rw [h3]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hterm i j k l).symm
  have hfact (ω : Ω) :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n, term i j k l ω) =
        ((‖W ω‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : conj (W ω) = ∑ j : Fin d, ∑ l : Fin n, conj (a j l) * (Z.proc ω (s l) j : ℂ) := by
      simp only [W, map_sum, map_mul, Complex.conj_ofReal]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj]
    simp only [W]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [term]; push_cast; ring
  have heq :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin n, ∑ l : Fin n,
          a i k * conj (a j l) * realKernelToComplex Z.K (s k - s l) i j) =
        ((∫ ω, ‖W ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp_rw [hcov, h4, hfact]; rw [integral_complex_ofReal]
  rw [heq]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Cramér's spectral positivity theorem** for a wide-sense stationary process:
`matrixFourierTransform Z.K ω` is positive semidefinite at all $\omega \in \mathbb{R}$. -/
theorem WSSProcess.posSemidef_matrixFourierTransform [SigmaFinite μ] (Z : WSSProcess Ω μ d)
    (ω : ℝ) : (matrixFourierTransform Z.K ω).PosSemidef := by
  have hcont : ∀ i j : Fin d, Continuous (fun τ ↦ realKernelToComplex Z.K τ i j) := fun i j ↦ by
    simp_rw [realKernelToComplex_apply]
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp
      Z.continuous_K))
  have hint : ∀ i j : Fin d, Integrable (fun τ ↦ realKernelToComplex Z.K τ i j) volume :=
    fun i j ↦ by
    simp_rw [realKernelToComplex_apply]
    exact (Complex.ofRealCLM.integrable_comp (Z.integrable_K i j)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hpsd := (Matrix.spectralDensityTransform_posSemidef_and_inversion hcont hint
    Z.isPosDefKernel).2.2.1 ω
  rw [matrixFourierTransform_apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    have hh := Z.isHermitian_matrixFourierTransform ω
    rwa [matrixFourierTransform_apply] at hh) fun z ↦ ?_
  have heq :
      star z ⬝ᵥ (((2 * Real.pi : ℝ) •
          Matrix.spectralDensityTransform (realKernelToComplex Z.K) ω) *ᵥ z) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (star z ⬝ᵥ (Matrix.spectralDensityTransform (realKernelToComplex Z.K) ω *ᵥ z)) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [heq]
  exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (hpsd.dotProduct_mulVec_nonneg z)

/-- Entrywise Lebesgue integrability of `matrixFourierTransform Z.K` on $\mathbb{R}$. -/
theorem WSSProcess.integrable_matrixFourierTransform [SigmaFinite μ] (Z : WSSProcess Ω μ d)
    (i j : Fin d) : Integrable (fun ω : ℝ ↦ matrixFourierTransform Z.K ω i j) volume := by
  have hcont : ∀ a b : Fin d, Continuous (fun τ ↦ realKernelToComplex Z.K τ a b) := fun a b ↦ by
    simp_rw [realKernelToComplex_apply]
    exact Complex.continuous_ofReal.comp ((continuous_apply b).comp ((continuous_apply a).comp
      Z.continuous_K))
  have hint : ∀ a b : Fin d, Integrable (fun τ ↦ realKernelToComplex Z.K τ a b) volume :=
    fun a b ↦ by
    simp_rw [realKernelToComplex_apply]
    exact (Complex.ofRealCLM.integrable_comp (Z.integrable_K a b)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hi := (Matrix.spectralDensityTransform_posSemidef_and_inversion hcont hint
    Z.isPosDefKernel).2.1 i j
  have heq : (fun ω : ℝ ↦ matrixFourierTransform Z.K ω i j) =
      fun ω ↦ (2 * Real.pi : ℝ) • Matrix.spectralDensityTransform (realKernelToComplex Z.K) ω i j :=
    funext fun ω ↦ by rw [matrixFourierTransform_apply, Matrix.smul_apply]
  rw [heq]; exact hi.smul (2 * Real.pi : ℝ)

/-- Spectral Fourier inversion recovering `realKernelToComplex Z.K τ` from
`matrixFourierTransform Z.K`. -/
theorem WSSProcess.matrixSpectralInversion [SigmaFinite μ] (Z : WSSProcess Ω μ d) (τ : ℝ) :
    (2 * Real.pi : ℝ)⁻¹ • Matrix.spectralCovTransform (matrixFourierTransform Z.K) τ =
      realKernelToComplex Z.K τ := by
  have hcont : ∀ a b : Fin d, Continuous (fun t ↦ realKernelToComplex Z.K t a b) := fun a b ↦ by
    simp_rw [realKernelToComplex_apply]
    exact Complex.continuous_ofReal.comp ((continuous_apply b).comp ((continuous_apply a).comp
      Z.continuous_K))
  have hint : ∀ a b : Fin d, Integrable (fun t ↦ realKernelToComplex Z.K t a b) volume :=
    fun a b ↦ by
    simp_rw [realKernelToComplex_apply]
    exact (Complex.ofRealCLM.integrable_comp (Z.integrable_K a b)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hinv := (Matrix.spectralDensityTransform_posSemidef_and_inversion hcont hint
    Z.isPosDefKernel).2.2.2 τ
  ext i j
  rw [Matrix.smul_apply, Matrix.spectralCovTransform_apply,
    MeasureTheory.spectralCovTransform_apply]
  have hcongr :
      (fun ω : ℝ ↦ Complex.exp ((⟪ω, τ⟫_ℝ : ℂ) * Complex.I) * matrixFourierTransform Z.K ω i j) =
        fun ω ↦ (2 * Real.pi : ℝ) • (Complex.exp ((⟪ω, τ⟫_ℝ : ℂ) * Complex.I) *
          Matrix.spectralDensityTransform (realKernelToComplex Z.K) ω i j) := by
    ext ω
    rw [matrixFourierTransform_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
    ring
  rw [hcongr, integral_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simpa only [Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply] using
    congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hinv

/-- Entrywise Bochner spectral inversion formula for `WSSProcess`:
$\int_{\mathbb{R}} e^{i\omega\tau}\,\widehat{K}_{ij}(\omega)\,d\omega = 2\pi\, K(\tau)_{ij}$. -/
theorem WSSProcess.integral_exp_mul_matrixFourierTransform [SigmaFinite μ]
    (Z : WSSProcess Ω μ d) (τ : ℝ) (i j : Fin d) :
    ∫ ω : ℝ, Complex.exp ((Complex.ofReal ω * Complex.ofReal τ) * Complex.I) *
        matrixFourierTransform Z.K ω i j =
      (2 * Real.pi : ℂ) * (Z.K τ i j : ℂ) := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * M i j)
    (Z.matrixSpectralInversion τ)
  have hc : ((2 * Real.pi : ℝ) : ℂ) * Complex.ofReal ((2 * Real.pi : ℝ)⁻¹) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [Matrix.smul_apply, Complex.real_smul, ← mul_assoc, hc, one_mul,
    Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply,
    realKernelToComplex_apply] at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm τ, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using h

end WSSSpectralTheory

/-! ### Part 2: Filtered WSS processes and LTI spectral block identities -/
section LTISpectralBlocks

/-- Scalar angular-frequency Fourier transform
$\widehat{f}(\omega) = \int_{\mathbb{R}} e^{-i\omega t} f(t)\,dt$ for $f : \mathbb{R} \to
\mathbb{R}$. -/
def scalarFourier (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (f t : ℂ)

theorem scalarFourier_def (f : ℝ → ℝ) :
    scalarFourier f = fun ω ↦
      ∫ t : ℝ, Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (f t : ℂ) := by
  rfl

@[simp] theorem scalarFourier_apply (f : ℝ → ℝ) (ω : ℝ) :
    scalarFourier f ω =
      ∫ t : ℝ, Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (f t : ℂ) := by
  rfl

theorem scalarFourier_neg (f : ℝ → ℝ) (ω : ℝ) :
    scalarFourier f (-ω) = conj (scalarFourier f ω) := by
  rw [scalarFourier_apply, scalarFourier_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_ofReal]

theorem scalarFourier_comp_neg (f : ℝ → ℝ) (ω : ℝ) :
    scalarFourier (fun τ ↦ f (-τ)) ω = scalarFourier f (-ω) := by
  let g : ℝ → ℂ := fun τ ↦
    Complex.exp (-(Complex.ofReal ω * Complex.ofReal (-τ)) * Complex.I) * (f τ : ℂ)
  have h1 : scalarFourier (fun τ ↦ f (-τ)) ω = ∫ τ : ℝ, g (-τ) := by
    simp only [scalarFourier_apply, g, neg_neg]
  have h2 : (∫ τ : ℝ, g τ) = scalarFourier f (-ω) :=
    integral_congr_ae (Eventually.of_forall fun τ ↦ by
      dsimp only [g, scalarFourier_apply]; congr 2; push_cast; ring)
  rw [h1, integral_neg_eq_self g volume, h2]

theorem scalarFourier_eq_smul_spectralDensity (f : ℝ → ℝ) (ω : ℝ) :
    scalarFourier f ω =
      (2 * Real.pi : ℝ) • MeasureTheory.spectralDensityTransform (fun t : ℝ ↦ (f t : ℂ)) ω := by
  rw [scalarFourier_apply, MeasureTheory.spectralDensityTransform_apply, Module.finrank_self,
    Nat.cast_one, Real.rpow_neg_one, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; congr 2
  rw [RCLike.inner_apply, conj_trivial, mul_comm t ω, Complex.ofReal_mul]

theorem scalarFourier_eq_smul_bochnerFourier (f : ℝ → ℝ) (ω : ℝ) :
    scalarFourier f ω =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) •
        MeasureTheory.bochnerFourier (fun t : ℝ ↦ (f t : ℂ)) ω := by
  rw [scalarFourier_apply, MeasureTheory.bochnerFourier_apply, Module.finrank_self, Nat.cast_one,
    smul_smul, ← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, smul_eq_mul]

theorem continuous_scalarFourier {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (scalarFourier f) := by
  rw [funext (scalarFourier_eq_smul_spectralDensity f)]
  exact (MeasureTheory.continuous_spectralDensityTransform
    (Complex.ofRealCLM.integrable_comp hf)).const_smul (2 * Real.pi : ℝ)

theorem norm_scalarFourier_le {f : ℝ → ℝ} (ω : ℝ) :
    ‖scalarFourier f ω‖ ≤ ∫ t : ℝ, ‖f t‖ :=
  (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])))

theorem memLp_scalarFourier_two {f : ℝ → ℝ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (scalarFourier f) 2 volume := by
  rw [funext (scalarFourier_eq_smul_bochnerFourier f)]
  exact ((Complex.ofRealCLM.integrable_comp hf₁).memLp_bochnerFourier_two
    (Complex.ofRealCLM.comp_memLp' hf₂)).const_smul ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ)

theorem scalarFourier_convolution {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (ω : ℝ) :
    scalarFourier (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ω =
      scalarFourier f ω * scalarFourier g ω := by
  have hconv : (fun x : ℝ ↦ ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x : ℂ)) =
      (fun x : ℝ ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun x : ℝ ↦ (g x : ℂ)) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ Complex.ofReal_mul (f y) (g (x - y)))
  have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x : ℝ ↦ (g x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hg
  have h1 : scalarFourier (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ω =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) •
        MeasureTheory.bochnerFourier (fun x : ℝ ↦
          ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x : ℂ)) ω := by
    simpa only using
      scalarFourier_eq_smul_bochnerFourier (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ω
  rw [h1, MeasureTheory.bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one, hconv,
    Real.fourier_mul_convolution_eq hfC hgC ((2 * Real.pi)⁻¹ • ω)]
  have hft (u : ℝ → ℝ) :
      𝓕 (fun τ : ℝ ↦ (u τ : ℂ)) ((2 * Real.pi)⁻¹ • ω) = scalarFourier u ω := by
    rw [Real.fourier_eq', scalarFourier_apply]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; rw [smul_eq_mul]; congr 2
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ω * τ) : ℝ) = -(ω * τ) by field_simp [hpi],
      Complex.ofReal_neg, Complex.ofReal_mul]
  rw [hft f, hft g, Complex.real_smul, Complex.real_smul]
  have hpow : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  linear_combination (scalarFourier f ω * scalarFourier g ω) * hpow

theorem scalarFourier_matrixFourierTransform_entry {d : ℕ}
    (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) (i j : Fin d) :
    matrixFourierTransform K ω i j = scalarFourier (fun τ ↦ K τ i j) ω := by
  rw [matrixFourierTransform_entry, scalarFourier_apply]

private lemma integrable_conv_lsmul {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    Integrable (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume := by
  have hint := hf.convolution_integrand (L := ContinuousLinearMap.lsmul ℝ ℝ) hg
  have heq : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      fun x ↦ ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (f y) (g (x - y)) ∂volume :=
    funext fun _ ↦ rfl
  rw [heq]; exact hint.integral_prod_left

/-- LTI target-channel autocovariance kernel
$K^{YY}(\tau) = (h \star h^\vee \star K_{00})(\tau)$. -/
def ltiKernelYY (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ h (-y))
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ K τ 0 0

/-- LTI target-auxiliary cross-covariance kernel
$K^{YX}(\tau) = (h \star \phi^\vee \star K_{01})(\tau)$. -/
def ltiKernelYX (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h φ : ℝ → ℝ) : ℝ → ℝ :=
  (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ φ (-y))
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ K τ 0 1

/-- LTI auxiliary-channel autocovariance kernel
$K^{XX}(\tau) = (\phi \star \phi^\vee \star K_{11})(\tau)$. -/
def ltiKernelXX (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ φ (-y))
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ K τ 1 1

theorem integrable_ltiKernelYY {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {h : ℝ → ℝ} (hh : Integrable h volume) :
    Integrable (ltiKernelYY K h) volume :=
  integrable_conv_lsmul (integrable_conv_lsmul hh hh.comp_neg) (hK 0 0)

theorem integrable_ltiKernelYX {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) :
    Integrable (ltiKernelYX K h φ) volume :=
  integrable_conv_lsmul (integrable_conv_lsmul hh hφ.comp_neg) (hK 0 1)

theorem integrable_ltiKernelXX {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    Integrable (ltiKernelXX K φ) volume :=
  integrable_conv_lsmul (integrable_conv_lsmul hφ hφ.comp_neg) (hK 1 1)

/-- Target spectral block identity
$\widehat{K}^{YY}(\omega) = |H(\omega)|^2 [\widehat{K}(\omega)]_{00}$. -/
theorem scalarFourier_ltiKernelYY {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {h : ℝ → ℝ} (hh : Integrable h volume) (ω : ℝ) :
    scalarFourier (ltiKernelYY K h) ω =
      ((‖scalarFourier h ω‖ ^ 2 : ℝ) : ℂ) * matrixFourierTransform K ω 0 0 := by
  rw [ltiKernelYY, scalarFourier_convolution (integrable_conv_lsmul hh hh.comp_neg) (hK 0 0),
    scalarFourier_convolution hh hh.comp_neg, scalarFourier_comp_neg, scalarFourier_neg,
    Complex.mul_conj', ← Complex.ofReal_pow, scalarFourier_matrixFourierTransform_entry]

/-- Cross-spectral block identity
$\widehat{K}^{YX}(\omega) = H(\omega)\overline{\Phi(\omega)} [\widehat{K}(\omega)]_{01}$. -/
theorem scalarFourier_ltiKernelYX {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) (ω : ℝ) :
    scalarFourier (ltiKernelYX K h φ) ω =
      scalarFourier h ω * conj (scalarFourier φ ω) * matrixFourierTransform K ω 0 1 := by
  rw [ltiKernelYX, scalarFourier_convolution (integrable_conv_lsmul hh hφ.comp_neg) (hK 0 1),
    scalarFourier_convolution hh hφ.comp_neg, scalarFourier_comp_neg, scalarFourier_neg,
    scalarFourier_matrixFourierTransform_entry]

/-- Auxiliary spectral block identity
$\widehat{K}^{XX}(\omega) = |\Phi(\omega)|^2 [\widehat{K}(\omega)]_{11}$. -/
theorem scalarFourier_ltiKernelXX {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume)
    {φ : ℝ → ℝ} (hφ : Integrable φ volume) (ω : ℝ) :
    scalarFourier (ltiKernelXX K φ) ω =
      ((‖scalarFourier φ ω‖ ^ 2 : ℝ) : ℂ) * matrixFourierTransform K ω 1 1 := by
  rw [ltiKernelXX, scalarFourier_convolution (integrable_conv_lsmul hφ hφ.comp_neg) (hK 1 1),
    scalarFourier_convolution hφ hφ.comp_neg, scalarFourier_comp_neg, scalarFourier_neg,
    Complex.mul_conj', ← Complex.ofReal_pow, scalarFourier_matrixFourierTransform_entry]

/-- **Spectral-domain baseline additivity and cancellation** (`SIMA__11_.tex` lines 1258–1260):
adding a fixed baseline covariance kernel $K_\xi$ shifts $\widehat{K}^{YY}, \widehat{K}^{YX},
\widehat{K}^{XX}$ additively and cancels identically in source differences. -/
theorem lti_baseline_spectral_cancellation
    {K₁ K₂ Kξ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK₁ : ∀ i j : Fin 2, Integrable (fun τ ↦ K₁ τ i j) volume)
    (hK₂ : ∀ i j : Fin 2, Integrable (fun τ ↦ K₂ τ i j) volume)
    (hKξ : ∀ i j : Fin 2, Integrable (fun τ ↦ Kξ τ i j) volume)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) (ω : ℝ) :
    let addK (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun τ ↦ K τ + Kξ τ
    (scalarFourier (ltiKernelYY (addK K₁) h) ω =
      scalarFourier (ltiKernelYY K₁ h) ω + scalarFourier (ltiKernelYY Kξ h) ω) ∧
    (scalarFourier (ltiKernelYX (addK K₁) h φ) ω =
      scalarFourier (ltiKernelYX K₁ h φ) ω + scalarFourier (ltiKernelYX Kξ h φ) ω) ∧
    (scalarFourier (ltiKernelXX (addK K₁) φ) ω =
      scalarFourier (ltiKernelXX K₁ φ) ω + scalarFourier (ltiKernelXX Kξ φ) ω) ∧
    (scalarFourier (ltiKernelYY (addK K₁) h) ω -
        scalarFourier (ltiKernelYY (addK K₂) h) ω =
      scalarFourier (ltiKernelYY K₁ h) ω - scalarFourier (ltiKernelYY K₂ h) ω) ∧
    (scalarFourier (ltiKernelYX (addK K₁) h φ) ω -
        scalarFourier (ltiKernelYX (addK K₂) h φ) ω =
      scalarFourier (ltiKernelYX K₁ h φ) ω - scalarFourier (ltiKernelYX K₂ h φ) ω) ∧
    (scalarFourier (ltiKernelXX (addK K₁) φ) ω -
        scalarFourier (ltiKernelXX (addK K₂) φ) ω =
      scalarFourier (ltiKernelXX K₁ φ) ω - scalarFourier (ltiKernelXX K₂ φ) ω) := by
  intro addK
  have hKadd (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume) :
      ∀ i j : Fin 2, Integrable (fun τ ↦ addK K τ i j) volume := fun i j ↦
    (hK i j).add (hKξ i j)
  have hFT (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume) (i j : Fin 2) :
      matrixFourierTransform (addK K) ω i j =
        matrixFourierTransform K ω i j + matrixFourierTransform Kξ ω i j := by
    rw [matrixFourierTransform_entry, matrixFourierTransform_entry, matrixFourierTransform_entry]
    have heq :
        (fun τ : ℝ ↦ Complex.exp (-(Complex.ofReal ω * Complex.ofReal τ) * Complex.I) *
            ((addK K τ i j : ℝ) : ℂ)) =
          fun τ ↦
            Complex.exp (-(Complex.ofReal ω * Complex.ofReal τ) * Complex.I) * (K τ i j : ℂ) +
              Complex.exp (-(Complex.ofReal ω * Complex.ofReal τ) * Complex.I) *
                (Kξ τ i j : ℂ) := by
      ext τ; simp [addK, mul_add]
    have hi (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (hM : Integrable (fun τ ↦ M τ i j) volume) :
        Integrable (fun τ : ℝ ↦
          Complex.exp (-(Complex.ofReal ω * Complex.ofReal τ) * Complex.I) * (M τ i j : ℂ))
          volume := by
      refine Integrable.mono' (hM.norm) ?_ (Eventually.of_forall fun τ ↦ ?_)
      · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
          (Complex.ofRealCLM.integrable_comp hM).aestronglyMeasurable
      · rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    rw [heq, integral_add (hi K (hK i j)) (hi Kξ (hKξ i j))]
  have hYY (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume) :
      scalarFourier (ltiKernelYY (addK K) h) ω =
        scalarFourier (ltiKernelYY K h) ω + scalarFourier (ltiKernelYY Kξ h) ω := by
    rw [scalarFourier_ltiKernelYY (hKadd K hK) hh, scalarFourier_ltiKernelYY hK hh,
      scalarFourier_ltiKernelYY hKξ hh, hFT K hK 0 0, mul_add]
  have hYX (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume) :
      scalarFourier (ltiKernelYX (addK K) h φ) ω =
        scalarFourier (ltiKernelYX K h φ) ω + scalarFourier (ltiKernelYX Kξ h φ) ω := by
    rw [scalarFourier_ltiKernelYX (hKadd K hK) hh hφ, scalarFourier_ltiKernelYX hK hh hφ,
      scalarFourier_ltiKernelYX hKξ hh hφ, hFT K hK 0 1, mul_add]
  have hXX (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ i j : Fin 2, Integrable (fun τ ↦ K τ i j) volume) :
      scalarFourier (ltiKernelXX (addK K) φ) ω =
        scalarFourier (ltiKernelXX K φ) ω + scalarFourier (ltiKernelXX Kξ φ) ω := by
    rw [scalarFourier_ltiKernelXX (hKadd K hK) hφ, scalarFourier_ltiKernelXX hK hφ,
      scalarFourier_ltiKernelXX hKξ hφ, hFT K hK 1 1, mul_add]
  refine ⟨hYY K₁ hK₁, hYX K₁ hK₁, hXX K₁ hK₁, ?_, ?_, ?_⟩
  · rw [hYY K₁ hK₁, hYY K₂ hK₂]; ring
  · rw [hYX K₁ hK₁, hYX K₂ hK₂]; ring
  · rw [hXX K₁ hK₁, hXX K₂ hK₂]; ring

section FilteredWSS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

private lemma measurable_filteredChannel (Z : WSSProcess Ω μ d)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) (k : Fin d) :
    Measurable (fun p : Ω × ℝ ↦ ∫ u : ℝ, κ u * Z.proc p.1 (p.2 - u) k ∂volume) := by
  let κ₀ := hκ.aestronglyMeasurable.mk κ
  have hκ₀_m : StronglyMeasurable κ₀ := hκ.aestronglyMeasurable.stronglyMeasurable_mk
  have hF_sm : StronglyMeasurable (fun q : (Ω × ℝ) × ℝ ↦
      κ₀ q.2 * Z.proc q.1.1 (q.1.2 - q.2) k) :=
    ((hκ₀_m.measurable.comp measurable_snd).mul
      ((Z.jointly_measurable k).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd)))).stronglyMeasurable
  have h_sm := hF_sm.integral_prod_right' (ν := volume)
  have h_eq : (fun p : Ω × ℝ ↦ ∫ u : ℝ, κ u * Z.proc p.1 (p.2 - u) k ∂volume) =
      fun p : Ω × ℝ ↦ ∫ u : ℝ, κ₀ u * Z.proc p.1 (p.2 - u) k ∂volume := by
    ext p
    refine integral_congr_ae (hκ.aestronglyMeasurable.ae_eq_mk.mono fun u hu ↦ ?_)
    dsimp only; rw [hu]
  rw [h_eq]; exact h_sm.measurable

private lemma memLp_two_filteredChannel [SigmaFinite μ] (Z : WSSProcess Ω μ d)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) (k : Fin d) (t : ℝ) :
    MemLp (fun ω : Ω ↦ ∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume) 2 μ := by
  have hm : Measurable (fun ω : Ω ↦ ∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume) :=
    (measurable_filteredChannel Z hκ k).comp (measurable_id.prodMk measurable_const)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  let κ₀ := hκ.aestronglyMeasurable.mk κ
  have hκ₀_int : Integrable κ₀ volume := hκ.congr hκ.aestronglyMeasurable.ae_eq_mk
  have hκ₀_m : Measurable κ₀ := hκ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_m : Measurable (fun q : Ω × ℝ ↦ ‖κ₀ q.2‖ₑ * ‖Z.proc q.1 (t - q.2) k‖ₑ ^ 2) :=
    (hκ₀_m.eNorm.comp measurable_snd).mul
      (((Z.jointly_measurable k).comp
        (measurable_fst.prodMk (measurable_const.sub measurable_snd))).eNorm.pow_const 2)
  have hpt_z (u : ℝ) :
      (∫⁻ ω, ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (Z.K 0 k k) := by
    rw [show (∫⁻ ω, ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal ((Z.proc ω (t - u) k) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
      ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two (t - u) k).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_K_zero]
  have hton :
      (∫⁻ ω, ∫⁻ u, ‖κ₀ u‖ₑ * ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂volume ∂μ) =
        (∫⁻ u, ‖κ₀ u‖ₑ ∂volume) * ENNReal.ofReal (Z.K 0 k k) := by
    rw [← lintegral_prod _ hg_m.aemeasurable, lintegral_prod_symm _ hg_m.aemeasurable]
    simp_rw [lintegral_const_mul' _ _ eNorm_ne_top, hpt_z]
    rw [lintegral_mul_const _ hκ₀_m.eNorm]
  have hton_lt : (∫⁻ ω, ∫⁻ u, ‖κ₀ u‖ₑ * ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂volume ∂μ) < ⊤ := by
    rw [hton]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hκ₀_int.hasFiniteIntegral.ne)
      ENNReal.ofReal_lt_top
  have hle_ae : ∀ᵐ ω ∂μ,
      ‖∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ u, ‖κ₀ u‖ₑ ∂volume) * (∫⁻ u, ‖κ₀ u‖ₑ * ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂volume) := by
    filter_upwards [ae_lt_top (hg_m.lintegral_prod_right') hton_lt.ne] with ω hω
    have h_eq_mk :
        (∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume) =
          ∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume :=
      integral_congr_ae (hκ.aestronglyMeasurable.ae_eq_mk.mono fun u hu ↦ by dsimp; rw [hu])
    have hκ₀_abs_m : Measurable fun u ↦ |κ₀ u| := continuous_abs.measurable.comp hκ₀_m
    have hint_sq : Integrable (fun u ↦ |κ₀ u| * (Z.proc ω (t - u) k) ^ 2) volume := by
      have hm_u : AEStronglyMeasurable (fun u ↦ |κ₀ u| * (Z.proc ω (t - u) k) ^ 2) volume :=
        (hκ₀_abs_m.mul (((Z.jointly_measurable k).comp
          (measurable_prodMk_left.comp (measurable_const.sub measurable_id))).pow_const
            2)).aestronglyMeasurable
      refine ⟨hm_u, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun u ↦ ?_)) hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    let u₁ : ℝ → ℝ := fun u ↦ √|κ₀ u|
    let u₂ : ℝ → ℝ := fun u ↦ √|κ₀ u| * |Z.proc ω (t - u) k|
    have hu₁_mem : MemLp u₁ 2 volume := by
      refine (memLp_two_iff_integrable_sq hκ₀_abs_m.sqrt.aestronglyMeasurable).mpr ?_
      exact hκ₀_int.abs.congr (Eventually.of_forall fun u ↦ (Real.sq_sqrt (abs_nonneg _)).symm)
    have hu₂_mem : MemLp u₂ 2 volume := by
      have hm₂ : AEStronglyMeasurable u₂ volume :=
        (hκ₀_abs_m.sqrt.mul (continuous_abs.measurable.comp ((Z.jointly_measurable k).comp
          (measurable_prodMk_left.comp (measurable_const.sub measurable_id))))).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm₂).mpr ?_
      exact hint_sq.congr (Eventually.of_forall fun u ↦ by
        dsimp only [u₂]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs])
    have hcs_real :
        ‖∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume‖ ^ 2 ≤
          (∫ u : ℝ, |κ₀ u| ∂volume) * (∫ u : ℝ, |κ₀ u| * (Z.proc ω (t - u) k) ^ 2 ∂volume) := by
      have hprod_le : ∀ u, |κ₀ u * Z.proc ω (t - u) k| ≤ u₁ u * u₂ u := fun u ↦ by
        dsimp only [u₁, u₂]
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hnorm_le : ‖∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume‖ ≤ ∫ u : ℝ, u₁ u * u₂ u ∂volume :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono (hu₁_mem.integrable_mul hu₂_mem |>.mono'
            ((hκ₀_m.mul ((Z.jointly_measurable k).comp
              (measurable_prodMk_left.comp
                (measurable_const.sub measurable_id)))).aestronglyMeasurable)
            (Eventually.of_forall hprod_le)).norm
            (hu₁_mem.integrable_mul hu₂_mem) fun u ↦ by
              rw [Real.norm_eq_abs]; exact hprod_le u)
      have hsq_le : ‖∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume‖ ^ 2 ≤
          (∫ u : ℝ, u₁ u * u₂ u ∂volume) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hcs := abs_real_inner_le_norm (hu₁_mem.toLp u₁) (hu₂_mem.toLp u₂)
      have hcs_sq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hin : ⟪hu₁_mem.toLp u₁, hu₂_mem.toLp u₂⟫_ℝ = ∫ u : ℝ, u₁ u * u₂ u ∂volume := by
        rw [L2.inner_def]
        exact integral_congr_ae ((hu₁_mem.coeFn_toLp.and hu₂_mem.coeFn_toLp).mono fun u
          ⟨ha, hb⟩ ↦ by dsimp only; rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm])
      have hn₁ : ‖hu₁_mem.toLp u₁‖ ^ 2 = ∫ u : ℝ, |κ₀ u| ∂volume := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hu₁_mem.coeFn_toLp.mono fun u ha ↦ by
          dsimp only [u₁] at ha ⊢
          rw [ha, RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (abs_nonneg _)])
      have hn₂ : ‖hu₂_mem.toLp u₂‖ ^ 2 = ∫ u : ℝ, |κ₀ u| * (Z.proc ω (t - u) k) ^ 2 ∂volume := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hu₂_mem.coeFn_toLp.mono fun u ha ↦ by
          dsimp only [u₂] at ha ⊢
          rw [ha, RCLike.inner_apply, conj_trivial, ← sq, mul_pow, Real.sq_sqrt (abs_nonneg _),
            sq_abs])
      rw [hin, sq_abs, mul_pow, hn₁, hn₂] at hcs_sq
      exact hsq_le.trans hcs_sq
    rw [h_eq_mk,
      show ‖∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume‖ ^ 2) from by
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two],
      show (∫⁻ u, ‖κ₀ u‖ₑ ∂volume) = ENNReal.ofReal (∫ u, |κ₀ u| ∂volume) from by
        rw [ofReal_integral_eq_lintegral_ofReal hκ₀_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun u ↦ Real.eNorm_eq_ofReal_abs _,
      show (∫⁻ u, ‖κ₀ u‖ₑ * ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂volume) =
        ENNReal.ofReal (∫ u, |κ₀ u| * (Z.proc ω (t - u) k) ^ 2 ∂volume) from by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq
          (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact lintegral_congr fun u ↦ by
          rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
      ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcs_real
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hle_int := lintegral_mono_ae hle_ae
  rw [lintegral_const_mul' _ _ hκ₀_int.hasFiniteIntegral.ne] at hle_int
  exact (hle_int.trans_lt (ENNReal.mul_lt_top hκ₀_int.hasFiniteIntegral hton_lt)).ne

private lemma integral_filteredChannel_eq_zero [IsFiniteMeasure μ] (Z : WSSProcess Ω μ d)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) (k : Fin d) (t : ℝ) :
    ∫ ω : Ω, (∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume) ∂μ = 0 := by
  let κ₀ := hκ.aestronglyMeasurable.mk κ
  have hκ₀_int : Integrable κ₀ volume := hκ.congr hκ.aestronglyMeasurable.ae_eq_mk
  have hκ₀_m : Measurable κ₀ := hκ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_eq : (fun ω : Ω ↦ ∫ u : ℝ, κ u * Z.proc ω (t - u) k ∂volume) =
      fun ω : Ω ↦ ∫ u : ℝ, κ₀ u * Z.proc ω (t - u) k ∂volume := by
    ext ω
    refine integral_congr_ae (hκ.aestronglyMeasurable.ae_eq_mk.mono fun u hu ↦ ?_)
    dsimp; rw [hu]
  rw [h_eq]
  let F : Ω × ℝ → ℝ := fun q ↦ κ₀ q.2 * Z.proc q.1 (t - q.2) k
  have hFm : Measurable F :=
    (hκ₀_m.comp measurable_snd).mul
      ((Z.jointly_measurable k).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
  have hF_fin : (∫⁻ q, ‖F q‖ₑ ∂(μ.prod volume)) < ⊤ := by
    have hle : ∀ q : Ω × ℝ,
        ‖F q‖ₑ ≤ ‖κ₀ q.2‖ₑ * (1 + ‖Z.proc q.1 (t - q.2) k‖ₑ ^ 2) := fun ⟨ω, u⟩ ↦ by
      dsimp only [F]; rw [eNorm_mul]
      gcongr
      by_cases h1 : ‖Z.proc ω (t - u) k‖ₑ ≤ 1
      · exact h1.trans le_self_add
      · have hgt : (1 : ℝ≥0∞) ≤ ‖Z.proc ω (t - u) k‖ₑ := (not_le.mp h1).le
        calc ‖Z.proc ω (t - u) k‖ₑ
            = ‖Z.proc ω (t - u) k‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖Z.proc ω (t - u) k‖ₑ * ‖Z.proc ω (t - u) k‖ₑ := by gcongr
          _ = ‖Z.proc ω (t - u) k‖ₑ ^ 2 := (sq _).symm
          _ ≤ 1 + ‖Z.proc ω (t - u) k‖ₑ ^ 2 := le_add_self
    refine (lintegral_mono hle).trans_lt ?_
    have hgm : Measurable fun q : Ω × ℝ ↦ ‖κ₀ q.2‖ₑ * (1 + ‖Z.proc q.1 (t - q.2) k‖ₑ ^ 2) :=
      (hκ₀_m.eNorm.comp measurable_snd).mul
        (measurable_const.add (((Z.jointly_measurable k).comp
          (measurable_fst.prodMk (measurable_const.sub measurable_snd))).eNorm.pow_const 2))
    rw [lintegral_prod_symm _ hgm.aemeasurable]
    have hinner (u : ℝ) :
        (∫⁻ ω, ‖κ₀ u‖ₑ * (1 + ‖Z.proc ω (t - u) k‖ₑ ^ 2) ∂μ) =
          ‖κ₀ u‖ₑ * (μ Set.univ + ENNReal.ofReal (Z.K 0 k k)) := by
      rw [lintegral_const_mul' _ _ eNorm_ne_top,
        lintegral_add_left measurable_const, lintegral_const, one_mul,
        show (∫⁻ ω, ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (Z.K 0 k k) from by
          rw [show (∫⁻ ω, ‖Z.proc ω (t - u) k‖ₑ ^ 2 ∂μ) =
              ∫⁻ ω, ENNReal.ofReal ((Z.proc ω (t - u) k) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
                rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
            ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two (t - u) k).integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_K_zero]]
    simp_rw [hinner, lintegral_mul_const _ hκ₀_m.eNorm]
    exact ENNReal.mul_lt_top hκ₀_int.hasFiniteIntegral
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ, ENNReal.ofReal_lt_top⟩)
  have hF_int : Integrable F (μ.prod volume) := ⟨hFm.aestronglyMeasurable, hF_fin⟩
  rw [show (∫ ω, ∫ u, κ₀ u * Z.proc ω (t - u) k ∂volume ∂μ) =
      ∫ q, F q ∂(μ.prod volume) from (integral_prod _ hF_int).symm,
    integral_prod_symm _ hF_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [F, Pi.zero_apply]
  rw [integral_const_mul, Z.mean_zero (t - u) k, mul_zero]

private lemma cov_conv_channel [SigmaFinite μ] (Z : WSSProcess Ω μ d)
    {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : Integrable κ₁ volume) (hκ₂ : Integrable κ₂ volume)
    (i₀ j₀ : Fin d) (s t : ℝ) :
    ∫ ω : Ω, (∫ u : ℝ, κ₁ u * Z.proc ω (s - u) i₀ ∂volume) *
        (∫ v : ℝ, κ₂ v * Z.proc ω (t - v) j₀ ∂volume) ∂μ =
      ((κ₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ κ₂ (-y))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ Z.K τ i₀ j₀) (s - t) := by
  let κ₁₀ := hκ₁.aestronglyMeasurable.mk κ₁
  let κ₂₀ := hκ₂.aestronglyMeasurable.mk κ₂
  have hκ₁_int : Integrable κ₁₀ volume := hκ₁.congr hκ₁.aestronglyMeasurable.ae_eq_mk
  have hκ₂_int : Integrable κ₂₀ volume := hκ₂.congr hκ₂.aestronglyMeasurable.ae_eq_mk
  have hκ₁_m : Measurable κ₁₀ := hκ₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hκ₂_m : Measurable κ₂₀ := hκ₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let F : Ω × (ℝ × ℝ) → ℝ := fun q ↦
    κ₁₀ q.2.1 * κ₂₀ q.2.2 * (Z.proc q.1 (s - q.2.1) i₀ * Z.proc q.1 (t - q.2.2) j₀)
  have hFm : Measurable F :=
    ((hκ₁_m.comp (measurable_fst.comp measurable_snd)).mul
      (hκ₂_m.comp (measurable_snd.comp measurable_snd))).mul
      (((Z.jointly_measurable i₀).comp
        (measurable_fst.prodMk (measurable_const.sub (measurable_fst.comp measurable_snd)))).mul
        ((Z.jointly_measurable j₀).comp
          (measurable_fst.prodMk (measurable_const.sub (measurable_snd.comp measurable_snd)))))
  have hF_fin : (∫⁻ q, ‖F q‖ₑ ∂(μ.prod (volume.prod volume))) < ⊤ := by
    have hle : ∀ q : Ω × (ℝ × ℝ),
        ‖F q‖ₑ ≤ (‖κ₁₀ q.2.1‖ₑ * ‖κ₂₀ q.2.2‖ₑ) *
          (‖Z.proc q.1 (s - q.2.1) i₀‖ₑ ^ 2 + ‖Z.proc q.1 (t - q.2.2) j₀‖ₑ ^ 2) :=
      fun ⟨ω, u, v⟩ ↦ by
      dsimp only [F]; simp only [eNorm_mul]
      refine mul_le_mul' le_rfl ?_
      rcases le_total ‖Z.proc ω (s - u) i₀‖ₑ ‖Z.proc ω (t - v) j₀‖ₑ with h | h
      · exact (mul_le_mul' h le_rfl).trans (by rw [← sq]; exact le_add_self)
      · exact (mul_le_mul' le_rfl h).trans (by rw [← sq]; exact le_self_add)
    refine (lintegral_mono hle).trans_lt ?_
    have hgm : Measurable fun q : Ω × (ℝ × ℝ) ↦
        (‖κ₁₀ q.2.1‖ₑ * ‖κ₂₀ q.2.2‖ₑ) *
          (‖Z.proc q.1 (s - q.2.1) i₀‖ₑ ^ 2 + ‖Z.proc q.1 (t - q.2.2) j₀‖ₑ ^ 2) :=
      ((hκ₁_m.eNorm.comp (measurable_fst.comp measurable_snd)).mul
        (hκ₂_m.eNorm.comp (measurable_snd.comp measurable_snd))).mul
        ((((Z.jointly_measurable i₀).comp
          (measurable_fst.prodMk
            (measurable_const.sub (measurable_fst.comp measurable_snd)))).eNorm.pow_const 2).add
          (((Z.jointly_measurable j₀).comp
            (measurable_fst.prodMk
              (measurable_const.sub (measurable_snd.comp measurable_snd)))).eNorm.pow_const 2))
    rw [lintegral_prod_symm _ hgm.aemeasurable]
    have hpt (r : ℝ) (k : Fin d) :
        (∫⁻ ω, ‖Z.proc ω r k‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (Z.K 0 k k) := by
      rw [show (∫⁻ ω, ‖Z.proc ω r k‖ₑ ^ 2 ∂μ) =
          ∫⁻ ω, ENNReal.ofReal ((Z.proc ω r k) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal (Z.memLp_two r k).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_K_zero]
    have hinner (p : ℝ × ℝ) :
        (∫⁻ ω, (‖κ₁₀ p.1‖ₑ * ‖κ₂₀ p.2‖ₑ) *
            (‖Z.proc ω (s - p.1) i₀‖ₑ ^ 2 + ‖Z.proc ω (t - p.2) j₀‖ₑ ^ 2) ∂μ) =
          (‖κ₁₀ p.1‖ₑ * ‖κ₂₀ p.2‖ₑ) *
            (ENNReal.ofReal (Z.K 0 i₀ i₀) + ENNReal.ofReal (Z.K 0 j₀ j₀)) := by
      have hm1 : Measurable fun ω : Ω ↦ ‖Z.proc ω (s - p.1) i₀‖ₑ ^ 2 :=
        ((Z.jointly_measurable i₀).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top),
        lintegral_add_left hm1, hpt, hpt]
    let D₀ : ℝ≥0∞ := ENNReal.ofReal (Z.K 0 i₀ i₀) + ENNReal.ofReal (Z.K 0 j₀ j₀)
    have hD₀ : D₀ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    have hm_κ : Measurable (fun p : ℝ × ℝ ↦ ‖κ₁₀ p.1‖ₑ * ‖κ₂₀ p.2‖ₑ) :=
      (hκ₁_m.eNorm.comp measurable_fst).mul (hκ₂_m.eNorm.comp measurable_snd)
    rw [show (∫⁻ p : ℝ × ℝ, ∫⁻ ω : Ω, (‖κ₁₀ p.1‖ₑ * ‖κ₂₀ p.2‖ₑ) *
          (‖Z.proc ω (s - p.1) i₀‖ₑ ^ 2 + ‖Z.proc ω (t - p.2) j₀‖ₑ ^ 2) ∂μ ∂(volume.prod volume)) =
        ∫⁻ p : ℝ × ℝ, (‖κ₁₀ p.1‖ₑ * ‖κ₂₀ p.2‖ₑ) * D₀ ∂(volume.prod volume) from
      lintegral_congr fun p ↦ hinner p]
    rw [lintegral_mul_const D₀ hm_κ, lintegral_prod _ hm_κ.aemeasurable]
    simp_rw [lintegral_const_mul' _ _ eNorm_ne_top,
      lintegral_mul_const _ hκ₁_m.eNorm]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hκ₁_int.hasFiniteIntegral hκ₂_int.hasFiniteIntegral) hD₀
  have hF_int : Integrable F (μ.prod (volume.prod volume)) := ⟨hFm.aestronglyMeasurable, hF_fin⟩
  have h_lhs :
      (∫ q : Ω × (ℝ × ℝ), F q ∂(μ.prod (volume.prod volume))) =
        ∫ ω : Ω, (∫ u : ℝ, κ₁ u * Z.proc ω (s - u) i₀ ∂volume) *
          (∫ v : ℝ, κ₂ v * Z.proc ω (t - v) j₀ ∂volume) ∂μ := by
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hprod_eq :
        (∫ p : ℝ × ℝ, F (ω, p) ∂(volume.prod volume)) =
          ∫ p : ℝ × ℝ, (κ₁₀ p.1 * Z.proc ω (s - p.1) i₀) *
            (κ₂₀ p.2 * Z.proc ω (t - p.2) j₀) ∂(volume.prod volume) := by
      refine integral_congr_ae (Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
      dsimp only [F]; ring
    dsimp only
    rw [hprod_eq, integral_prod_mul (fun u ↦ κ₁₀ u * Z.proc ω (s - u) i₀)
      (fun v ↦ κ₂₀ v * Z.proc ω (t - v) j₀)]
    congr 1
    · refine integral_congr_ae (hκ₁.aestronglyMeasurable.ae_eq_mk.mono fun u hu ↦ ?_)
      dsimp; rw [hu]
    · refine integral_congr_ae (hκ₂.aestronglyMeasurable.ae_eq_mk.mono fun v hv ↦ ?_)
      dsimp; rw [hv]
  have h_rhs :
      (∫ q : Ω × (ℝ × ℝ), F q ∂(μ.prod (volume.prod volume))) =
        ∫ p : ℝ × ℝ, κ₁₀ p.1 * κ₂₀ p.2 * Z.K ((s - p.1) - (t - p.2)) i₀ j₀
          ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    dsimp only [F]; rw [integral_const_mul, Z.cov_eq (s - u) (t - v) i₀ j₀]
  have hconv_prod :
      ((κ₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ κ₂ (-y))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ Z.K τ i₀ j₀) (s - t) =
        ∫ p : ℝ × ℝ, κ₁₀ p.1 * κ₂₀ p.2 * Z.K ((s - p.1) - (t - p.2)) i₀ j₀
          ∂(volume.prod volume) := by
    let G : ℝ × ℝ → ℝ := fun q ↦
      (κ₁₀ q.1 * κ₂₀ (q.1 - q.2)) * Z.K ((s - t) - q.2) i₀ j₀
    have hGm : Measurable G :=
      ((hκ₁_m.comp measurable_fst).mul
        (hκ₂_m.comp (measurable_fst.sub measurable_snd))).mul
        (((continuous_apply j₀).comp ((continuous_apply i₀).comp Z.continuous_K)).measurable.comp
          (measurable_const.sub measurable_snd))
    have hK_bound : ∀ τ : ℝ, |Z.K τ i₀ j₀| ≤ (Z.K 0 i₀ i₀ + Z.K 0 j₀ j₀) := fun τ ↦ by
      have hcov_τ := Z.cov_eq τ 0 i₀ j₀
      rw [sub_zero] at hcov_τ
      rw [← hcov_τ]
      have hsq : |∫ ω, Z.proc ω τ i₀ * Z.proc ω 0 j₀ ∂μ| ≤
          ∫ ω, |Z.proc ω τ i₀ * Z.proc ω 0 j₀| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ Z.proc ω τ i₀ * Z.proc ω 0 j₀)
      refine hsq.trans <| (integral_mono ((Z.memLp_two τ i₀).integrable_mul
        (Z.memLp_two 0 j₀)).norm ((Z.memLp_two τ i₀).integrable_sq.add
        (Z.memLp_two 0 j₀).integrable_sq) fun ω ↦ ?_).trans_eq ?_
      · simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|Z.proc ω τ i₀| - |Z.proc ω 0 j₀|),
          sq_abs (Z.proc ω τ i₀), sq_abs (Z.proc ω 0 j₀)]
      · simp only [Pi.add_apply]
        rw [integral_add (Z.memLp_two τ i₀).integrable_sq (Z.memLp_two 0 j₀).integrable_sq,
          variance_eq_K_zero, variance_eq_K_zero]
    let C := Z.K 0 i₀ i₀ + Z.K 0 j₀ j₀
    have hC : 0 ≤ C := by
      have h0 := hK_bound 0
      exact (abs_nonneg _).trans h0
    have hG_int : Integrable G (volume.prod volume) := by
      have h_sub : Integrable (fun q : ℝ × ℝ ↦ κ₁₀ q.1 * κ₂₀ (q.1 - q.2)) (volume.prod volume) := by
        have hm_fun : Measurable fun q : ℝ × ℝ ↦ κ₁₀ q.1 * κ₂₀ (q.1 - q.2) :=
          (hκ₁_m.comp measurable_fst).mul (hκ₂_m.comp (measurable_fst.sub measurable_snd))
        refine ⟨hm_fun.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_fun.eNorm.aemeasurable]
        have hpt (u : ℝ) : (∫⁻ η, ‖κ₁₀ u * κ₂₀ (u - η)‖ₑ ∂volume) =
            ‖κ₁₀ u‖ₑ * ∫⁻ v, ‖κ₂₀ v‖ₑ ∂volume := by
          simp_rw [eNorm_mul, lintegral_const_mul' _ _ eNorm_ne_top]
          congr 1; exact lintegral_sub_left_eq_self (fun v ↦ ‖κ₂₀ v‖ₑ) u
        simp_rw [hpt, lintegral_mul_const _ hκ₁_m.eNorm]
        exact ENNReal.mul_lt_top hκ₁_int.hasFiniteIntegral hκ₂_int.hasFiniteIntegral
      refine Integrable.mono' (h_sub.norm.mul_const C) hGm.aestronglyMeasurable
        (Eventually.of_forall fun ⟨u, η⟩ ↦ ?_)
      dsimp only [G]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hK_bound _) (abs_nonneg _)
    have hconv_ae (η : ℝ) :
        (κ₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ κ₂ (-y)) η =
          ∫ u : ℝ, κ₁₀ u * κ₂₀ (u - η) ∂volume := by
      rw [convolution_lsmul]
      have hκ₂_shift :
          (fun u : ℝ ↦ κ₂ (-(η - u))) =ᵐ[volume] fun u : ℝ ↦ κ₂₀ (u - η) := by
        have hmp : MeasurePreserving (fun u : ℝ ↦ u - η) volume volume :=
          measurePreserving_sub_right volume η
        exact (hmp.quasiMeasurePreserving.ae_eq_comp hκ₂.aestronglyMeasurable.ae_eq_mk).mono
          fun u hu ↦ by
            dsimp only [Function.comp_def] at hu ⊢
            rw [show -(η - u) = u - η by ring, hu]
      refine integral_congr_ae ((hκ₁.aestronglyMeasurable.ae_eq_mk.and hκ₂_shift).mono
        fun u ⟨hu1, hu2⟩ ↦ ?_)
      dsimp only at hu1 hu2 ⊢
      rw [smul_eq_mul, hu1, hu2]
    have h_step1 :
        ((κ₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ κ₂ (-y))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun τ ↦ Z.K τ i₀ j₀) (s - t) =
          ∫ q : ℝ × ℝ, G q ∂(volume.prod volume) := by
      rw [convolution_lsmul, integral_prod_symm _ hG_int]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only [G]; rw [hconv_ae η, smul_eq_mul, ← integral_mul_const]
    let G₂ : ℝ × ℝ → ℝ := fun q ↦ κ₁₀ q.1 * κ₂₀ q.2 * Z.K ((s - q.1) - (t - q.2)) i₀ j₀
    have hG₂m : Measurable G₂ :=
      ((hκ₁_m.comp measurable_fst).mul (hκ₂_m.comp measurable_snd)).mul
        (((continuous_apply j₀).comp ((continuous_apply i₀).comp Z.continuous_K)).measurable.comp
          ((measurable_const.sub measurable_fst).sub (measurable_const.sub measurable_snd)))
    have hG₂_int : Integrable G₂ (volume.prod volume) :=
      Integrable.mono' ((hκ₁_int.norm.mul_prod hκ₂_int.norm).mul_const C) hG₂m.aestronglyMeasurable
        (Eventually.of_forall fun ⟨u, v⟩ ↦ by
          dsimp only [G₂]; rw [norm_mul, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hK_bound _) (by positivity))
    have h_step2 :
        (∫ q : ℝ × ℝ, G q ∂(volume.prod volume)) =
          ∫ p : ℝ × ℝ, G₂ p ∂(volume.prod volume) := by
      rw [integral_prod _ hG_int, integral_prod _ hG₂_int]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← integral_sub_left_eq_self (fun v ↦ G₂ (u, v)) volume u]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only [G, G₂]
      congr 2; ring
    exact h_step1.trans h_step2
  rw [← h_lhs, h_rhs, hconv_prod]

/-- Filtered 2-channel wide-sense stationary process $(h \star Z_0, \phi \star Z_1)$ associated
to `Z : WSSProcess Ω μ 2` and impulse responses $h, \phi \in L^1(\mathbb{R})$. -/
def filteredWSSProcess [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    (h : ℝ → ℝ) (hh : Integrable h volume)
    (φ : ℝ → ℝ) (hφ : Integrable φ volume) : WSSProcess Ω μ 2 where
  proc := fun ω t i ↦
    if i = 0 then ∫ u : ℝ, h u * Z.proc ω (t - u) 0 ∂volume
    else ∫ u : ℝ, φ u * Z.proc ω (t - u) 1 ∂volume
  K := fun τ ↦ Matrix.of
    ![![ltiKernelYY Z.K h τ, ltiKernelYX Z.K h φ τ],
      ![ltiKernelYX Z.K h φ (-τ), ltiKernelXX Z.K φ τ]]
  jointly_measurable := fun i ↦ by
    fin_cases i
    · simpa using measurable_filteredChannel Z hh 0
    · simpa using measurable_filteredChannel Z hφ 1
  memLp_two := fun t i ↦ by
    fin_cases i
    · simpa using memLp_two_filteredChannel Z hh 0 t
    · simpa using memLp_two_filteredChannel Z hφ 1 t
  mean_zero := fun t i ↦ by
    fin_cases i
    · simpa using integral_filteredChannel_eq_zero Z hh 0 t
    · simpa using integral_filteredChannel_eq_zero Z hφ 1 t
  cov_eq := fun s t i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · simpa [ltiKernelYY] using cov_conv_channel Z hh hh 0 0 s t
    · simpa [ltiKernelYX] using cov_conv_channel Z hh hφ 0 1 s t
    · have hswap :
          (∫ ω, (∫ u, φ u * Z.proc ω (s - u) 1 ∂volume) *
              (∫ v, h v * Z.proc ω (t - v) 0 ∂volume) ∂μ) =
            ∫ ω, (∫ v, h v * Z.proc ω (t - v) 0 ∂volume) *
              (∫ u, φ u * Z.proc ω (s - u) 1 ∂volume) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
      change (∫ ω, (∫ u, φ u * Z.proc ω (s - u) 1 ∂volume) *
          (∫ v, h v * Z.proc ω (t - v) 0 ∂volume) ∂μ) = ltiKernelYX Z.K h φ (-(s - t))
      rw [show -(s - t) = t - s by ring]
      exact hswap.trans (cov_conv_channel Z hh hφ 0 1 t s)
    · simpa [ltiKernelXX] using cov_conv_channel Z hφ hφ 1 1 s t
  integrable_K := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · simpa using integrable_ltiKernelYY Z.integrable_K hh
    · simpa using integrable_ltiKernelYX Z.integrable_K hh hφ
    · simpa using (integrable_ltiKernelYX Z.integrable_K hh hφ).comp_neg
    · simpa using integrable_ltiKernelXX Z.integrable_K hφ

@[simp] theorem filteredWSSProcess_proc_zero [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    (h : ℝ → ℝ) (hh : Integrable h volume) (φ : ℝ → ℝ) (hφ : Integrable φ volume)
    (ω : Ω) (t : ℝ) :
    (filteredWSSProcess Z h hh φ hφ).proc ω t 0 = ∫ u : ℝ, h u * Z.proc ω (t - u) 0 ∂volume := by
  dsimp only [filteredWSSProcess]
  split_ifs with h0
  · exact congrArg (fun p ↦ ∫ u : ℝ, h u * p ω (t - u) 0 ∂volume) (rfl : Z.proc = Z.proc)
  · exact absurd rfl h0

@[simp] theorem filteredWSSProcess_proc_one [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    (h : ℝ → ℝ) (hh : Integrable h volume) (φ : ℝ → ℝ) (hφ : Integrable φ volume)
    (ω : Ω) (t : ℝ) :
    (filteredWSSProcess Z h hh φ hφ).proc ω t 1 = ∫ u : ℝ, φ u * Z.proc ω (t - u) 1 ∂volume := by
  dsimp only [filteredWSSProcess]
  split_ifs with h0
  · exact absurd h0 (by decide)
  · exact congrArg (fun p ↦ ∫ u : ℝ, φ u * p ω (t - u) 1 ∂volume) (rfl : Z.proc = Z.proc)

theorem filteredWSSProcess_matrixFourierTransform [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    (h : ℝ → ℝ) (hh : Integrable h volume) (φ : ℝ → ℝ) (hφ : Integrable φ volume) (ω : ℝ) :
    matrixFourierTransform (filteredWSSProcess Z h hh φ hφ).K ω =
      Matrix.of
        ![![scalarFourier (ltiKernelYY Z.K h) ω, scalarFourier (ltiKernelYX Z.K h φ) ω],
          ![conj (scalarFourier (ltiKernelYX Z.K h φ) ω),
            scalarFourier (ltiKernelXX Z.K φ) ω]] := by
  ext i j
  rw [scalarFourier_matrixFourierTransform_entry]
  fin_cases i <;> fin_cases j <;> dsimp
  · rfl
  · rfl
  · change scalarFourier (fun τ ↦ ltiKernelYX Z.K h φ (-τ)) ω = _
    rw [scalarFourier_comp_neg, scalarFourier_neg]
  · rfl

/-- Nonnegativity and vanishing imaginary part of the diagonal filtered LTI spectral densities
$S_{XX}(\omega) = \mathrm{Re}\,\widehat{K}^{XX}(\omega)$ and
$S_{YY}(\omega) = \mathrm{Re}\,\widehat{K}^{YY}(\omega)$. -/
theorem filtered_spectral_nonneg_and_im_zero [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) (ω : ℝ) :
    0 ≤ (scalarFourier (ltiKernelXX Z.K φ) ω).re ∧
      0 ≤ (scalarFourier (ltiKernelYY Z.K h) ω).re ∧
      (scalarFourier (ltiKernelXX Z.K φ) ω).im = 0 ∧
      (scalarFourier (ltiKernelYY Z.K h) ω).im = 0 := by
  let Zf := filteredWSSProcess Z h hh φ hφ
  have hpsd := Zf.posSemidef_matrixFourierTransform ω
  have h00 : matrixFourierTransform Zf.K ω 0 0 = scalarFourier (ltiKernelYY Z.K h) ω := by
    rw [filteredWSSProcess_matrixFourierTransform]; rfl
  have h11 : matrixFourierTransform Zf.K ω 1 1 = scalarFourier (ltiKernelXX Z.K φ) ω := by
    rw [filteredWSSProcess_matrixFourierTransform]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [h11] using hpsd.diag_re_nonneg 1
  · simpa only [h00] using hpsd.diag_re_nonneg 0
  · simpa only [h11] using hpsd.diag_im_eq_zero 1
  · simpa only [h00] using hpsd.diag_im_eq_zero 0

/-- Frequency-wise Cauchy–Schwarz inequality for filtered LTI spectral blocks:
$\|\widehat{K}^{YX}(\omega)\|^2 \le \widehat{K}^{YY}(\omega)\,\widehat{K}^{XX}(\omega)$. -/
theorem filtered_spectral_cauchy_schwarz [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) (ω : ℝ) :
    ‖scalarFourier (ltiKernelYX Z.K h φ) ω‖ ^ 2 ≤
      (scalarFourier (ltiKernelYY Z.K h) ω).re * (scalarFourier (ltiKernelXX Z.K φ) ω).re := by
  let Zf := filteredWSSProcess Z h hh φ hφ
  have hpsd := Zf.posSemidef_matrixFourierTransform ω
  have h00 : matrixFourierTransform Zf.K ω 0 0 = scalarFourier (ltiKernelYY Z.K h) ω := by
    rw [filteredWSSProcess_matrixFourierTransform]; rfl
  have h01 : matrixFourierTransform Zf.K ω 0 1 = scalarFourier (ltiKernelYX Z.K h φ) ω := by
    rw [filteredWSSProcess_matrixFourierTransform]; rfl
  have h11 : matrixFourierTransform Zf.K ω 1 1 = scalarFourier (ltiKernelXX Z.K φ) ω := by
    rw [filteredWSSProcess_matrixFourierTransform]; rfl
  simpa only [h00, h01, h11] using hpsd.norm_sq_le_mul_diag 0 1

/-- Range/kernel compatibility derived from positive semidefiniteness of the filtered WSS
spectral matrix: whenever $\widehat{K}^{XX}(\omega) = 0$, necessarily
$\widehat{K}^{YX}(\omega) = 0$. -/
theorem filtered_spectral_compat [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) (ω : ℝ)
    (h0 : (scalarFourier (ltiKernelXX Z.K φ) ω).re = 0) :
    scalarFourier (ltiKernelYX Z.K h φ) ω = 0 := by
  have hcs := filtered_spectral_cauchy_schwarz Z hh hφ ω
  rw [h0, mul_zero] at hcs
  have hsq : ‖scalarFourier (ltiKernelYX Z.K h φ) ω‖ ^ 2 = 0 :=
    le_antisymm hcs (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Lebesgue integrability of the filtered spectral blocks
$\widehat{K}^{YY}, \widehat{K}^{YX}, \widehat{K}^{XX} \in L^1(\mathbb{R})$. -/
theorem integrable_filtered_spectralYX [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) :
    Integrable (fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re) volume ∧
      Integrable (scalarFourier (ltiKernelYX Z.K h φ)) volume ∧
      Integrable (fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re) volume := by
  let Zf := filteredWSSProcess Z h hh φ hφ
  have hi00 := Zf.integrable_matrixFourierTransform 0 0
  have hi01 := Zf.integrable_matrixFourierTransform 0 1
  have hi11 := Zf.integrable_matrixFourierTransform 1 1
  have h00 : (fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re) =
      fun ω ↦ (matrixFourierTransform Zf.K ω 0 0).re := by
    ext ω; rw [filteredWSSProcess_matrixFourierTransform]; rfl
  have h01 : scalarFourier (ltiKernelYX Z.K h φ) =
      fun ω ↦ matrixFourierTransform Zf.K ω 0 1 := by
    ext ω; rw [filteredWSSProcess_matrixFourierTransform]; rfl
  have h11 : (fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re) =
      fun ω ↦ (matrixFourierTransform Zf.K ω 1 1).re := by
    ext ω; rw [filteredWSSProcess_matrixFourierTransform]; rfl
  exact ⟨h00 ▸ Complex.reCLM.integrable_comp hi00, h01 ▸ hi01,
    h11 ▸ Complex.reCLM.integrable_comp hi11⟩

/-- Square-integrability of the filtered cross-spectral density
$\widehat{K}^{YX} \in L^2(\mathbb{R})$ and boundedness of
$\widehat{K}^{XX} \in L^\infty(\mathbb{R})$. -/
theorem memLp_two_filtered_spectralYX [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume) :
    MemLp (scalarFourier (ltiKernelYX Z.K h φ)) 2 volume ∧
      ∃ C : ℝ, ∀ ω : ℝ, ‖(scalarFourier (ltiKernelXX Z.K φ) ω).re‖ ≤ C := by
  have hi := integrable_filtered_spectralYX Z hh hφ
  let M_YX : ℝ := ∫ τ : ℝ, ‖ltiKernelYX Z.K h φ τ‖
  let M_XX : ℝ := ∫ τ : ℝ, ‖ltiKernelXX Z.K φ τ‖
  have hYX_bound (ω : ℝ) : ‖scalarFourier (ltiKernelYX Z.K h φ) ω‖ ≤ M_YX :=
    norm_scalarFourier_le ω
  have hXX_bound (ω : ℝ) : ‖(scalarFourier (ltiKernelXX Z.K φ) ω).re‖ ≤ M_XX := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_scalarFourier_le ω)
  have hmem₂ : MemLp (scalarFourier (ltiKernelYX Z.K h φ)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hi.2.1.aestronglyMeasurable).mpr ?_
    refine Integrable.mono' (hi.2.1.norm.const_mul M_YX)
      (hi.2.1.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hYX_bound ω) (norm_nonneg _)
  exact ⟨hmem₂, M_XX, hXX_bound⟩

end FilteredWSS
end LTISpectralBlocks

end Papers.arxiv_2602_03330
end
