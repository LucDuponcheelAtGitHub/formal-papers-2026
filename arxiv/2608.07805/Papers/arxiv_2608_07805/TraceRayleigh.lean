module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank, Paata Ivanisvili, "A
   counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.ParityTrace
public import Papers.arxiv_2608_07805.SiCinBounds

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trace Evaluation and Rayleigh Quotient for $T_{\mathrm{even}}$

This module proves that $T_{\mathrm{even}}$ is trace class on $L^2_{\mathrm{even}}(I)$, computes
its exact trace $\tau = \mathrm{Tr}\, T_{\mathrm{even}} = \frac{\pi}{12} + \frac{1}{4}
\mathrm{Si}(\pi)$ and Rayleigh quotient $a_0 = \langle e_0, T_{\mathrm{even}} e_0 \rangle =
\mathrm{Si}(2\pi) + \frac{\mathrm{Cin}(2\pi)}{\pi} - \frac{\pi}{2}$, and derives the tight
numerical estimates $\tau < 0.725$, $0.6232 < a_0 < 0.6234$, and $0.62 \le \|T_{\mathrm{even}}\|$
from Section 1 (line 209) and Section 4 (`lem:trace-and-rayleigh`) of Rupert L. Frank and Paata
Ivanisvili, *A counterexample to the Kato conjecture for positive commutators*
(`arXiv:2608.07805v1`).

## Main declarations

* `Papers.«arxiv-2608.07805».isTraceClass_katoTeven`: $T_{\mathrm{even}}$ is trace class on
  $L^2_{\mathrm{even}}(I)$.
* `Papers.«arxiv-2608.07805».operatorTrace_katoTeven`:
  $\mathrm{Tr}\, T_{\mathrm{even}} = \frac{\pi}{12} + \frac{1}{4}\mathrm{Si}(\pi)$.
* `Papers.«arxiv-2608.07805».operatorTrace_katoTeven_lt`:
  $(\mathrm{Tr}\, T_{\mathrm{even}}).\mathrm{re} < 0.725$.
* `Papers.«arxiv-2608.07805».inner_evenCosBasis_zero_katoTeven`:
  $\langle e_0, T_{\mathrm{even}} e_0 \rangle = \mathrm{Si}(2\pi) +
  \frac{\mathrm{Cin}(2\pi)}{\pi} - \frac{\pi}{2}$.
* `Papers.«arxiv-2608.07805».inner_evenCosBasis_zero_katoTeven_bounds`:
  $0.6232 < \langle e_0, T_{\mathrm{even}} e_0 \rangle.\mathrm{re} < 0.6234$.
* `Papers.«arxiv-2608.07805».ge_norm_katoTeven`: $0.62 \le \|T_{\mathrm{even}}\|$.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* Section 1 (line 209): `ge_norm_katoTeven`.
* Section 4 (`\label{lem:trace-and-rayleigh}`, `\label{eq:tau-exact}`, `\label{eq:a0-exact}`,
  `\label{eq:tau-a0-numerical}`, `\label{eq:a0-convolution}`, `\label{eq:W-prime}`):
  `isTraceClass_katoTeven`, `operatorTrace_katoTeven`, `operatorTrace_katoTeven_lt`,
  `inner_evenCosBasis_zero_katoTeven`, `inner_evenCosBasis_zero_katoTeven_bounds`.

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. Trace-class membership and exact trace $\tau = \mathrm{Tr}\, T_{\mathrm{even}}$ -/

section TraceKatoTeven

private lemma aRLp_mem_evenSubspace (r : ℝ) : aRLp r ∈ evenSubspace := by
  rw [mem_evenSubspace_iff]
  have hneg := (Measure.measurePreserving_neg volume).restrict_image_emb
    (Homeomorph.neg ℝ).measurableEmbedding katoI
  have himg : (fun x : ℝ ↦ -x) '' katoI = katoI := by
    ext θ; simp only [Set.mem_image]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ (neg_mem_katoI_iff.2 hφ),
      fun h ↦ ⟨-θ, neg_mem_katoI_iff.2 h, neg_neg θ⟩⟩
  rw [himg, ← muI_def] at hneg
  filter_upwards [coeFn_aRLp r, hneg.quasiMeasurePreserving.ae_eq_comp (coeFn_aRLp r)]
    with θ h1 h2
  dsimp only [Function.comp_def] at h2
  rw [h2, h1, aRFun_neg]

private lemma inner_evenCosBasis_aRLp (n : ℕ) (r : ℝ) :
    ⟪evenCosBasis n, (⟨aRLp r, aRLp_mem_evenSubspace r⟩ : evenSubspace)⟫_ℂ =
      ∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_evenCosBasis n, coeFn_aRLp r] with θ h1 h2
  rw [RCLike.inner_apply', h1, h2, evenCosBasisFun_def, Complex.conj_ofReal]

private lemma integrableOn_evenCosBasis_cosh_sq_weighted (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (r / (Real.exp (Real.pi * r) - 1)) *
      ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2) (Set.Ioi 0) := by
  have hcont_in : Continuous (fun r : ℝ ↦
      ∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) := by
    have hfun : (fun r : ℝ ↦ ∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) =
        fun r : ℝ ↦ ((Real.sqrt (2 / Real.pi) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) *
            (Real.cos θ * Real.cosh (r * θ)) : ℝ) : ℂ) := by
      ext r
      have h_ae : (fun θ ↦ (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =ᵐ[muI]
          fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
            ((Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) *
              (Real.cos θ * Real.cosh (r * θ)) : ℝ) : ℂ) := by
        filter_upwards [coeFn_evenCosBasis n] with θ hθ
        rw [hθ, evenCosBasisFun_def, aRFun_def]; push_cast; ring
      rw [integral_congr_ae h_ae, integral_const_mul, muI_def, katoI_def,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_ofReal]
      push_cast; rfl
    rw [hfun]
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) (-Real.pi / 2) (Real.pi / 2)))
  have hw_meas : AEStronglyMeasurable (fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1)).aestronglyMeasurable
  refine integrableOn_cosh_sq_weighted.mono'
    (hw_meas.mul (hcont_in.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hden : 0 < Real.exp (Real.pi * r) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
  have hw_nn : 0 ≤ r / (Real.exp (Real.pi * r) - 1) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ≤ ‖aRLp r‖ := by
    rw [← inner_evenCosBasis_aRLp n r]
    calc ‖⟪evenCosBasis n, (⟨aRLp r, aRLp_mem_evenSubspace r⟩ : evenSubspace)⟫_ℂ‖
        ≤ ‖evenCosBasis n‖ * ‖(⟨aRLp r, aRLp_mem_evenSubspace r⟩ : evenSubspace)‖ :=
          norm_inner_le_norm _ _
      _ = ‖aRLp r‖ := by rw [evenCosBasis.orthonormal.1 n, one_mul]; rfl
  have hsq : ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 ≤ ‖aRLp r‖ ^ 2 :=
    by nlinarith [norm_nonneg (aRLp r),
      norm_nonneg (∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)]
  exact mul_le_mul_of_nonneg_left hsq hw_nn

private lemma summable_and_tsum_inner_evenCosBasis_katoTeven :
    Summable (fun n : ℕ ↦ (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re) ∧
      (∑' n : ℕ, (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re) =
        2 * ∫ r in Set.Ioi (0 : ℝ),
          (r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2 := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w : ℝ → ℝ := fun r ↦ r / (Real.exp (Real.pi * r) - 1)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n r ↦ ENNReal.ofReal (w r *
    ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2)
  have hnonneg_n (n : ℕ) : ∀ᵐ r ∂μR, 0 ≤ w r *
      ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    dsimp only [w]; positivity
  have hmeas_n (n : ℕ) : AEMeasurable (g n) μR :=
    (integrableOn_evenCosBasis_cosh_sq_weighted n).aemeasurable.ennreal_ofReal
  have hlint_n (n : ℕ) : ∫⁻ r, g n r ∂μR =
      ENNReal.ofReal ((1 / 2 : ℝ) * (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_evenCosBasis_cosh_sq_weighted n)
      (hnonneg_n n), inner_katoTeven_eq_integral (evenCosBasis n)]
    congr 1; ring
  have hsum_r : ∀ᵐ r ∂μR, ∑' n : ℕ, g n r = ENNReal.ofReal (w r * ‖aRLp r‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
    have hpars : ∑' n : ℕ, ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 =
        ‖aRLp r‖ ^ 2 := by
      simp_rw [← inner_evenCosBasis_aRLp _ r]
      exact evenCosBasis.tsum_norm_sq_inner (⟨aRLp r, aRLp_mem_evenSubspace r⟩ : evenSubspace)
    have hsum_nn : Summable fun n : ℕ ↦
        w r * ‖∫ θ, (evenCosBasis n : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 := by
      have hb := evenCosBasis.summable_norm_sq_inner
        (⟨aRLp r, aRLp_mem_evenSubspace r⟩ : evenSubspace)
      simpa only [← inner_evenCosBasis_aRLp _ r] using hb.mul_left (w r)
    simp_rw [g]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn, tsum_mul_left, hpars]
  have hnonneg_rhs : ∀ᵐ r ∂μR, 0 ≤ w r * ‖aRLp r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    dsimp only [w]; positivity
  have htonelli : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) *
      (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re) =
      ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2) := by
    calc ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) *
          (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re)
        = ∑' n : ℕ, ∫⁻ r, g n r ∂μR := tsum_congr fun n ↦ (hlint_n n).symm
      _ = ∫⁻ r, ∑' n : ℕ, g n r ∂μR := (lintegral_tsum hmeas_n).symm
      _ = ∫⁻ r, ENNReal.ofReal (w r * ‖aRLp r‖ ^ 2) ∂μR := lintegral_congr_ae hsum_r
      _ = ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal integrableOn_cosh_sq_weighted hnonneg_rhs).symm
  have hnn_diag (n : ℕ) : 0 ≤ (1 / 2 : ℝ) *
      (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.1 isPositive_katoTeven
    have hre : 0 ≤ (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re := by
      simpa using hpos.re_inner_nonneg_right (evenCosBasis n)
    positivity
  have hlt_top : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) *
      (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re)) ≠ ⊤ := by
    rw [htonelli]; exact ENNReal.ofReal_ne_top
  have hsum_half : Summable fun n : ℕ ↦ (1 / 2 : ℝ) *
      (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re :=
    (ENNReal.summable_toReal hlt_top).congr fun n ↦ ENNReal.toReal_ofReal (hnn_diag n)
  have hsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) * (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re) =
      ∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2 := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg hnn_diag hsum_half
    rw [htonelli] at h1
    have h_int_nn : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2 :=
      integral_nonneg_of_ae hnonneg_rhs
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn_diag) h_int_nn).1 h1
  refine ⟨(summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 hsum_half, ?_⟩
  rw [← hsum_eq, tsum_mul_left]
  ring

private lemma isHilbertSchmidt_sqrt_katoTeven :
    (CFC.sqrt katoTeven).IsHilbertSchmidt := by
  let S := CFC.sqrt katoTeven
  have hS_pos : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg katoTeven)
  have hS_symm : ∀ u v : evenSubspace, ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ := hS_pos.isSelfAdjoint.isSymmetric
  have hS_sq : S ∘L S = katoTeven := CFC.sqrt_mul_sqrt_self katoTeven isPositive_katoTeven
  have hnorm_sq (n : ℕ) : ‖S (evenCosBasis n)‖ ^ 2 =
      (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re := by
    have hinner : ⟪S (evenCosBasis n), S (evenCosBasis n)⟫_ℂ =
        ⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ := by
      rw [hS_symm (evenCosBasis n) (S (evenCosBasis n)), ← ContinuousLinearMap.comp_apply, hS_sq]
    have hre := congrArg Complex.re hinner
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S (evenCosBasis n))).trans hre
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.1 isPositive_katoTeven
  have hnn (n : ℕ) : 0 ≤ (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re :=
    hpos.re_inner_nonneg_right _
  have hsum := summable_and_tsum_inner_evenCosBasis_katoTeven.1
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S evenCosBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm_sq,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_ne_top

/-- The even restriction `katoTeven` is trace class on `evenSubspace`. -/
theorem isTraceClass_katoTeven : IsTraceClass katoTeven := by
  let S := CFC.sqrt katoTeven
  have hS_adj : ContinuousLinearMap.adjoint S = S :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1
      (CFC.sqrt_nonneg katoTeven)).isSelfAdjoint.adjoint_eq
  have hfac : ContinuousLinearMap.adjoint S ∘L S = katoTeven := by
    rw [hS_adj]; exact CFC.sqrt_mul_sqrt_self katoTeven isPositive_katoTeven
  rw [← hfac]
  exact IsTraceClass.of_adjoint_comp isHilbertSchmidt_sqrt_katoTeven
    isHilbertSchmidt_sqrt_katoTeven

private lemma norm_sq_aRLp_eq_integral'' (r : ℝ) :
    ‖aRLp r‖ ^ 2 = ∫ θ, aRFun r θ ^ 2 ∂muI := by
  have hu : ‖aRLp r‖ ^ 2 = ∫ θ, ‖(aRLp r : ℝ → ℂ) θ‖ ^ 2 ∂muI := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (aRLp r), L2.inner_def,
      ← integral_re (L2.integrable_inner (aRLp r) (aRLp r))]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_); dsimp only
    rw [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    have hn : ‖(aRLp r : ℝ → ℂ) θ‖ ^ 2 = Complex.normSq ((aRLp r : ℝ → ℂ) θ) :=
      (Complex.normSq_eq_norm_sq _).symm
    rw [hn, Complex.normSq_apply]; ring
  rw [hu]
  refine integral_congr_ae ((coeFn_aRLp r).mono fun θ hθ ↦ ?_)
  dsimp only; rw [hθ, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma cos_sq_mul_logSincSecondDeriv_two_mul_local {θ : ℝ} (hθ : θ ∈ katoI) :
    Real.cos θ ^ 2 * logSincSecondDeriv (2 * θ) =
      (1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2 := by
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp [logSincSecondDeriv_zero]; ring
  have hθ_Ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h := mem_katoI_iff.1 hθ
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_ne : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hθ).1], (mem_katoI_iff.1 hθ).2⟩).ne'
  have hsinc_pos : 0 < Real.sinc θ := sinc_pos_of_mem_Ioo hθ_Ioo
  have hsin_ne : Real.sin θ ≠ 0 := by
    rw [Real.sinc_of_ne_zero hθ0] at hsinc_pos
    intro h0
    simp [h0] at hsinc_pos
  rw [logSincSecondDeriv_of_ne_zero (mul_ne_zero two_ne_zero hθ0),
    logSincSecondDeriv_of_ne_zero hθ0, Real.sinc_of_ne_zero hθ0, Real.sin_two_mul]
  have hpyth : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hθ0, hsin_ne, hcos_ne]
  rw [hpyth]
  ring

private lemma continuousOn_katoEvenIntegrand :
    ContinuousOn (fun θ : ℝ ↦ Real.cos θ ^ 2 * logSincSecondDeriv 0 +
        ((1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  have hsub : Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
  exact ((Real.continuous_cos.pow 2).continuousOn.mul continuousOn_const).add
    ((continuousOn_const.mul (continuousOn_logSincSecondDeriv.mono hsub)).add
      (continuousOn_const.mul (Real.continuous_sinc.pow 2).continuousOn))

private lemma operatorTrace_katoTeven_eq_half_integral :
    katoTeven.operatorTrace =
      (((1 / 2 : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos θ ^ 2 * logSincSecondDeriv 0 +
          ((1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2)) : ℝ) : ℂ) := by
  have hmem :
      katoTeven ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        evenSubspace evenSubspace).finiteSubmodule :=
    Eq.mp (isTraceClass_def katoTeven) isTraceClass_katoTeven
  have htr_eq :=
    (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem evenCosBasis).symm
  have hdiag_im (n : ℕ) : (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).im = 0 := by
    have hsym : ⟪katoTeven (evenCosBasis n), evenCosBasis n⟫_ℂ =
        ⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ :=
      isSelfAdjoint_katoTeven.isSymmetric (evenCosBasis n) (evenCosBasis n)
    have hconj := inner_conj_symm (𝕜 := ℂ) (katoTeven (evenCosBasis n)) (evenCosBasis n)
    rw [hsym] at hconj
    have h1 := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h1
    linarith
  have hdiag_re (n : ℕ) :
      ⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ =
        (((⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re : ℝ) : ℂ) :=
    Complex.ext rfl (hdiag_im n)
  have hre_tsum : katoTeven.operatorTrace =
      ((∑' n : ℕ, (⟪evenCosBasis n, katoTeven (evenCosBasis n)⟫_ℂ).re : ℝ) : ℂ) := by
    rw [htr_eq, tsum_congr hdiag_re]
    exact (Complex.ofReal_tsum _).symm
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w : ℝ → ℝ := fun r ↦ r / (Real.exp (Real.pi * r) - 1)
  let g : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦ ENNReal.ofReal (w r * aRFun r θ ^ 2)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hfun : Function.uncurry g = fun p : ℝ × ℝ ↦ ENNReal.ofReal
        ((p.1 / (Real.exp (Real.pi * p.1) - 1)) * (Real.cos p.2 * Real.cosh (p.1 * p.2)) ^ 2) := by
      ext p; dsimp only [Function.uncurry, g, w]; rw [aRFun_def]
    rw [hfun]; fun_prop
  have hlhs_eq : ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2) =
      ∫⁻ r, ∫⁻ θ, g r θ ∂muI ∂μR := by
    have hnonneg_r : ∀ᵐ r ∂μR, 0 ≤ w r * ‖aRLp r‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hden : 0 < Real.exp (Real.pi * r) - 1 := by
        have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
      dsimp only [w]; positivity
    rw [ofReal_integral_eq_lintegral_ofReal integrableOn_cosh_sq_weighted hnonneg_r]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
    have hsq_int : Integrable (fun θ ↦ aRFun r θ ^ 2) muI :=
      (L2.integrable_inner (𝕜 := ℂ) (aRLp r) (aRLp r)).re.congr
        ((coeFn_aRLp r).mono fun θ hθ ↦ by dsimp only; rw [hθ, RCLike.inner_apply']; simp [sq])
    have hg_r : (fun θ ↦ g r θ) =
        fun θ ↦ ENNReal.ofReal (w r) * ENNReal.ofReal (aRFun r θ ^ 2) := by
      ext θ; dsimp only [g]; rw [ENNReal.ofReal_mul hw_nn]
    have ha_cont : Continuous fun θ ↦ aRFun r θ ^ 2 := by
      have h : (fun θ ↦ aRFun r θ ^ 2) = fun θ ↦ (Real.cos θ * Real.cosh (r * θ)) ^ 2 := by
        ext θ; rw [aRFun_def]
      rw [h]; fun_prop
    have hlin := ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)
    rw [hg_r, lintegral_const_mul _ ha_cont.measurable.ennreal_ofReal, ← hlin,
      ← norm_sq_aRLp_eq_integral'' r, ← ENNReal.ofReal_mul hw_nn]
  let niceFun : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 2 * logSincSecondDeriv 0 +
    ((1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2)
  let rhsFun : ℝ → ℝ := fun θ ↦ (1 / 4 : ℝ) * niceFun θ
  have hrhs_ae : (fun θ ↦ ∫⁻ r, g r θ ∂μR) =ᵐ[muI] fun θ ↦ ENNReal.ofReal (rhsFun θ) := by
    rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
    have h2θ_lt : |2 * θ| < Real.pi := by
      have h := mem_katoI_iff.1 hθ; exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h0_lt : |(0 : ℝ)| < Real.pi := by simpa using Real.pi_pos
    have hi0 := integrableOn_cosh_weighted h0_lt; have hi2 := integrableOn_cosh_weighted h2θ_lt
    have hfun_eq : (fun r ↦ w r * aRFun r θ ^ 2) = fun r ↦
        ((1 / 2 : ℝ) * Real.cos θ ^ 2) *
          ((r * Real.cosh (r * 0)) / (Real.exp (Real.pi * r) - 1) +
            (r * Real.cosh (r * (2 * θ))) / (Real.exp (Real.pi * r) - 1)) := by
      ext r; dsimp only [w]; rw [aRFun_def, mul_pow, mul_zero, Real.cosh_zero]
      have h2 : 2 * Real.cosh (r * θ) ^ 2 = 1 + Real.cosh (2 * (r * θ)) := by
        have h := Real.cosh_two_mul (r * θ)
        have hsq : Real.sinh (r * θ) ^ 2 = Real.cosh (r * θ) ^ 2 - 1 := by
          linarith [Real.cosh_sq_sub_sinh_sq (r * θ)]
        linarith
      rw [show 2 * (r * θ) = r * (2 * θ) by ring] at h2
      rw [show Real.cosh (r * θ) ^ 2 = (1 + Real.cosh (r * (2 * θ))) / 2 by linarith]; ring
    have hnn_r : ∀ᵐ r ∂μR, 0 ≤ w r * aRFun r θ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hden : 0 < Real.exp (Real.pi * r) - 1 := by
        have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
      dsimp only [w]; positivity
    change ∫⁻ r, ENNReal.ofReal (w r * aRFun r θ ^ 2) ∂μR = ENNReal.ofReal (rhsFun θ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfun_eq ▸ (hi0.add hi2).const_mul _) hnn_r]
    congr 1
    have h0_eq : logSincSecondDeriv 0 =
        2 * ∫ r, (r * Real.cosh (r * 0)) / (Real.exp (Real.pi * r) - 1) ∂μR :=
      logSincSecondDeriv_eq_integral h0_lt
    have h2_eq : logSincSecondDeriv (2 * θ) =
        2 * ∫ r, (r * Real.cosh (r * (2 * θ))) / (Real.exp (Real.pi * r) - 1) ∂μR :=
      logSincSecondDeriv_eq_integral h2θ_lt
    rw [hfun_eq, integral_const_mul, integral_add hi0 hi2]
    dsimp only [rhsFun, niceFun]
    rw [← cos_sq_mul_logSincSecondDeriv_two_mul_local hθ, h0_eq, h2_eq]
    ring
  have hrhs_nn : ∀ᵐ θ ∂muI, 0 ≤ rhsFun θ := by
    rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
    have hθ_Ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
      have h := mem_katoI_iff.1 hθ; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hnn0 := logSincSecondDeriv_nonneg ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
    have hnnθ := logSincSecondDeriv_nonneg hθ_Ioo
    dsimp only [rhsFun, niceFun]; positivity
  have hnice_ii : IntervalIntegrable niceFun volume (-Real.pi / 2) (Real.pi / 2) :=
    continuousOn_katoEvenIntegrand.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hrhs_int : Integrable rhsFun muI := by
    have hnice_on : IntegrableOn niceFun (Set.Ioc (-Real.pi / 2) (Real.pi / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).1 hnice_ii
    rw [muI_def, katoI_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hnice_on.const_mul (1 / 4 : ℝ))
  have h_eq_int : 2 * ∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), niceFun θ := by
    have henn : ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2) =
        ENNReal.ofReal (∫ θ, rhsFun θ ∂muI) := by
      rw [hlhs_eq, lintegral_lintegral_swap hg_meas.aemeasurable, lintegral_congr_ae hrhs_ae,
        ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn]
    have hnn_l : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), w r * ‖aRLp r‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hden : 0 < Real.exp (Real.pi * r) - 1 := by
        have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
      dsimp only [w]; positivity
    have hnn_r : 0 ≤ ∫ θ, rhsFun θ ∂muI := integral_nonneg_of_ae hrhs_nn
    have heq := (ENNReal.ofReal_eq_ofReal_iff hnn_l hnn_r).1 henn
    have hrhs_eq : ∫ θ, rhsFun θ ∂muI =
        (1 / 4 : ℝ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), niceFun θ := by
      rw [muI_def, katoI_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact intervalIntegral.integral_const_mul (1 / 4 : ℝ) niceFun
    rw [heq, hrhs_eq]; ring
  rw [hre_tsum, summable_and_tsum_inner_evenCosBasis_katoTeven.2]
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) h_eq_int

private lemma integrable_logSincSecondDeriv_half_pi :
    IntervalIntegrable logSincSecondDeriv volume (-Real.pi / 2) (Real.pi / 2) :=
  (continuousOn_logSincSecondDeriv.mono fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩).intervalIntegrable_of_Icc
    (by linarith [Real.pi_pos])

private lemma integral_cos_sq_half_pi :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 2 := by
  rw [integral_cos_sq]
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma integral_logSincSecondDeriv_half_pi :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), logSincSecondDeriv θ = 4 / Real.pi := by
  have hsub : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt logSincDeriv (logSincSecondDeriv θ) θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact hasDerivAt_logSincDeriv ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub integrable_logSincSecondDeriv_half_pi,
    logSincDeriv_of_ne_zero (by positivity),
    logSincDeriv_of_ne_zero (by linarith [Real.pi_pos] : -Real.pi / 2 ≠ 0),
    show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.tan_neg, Real.tan_pi_div_two]
  simp only [inv_zero, sub_zero, neg_zero]
  field_simp [Real.pi_ne_zero]; ring

private lemma hasDerivAt_mul_sinc_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * Real.sinc x ^ 2)
      (2 * Real.sinc t * Real.cos t - Real.sinc t ^ 2) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
        ‖slope (fun u : ℝ ↦ u * Real.sinc u ^ 2) 0 x - 1‖ ≤ x ^ 2 / 3 := by
      have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hne
      rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hne,
        Real.norm_eq_abs, abs_sub_comm]
      have hx_abs : |x| < 1 := abs_lt.2 hx
      have hsinc_lo : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
        have hpos_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 6 ≤ Real.sinc y := fun y hy ↦ by
          rcases eq_or_lt_of_le hy with rfl | hy0
          · simp
          · rw [Real.sinc_of_ne_zero hy0.ne', le_div_iff₀ hy0]
            nlinarith [Real.sin_ge_sub_cube hy]
        rcases le_or_gt 0 x with hxp | hxn
        · exact hpos_ge x hxp
        · rw [← Real.sinc_neg, show x ^ 2 = (-x) ^ 2 by ring]
          exact hpos_ge (-x) (neg_nonneg.2 hxn.le)
      have hsinc_le : Real.sinc x ≤ 1 := Real.sinc_le_one x
      have hx2_le : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
      have hsinc_nn : 0 ≤ Real.sinc x := by linarith
      have hsq_lo : 1 - x ^ 2 / 3 ≤ Real.sinc x ^ 2 := by
        have h : (1 - x ^ 2 / 6) ^ 2 ≤ Real.sinc x ^ 2 := by nlinarith
        linarith [sq_nonneg (x ^ 2)]
      have hsq_le : Real.sinc x ^ 2 ≤ 1 := by nlinarith
      rw [abs_of_nonneg (sub_nonneg.2 hsq_le)]
      linarith
    have hlim : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / 3) (𝓝[≠] 0) (𝓝 0) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using (((continuous_pow 2).div_const 3).tendsto (0 : ℝ))
    have hsub : Filter.Tendsto (fun x ↦ slope (fun u ↦ u * Real.sinc u ^ 2) 0 x - 1)
        (𝓝[≠] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
    have htend : Filter.Tendsto (slope (fun u : ℝ ↦ u * Real.sinc u ^ 2) 0) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hsub.add_const (1 : ℝ)
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [Real.sinc_zero, Real.cos_zero]
    norm_num
    exact htend
  · have hsinc_eq : (fun x : ℝ ↦ x * Real.sinc x ^ 2) =ᶠ[𝓝 t]
        fun x : ℝ ↦ Real.sin x ^ 2 / x := by
      filter_upwards [compl_singleton_mem_nhds ht0] with x hx
      rw [Real.sinc_of_ne_zero hx]; field_simp [hx]
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2 / x)
        (((2 * Real.sin t * Real.cos t) * t - Real.sin t ^ 2 * 1) / t ^ 2) t :=
      (((Real.hasDerivAt_sin t).pow 2).congr_deriv (by ring)).div (hasDerivAt_id t) ht0
    refine (hderiv.congr_of_eventuallyEq hsinc_eq).congr_deriv ?_
    rw [Real.sinc_of_ne_zero ht0]; field_simp [ht0]

private lemma integral_sinc_sq_half_pi :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sinc θ ^ 2 =
      2 * sinIntegral Real.pi - 4 / Real.pi := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have heven : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sinc θ ^ 2 =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sinc θ ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun θ : ℝ ↦ Real.sinc θ ^ 2) (μ := volume)
      ((Real.continuous_sinc.pow 2).intervalIntegrable (-Real.pi / 2) 0)
      ((Real.continuous_sinc.pow 2).intervalIntegrable 0 (Real.pi / 2))
    have hneg : ∫ θ in (-Real.pi / 2)..(0 : ℝ), Real.sinc θ ^ 2 =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sinc θ ^ 2 := by
      have h := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ Real.sinc θ ^ 2)
        (a := 0) (b := Real.pi / 2)
      simp_rw [Real.sinc_neg] at h
      simpa [neg_div, neg_zero] using h.symm
    rw [← hsplit, hneg]; ring
  have hid : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ sinIntegral (2 * t) - t * Real.sinc t ^ 2) (Real.sinc θ ^ 2) θ := by
    intro θ _
    have hsi : HasDerivAt (fun t : ℝ ↦ sinIntegral (2 * t)) (Real.sinc (2 * θ) * 2) θ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.sinc s)
          (Real.sinc (2 * θ)) (2 * θ) :=
        intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
          Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter
          Real.continuous_sinc.continuousAt
      have hfun : (fun t : ℝ ↦ sinIntegral (2 * t)) =
          (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.sinc s) ∘ fun t : ℝ ↦ 2 * t := by
        ext t; rw [Function.comp_apply, sinIntegral_def]
      rw [hfun]
      exact h1.comp θ (((hasDerivAt_id θ).const_mul 2).congr_deriv (mul_one 2))
    have hd := hsi.sub (hasDerivAt_mul_sinc_sq θ)
    refine hd.congr_deriv ?_
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hθ0), Real.sinc_of_ne_zero hθ0,
        Real.sin_two_mul]
      field_simp [hθ0]; ring
  rw [heven, intervalIntegral.integral_eq_sub_of_hasDerivAt hid
    ((Real.continuous_sinc.pow 2).intervalIntegrable _ _)]
  simp only [mul_zero, zero_mul, sub_zero]
  have hsi0 : sinIntegral 0 = 0 := by rw [sinIntegral_def, intervalIntegral.integral_same]
  rw [hsi0, Real.sinc_of_ne_zero hpi2.ne', Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]; ring

/-- **Lemma (`lem:trace-and-rayleigh`, trace identity `eq:tau-exact`)**:
$\mathrm{Tr}\, T_{\mathrm{even}} = \frac{\pi}{12} + \frac{1}{4}\mathrm{Si}(\pi)$. -/
theorem operatorTrace_katoTeven :
    katoTeven.operatorTrace = ((Real.pi / 12 + sinIntegral Real.pi / 4 : ℝ) : ℂ) := by
  rw [operatorTrace_katoTeven_eq_half_integral]
  congr 1
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2 * logSincSecondDeriv 0)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    ((Real.continuous_cos.pow 2).mul continuous_const).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * logSincSecondDeriv θ)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    integrable_logSincSecondDeriv_half_pi.const_mul (1 / 4 : ℝ)
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.sinc θ ^ 2)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    ((Real.continuous_sinc.pow 2).const_mul (1 / 4 : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 (h2.add h3),
    intervalIntegral.integral_mul_const, integral_cos_sq_half_pi, logSincSecondDeriv_zero,
    intervalIntegral.integral_add h2 h3,
    intervalIntegral.integral_const_mul, integral_logSincSecondDeriv_half_pi,
    intervalIntegral.integral_const_mul, integral_sinc_sq_half_pi]
  ring

/-- **Lemma (`lem:trace-and-rayleigh`, numerical bound `eq:tau-a0-numerical`)**:
$(\mathrm{Tr}\, T_{\mathrm{even}}).\mathrm{re} < 0.725$. -/
theorem operatorTrace_katoTeven_lt : katoTeven.operatorTrace.re < (0.725 : ℝ) := by
  rw [operatorTrace_katoTeven, Complex.ofReal_re]
  have hpi := Real.pi_lt_d6
  have hsi := sinIntegral_pi_bounds.2
  linarith

end TraceKatoTeven

/-! ### 2. Exact Rayleigh quotient $a_0 = \langle e_0, T_{\mathrm{even}} e_0 \rangle$ -/

section RayleighQuotient

private def katoW (t : ℝ) : ℝ :=
  (Real.pi - t) / 4 + ((Real.pi - t) / 8) * Real.cos (2 * t) + (3 / 16 : ℝ) * Real.sin (2 * t)

private def katoWDeriv (t : ℝ) : ℝ :=
  ((t - Real.pi) / 4) * Real.sin (2 * t) + (Real.cos (2 * t) - 1) / 4

private lemma hasDerivAt_katoW (t : ℝ) : HasDerivAt katoW (katoWDeriv t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.pi - x) / 4) (-(1 / 4 : ℝ)) t := by
    simpa [sub_eq_add_neg, neg_div] using ((hasDerivAt_id t).const_sub Real.pi).div_const 4
  have h2a : HasDerivAt (fun x : ℝ ↦ (Real.pi - x) / 8) (-(1 / 8 : ℝ)) t := by
    simpa [sub_eq_add_neg, neg_div] using ((hasDerivAt_id t).const_sub Real.pi).div_const 8
  have hcos2 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2))
  have hsin2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t (((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2))
  have h2 := h2a.mul hcos2
  have h3 := hsin2.const_mul (3 / 16 : ℝ)
  refine ((h1.add h2).add h3).congr_deriv ?_
  dsimp only [katoWDeriv]
  ring

private lemma katoW_eq_integral (t : ℝ) :
    katoW t = ∫ θ in (-Real.pi / 2 + t)..(Real.pi / 2), Real.cos θ ^ 2 * Real.cos (θ - t) ^ 2 := by
  have hid : ∀ θ : ℝ, Real.cos θ ^ 2 * Real.cos (θ - t) ^ 2 =
      (1 / 4 : ℝ) + (1 / 8 : ℝ) * Real.cos (2 * t) + (1 / 4 : ℝ) * Real.cos (2 * θ) +
        (1 / 4 : ℝ) * Real.cos (2 * (θ - t)) +
        (1 / 8 : ℝ) * Real.cos (4 * θ - 2 * t) := fun θ ↦ by
    have h1 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
      have := Real.cos_two_mul θ; rw [Real.cos_sq'] at this
      linarith [Real.sin_sq_add_cos_sq θ]
    have h2 : Real.cos (θ - t) ^ 2 = (1 + Real.cos (2 * (θ - t))) / 2 := by
      have := Real.cos_two_mul (θ - t); rw [Real.cos_sq'] at this
      linarith [Real.sin_sq_add_cos_sq (θ - t)]
    have h3 : Real.cos (2 * θ) * Real.cos (2 * (θ - t)) =
        (Real.cos (2 * t) + Real.cos (4 * θ - 2 * t)) / 2 := by
      have ha := Real.cos_add (2 * θ) (2 * (θ - t))
      have hs := Real.cos_sub (2 * θ) (2 * (θ - t))
      rw [show 2 * θ + 2 * (θ - t) = 4 * θ - 2 * t by ring] at ha
      rw [show 2 * θ - 2 * (θ - t) = 2 * t by ring] at hs
      linarith
    rw [h1, h2]; linarith
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ) + (1 / 8 : ℝ) * Real.cos (2 * t))
      volume (-Real.pi / 2 + t) (Real.pi / 2) := intervalIntegrable_const
  have hi_a : IntervalIntegrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.cos (2 * θ))
      volume (-Real.pi / 2 + t) (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hi_b : IntervalIntegrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.cos (2 * (θ - t)))
      volume (-Real.pi / 2 + t) (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hi_d : IntervalIntegrable (fun θ : ℝ ↦ (1 / 8 : ℝ) * Real.cos (4 * θ - 2 * t))
      volume (-Real.pi / 2 + t) (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [hid]
  rw [intervalIntegral.integral_add (hi_c.add hi_a |>.add hi_b) hi_d,
    intervalIntegral.integral_add (hi_c.add hi_a) hi_b,
    intervalIntegral.integral_add hi_c hi_a,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have ha_eq : ∫ θ in (-Real.pi / 2 + t)..(Real.pi / 2), Real.cos (2 * θ) =
      Real.sin (2 * t) / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi / 2 + t) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 2) (Real.cos (2 * θ)) θ := fun θ _ ↦ by
      simpa using (((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).div_const
        2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring,
      show 2 * (-Real.pi / 2 + t) = -(Real.pi - 2 * t) by ring,
      Real.sin_pi, Real.sin_neg, Real.sin_pi_sub]; ring
  have hb_eq : ∫ θ in (-Real.pi / 2 + t)..(Real.pi / 2), Real.cos (2 * (θ - t)) =
      Real.sin (2 * t) / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi / 2 + t) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ Real.sin (2 * (x - t)) / 2) (Real.cos (2 * (θ - t))) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (x - t)) 2 θ := by
          simpa using ((hasDerivAt_id θ).sub_const t).const_mul 2
        simpa using (((Real.hasDerivAt_sin (2 * (θ - t))).comp θ h1).div_const 2).congr_deriv
          (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show 2 * (Real.pi / 2 - t) = Real.pi - 2 * t by ring,
      show 2 * (-Real.pi / 2 + t - t) = -Real.pi by ring,
      Real.sin_pi_sub, Real.sin_neg, Real.sin_pi]; ring
  have hd_eq : ∫ θ in (-Real.pi / 2 + t)..(Real.pi / 2), Real.cos (4 * θ - 2 * t) =
      -(Real.sin (2 * t) / 2) := by
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi / 2 + t) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ Real.sin (4 * x - 2 * t) / 4) (Real.cos (4 * θ - 2 * t)) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x - 2 * t) 4 θ := by
          simpa using ((hasDerivAt_id θ).const_mul 4).sub_const (2 * t)
        simpa using (((Real.hasDerivAt_sin (4 * θ - 2 * t)).comp θ h1).div_const 4).congr_deriv
          (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show 4 * (Real.pi / 2) - 2 * t = 2 * Real.pi - 2 * t by ring,
      show 4 * (-Real.pi / 2 + t) - 2 * t = -(2 * Real.pi - 2 * t) by ring,
      Real.sin_neg, Real.sin_two_pi_sub]; ring
  rw [ha_eq, hb_eq, hd_eq]
  dsimp only [katoW]
  ring

private lemma katoW_nonneg {t : ℝ} (htpi : t ≤ Real.pi) : 0 ≤ katoW t := by
  rw [katoW_eq_integral t]
  refine intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ by positivity

private lemma katoW_le_cube {t : ℝ} (_ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    katoW t ≤ (Real.pi - t) ^ 3 / 3 := by
  rw [katoW_eq_integral t]
  have hpi2 : -Real.pi / 2 + t ≤ Real.pi / 2 := by linarith
  have hcos_le : ∀ θ ∈ Set.Icc (-Real.pi / 2 + t) (Real.pi / 2),
      Real.cos θ ^ 2 * Real.cos (θ - t) ^ 2 ≤ (Real.pi / 2 - θ) ^ 2 := by
    intro θ hθ
    have hcos_eq : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
    have hsin_abs : |Real.sin (Real.pi / 2 - θ)| ≤ Real.pi / 2 - θ := by
      have h1 : |Real.sin (Real.pi / 2 - θ)| ≤ |Real.pi / 2 - θ| := Real.abs_sin_le_abs
      rw [abs_of_nonneg (a := Real.pi / 2 - θ) (by linarith [hθ.2])] at h1
      exact h1
    have hsq1 : Real.cos θ ^ 2 ≤ (Real.pi / 2 - θ) ^ 2 := by
      rw [hcos_eq, ← sq_abs (Real.sin (Real.pi / 2 - θ))]
      nlinarith [abs_nonneg (Real.sin (Real.pi / 2 - θ))]
    have hsq2 : Real.cos (θ - t) ^ 2 ≤ 1 := by
      nlinarith [Real.cos_le_one (θ - t), Real.neg_one_le_cos (θ - t)]
    exact (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)).trans (by simpa using hsq1)
  have hmono := intervalIntegral.integral_mono_on hpi2
    (Continuous.intervalIntegrable (by fun_prop) (μ := volume) (-Real.pi / 2 + t) (Real.pi / 2))
    (Continuous.intervalIntegrable (by fun_prop) (μ := volume) (-Real.pi / 2 + t) (Real.pi / 2))
    hcos_le
  have hint_sq : ∫ θ in (-Real.pi / 2 + t)..(Real.pi / 2), (Real.pi / 2 - θ) ^ 2 =
      (Real.pi - t) ^ 3 / 3 := by
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi / 2 + t) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ -((Real.pi / 2 - x) ^ 3 / 3)) ((Real.pi / 2 - θ) ^ 2) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - x) (-1) θ := by
          simpa using (hasDerivAt_id θ).const_sub (Real.pi / 2)
        have h2 := ((h1.pow 3).div_const 3).neg
        refine h2.congr_deriv ?_
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ (Real.pi / 2 - θ) ^ 2).intervalIntegrable _ _)]
    have hdiff : Real.pi / 2 - (-Real.pi / 2 + t) = Real.pi - t := by ring
    rw [sub_self, zero_pow (by norm_num), zero_div, neg_zero, zero_sub, neg_neg, hdiff]
  exact hmono.trans_eq hint_sq

private lemma katoW_mul_logSincSecondDeriv_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 ≤ katoW t * logSincSecondDeriv t :=
  mul_nonneg (katoW_nonneg ht.2.le)
    (logSincSecondDeriv_nonneg ⟨(neg_lt_zero.2 Real.pi_pos).trans ht.1, ht.2⟩)

private lemma measurable_logSincSecondDeriv : Measurable logSincSecondDeriv := by
  have hlog_eq : logSincSecondDeriv = fun x : ℝ ↦
      if x = 0 then (1 / 3 : ℝ) else (Real.sin x)⁻¹ ^ 2 - x⁻¹ ^ 2 :=
    funext logSincSecondDeriv_def
  rw [hlog_eq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Real.continuous_sin.measurable.inv.pow_const 2).sub (measurable_id.inv.pow_const 2))

private lemma inner_evenCosBasis_zero_katoTeven_eq_katoW :
    (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re =
      (4 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) Real.pi, katoW t * logSincSecondDeriv t := by
  have he0_eq : ⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ =
      ⟪(evenCosBasis 0 : Lp ℂ 2 muI), katoT (evenCosBasis 0 : Lp ℂ 2 muI)⟫_ℂ := by
    change ⟪(evenCosBasis 0 : Lp ℂ 2 muI), (katoTeven (evenCosBasis 0) : Lp ℂ 2 muI)⟫_ℂ = _
    rw [katoTeven_apply]
  have hprod : ⟪(evenCosBasis 0 : Lp ℂ 2 muI), katoT (evenCosBasis 0 : Lp ℂ 2 muI)⟫_ℂ =
      (((2 / Real.pi) * ∫ p : ℝ × ℝ,
        Real.cos p.1 ^ 2 * Real.cos p.2 ^ 2 * logSincSecondDeriv (p.1 - p.2)
          ∂(muI.prod muI) : ℝ) : ℂ) := by
    rw [inner_katoT_right]
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI),
        ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) p.1 = evenCosBasisFun 0 p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (coeFn_evenCosBasis 0)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI),
        ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) p.2 = evenCosBasisFun 0 p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (coeFn_evenCosBasis 0)
    have hae : (fun p : ℝ × ℝ ↦
        starRingEnd ℂ (((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) p.1) *
          (katoTKernel p.1 p.2 : ℂ) *
          ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) p.2) =ᵐ[muI.prod muI]
        fun p : ℝ × ℝ ↦ (((2 / Real.pi) *
          (Real.cos p.1 ^ 2 * Real.cos p.2 ^ 2 * logSincSecondDeriv (p.1 - p.2)) : ℝ) : ℂ) := by
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2, evenCosBasisFun_def, evenCosBasisFun_def, katoTKernel_def]
      simp only [mul_zero, zero_add, Nat.cast_one, one_mul, Complex.conj_ofReal]
      have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
        Real.mul_self_sqrt (by positivity)
      simp only [Complex.ofReal_mul]
      calc (Real.sqrt (2 / Real.pi) : ℂ) * (Real.cos p.1 : ℂ) *
            ((Real.cos p.1 : ℂ) * (Real.cos p.2 : ℂ) * (logSincSecondDeriv (p.1 - p.2) : ℂ)) *
            ((Real.sqrt (2 / Real.pi) : ℂ) * (Real.cos p.2 : ℂ))
          = ((Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
              ((Real.cos p.1 : ℂ) ^ 2 * (Real.cos p.2 : ℂ) ^ 2 *
                (logSincSecondDeriv (p.1 - p.2) : ℂ)) := by
            simp only [Complex.ofReal_mul]; ring
        _ = ((2 / Real.pi : ℝ) : ℂ) *
              ((Real.cos p.1 : ℂ) ^ 2 * (Real.cos p.2 : ℂ) ^ 2 *
                (logSincSecondDeriv (p.1 - p.2) : ℂ)) := by rw [hsq]
        _ = ((2 / Real.pi : ℝ) : ℂ) *
              (((Real.cos p.1 ^ 2 : ℝ) : ℂ) * ((Real.cos p.2 ^ 2 : ℝ) : ℂ) *
                (logSincSecondDeriv (p.1 - p.2) : ℂ)) := by
            simp only [Complex.ofReal_pow]
    rw [integral_congr_ae hae, integral_complex_ofReal, integral_const_mul]
  rw [he0_eq, hprod, Complex.ofReal_re]
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.cos p.1 ^ 2 * Real.cos p.2 ^ 2 * logSincSecondDeriv (p.1 - p.2)
  have hF_bd : ∃ C : ℝ, ∀ θ ∈ katoI, ∀ φ ∈ katoI, |F (θ, φ)| ≤ C := by
    obtain ⟨C, _, hC⟩ := exists_bound_katoTKernel
    refine ⟨C, fun θ hθ φ hφ ↦ ?_⟩
    dsimp only [F]
    have hker : |F (θ, φ)| ≤ |katoTKernel θ φ| := by
      rw [katoTKernel_def, abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |Real.cos θ ^ 2| ≤ |Real.cos θ| := by
        rw [abs_pow, sq]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : |Real.cos φ ^ 2| ≤ |Real.cos φ| := by
        rw [abs_pow, sq]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    exact hker.trans (hC θ hθ φ hφ)
  have hF_meas : Measurable F :=
    (((Real.continuous_cos.measurable.pow_const 2).comp measurable_fst).mul
      ((Real.continuous_cos.measurable.pow_const 2).comp measurable_snd)).mul
      (measurable_logSincSecondDeriv.comp (measurable_fst.sub measurable_snd))
  have hF_int : Integrable F (muI.prod muI) := by
    obtain ⟨C, hC⟩ := hF_bd
    have : IsFiniteMeasure (muI.prod muI) := inferInstance
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.1 ∈ katoI :=
      Measure.quasiMeasurePreserving_fst.ae (muI_def ▸ ae_restrict_mem measurableSet_katoI)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.2 ∈ katoI :=
      Measure.quasiMeasurePreserving_snd.ae (muI_def ▸ ae_restrict_mem measurableSet_katoI)
    filter_upwards [hp1, hp2] with p h1 h2
    exact hC p.1 h1 p.2 h2
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hsplit_symm : ∫ p : ℝ × ℝ, F p ∂(muI.prod muI) =
      2 * ∫ p in S₁, F p ∂(muI.prod muI) := by
    let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
    let S₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
    have hS₀ : MeasurableSet S₀ := (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag_null : (muI.prod muI) S₀ = 0 := by
      rw [Measure.prod_apply hS₀]
      have hsec : ∀ θ : ℝ, volume {φ : ℝ | θ = φ} = 0 := fun θ ↦ by
        have : {φ : ℝ | θ = φ} = {θ} := by ext φ; simp [eq_comm]
        rw [this, Real.volume_singleton]
      have hmu_sec : ∀ θ : ℝ, muI (Prod.mk θ ⁻¹' S₀) = 0 := fun θ ↦ by
        change muI {φ : ℝ | θ = φ} = 0
        rw [muI_def]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hsec θ)) (by simp)
      simp_rw [hmu_sec]
      exact lintegral_zero
    have h_univ : S₁ ∪ S₂ ∪ S₀ = Set.univ := by
      ext ⟨θ, φ⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂, S₀]
      rcases lt_trichotomy φ θ with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    have h_ae_union : (muI.prod muI) ((S₁ ∪ S₂)ᶜ) = 0 := by
      have hsub : (S₁ ∪ S₂)ᶜ ⊆ S₀ := fun ⟨θ, φ⟩ hp ↦ by
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, S₁, S₂] at hp
        push Not at hp
        exact le_antisymm hp.1 hp.2
      exact measure_mono_null hsub hdiag_null
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun ⟨θ, φ⟩ h1 h2 ↦
      lt_asymm (show φ < θ from h1) (show θ < φ from h2)
    have hadd : ∫ p : ℝ × ℝ, F p ∂(muI.prod muI) =
        ∫ p in S₁, F p ∂(muI.prod muI) + ∫ p in S₂, F p ∂(muI.prod muI) := by
      have hsum := setIntegral_union hdisj hS₂
        (hF_int.integrableOn.mono_set (Set.subset_univ _))
        (hF_int.integrableOn.mono_set (Set.subset_univ _))
      have huniv : ∫ p in S₁ ∪ S₂, F p ∂(muI.prod muI) = ∫ p, F p ∂(muI.prod muI) := by
        symm
        rw [← setIntegral_univ]
        refine setIntegral_congr_set ?_
        have h_ae : ∀ᵐ a ∂(muI.prod muI), a ∈ S₁ ∪ S₂ := ae_iff.2 h_ae_union
        exact h_ae.mono fun a ha ↦ ⟨fun _ ↦ ha, fun _ ↦ Set.mem_univ a⟩
      rw [← hsum, huniv]
    have hswap_S2 : ∫ p in S₂, F p ∂(muI.prod muI) = ∫ p in S₁, F p ∂(muI.prod muI) := by
      have hmp : MeasurePreserving Prod.swap (muI.prod muI) (muI.prod muI) :=
        Measure.measurePreserving_swap
      have hpre : Prod.swap ⁻¹' S₁ = S₂ := by ext ⟨θ, φ⟩; rfl
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.prodComm).measurableEmbedding F S₁
      rw [hpre] at h1
      rw [← h1]
      refine setIntegral_congr_fun hS₂ fun p _ ↦ ?_
      dsimp only [F, Prod.swap]
      rw [← logSincSecondDeriv_neg (p.1 - p.2), neg_sub]
      ring
    change ∫ p : ℝ × ℝ, F p ∂(muI.prod muI) = 2 * ∫ p in S₁, F p ∂(muI.prod muI)
    rw [hadd, hswap_S2]; ring
  let G : ℝ × ℝ → ℝ := fun q ↦
    if q.1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧ q.2 ∈ Set.Ioo (-Real.pi / 2 + q.1) (Real.pi / 2)
    then Real.cos q.2 ^ 2 * Real.cos (q.2 - q.1) ^ 2 * logSincSecondDeriv q.1 else 0
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1 - p.2, p.1)
      invFun := fun q ↦ (q.2, q.2 - q.1)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨t, θ⟩ ↦ by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_fst
      measurable_invFun := measurable_snd.prodMk (measurable_snd.sub measurable_fst) }
  have hmp_shear : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    let f1 : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - p.2, p.2)
    let f2 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.1 + q.2)
    have hm1 : Measurable f1 := (measurable_fst.sub measurable_snd).prodMk measurable_snd
    have hm2 : Measurable f2 := measurable_fst.prodMk (measurable_fst.add measurable_snd)
    have hmp1 : MeasurePreserving f1 (volume.prod volume) (volume.prod volume) := by
      refine ⟨hm1, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply hm1 hs,
        ← one_mul ((volume.prod volume) (f1 ⁻¹' s)),
        ← lintegral_indicator_const (hs.preimage hm1),
        ← one_mul ((volume.prod volume) s),
        ← lintegral_indicator_const hs,
        lintegral_prod_symm _ (measurable_const.indicator (hs.preimage hm1)).aemeasurable,
        lintegral_prod_symm _ (measurable_const.indicator hs).aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      simp only [f1]
      exact lintegral_sub_right_eq_self (fun x ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) y
    have hmp2 : MeasurePreserving f2 (volume.prod volume) (volume.prod volume) := by
      refine ⟨hm2, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply hm2 hs,
        ← one_mul ((volume.prod volume) (f2 ⁻¹' s)),
        ← lintegral_indicator_const (hs.preimage hm2),
        ← one_mul ((volume.prod volume) s),
        ← lintegral_indicator_const hs,
        lintegral_prod _ (measurable_const.indicator (hs.preimage hm2)).aemeasurable,
        lintegral_prod _ (measurable_const.indicator hs).aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      simp only [f2]
      exact lintegral_add_left_eq_self (fun y ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, y)) u
    have hcomp : f2 ∘ f1 = e := by ext ⟨x, y⟩ <;> simp [f1, f2, e]
    simpa [hcomp] using hmp2.comp hmp1
  have himg_eq : (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1)) ⁻¹'
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
        q.2 ∈ Set.Ioo (-Real.pi / 2 + q.1) (Real.pi / 2)} =
      {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} := by
    ext ⟨θ, φ⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, mem_katoI_iff]
    constructor
    · rintro ⟨⟨ht0, htpi⟩, ⟨hlo, hhi⟩⟩
      refine ⟨⟨by linarith, hhi⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hθ1, hθ2⟩, ⟨hφ1, hφ2⟩, hlt⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hθ2⟩⟩
  have hLHS_vol : ∫ p in S₁, F p ∂(muI.prod muI) =
      ∫ p in {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1}, F p ∂(volume.prod volume) := by
    have hS1_m : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
    have hdom_m : MeasurableSet {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} :=
      (measurableSet_katoI.preimage measurable_fst).inter
        ((measurableSet_katoI.preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    rw [muI_def, Measure.prod_restrict, ← integral_indicator hS1_m,
      ← integral_indicator (measurableSet_katoI.prod measurableSet_katoI),
      ← integral_indicator hdom_m]
    congr 1; ext ⟨θ, φ⟩
    by_cases h : θ ∈ katoI ∧ φ ∈ katoI ∧ φ < θ
    · have h1 : (θ, φ) ∈ S₁ := h.2.2
      have h2 : (θ, φ) ∈ katoI ×ˢ katoI := ⟨h.1, h.2.1⟩
      have h3 : (θ, φ) ∈ {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} := h
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h3]
    · have h3 : (θ, φ) ∉ {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} := h
      rw [Set.indicator_of_notMem h3]
      by_cases h2 : (θ, φ) ∈ katoI ×ˢ katoI
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem (fun h1 ↦ h ⟨h2.1, h2.2, h1⟩)]
      · rw [Set.indicator_of_notMem h2]
  let Tset : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    q.2 ∈ Set.Ioo (-Real.pi / 2 + q.1) (Real.pi / 2)}
  have hTset_meas : MeasurableSet Tset :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt (measurable_const.add measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  let Fq : ℝ × ℝ → ℝ := fun q ↦
    Real.cos q.2 ^ 2 * Real.cos (q.2 - q.1) ^ 2 * logSincSecondDeriv q.1
  have hshear_int :
      ∫ p in {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1}, F p ∂(volume.prod volume) =
      ∫ q in Tset, Fq q ∂(volume.prod volume) := by
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have hpre := hmp_shear.setIntegral_preimage_emb hemb Fq Tset
    have hpre_set : e ⁻¹' Tset = {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} := himg_eq
    rw [hpre_set] at hpre
    rw [← hpre]
    have hmeas_dom : MeasurableSet {p : ℝ × ℝ | p.1 ∈ katoI ∧ p.2 ∈ katoI ∧ p.2 < p.1} :=
      (measurableSet_katoI.preimage measurable_fst).inter
        ((measurableSet_katoI.preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    refine setIntegral_congr_fun hmeas_dom fun ⟨θ, φ⟩ _ ↦ ?_
    dsimp only [F, Fq, e]; simp
  have hFq_int : IntegrableOn Fq Tset (volume.prod volume) := by
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have hS1_m : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
    have hF_S1 : IntegrableOn F S₁ (muI.prod muI) := hF_int.integrableOn
    rw [IntegrableOn, muI_def, Measure.prod_restrict, Measure.restrict_restrict hS1_m] at hF_S1
    have hset_eq : e ⁻¹' Tset = S₁ ∩ (katoI ×ˢ katoI) :=
      himg_eq.trans (by ext ⟨θ, φ⟩; simp [S₁]; tauto)
    have hmap : Measure.map e ((volume.prod volume).restrict (e ⁻¹' Tset)) =
        (volume.prod volume).restrict Tset :=
      (hmp_shear.restrict_preimage_emb hemb Tset).map_eq
    have hFq_m : Measurable Fq :=
      (((Real.continuous_cos.measurable.pow_const 2).comp measurable_snd).mul
        ((Real.continuous_cos.measurable.pow_const 2).comp
          (measurable_snd.sub measurable_fst))).mul
        (measurable_logSincSecondDeriv.comp measurable_fst)
    rw [IntegrableOn, ← hmap, integrable_map_measure hFq_m.aestronglyMeasurable
      hemb.measurable.aemeasurable, hset_eq]
    exact hF_S1.congr (Filter.Eventually.of_forall fun ⟨θ, φ⟩ ↦ by
      dsimp only [Function.comp_apply, Fq, e, F]; simp)
  have hTset_ind : ∀ q : ℝ × ℝ,
      Tset.indicator Fq q =
        (Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun t ↦ (Set.Ioo (-Real.pi / 2 + t) (Real.pi / 2)).indicator
            (fun θ ↦ Real.cos θ ^ 2 * Real.cos (θ - t) ^ 2 * logSincSecondDeriv t) q.2) q.1 := by
    intro ⟨t, θ⟩
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases hθ : θ ∈ Set.Ioo (-Real.pi / 2 + t) (Real.pi / 2)
      · have ht' : 0 < t ∧ t < Real.pi := ht
        have hθ' : -Real.pi / 2 + t < θ ∧ θ < Real.pi / 2 := hθ
        simp [Tset, Fq, ht, ht', hθ', Set.indicator_apply]
      · have ht' : 0 < t ∧ t < Real.pi := ht
        have hθ' : ¬ (-Real.pi / 2 + t < θ ∧ θ < Real.pi / 2) := hθ
        simp [Tset, Fq, ht, ht', hθ', Set.indicator_apply]
    · have ht' : ¬ (0 < t ∧ t < Real.pi) := ht
      simp [Tset, Fq, ht, ht', Set.indicator_apply]
  have h_tonelli : ∫ q in Tset, Fq q ∂(volume.prod volume) =
      ∫ t in Set.Ioo (0 : ℝ) Real.pi, katoW t * logSincSecondDeriv t := by
    rw [← integral_indicator hTset_meas]
    have hind_int : Integrable (Tset.indicator Fq) (volume.prod volume) :=
      (integrable_indicator_iff hTset_meas).2 hFq_int
    rw [integral_prod _ hind_int]
    have hsec : (fun t : ℝ ↦ ∫ θ : ℝ, Tset.indicator Fq (t, θ)) =
        (Set.Ioo (0 : ℝ) Real.pi).indicator (fun t ↦ katoW t * logSincSecondDeriv t) := by
      ext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) Real.pi
      · simp only [Set.indicator_of_mem ht]
        have h_eq : (fun θ : ℝ ↦ Tset.indicator Fq (t, θ)) =
            (Set.Ioo (-Real.pi / 2 + t) (Real.pi / 2)).indicator
              (fun θ ↦ Real.cos θ ^ 2 * Real.cos (θ - t) ^ 2 * logSincSecondDeriv t) := by
          ext θ; exact (hTset_ind (t, θ)).trans (by simp [ht])
        rw [h_eq, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [ht.2]),
          intervalIntegral.integral_mul_const, ← katoW_eq_integral t]
      · simp only [Set.indicator_of_notMem ht]
        have h_eq : (fun θ : ℝ ↦ Tset.indicator Fq (t, θ)) = fun _ ↦ 0 := by
          ext θ; exact (hTset_ind (t, θ)).trans (by simp [ht])
        rw [h_eq, integral_zero]
    rw [hsec, integral_indicator measurableSet_Ioo]
  rw [hsplit_symm, hLHS_vol, hshear_int, h_tonelli]
  ring

private lemma tendsto_katoW_mul_logSincDeriv_pi :
    Filter.Tendsto (fun b : ℝ ↦ katoW b * logSincDeriv b) (𝓝[<] Real.pi) (𝓝 0) := by
  have h_eq : (fun b : ℝ ↦ katoW b * logSincDeriv b) =ᶠ[𝓝[<] Real.pi]
      fun b : ℝ ↦ katoW b / b - (katoW b / Real.sin b) * Real.cos b := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
    rw [logSincDeriv_of_ne_zero hb.1.ne', Real.tan_eq_sin_div_cos, inv_div]
    ring
  have ht1 : Filter.Tendsto (fun b : ℝ ↦ katoW b / b) (𝓝[<] Real.pi) (𝓝 0) := by
    have hcont : ContinuousAt (fun b : ℝ ↦ katoW b / b) Real.pi := by
      have hk_cont : Continuous katoW := by unfold katoW; fun_prop
      exact hk_cont.continuousAt.div continuousAt_id Real.pi_ne_zero
    have hpi0 : katoW Real.pi / Real.pi = 0 := by
      simp [katoW, Real.sin_two_mul, Real.sin_pi]
    simpa [hpi0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (fun b : ℝ ↦ (katoW b / Real.sin b) * Real.cos b)
      (𝓝[<] Real.pi) (𝓝 0) := by
    have hnorm : ∀ᶠ b in 𝓝[<] Real.pi, ‖katoW b / Real.sin b‖ ≤ (Real.pi - b) ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)] with b hb
      have hb0 : 0 < b := lt_trans (half_pos Real.pi_pos) hb.1
      have hsin_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hb.2
      have hsin_ge : (2 / Real.pi) * (Real.pi - b) ≤ Real.sin b := by
        have h1 : (2 / Real.pi) * (Real.pi - b) ≤ Real.sin (Real.pi - b) := by
          refine Real.mul_le_sin (by linarith [hb.2]) ?_
          linarith [hb.1]
        simpa [Real.sin_pi_sub] using h1
      have hsin_ge' : (Real.pi - b) / 3 ≤ Real.sin b := by
        have hpi3 : Real.pi < 6 := by linarith [Real.pi_lt_d2]
        have h23 : (1 / 3 : ℝ) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        nlinarith [sub_pos.2 hb.2]
      have hW_nn : 0 ≤ katoW b := katoW_nonneg hb.2.le
      have hW_le : katoW b ≤ (Real.pi - b) ^ 3 / 3 := katoW_le_cube hb0.le hb.2.le
      rw [Real.norm_of_nonneg (div_nonneg hW_nn hsin_pos.le), div_le_iff₀ hsin_pos]
      calc katoW b ≤ (Real.pi - b) ^ 3 / 3 := hW_le
        _ = (Real.pi - b) ^ 2 * ((Real.pi - b) / 3) := by ring
        _ ≤ (Real.pi - b) ^ 2 * Real.sin b := mul_le_mul_of_nonneg_left hsin_ge' (sq_nonneg _)
    have hzero : Filter.Tendsto (fun b : ℝ ↦ (Real.pi - b) ^ 2) (𝓝[<] Real.pi) (𝓝 0) := by
      have hc : Continuous (fun b : ℝ ↦ (Real.pi - b) ^ 2) := by fun_prop
      simpa using (hc.tendsto Real.pi).mono_left nhdsWithin_le_nhds
    have hq : Filter.Tendsto (fun b : ℝ ↦ katoW b / Real.sin b) (𝓝[<] Real.pi) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
          (.of_forall fun _ ↦ norm_nonneg _) hnorm)
    have hcos : Filter.Tendsto Real.cos (𝓝[<] Real.pi) (𝓝 (Real.cos Real.pi)) :=
      Real.continuous_cos.tendsto Real.pi |>.mono_left nhdsWithin_le_nhds
    simpa using hq.mul hcos
  simpa using (ht1.sub ht2).congr' h_eq.symm

private lemma integral_katoW_mul_logSincSecondDeriv :
    (4 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) Real.pi, katoW t * logSincSecondDeriv t =
      sinIntegral (2 * Real.pi) + cosIntegralEin (2 * Real.pi) / Real.pi - Real.pi / 2 := by
  let bSeq : ℕ → ℝ := fun n ↦ Real.pi * (1 - ((n : ℝ) + 2)⁻¹)
  have hb_mem (n : ℕ) : bSeq n ∈ Set.Ioo (0 : ℝ) Real.pi := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
    have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨mul_pos Real.pi_pos (sub_pos.2 hinv_lt),
      mul_lt_of_lt_one_right Real.pi_pos (sub_lt_self 1 hinv_pos)⟩
  have hb_mono : Monotone bSeq := by
    intro m n hmn
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ := inv_anti₀ hm hle
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) Real.pi_pos.le
  have hb_tend_lt : Filter.Tendsto bSeq Filter.atTop (𝓝[<] Real.pi) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hb_mem n).2⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul Real.pi
  have hS_iUnion : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (bSeq n)) = Set.Ioo (0 : ℝ) Real.pi := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, ht0, htb⟩; exact ⟨ht0, htb.trans_lt (hb_mem n).2⟩
    · rintro ⟨ht0, htpi⟩
      obtain ⟨n, hn⟩ :=
        ((tendsto_order.1 (hb_tend_lt.mono_right nhdsWithin_le_nhds)).1 t htpi).exists
      exact ⟨n, ht0, hn.le⟩
  have hint_b (n : ℕ) :
      ∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t =
        katoW (bSeq n) * logSincDeriv (bSeq n) -
          ∫ t in (0 : ℝ)..(bSeq n), katoWDeriv t * logSincDeriv t := by
    have hW_d : ∀ t ∈ Set.uIcc (0 : ℝ) (bSeq n), HasDerivAt katoW (katoWDeriv t) t :=
      fun t _ ↦ hasDerivAt_katoW t
    have hF_d : ∀ t ∈ Set.uIcc (0 : ℝ) (bSeq n),
        HasDerivAt logSincDeriv (logSincSecondDeriv t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (hb_mem n).1.le] at ht
      exact hasDerivAt_logSincDeriv
        ⟨(neg_lt_zero.2 Real.pi_pos).trans_le ht.1, ht.2.trans_lt (hb_mem n).2⟩
    have hsub : Set.Icc (0 : ℝ) (bSeq n) ⊆ Set.Ioo (-Real.pi) Real.pi := fun t ht ↦
      ⟨(neg_lt_zero.2 Real.pi_pos).trans_le ht.1, ht.2.trans_lt (hb_mem n).2⟩
    have hW'_int : IntervalIntegrable katoWDeriv volume 0 (bSeq n) :=
      (by unfold katoWDeriv; fun_prop : Continuous katoWDeriv).intervalIntegrable _ _
    have hF''_int : IntervalIntegrable logSincSecondDeriv volume 0 (bSeq n) :=
      (continuousOn_logSincSecondDeriv.mono hsub).intervalIntegrable_of_Icc (hb_mem n).1.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hW_d hF_d hW'_int hF''_int
    simpa [logSincDeriv_zero] using hibp
  let G : ℝ → ℝ := fun t ↦
    ((Real.pi - t) * (2 * Real.sinc (2 * t)) +
        2 * Real.sin t * Real.sinc t -
        (2 * (Real.pi - t) * Real.cos t ^ 2 + 2 * Real.sin t * Real.cos t)) / 4
  have hG_cont : Continuous G := by
    unfold G
    fun_prop
  have hG_eq : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
      -(katoWDeriv t * logSincDeriv t) = G t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have hcos2 : 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 := by
      have := Real.cos_two_mul t; rw [Real.cos_sq'] at this; linarith [Real.sin_sq_add_cos_sq t]
    have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    rw [logSincDeriv_of_ne_zero ht0, Real.tan_eq_sin_div_cos, inv_div]
    dsimp only [katoWDeriv, G]
    rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero ht0), Real.sinc_of_ne_zero ht0]
    field_simp [ht0, hsin_ne]
    rw [show t * 2 = 2 * t by ring, hsin2]
    have hc2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by linarith
    rw [hc2]
    ring
  have hG_int : ∫ t in (0 : ℝ)..Real.pi, G t =
      (Real.pi / 4) * (sinIntegral (2 * Real.pi) + cosIntegralEin (2 * Real.pi) / Real.pi -
        Real.pi / 2) := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Real.pi - t) * (2 * Real.sinc (2 * t)))
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.sin t * Real.sinc t)
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi3 : IntervalIntegrable
        (fun t : ℝ ↦ 2 * (Real.pi - t) * Real.cos t ^ 2 + 2 * Real.sin t * Real.cos t)
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    have hid_G : G = fun t : ℝ ↦
        ((Real.pi - t) * (2 * Real.sinc (2 * t)) + 2 * Real.sin t * Real.sinc t -
          (2 * (Real.pi - t) * Real.cos t ^ 2 + 2 * Real.sin t * Real.cos t)) / 4 := rfl
    rw [hid_G]
    simp_rw [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    have h_part1 : ∫ t in (0 : ℝ)..Real.pi, (Real.pi - t) * (2 * Real.sinc (2 * t)) =
        Real.pi * sinIntegral (2 * Real.pi) - (1 / 2 : ℝ) * (1 - Real.cos (2 * Real.pi)) := by
      have h_eq : (fun t : ℝ ↦ (Real.pi - t) * (2 * Real.sinc (2 * t))) =
          fun t ↦ 2 * Real.pi * Real.sinc (2 * t) - Real.sin (2 * t) := by
        ext t
        by_cases ht0 : t = 0
        · simp [ht0, mul_comm]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero ht0)]
          field_simp [ht0]
      rw [h_eq, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left Real.sinc two_ne_zero
        (a := 0) (b := Real.pi)
      rw [mul_zero, smul_eq_mul] at hcomp
      have hsi2 : ∫ t in (0 : ℝ)..Real.pi, Real.sinc (2 * t) = sinIntegral (2 * Real.pi) / 2 := by
        rw [sinIntegral_def, hcomp]; ring
      have hsin2 : ∫ t in (0 : ℝ)..Real.pi, Real.sin (2 * t) = 0 := by
        have h := intervalIntegral.integral_comp_mul_left Real.sin two_ne_zero
          (a := 0) (b := Real.pi)
        rw [mul_zero, smul_eq_mul, integral_sin, Real.cos_zero, Real.cos_two_mul,
          Real.cos_pi] at h
        linarith
      rw [hsi2, hsin2, Real.cos_two_mul, Real.cos_pi]; ring
    have h_part2 : ∫ t in (0 : ℝ)..Real.pi, 2 * Real.sin t * Real.sinc t =
        cosIntegralEin (2 * Real.pi) := by
      rw [cosIntegralEin_def]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.sin (u / 2) * Real.sinc (u / 2)) two_ne_zero (a := 0) (b := Real.pi)
      simp only [mul_zero, smul_eq_mul] at hcomp
      have hcongr : ∫ x in (0 : ℝ)..Real.pi, Real.sin (2 * x / 2) * Real.sinc (2 * x / 2) =
          ∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.sinc t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [mul_div_cancel_left₀ _ two_ne_zero]
      rw [hcongr] at hcomp
      calc ∫ t in (0 : ℝ)..Real.pi, 2 * Real.sin t * Real.sinc t
          = 2 * ∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.sinc t := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun t _ ↦ by ring
        _ = ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (t / 2) * Real.sinc (t / 2) := by
              linarith
    have h_part3 : ∫ t in (0 : ℝ)..Real.pi,
        (2 * (Real.pi - t) * Real.cos t ^ 2 + 2 * Real.sin t * Real.cos t) =
        Real.pi ^ 2 / 2 := by
      have hid_antid : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x : ℝ ↦ -((Real.pi - x) ^ 2 / 2) +
              (Real.pi - x) * Real.sin x * Real.cos x + (3 / 2 : ℝ) * Real.sin x ^ 2)
            (2 * (Real.pi - t) * Real.cos t ^ 2 + 2 * Real.sin t * Real.cos t) t := by
        intro t _
        have hsub : HasDerivAt (fun x : ℝ ↦ Real.pi - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub Real.pi
        have hd1 : HasDerivAt (fun x : ℝ ↦ -((Real.pi - x) ^ 2 / 2)) (Real.pi - t) t := by
          have h := ((hsub.pow 2).div_const 2).neg
          refine h.congr_deriv ?_; ring
        have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.pi - x) * Real.sin x * Real.cos x)
            ((-1) * Real.sin t * Real.cos t +
              (Real.pi - t) * (Real.cos t * Real.cos t - Real.sin t * Real.sin t)) t := by
          have hA := hsub.mul (Real.hasDerivAt_sin t)
          have hB := hA.mul (Real.hasDerivAt_cos t)
          refine hB.congr_deriv ?_
          simp only [Pi.mul_apply]; ring
        have hd3 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * Real.sin x ^ 2)
            (3 * Real.sin t * Real.cos t) t := by
          have h := ((Real.hasDerivAt_sin t).pow 2).const_mul (3 / 2 : ℝ)
          refine h.congr_deriv ?_; ring
        refine ((hd1.add hd2).add hd3).congr_deriv ?_
        have hpyth : Real.sin t * Real.sin t + Real.cos t * Real.cos t = 1 := by
          linear_combination Real.sin_sq_add_cos_sq t
        simp only [sq]
        linear_combination -(Real.pi - t) * hpyth
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hid_antid
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [sub_self, zero_pow two_ne_zero, zero_div, neg_zero, zero_mul, Real.sin_pi,
        mul_zero, zero_add, Real.sin_zero, Real.cos_zero]
      ring
    rw [h_part1, h_part2, h_part3]
    have hcos2pi : Real.cos (2 * Real.pi) = 1 := by
      simp only [Real.cos_two_mul, Real.cos_pi]; norm_num
    rw [hcos2pi]
    field_simp [Real.pi_ne_zero]
    ring
  have hint_b_eq (n : ℕ) :
      ∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t =
        katoW (bSeq n) * logSincDeriv (bSeq n) + ∫ t in (0 : ℝ)..(bSeq n), G t := by
    rw [hint_b n, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 (bSeq n) →
        -(katoWDeriv t * logSincDeriv t) = G t := by
      filter_upwards with t ht
      rw [Set.uIoc_of_le (hb_mem n).1.le] at ht
      exact hG_eq t ⟨ht.1, ht.2.trans_lt (hb_mem n).2⟩
    exact h_ae
  have hG_tend : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(bSeq n), G t) Filter.atTop
      (𝓝 (∫ t in (0 : ℝ)..Real.pi, G t)) := by
    have hcont_prim : Continuous fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, G t :=
      intervalIntegral.continuous_primitive (fun a b ↦ hG_cont.intervalIntegrable a b) 0
    exact (hcont_prim.tendsto Real.pi).comp (hb_tend_lt.mono_right nhdsWithin_le_nhds)
  have hW_tend : Filter.Tendsto (fun n : ℕ ↦ katoW (bSeq n) * logSincDeriv (bSeq n)) Filter.atTop
      (𝓝 0) := tendsto_katoW_mul_logSincDeriv_pi.comp hb_tend_lt
  have hLHS_tend :
      Filter.Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t)
        Filter.atTop (𝓝 (∫ t in (0 : ℝ)..Real.pi, G t)) := by
    simp_rw [hint_b_eq]
    simpa using hW_tend.add hG_tend
  have hkW_m : Measurable katoW := (by unfold katoW; fun_prop : Continuous katoW).measurable
  have h_enn : ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (katoW t * logSincSecondDeriv t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..Real.pi, G t) := by
    have h_set_eq (n : ℕ) :
        ∫⁻ t in Set.Ioc (0 : ℝ) (bSeq n), ENNReal.ofReal (katoW t * logSincSecondDeriv t) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t) := by
      have hsub : Set.Icc (0 : ℝ) (bSeq n) ⊆ Set.Ioo (-Real.pi) Real.pi := fun t ht ↦
        ⟨(neg_lt_zero.2 Real.pi_pos).trans_le ht.1, ht.2.trans_lt (hb_mem n).2⟩
      have hi : IntegrableOn (fun t ↦ katoW t * logSincSecondDeriv t)
          (Set.Ioc 0 (bSeq n)) volume := by
        have hii : IntervalIntegrable (fun t ↦ katoW t * logSincSecondDeriv t) volume 0 (bSeq n) :=
          ((by unfold katoW; fun_prop : Continuous katoW).continuousOn.mul
            (continuousOn_logSincSecondDeriv.mono hsub)).intervalIntegrable_of_Icc (hb_mem n).1.le
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_mem n).1.le).1 hii
      have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (bSeq n))),
          0 ≤ katoW t * logSincSecondDeriv t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact katoW_mul_logSincSecondDeriv_nonneg ⟨ht.1, ht.2.trans_lt (hb_mem n).2⟩
      rw [intervalIntegral.integral_of_le (hb_mem n).1.le,
        ofReal_integral_eq_lintegral_ofReal hi hnn]
    have h_lim_enn : Filter.Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t)) Filter.atTop
        (𝓝 (ENNReal.ofReal (∫ t in (0 : ℝ)..Real.pi, G t))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLHS_tend
    have h_iSup : (⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (bSeq n),
        ENNReal.ofReal (katoW t * logSincSecondDeriv t)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (katoW t * logSincSecondDeriv t) := by
      have hmono : Monotone fun n ↦ Set.Ioc (0 : ℝ) (bSeq n) := fun m n hmn ↦
        Set.Ioc_subset_Ioc_right (hb_mono hmn)
      have hind_mono : Monotone fun n : ℕ ↦
          (Set.Ioc (0 : ℝ) (bSeq n)).indicator
            (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) := fun m n hmn t ↦ by
        by_cases ht : t ∈ Set.Ioc (0 : ℝ) (bSeq m)
        · simp [Set.indicator_of_mem ht, Set.indicator_of_mem (hmono hmn ht)]
        · simp [Set.indicator_of_notMem ht]
      have hf_m : Measurable fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s) :=
        (hkW_m.mul measurable_logSincSecondDeriv).ennreal_ofReal
      have h_iSup_ind : (⨆ n : ℕ, (Set.Ioc (0 : ℝ) (bSeq n)).indicator
            (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s))) =
          (Set.Ioo (0 : ℝ) Real.pi).indicator
            (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) := by
        ext t
        rw [iSup_apply]
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) Real.pi
        · rw [Set.indicator_of_mem ht]
          rw [← hS_iUnion, Set.mem_iUnion] at ht
          obtain ⟨n₀, hn₀⟩ := ht
          refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le n₀ ?_)
          · by_cases hnt : t ∈ Set.Ioc (0 : ℝ) (bSeq n)
            · simp [Set.indicator_of_mem hnt]
            · simp [Set.indicator_of_notMem hnt]
          · simp [Set.indicator_of_mem hn₀]
        · rw [Set.indicator_of_notMem ht]
          have ht' : ∀ n : ℕ, t ∉ Set.Ioc (0 : ℝ) (bSeq n) := fun n hn ↦
            ht (hS_iUnion ▸ Set.mem_iUnion.2 ⟨n, hn⟩)
          exact le_antisymm (iSup_le fun n ↦ by rw [Set.indicator_of_notMem (ht' n)]) (by simp)
      have h_lhs_ind : (⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (bSeq n),
          ENNReal.ofReal (katoW t * logSincSecondDeriv t)) =
          ⨆ n : ℕ, ∫⁻ t, (Set.Ioc (0 : ℝ) (bSeq n)).indicator
            (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) t :=
        iSup_congr fun n ↦
          (lintegral_indicator measurableSet_Ioc
            (f := fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s))).symm
      calc (⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (bSeq n),
            ENNReal.ofReal (katoW t * logSincSecondDeriv t))
          = ⨆ n : ℕ, ∫⁻ t, (Set.Ioc (0 : ℝ) (bSeq n)).indicator
              (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) t := h_lhs_ind
        _ = ∫⁻ t, ⨆ n : ℕ, (Set.Ioc (0 : ℝ) (bSeq n)).indicator
              (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) t :=
            (lintegral_iSup (fun n ↦ hf_m.indicator measurableSet_Ioc) hind_mono).symm
        _ = ∫⁻ t, (Set.Ioo (0 : ℝ) Real.pi).indicator
              (fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s)) t := by
            congr 1; ext t; exact (iSup_apply ..).symm.trans (congrFun h_iSup_ind t)
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (katoW t * logSincSecondDeriv t) :=
            lintegral_indicator measurableSet_Ioo
              (f := fun s ↦ ENNReal.ofReal (katoW s * logSincSecondDeriv s))
    have h_mono_enn : Monotone fun n : ℕ ↦
        ENNReal.ofReal (∫ t in (0 : ℝ)..(bSeq n), katoW t * logSincSecondDeriv t) := by
      intro m n hmn
      dsimp only
      rw [← h_set_eq m, ← h_set_eq n]
      exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (hb_mono hmn))
    have h_sup_eq := tendsto_nhds_unique h_lim_enn (tendsto_atTop_iSup h_mono_enn)
    simp_rw [← h_set_eq] at h_sup_eq
    rw [h_iSup] at h_sup_eq
    exact h_sup_eq.symm
  have h_int_on : IntegrableOn (fun t ↦ katoW t * logSincSecondDeriv t) (Set.Ioo 0 Real.pi) := by
    refine ⟨(hkW_m.mul measurable_logSincSecondDeriv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae : (fun t ↦ ‖katoW t * logSincSecondDeriv t‖ₑ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
        fun t ↦ ENNReal.ofReal (katoW t * logSincSecondDeriv t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (katoW_mul_logSincSecondDeriv_nonneg ht)]
    rw [lintegral_congr_ae hae, h_enn]
    exact ENNReal.ofReal_lt_top
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      0 ≤ katoW t * logSincSecondDeriv t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katoW_mul_logSincSecondDeriv_nonneg ht
  have h_real_eq : ∫ t in Set.Ioo (0 : ℝ) Real.pi, katoW t * logSincSecondDeriv t =
      ∫ t in (0 : ℝ)..Real.pi, G t := by
    have he := ofReal_integral_eq_lintegral_ofReal h_int_on hnn
    rw [h_enn] at he
    have h1 : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) Real.pi, katoW t * logSincSecondDeriv t :=
      integral_nonneg_of_ae hnn
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, G t := by
      refine ge_of_tendsto' hLHS_tend fun n ↦ ?_
      refine intervalIntegral.integral_nonneg (hb_mem n).1.le fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact mul_nonneg (katoW_nonneg Real.pi_pos.le)
          (logSincSecondDeriv_nonneg ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩)
      · exact katoW_mul_logSincSecondDeriv_nonneg ⟨ht0, ht.2.trans_lt (hb_mem n).2⟩
    exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 he
  rw [h_real_eq, hG_int]
  field_simp [Real.pi_ne_zero]


/-- **Lemma (`lem:trace-and-rayleigh`, Rayleigh quotient `eq:a0-exact`)**:
$\langle e_0, T_{\mathrm{even}} e_0 \rangle = \mathrm{Si}(2\pi) + \frac{\mathrm{Cin}(2\pi)}{\pi} -
\frac{\pi}{2}$. -/
theorem inner_evenCosBasis_zero_katoTeven :
    (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re =
      sinIntegral (2 * Real.pi) + cosIntegralEin (2 * Real.pi) / Real.pi - Real.pi / 2 :=
  inner_evenCosBasis_zero_katoTeven_eq_katoW.trans integral_katoW_mul_logSincSecondDeriv

/-- **Lemma (`lem:trace-and-rayleigh`, numerical bounds `eq:tau-a0-numerical`)**:
$0.6232 < \langle e_0, T_{\mathrm{even}} e_0 \rangle.\mathrm{re} < 0.6234$. -/
theorem inner_evenCosBasis_zero_katoTeven_bounds :
    (0.6232 : ℝ) < (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re ∧
      (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re < (0.6234 : ℝ) := by
  rw [inner_evenCosBasis_zero_katoTeven]
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hsi := sinIntegral_two_pi_bounds
  have hcin := cosIntegralEin_two_pi_bounds
  have hcin_div_lo : (2.4376533 : ℝ) / (3.141593 : ℝ) < cosIntegralEin (2 * Real.pi) / Real.pi := by
    have : (2.4376533 : ℝ) / (3.141593 : ℝ) < (2.4376533 : ℝ) / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
    have : (2.4376533 : ℝ) / Real.pi < cosIntegralEin (2 * Real.pi) / Real.pi :=
      div_lt_div_of_pos_right hcin.1 Real.pi_pos
    linarith
  have hcin_div_hi : cosIntegralEin (2 * Real.pi) / Real.pi < (2.4376535 : ℝ) / (3.141592 : ℝ) := by
    have : cosIntegralEin (2 * Real.pi) / Real.pi < (2.4376535 : ℝ) / Real.pi :=
      div_lt_div_of_pos_right hcin.2 Real.pi_pos
    have : (2.4376535 : ℝ) / Real.pi < (2.4376535 : ℝ) / (3.141592 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
    linarith
  norm_num at hcin_div_lo hcin_div_hi
  constructor <;> linarith

/-- Lower bound $\|T_{\mathrm{even}}\| \ge 0.62$ (Section 1, line 209), obtained from the
Rayleigh quotient $a_0 = \langle e_0, T_{\mathrm{even}} e_0 \rangle > 0.6232$. -/
theorem ge_norm_katoTeven : (0.62 : ℝ) ≤ ‖katoTeven‖ := by
  have ha0 := inner_evenCosBasis_zero_katoTeven_bounds.1
  have he0_norm : ‖evenCosBasis 0‖ = 1 := evenCosBasis.orthonormal.1 0
  have hbound : (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re ≤ ‖katoTeven‖ := by
    calc (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re
        ≤ ‖⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖evenCosBasis 0‖ * ‖katoTeven (evenCosBasis 0)‖ := norm_inner_le_norm _ _
      _ ≤ ‖evenCosBasis 0‖ * (‖katoTeven‖ * ‖evenCosBasis 0‖) :=
          mul_le_mul_of_nonneg_left (katoTeven.le_opNorm _) (norm_nonneg _)
      _ = ‖katoTeven‖ := by rw [he0_norm, mul_one, one_mul]
  linarith

end RayleighQuotient

end Papers.arxiv_2608_07805

