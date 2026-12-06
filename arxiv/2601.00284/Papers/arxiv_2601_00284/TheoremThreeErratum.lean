module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00284.InnovationKernels
public import Papers.arxiv_2601_00284.LagWindowCov

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Proof-of-Theorem-3.3 Discrepancy and Sharp Cauchy-Schwarz / Parseval Repair

This module formalizes the mathematical discrepancy in the proof of Theorem 3.3 in
Appendix C of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the
spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`,
`spectral_NN.tex`, lines 1775–1797), together with the sharp repaired bounds:

* `literalUnnormalizedA1`, `normalizedTruncSpectralKernel`: the literal unnormalized $A_1(q)$
  term from lines 1775–1781 and its $(2\pi)^{-1}$-normalized repair;
* `exists_literalUnnormalizedA1_erratum_witness`: explicit proof on `witnessWhiteNoise` that
  $A_1(q) = (2\pi - 1)\|c_0^Z\|_{\mathcal{S}} > 0$ fails to converge to $0$, violates the
  unscaled inequality $A_1^2 \le \int_{-\pi}^{\pi} \|\cdots\|_{\mathcal{S}}^2\, d\theta$, while
  the tail bound $2\pi \sum_{|h|>q} \|c_h^Z\|_{\mathcal{S}}^2$ vanishes for every $q$;
* `sq_intervalIntegral_norm_le_two_pi_mul_integral_sq`: sharp Cauchy-Schwarz bound restoring
  the missing $2\pi$ factor;
* `repaired_normalized_A1_parseval_and_tendsto`: exact $(2\pi)^{-1}$-normalized Parseval
  identity $2\pi \int_{-\pi}^\pi \|f^X(\theta) - S_{q,\mathrm{norm}}(\theta)\|_{\mathcal{S}}^2
  \, d\theta = \sum_{|h| > q} \|c_h^X\|_{\mathcal{S}}^2$ and convergence $A_{1,\mathrm{norm}}(q)
  \to 0$.

## Source correspondence

* `spectral_NN.tex` (proof of Theorem 3.3, lines 1771–1798).

## Formalization Notes

* **Proof of Theorem 3.3 (`spectral_NN.tex`, lines 1775–1797)**: omits $(2\pi)^{-1}$ on
  $\sum_{|h|\le q} C_h^X \exp(-\mi h\theta)$ in $A_1$, omits $2\pi$ in Cauchy-Schwarz on line
  1785, and misplaces $2\pi$ in the Parseval identity on line 1796.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem neg_pi_le_pi_te : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private theorem two_pi_pos_te : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private noncomputable abbrev fMuTE : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private theorem fmTE : IsFiniteMeasure fMuTE :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

section ProofOfTheoremThreeErratum

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Literal unnormalized $A_1(q)$ integral from lines 1775-1781 of `spectral_NN.tex`, omitting
$(2\pi)^{-1}$ on $\sum_{|h| \le q} C_h^X \exp(-\mi h \theta)$. -/
noncomputable def literalUnnormalizedA1 (q : ℕ) (P : L2QProcess Q Ω μ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ -
    ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • autocovKernel P h‖

/-- Normalized truncated spectral density kernel
$\frac{1}{2\pi} \sum_{|h| \le q} e^{-\mi h \theta} c_h^P$ repairing $A_1$. -/
noncomputable def normalizedTruncSpectralKernel (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : L2QQ Q :=
  ∑ h ∈ Finset.Icc (-(q : ℤ)) q, spectralWeight h θ • autocovKernel P h

theorem normalizedTruncSpectralKernel_def (q : ℕ) (P : L2QProcess Q Ω μ) (θ : ℝ) :
    normalizedTruncSpectralKernel q P θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q, spectralWeight h θ • autocovKernel P h := by rfl

private theorem continuous_normalizedTruncSpectralKernel (q : ℕ) (P : L2QProcess Q Ω μ) :
    Continuous (normalizedTruncSpectralKernel q P) := by
  rw [show normalizedTruncSpectralKernel q P = fun θ ↦
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q, spectralWeight h θ • autocovKernel P h from
    funext (normalizedTruncSpectralKernel_def q P)]
  have hw (h : ℤ) : Continuous fun θ ↦ spectralWeight h θ := by
    rw [show spectralWeight h = fun θ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) from funext (spectralWeight_def h)]
    fun_prop
  fun_prop

private theorem norm_witnessWhiteNoise_autocov_zero_pos :
    0 < ‖autocovKernel witnessWhiteNoise 0‖ := by
  have h1 : l2Inner (autocovOp witnessWhiteNoise 0 (cosineMode 0)) (cosineMode 0) = 1 := by
    have hc := ((hasSum_autocovKernel_witnessWhiteNoise_zero.mapL
      (kernelCLMMap (Q := unitCubeDomain 1))).mapL
        (ContinuousLinearMap.apply ℂ (L2Q (unitCubeDomain 1)) (cosineMode 0))).mapL
        (innerSL ℂ (cosineMode 0))
    simp only [ContinuousLinearMap.apply_apply] at hc
    have hpt : (fun m : ℕ ↦ (innerSL ℂ (cosineMode 0))
        ((kernelCLMMap (((4 : ℝ)⁻¹ ^ m : ℂ) • tensorKernel (cosineMode m) (cosineMode m)))
          (cosineMode 0))) = fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0 := by
      ext m
      simp only [kernelCLMMap_apply, kernelCLM_smul, smul_apply, kernelCLM_tensorKernel,
        innerSL_apply_apply, inner_smul_right, l2Inner_def]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [orthonormal_cosineMode.1 0]
      · simp [hm, orthonormal_cosineMode.2 hm.symm]
    rw [hpt] at hc
    simpa [← l2Inner_def, autocovOp_def] using hc.unique (hasSum_ite_eq 0 (1 : ℂ))
  by_contra! hle
  have hz : autocovKernel witnessWhiteNoise 0 = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [autocovOp_def, hz, kernelCLM_zero, zero_apply, l2Inner_zero_left] at h1
  exact zero_ne_one h1

/-- **Formal counterexample (`spectral_NN.tex`, proof of Theorem 3.3, lines 1775–1797)**: on the
unit-interval Gaussian white noise process `witnessWhiteNoise`, for EVERY $q \in \mathbb{N}$:
1. the literal $A_1(q)$ equals $(2\pi - 1) \|c_0^Z\|_{\mathcal{S}} > 0$ and fails to converge to
   $0$ as $q \to \infty$;
2. the unguarded Cauchy-Schwarz step $A_1^2 \le \int_{-\pi}^\pi \|f^X - \sum_{|h| \le q} c_h^X
   e^{-\mi h \theta}\|_{\mathcal{S}}^2\, d\theta$ (line 1785, missing factor $2\pi$) strictly
   fails;
3. the tail bound $2\pi \sum_{|h| > q} \|c_h^X\|_{\mathcal{S}}^2$ (line 1796) equals $0$ while
   $A_1(q)^2 > 0$. -/
theorem exists_literalUnnormalizedA1_erratum_witness :
    IsMeanZeroWeaklyStationary witnessWhiteNoise ∧
      IsRealValuedProcess witnessWhiteNoise ∧
      SummableAutocovKernel witnessWhiteNoise ∧
      HasLagWindowDecay truncKernel witnessWhiteNoise ∧
      (∀ q : ℕ,
        literalUnnormalizedA1 q witnessWhiteNoise =
          (2 * Real.pi - 1) * ‖autocovKernel witnessWhiteNoise 0‖ ∧
        0 < literalUnnormalizedA1 q witnessWhiteNoise ∧
        (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel witnessWhiteNoise θ -
          ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
            Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
              autocovKernel witnessWhiteNoise h‖ ^ 2) <
          (literalUnnormalizedA1 q witnessWhiteNoise) ^ 2 ∧
        2 * Real.pi * (∑' h : {h : ℤ // (q : ℤ) < |h|},
          ‖autocovKernel witnessWhiteNoise h.1‖ ^ 2) = 0) ∧
      ¬ Tendsto (fun q : ℕ ↦ literalUnnormalizedA1 q witnessWhiteNoise) atTop (nhds 0) := by
  have hWN2 := ((isWhiteNoiseProcess_iff _).mp isWhiteNoiseProcess_witnessWhiteNoise).2
  have hc0_pos : 0 < ‖autocovKernel witnessWhiteNoise 0‖ := norm_witnessWhiteNoise_autocov_zero_pos
  have hpi2 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hconst_diff (q : ℕ) (θ : ℝ) :
      spectralDensityKernel witnessWhiteNoise θ -
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q, Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          autocovKernel witnessWhiteNoise h =
        (((2 * Real.pi)⁻¹ - 1 : ℝ) : ℂ) • autocovKernel witnessWhiteNoise 0 := by
    rw [spectralDensityKernel_of_isWhiteNoiseProcess isWhiteNoiseProcess_witnessWhiteNoise θ,
      Finset.sum_eq_single (0 : ℤ) (fun h _ hh ↦ by simp [hWN2 h hh])
        (fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0)]
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]
    nth_rw 2 [← one_smul ℂ (autocovKernel witnessWhiteNoise 0)]
    rw [← sub_smul]; push_cast; rfl
  have hnorm_pt (q : ℕ) (θ : ℝ) :
      ‖spectralDensityKernel witnessWhiteNoise θ -
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q, Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          autocovKernel witnessWhiteNoise h‖ =
        (1 - (2 * Real.pi)⁻¹) * ‖autocovKernel witnessWhiteNoise 0‖ := by
    rw [hconst_diff q θ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hpi2.le))]; ring
  have hA1 (q : ℕ) :
      literalUnnormalizedA1 q witnessWhiteNoise =
        (2 * Real.pi - 1) * ‖autocovKernel witnessWhiteNoise 0‖ := by
    rw [literalUnnormalizedA1]; simp_rw [hnorm_pt q, intervalIntegral.integral_const, smul_eq_mul]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [two_pi_pos_te.ne']
  have hclaim : ∀ q : ℕ,
      literalUnnormalizedA1 q witnessWhiteNoise =
        (2 * Real.pi - 1) * ‖autocovKernel witnessWhiteNoise 0‖ ∧
      0 < literalUnnormalizedA1 q witnessWhiteNoise ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel witnessWhiteNoise θ -
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q, Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          autocovKernel witnessWhiteNoise h‖ ^ 2) <
        (literalUnnormalizedA1 q witnessWhiteNoise) ^ 2 ∧
      2 * Real.pi * (∑' h : {h : ℤ // (q : ℤ) < |h|},
        ‖autocovKernel witnessWhiteNoise h.1‖ ^ 2) = 0 := fun q ↦ by
    have hA1_pos : 0 < literalUnnormalizedA1 q witnessWhiteNoise := by
      rw [hA1 q]; exact mul_pos (by linarith) hc0_pos
    have hL2 : (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel witnessWhiteNoise θ -
        ∑ h ∈ Finset.Icc (-(q : ℤ)) q, Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          autocovKernel witnessWhiteNoise h‖ ^ 2) =
        (literalUnnormalizedA1 q witnessWhiteNoise) ^ 2 / (2 * Real.pi) := by
      simp_rw [hnorm_pt q, intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - -Real.pi = 2 * Real.pi by ring, hA1 q]
      field_simp [two_pi_pos_te.ne']
    have hlt : (literalUnnormalizedA1 q witnessWhiteNoise) ^ 2 / (2 * Real.pi) <
        (literalUnnormalizedA1 q witnessWhiteNoise) ^ 2 :=
      div_lt_self (sq_pos_of_pos hA1_pos) hpi2
    have htail0 : 2 * Real.pi * (∑' h : {h : ℤ // (q : ℤ) < |h|},
        ‖autocovKernel witnessWhiteNoise h.1‖ ^ 2) = 0 := by
      have hz : (fun h : {h : ℤ // (q : ℤ) < |h|} ↦
          ‖autocovKernel witnessWhiteNoise h.1‖ ^ 2) = fun _ ↦ 0 := funext fun ⟨h, hh⟩ ↦ by
        have hne : h ≠ 0 := fun h0 ↦ by subst h0; simp at hh; omega
        simp [hWN2 h hne]
      rw [hz, tsum_zero, mul_zero]
    exact ⟨hA1 q, hA1_pos, hL2 ▸ hlt, htail0⟩
  refine ⟨isMeanZeroWeaklyStationary_witnessWhiteNoise, isRealValuedProcess_witnessWhiteNoise,
    summableAutocovKernel_of_isWhiteNoiseProcess isWhiteNoiseProcess_witnessWhiteNoise,
    hasLagWindowDecay_trunc witnessWhiteNoise, hclaim, fun hlim ↦ ?_⟩
  have hconst : (fun q : ℕ ↦ literalUnnormalizedA1 q witnessWhiteNoise) =
      fun _ ↦ (2 * Real.pi - 1) * ‖autocovKernel witnessWhiteNoise 0‖ := funext hA1
  rw [hconst] at hlim
  exact ((mul_pos (by linarith) hc0_pos).ne' (tendsto_nhds_unique hlim tendsto_const_nhds).symm)

private theorem sq_intervalIntegral_norm_le_sub_mul {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {G : ℝ → E} (hG : MemLp G 2 (volume.restrict (Set.Ioc a b))) :
    (∫ θ in a..b, ‖G θ‖) ^ 2 ≤ (b - a) * ∫ θ in a..b, ‖G θ‖ ^ 2 := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hG.norm
  simpa only [one_mul, one_pow, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] using hcs

/-- **Repaired Cauchy-Schwarz bound on $[-\pi, \pi]$** (restoring the missing $2\pi$ factor from
`spectral_NN.tex`, line 1785):
$\left(\int_{-\pi}^\pi \|G(\theta)\| \, d\theta\right)^2 \le
2\pi \int_{-\pi}^\pi \|G(\theta)\|^2 \, d\theta$. -/
theorem sq_intervalIntegral_norm_le_two_pi_mul_integral_sq {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E} (hG : MemLp G 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    (∫ θ in (-Real.pi)..Real.pi, ‖G θ‖) ^ 2 ≤
      2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi, ‖G θ‖ ^ 2 := by
  have := fmTE
  have hsub := sq_intervalIntegral_norm_le_sub_mul neg_pi_le_pi_te hG
  simpa only [show Real.pi - -Real.pi = 2 * Real.pi by ring] using hsub

private theorem intervalIntegral_spectralWeight_mul_star (h k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, spectralWeight h θ * star (spectralWeight k θ)) =
      if h = k then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) else 0 := by
  have hprod (θ : ℝ) : spectralWeight h θ * star (spectralWeight k θ) =
      (((4 * Real.pi ^ 2)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((k - h : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [spectralWeight_def, star_spectralWeight, spectralWeight_def]
    calc _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-(((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) := by ring
      _ = (((4 * Real.pi ^ 2)⁻¹ : ℝ) : ℂ) *
            Complex.exp (((k - h : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1
          · push_cast; ring
          · congr 1; push_cast; ring
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  split_ifs with hhk
  · subst hhk
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; field_simp [Real.pi_pos.ne']; ring
  · set n : ℤ := k - h
    have hc0 : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hhk))) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (fun x : ℝ ↦
        ((n : ℂ) * Complex.I)⁻¹ * Complex.exp ((n : ℂ) * ((x : ℂ) * Complex.I)))
        (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ ↦ by
      have hl := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_mul (n : ℂ)
      simp only [id_eq, Complex.ofReal_one, one_mul] at hl
      exact (((Complex.hasDerivAt_exp _).comp θ hl).const_mul ((n : ℂ) * Complex.I)⁻¹).congr_deriv
        (by rw [mul_comm (Complex.exp _) ((n : ℂ) * Complex.I), inv_mul_cancel_left₀ hc0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (μ := volume) _ _),
      show (n : ℂ) * ((Real.pi : ℂ) * Complex.I) = (n : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, mul_zero]

private theorem norm_spectralDensityKernel_sub_normalizedTrunc_le (P : L2QProcess Q Ω μ)
    (hP : SummableAutocovKernel P) (q : ℕ) (θ : ℝ) :
    ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖ ≤
      (2 * Real.pi)⁻¹ * ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ := by
  let S := {h : ℤ // (q : ℤ) < |h|}
  have hmem (h : ℤ) : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↔ (q : ℤ) < |h| := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, lt_abs]; omega
  have hsub : spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ =
      ∑' h : S, spectralWeight h.1 θ • autocovKernel P h.1 := by
    have hsp := (summable_spectral_term hP θ).sum_add_tsum_compl (s := Finset.Icc (-(q : ℤ)) q)
    rw [(hasSum_spectralDensityKernel hP θ).tsum_eq] at hsp
    have heq := (eq_sub_of_add_eq' hsp).symm
    rw [← normalizedTruncSpectralKernel_def] at heq
    exact heq.trans ((Equiv.subtypeEquiv (Equiv.refl ℤ) hmem).tsum_eq
      fun x : S ↦ spectralWeight x.1 θ • autocovKernel P x.1)
  have hS_norm : Summable fun h : S ↦ ‖spectralWeight h.1 θ • autocovKernel P h.1‖ := by
    simp only [norm_smul, norm_spectralWeight]
    exact (hP.comp_injective Subtype.val_injective).mul_left (2 * Real.pi)⁻¹
  rw [hsub]
  calc ‖∑' h : S, spectralWeight h.1 θ • autocovKernel P h.1‖
      ≤ ∑' h : S, ‖spectralWeight h.1 θ • autocovKernel P h.1‖ := norm_tsum_le_tsum_norm hS_norm
    _ = (2 * Real.pi)⁻¹ * ∑' h : S, ‖autocovKernel P h.1‖ := by
        simp_rw [norm_smul, norm_spectralWeight, tsum_mul_left]

private theorem two_pi_mul_integral_norm_sq_tail (P : L2QProcess Q Ω μ)
    (hP : SummableAutocovKernel P) (q : ℕ) :
    2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖ ^ 2 =
      ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ ^ 2 := by
  let S := {h : ℤ // (q : ℤ) < |h|}
  let R (θ : ℝ) : L2QQ Q := spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ
  have hP_S : Summable fun h : S ↦ ‖autocovKernel P h.1‖ :=
    hP.comp_injective Subtype.val_injective
  let B : ℝ := ∑' h : S, ‖autocovKernel P h.1‖
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hP_sq : Summable fun h : S ↦ ‖autocovKernel P h.1‖ ^ 2 :=
    (hP_S.mul_left B).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun h ↦ by
      rw [sq, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hP_S.le_tsum h fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have hmem (h : ℤ) : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↔ (q : ℤ) < |h| := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, lt_abs]; omega
  have hR_def (θ : ℝ) : R θ = ∑' h : S, spectralWeight h.1 θ • autocovKernel P h.1 := by
    have hsp :=
      (summable_spectral_term hP θ).sum_add_tsum_compl (s := Finset.Icc (-(q : ℤ)) q)
    rw [(hasSum_spectralDensityKernel hP θ).tsum_eq] at hsp
    have heq := (eq_sub_of_add_eq' hsp).symm
    rw [← normalizedTruncSpectralKernel_def] at heq
    exact heq.trans ((Equiv.subtypeEquiv (Equiv.refl ℤ) hmem).tsum_eq
      fun x : S ↦ spectralWeight x.1 θ • autocovKernel P x.1)
  let I (N : ℕ) : Finset S := (Finset.Icc (-(N : ℤ)) N).subtype (fun h : ℤ ↦ (q : ℤ) < |h|)
  let T (N : ℕ) (θ : ℝ) : L2QQ Q := ∑ h ∈ I N, spectralWeight h.1 θ • autocovKernel P h.1
  have hw (h : ℤ) : Continuous fun θ : ℝ ↦ spectralWeight h θ := by
    rw [show spectralWeight h = fun θ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) from funext (spectralWeight_def h)]
    fun_prop
  have hT_cont (N : ℕ) : Continuous (T N) := by
    rw [show T N = fun θ ↦ ∑ h ∈ I N, spectralWeight h.1 θ • autocovKernel P h.1 from rfl]
    fun_prop
  have hR_cont : Continuous R :=
    (continuous_spectralDensityKernel hP).sub (continuous_normalizedTruncSpectralKernel q P)
  have hT_parseval (N : ℕ) : 2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi, ‖T N θ‖ ^ 2 =
      ∑ h ∈ I N, ‖autocovKernel P h.1‖ ^ 2 := by
    have hpt (θ : ℝ) : ((‖T N θ‖ ^ 2 : ℝ) : ℂ) = ∑ h ∈ I N, ∑ k ∈ I N,
        (spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
          hsInner (autocovKernel P h.1) (autocovKernel P k.1) := by
      rw [Complex.ofReal_pow, ← hsInner_self (T N θ)]
      dsimp only [T]
      rw [hsInner_def, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← hsInner_def, ← Complex.star_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_sq : IntervalIntegrable (fun θ ↦ ‖T N θ‖ ^ 2) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ ↦ ‖T N θ‖ ^ 2).intervalIntegrable _ _
    have hint_hk (h k : S) : IntervalIntegrable (fun θ : ℝ ↦
        (spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
          hsInner (autocovKernel P h.1) (autocovKernel P k.1)) volume (-Real.pi) Real.pi :=
      (((hw h.1).mul (continuous_star.comp (hw k.1))).mul continuous_const).intervalIntegrable _ _
    have hc_int : ((∫ θ in (-Real.pi)..Real.pi, ‖T N θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ I N, ∑ k ∈ I N,
          (∫ θ in (-Real.pi)..Real.pi, spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
            hsInner (autocovKernel P h.1) (autocovKernel P k.1) := by
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm hint_sq
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm, intervalIntegral.integral_congr fun θ _ ↦ hpt θ]
      rw [intervalIntegral.integral_finsetSum (f := fun (h : S) (θ : ℝ) ↦ ∑ k ∈ I N,
        (spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
          hsInner (autocovKernel P h.1) (autocovKernel P k.1)) fun h _ ↦
            (by fun_prop : Continuous fun θ : ℝ ↦ ∑ k ∈ I N,
              (spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
                hsInner (autocovKernel P h.1) (autocovKernel P k.1)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (f := fun (k : S) (θ : ℝ) ↦
        (spectralWeight h.1 θ * star (spectralWeight k.1 θ)) *
          hsInner (autocovKernel P h.1) (autocovKernel P k.1)) fun k _ ↦ hint_hk h k]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_mul_const _ _
    simp_rw [intervalIntegral_spectralWeight_mul_star] at hc_int
    have hdiag : ((∫ θ in (-Real.pi)..Real.pi, ‖T N θ‖ ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi)⁻¹ * ∑ h ∈ I N, ‖autocovKernel P h.1‖ ^ 2 : ℝ) : ℂ) := by
      refine hc_int.trans ?_
      have hs : ∑ h ∈ I N, ∑ k ∈ I N,
          (if h.1 = k.1 then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) else 0) *
            hsInner (autocovKernel P h.1) (autocovKernel P k.1) =
          ∑ h ∈ I N, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((‖autocovKernel P h.1‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have heq_ite (k : S) : (if h.1 = k.1 then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) else 0) *
            hsInner (autocovKernel P h.1) (autocovKernel P k.1) =
            if k = h then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              hsInner (autocovKernel P h.1) (autocovKernel P k.1) else 0 := by
          by_cases hhk : k = h
          · subst hhk; simp
          · simp [hhk, show h.1 ≠ k.1 from fun he ↦ hhk (Subtype.ext he.symm)]
        simp_rw [heq_ite]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hn ↦ (hn hh).elim, hsInner_self,
          Complex.ofReal_pow]
      rw [hs, ← Finset.mul_sum]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_sum]
    have hre := Complex.ofReal_inj.mp hdiag
    rw [hre, ← mul_assoc, mul_inv_cancel₀ two_pi_pos_te.ne', one_mul]
  have hRHS : Tendsto (fun N : ℕ ↦ ∑ h ∈ I N, ‖autocovKernel P h.1‖ ^ 2) atTop
      (nhds (∑' h : S, ‖autocovKernel P h.1‖ ^ 2)) := by
    have hI_top : Tendsto I atTop atTop := tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup (fun h : S ↦ h.1.natAbs), fun N hN h hs ↦ Finset.mem_subtype.mpr <|
        Finset.mem_Icc.mpr <| abs_le.mp <| by
          rw [← Int.natCast_natAbs h.1]
          exact_mod_cast (Finset.le_sup (f := fun h : S ↦ h.1.natAbs) hs).trans hN⟩
    exact hP_sq.hasSum.comp hI_top
  let tail (N : ℕ) : ℝ := ∑' h : S, if h ∈ I N then 0 else ‖autocovKernel P h.1‖
  have htail_lim : Tendsto tail atTop (nhds 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hP_S
      (f := fun N (h : S) ↦ if h ∈ I N then 0 else ‖autocovKernel P h.1‖)
      (g := fun _ ↦ (0 : ℝ))
      (fun h ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨h.1.natAbs, fun N hN ↦ by
        have hm : h ∈ I N := Finset.mem_subtype.mpr (Finset.mem_Icc.mpr (abs_le.mp (by
          rw [← Int.natCast_natAbs h.1]; exact_mod_cast hN)))
        simp [hm]⟩))
      (Eventually.of_forall fun N h ↦ by split_ifs <;> simp)
    simpa only [tsum_zero] using h0
  have hR_bd (θ : ℝ) : ‖R θ‖ ≤ (2 * Real.pi)⁻¹ * B :=
    norm_spectralDensityKernel_sub_normalizedTrunc_le P hP q θ
  have hT_bd (N : ℕ) (θ : ℝ) : ‖T N θ‖ ≤ (2 * Real.pi)⁻¹ * B := by
    dsimp only [T]
    calc ‖∑ h ∈ I N, spectralWeight h.1 θ • autocovKernel P h.1‖
        ≤ ∑ h ∈ I N, ‖spectralWeight h.1 θ • autocovKernel P h.1‖ := norm_sum_le _ _
      _ = (2 * Real.pi)⁻¹ * ∑ h ∈ I N, ‖autocovKernel P h.1‖ := by
          simp_rw [norm_smul, norm_spectralWeight, Finset.mul_sum]
      _ ≤ (2 * Real.pi)⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hP_S.sum_le_tsum (I N) fun _ _ ↦ norm_nonneg _) (by positivity)
  have hdiff_bd (N : ℕ) (θ : ℝ) : ‖R θ - T N θ‖ ≤ (2 * Real.pi)⁻¹ * tail N := by
    have hS : Summable fun h : S ↦ spectralWeight h.1 θ • autocovKernel P h.1 :=
      (summable_spectral_term hP θ).comp_injective Subtype.val_injective
    have hsub : R θ - T N θ =
        ∑' h : ↥(I N : Set S)ᶜ, spectralWeight h.1.1 θ • autocovKernel P h.1.1 := by
      have hsp := hS.sum_add_tsum_compl (s := I N)
      rw [← hR_def θ] at hsp
      exact (eq_sub_of_add_eq' hsp).symm
    have hS_compl_norm : Summable fun h : ↥(I N : Set S)ᶜ ↦
        ‖spectralWeight h.1.1 θ • autocovKernel P h.1.1‖ := by
      simp only [norm_smul, norm_spectralWeight]
      exact (hP_S.comp_injective Subtype.val_injective).mul_left (2 * Real.pi)⁻¹
    have htail_eq : ∑' h : ↥(I N : Set S)ᶜ, ‖spectralWeight h.1.1 θ • autocovKernel P h.1.1‖ =
        (2 * Real.pi)⁻¹ * tail N := by
      have h1 : (fun h : ↥(I N : Set S)ᶜ ↦ ‖spectralWeight h.1.1 θ • autocovKernel P h.1.1‖) =
          fun h ↦ (2 * Real.pi)⁻¹ * ‖autocovKernel P h.1.1‖ := funext fun h ↦ by
        rw [norm_smul, norm_spectralWeight]
      rw [h1, tsum_mul_left, tsum_subtype (I N : Set S)ᶜ (fun h : S ↦ ‖autocovKernel P h.1‖)]
      congr 1; refine tsum_congr fun h ↦ ?_; rw [Set.indicator_apply]
      by_cases hm : h ∈ I N <;> simp [hm]
    rw [hsub]
    exact (norm_tsum_le_tsum_norm hS_compl_norm).trans_eq htail_eq
  have hLHS : Tendsto (fun N : ℕ ↦ 2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi, ‖T N θ‖ ^ 2) atTop
      (nhds (2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi, ‖R θ‖ ^ 2)) := by
    have hlim_int : Tendsto (fun N : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, ‖T N θ‖ ^ 2) atTop
        (nhds (∫ θ in (-Real.pi)..Real.pi, ‖R θ‖ ^ 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
        simpa only [mul_zero] using htail_lim.const_mul (2 * Real.pi * (2 * ((2 * Real.pi)⁻¹ * B) *
          (2 * Real.pi)⁻¹)))
      have hiR : IntervalIntegrable (fun θ ↦ ‖R θ‖ ^ 2) volume (-Real.pi) Real.pi :=
        (by fun_prop : Continuous fun θ ↦ ‖R θ‖ ^ 2).intervalIntegrable _ _
      have hiT : IntervalIntegrable (fun θ ↦ ‖T N θ‖ ^ 2) volume (-Real.pi) Real.pi :=
        (by fun_prop : Continuous fun θ ↦ ‖T N θ‖ ^ 2).intervalIntegrable _ _
      rw [norm_sub_rev, ← intervalIntegral.integral_sub hiR hiT]
      have hpt_sq (θ : ℝ) : |‖R θ‖ ^ 2 - ‖T N θ‖ ^ 2| ≤
          2 * ((2 * Real.pi)⁻¹ * B) * ((2 * Real.pi)⁻¹ * tail N) := by
        have h1 : |‖R θ‖ - ‖T N θ‖| ≤ (2 * Real.pi)⁻¹ * tail N :=
          (abs_norm_sub_norm_le _ _).trans (hdiff_bd N θ)
        have h2 : |‖R θ‖ + ‖T N θ‖| ≤ 2 * ((2 * Real.pi)⁻¹ * B) := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          linarith [hR_bd θ, hT_bd N θ]
        calc |‖R θ‖ ^ 2 - ‖T N θ‖ ^ 2| = |‖R θ‖ + ‖T N θ‖| * |‖R θ‖ - ‖T N θ‖| := by
              rw [sq_sub_sq, abs_mul]
          _ ≤ 2 * ((2 * Real.pi)⁻¹ * B) * ((2 * Real.pi)⁻¹ * tail N) :=
              mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      calc ‖∫ θ in (-Real.pi)..Real.pi, (‖R θ‖ ^ 2 - ‖T N θ‖ ^ 2)‖
          ≤ ∫ θ in (-Real.pi)..Real.pi, ‖‖R θ‖ ^ 2 - ‖T N θ‖ ^ 2‖ :=
            intervalIntegral.norm_integral_le_integral_norm neg_pi_le_pi_te
        _ ≤ ∫ _ in (-Real.pi)..Real.pi,
              2 * ((2 * Real.pi)⁻¹ * B) * ((2 * Real.pi)⁻¹ * tail N) :=
            intervalIntegral.integral_mono_on neg_pi_le_pi_te (hiR.sub hiT).norm
              intervalIntegrable_const fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hpt_sq θ
        _ = 2 * Real.pi * (2 * ((2 * Real.pi)⁻¹ * B) * (2 * Real.pi)⁻¹) * tail N := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show Real.pi - -Real.pi = 2 * Real.pi by ring]; ring
    exact hlim_int.const_mul (2 * Real.pi)
  exact tendsto_nhds_unique (hLHS.congr fun N ↦ hT_parseval N) hRHS

/-- **Repaired Theorem 3 (Theorem 3.3) proof step (`spectral_NN.tex`, lines 1785–1798)**:
restoring `(2π)⁻¹` in `normalizedTruncSpectralKernel` and the missing `2π` Cauchy-Schwarz factor
yields:
1. $A_{1,\mathrm{norm}}(q)^2 \le 2\pi \int_{-\pi}^\pi \|f^X(\theta) - S_{q,\mathrm{norm}}(\theta)
   \|_{\mathcal{S}}^2\, d\theta$,
2. $2\pi \int_{-\pi}^\pi \|f^X(\theta) - S_{q,\mathrm{norm}}(\theta)\|_{\mathcal{S}}^2\, d\theta =
   \sum_{|h| > q} \|c_h^X\|_{\mathcal{S}}^2$,
3. $A_{1,\mathrm{norm}}(q) \to 0$ as $q \to \infty$. -/
theorem repaired_normalized_A1_parseval_and_tendsto (P : L2QProcess Q Ω μ)
    (hP : SummableAutocovKernel P) :
    (∀ q : ℕ,
      (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖) ^ 2 ≤
        2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi,
          ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖ ^ 2 ∧
      2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi,
          ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖ ^ 2 =
        ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ ^ 2) ∧
    Tendsto (fun q : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
      ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖) atTop (nhds 0) := by
  have h1 : ∀ q : ℕ, (∫ θ in (-Real.pi)..Real.pi,
      ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖) ^ 2 ≤
      2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖ ^ 2 := fun q ↦ by
    have := fmTE
    have hc : Continuous (fun θ ↦
        spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ) :=
      (continuous_spectralDensityKernel hP).sub (continuous_normalizedTruncSpectralKernel q P)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine sq_intervalIntegral_norm_le_two_pi_mul_integral_sq
      (MemLp.of_bound hc.aestronglyMeasurable C ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hC θ (Set.Ioc_subset_Icc_self hθ)
  refine ⟨fun q ↦ ⟨h1 q, two_pi_mul_integral_norm_sq_tail P hP q⟩, ?_⟩
  have htail_lim : Tendsto (fun q : ℕ ↦ ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0)
      atTop (nhds 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hP
      (f := fun q h ↦ if q < h.natAbs then ‖autocovKernel P h‖ else 0) (g := fun _ ↦ (0 : ℝ))
      (fun h ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨h.natAbs, fun q hq ↦ by
        simp [not_lt.mpr hq]⟩))
      (Eventually.of_forall fun q h ↦ by split_ifs <;> simp)
    simpa only [tsum_zero] using h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) htail_lim
  rw [sub_zero, Real.norm_of_nonneg (intervalIntegral.integral_nonneg neg_pi_le_pi_te
    fun _ _ ↦ norm_nonneg _)]
  have hc : Continuous (fun θ ↦
      spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ) :=
    (continuous_spectralDensityKernel hP).sub (continuous_normalizedTruncSpectralKernel q P)
  have htail_eq : ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ =
      ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0 := by
    have hmem (h : ℤ) : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↔ (q : ℤ) < |h| := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, lt_abs]; omega
    have heq := (Equiv.subtypeEquiv (Equiv.refl ℤ) hmem).tsum_eq
      fun x : {h : ℤ // (q : ℤ) < |h|} ↦ ‖autocovKernel P x.1‖
    have heq' : (∑' x : ↥(Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ, ‖autocovKernel P x.1‖) =
        ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ := heq
    rw [← heq', tsum_subtype (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ (fun h ↦ ‖autocovKernel P h‖)]
    refine tsum_congr fun h ↦ ?_; rw [Set.indicator_apply]
    have hmem' : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ ↔ q < h.natAbs := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
    by_cases hq' : q < h.natAbs
    · have hm : h ∈ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ := hmem'.mpr hq'
      simp only [hm, hq', ↓reduceIte]
    · have hm : h ∉ (Finset.Icc (-(q : ℤ)) q : Set ℤ)ᶜ := mt hmem'.mp hq'
      simp only [hm, hq', ↓reduceIte]
  calc (∫ θ in (-Real.pi)..Real.pi,
        ‖spectralDensityKernel P θ - normalizedTruncSpectralKernel q P θ‖)
      ≤ ∫ _ in (-Real.pi)..Real.pi,
          ((2 * Real.pi)⁻¹ * ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖) :=
        intervalIntegral.integral_mono_on neg_pi_le_pi_te
          (hc.norm.intervalIntegrable (μ := volume) (-Real.pi) Real.pi) intervalIntegrable_const
          fun θ _ ↦ norm_spectralDensityKernel_sub_normalizedTrunc_le P hP q θ
    _ = ∑' h : {h : ℤ // (q : ℤ) < |h|}, ‖autocovKernel P h.1‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc,
          mul_inv_cancel₀ two_pi_pos_te.ne', one_mul]
    _ = ∑' h : ℤ, if q < h.natAbs then ‖autocovKernel P h‖ else 0 := htail_eq

end ProofOfTheoremThreeErratum

end Papers.arxiv_2601_00284
